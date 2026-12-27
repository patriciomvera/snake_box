import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15435874358) (lf 90119) (lf 90119)) (lf 7315365933) (lf 14832804051) (lf 8657969249)) (node (lf 43432789794827) (lf 11437260579116744491030) (lf 15101304989) (lf 3293509)) (node (lf 47830836371475) (lf 98531217785703672605851654) (lf 9076870067985174806694) (lf 3539315)) (node (lf 53328528793617) (lf 12322848423588720623686) (lf 70926084153393) (lf 10469810204))) (node (node (node (lf 4765048839) (lf 15033172035) (lf 4765048839) (lf 4765048839)) (lf 11142112670088899674126) (lf 12617996333166656798742) (lf 3244303)) (node (lf 113811198697611) (lf 1548349) (lf 6510338079) (lf 3342675)) (node (lf 32437539397651) (lf 7047028807) (lf 1630362445917274154) (lf 3408255)) (node (lf 1876141) (lf 1071971074416656526) (lf 1085498367919390896) (lf 15369224222))) (node (node (node (lf 13422952585) (lf 14362124374) (lf 13422952585) (lf 13422952585)) (lf 62125695672337) (lf 53332287348809) (lf 3309861)) (node (lf 7674638247921714299016) (lf 139100905906333) (lf 15101296848) (lf 3162467)) (node (lf 12550660251) (lf 12175328511995280900106) (lf 110016382146554406048989228) (lf 123154966773776)) (node (lf 7046766631) (lf 123709085573321) (lf 16577781975) (lf 15033172003))) (node (node (node (lf 13624500363) (lf 16107044965) (lf 13624500363) (lf 13624500363)) (lf 3959857203) (lf 14765670602) (lf 3424567)) (node (lf 14161207443) (lf 1745097) (lf 1892455) (lf 3178861)) (node (lf 17044242358287) (lf 7315628109) (lf 16175194347) (lf 14362001432)) (node (lf 129204361732267) (lf 1728595) (lf 14020102025498287898684) (lf 113261375242286)))) (node (node (node (node (lf 1204359) (lf 12482797626) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 16443449557) (lf 3227907)) (node (lf 81605370651179753903570950) (lf 33539064422427) (lf 14832738461) (lf 3342663)) (node (lf 47832447049751) (lf 127008023060679) (lf 13282128667113555558440) (lf 3342709)) (node (lf 53328528744465) (lf 12322848423038629232654) (lf 13577380161132188991536) (lf 131951865233436))) (node (node (node (lf 10134610055) (lf 15704342595) (lf 10134610055) (lf 10134610055)) (lf 792729753094504590) (lf 119311441649815) (lf 3211543)) (node (lf 113811198828687) (lf 68723570860077) (lf 1843297) (lf 3490135)) (node (lf 10404224881745549475850) (lf 14564270279) (lf 1071986469458690218) (lf 3539327)) (node (lf 56628003282983) (lf 53331750412365) (lf 203417436569682) (lf 138549069316126))) (node (node (node (lf 5033287691) (lf 131955757547606) (lf 5033287691) (lf 5033287691)) (lf 132503030849709) (lf 123709622509781) (lf 3309867)) (node (lf 1812127763) (lf 4228341791) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 1286173) (lf 13758980235) (lf 132507057873101) (lf 128652524994576)) (node (lf 32438747504683) (lf 123709085573265) (lf 16443580633) (lf 1876131))) (node (node (node (lf 24740957921293) (lf 128658296356966) (lf 24740957921293) (lf 24740957921293)) (lf 3691405331) (lf 120960373571738) (lf 3359035)) (node (lf 15944596496403) (lf 1876181) (lf 1612345848116297798) (lf 3285391)) (node (lf 86441664369572614550765582) (lf 13758980237) (lf 16040943847) (lf 15435874328)) (node (lf 129204361715851) (lf 12470386349580669698066) (lf 139104597410012) (lf 15369355310)))) (node (node (node (node (lf 1335443) (lf 12483076154) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 1761367) (lf 3350935)) (node (lf 87420906365063) (lf 11584834534455803985946) (lf 139103322218701) (lf 3359055)) (node (lf 86871553228934) (lf 127007486173319) (lf 15638257865) (lf 3219847)) (node (lf 417827) (lf 131405666967751) (lf 132507192107217) (lf 95668115193886))) (node (node (node (lf 13355901063) (lf 123159127523406) (lf 13355901063) (lf 13355901063)) (lf 1071953480082833550) (lf 135804116066455) (lf 3408159)) (node (lf 26939175854093) (lf 12685107373) (lf 106390194929471084095537232) (lf 3318163)) (node (lf 10671595675) (lf 15638077641) (lf 1941613) (lf 9663963152)) (node (lf 56628003266567) (lf 53331750412305) (lf 2007157) (lf 1335350))) (node (node (node (lf 9597722763) (lf 126458870415456) (lf 9597722763) (lf 9597722763)) (lf 11879686289) (lf 14564384969) (lf 3440943)) (node (lf 5570256915) (lf 1548465) (lf 827491) (lf 3178857)) (node (lf 846763051944411276) (lf 15772246155) (lf 130307900154029) (lf 10603446296)) (node (lf 58827831894059) (lf 132505178579089) (lf 135256306680024) (lf 15704809578))) (node (node (node (lf 918828891648401546) (lf 138554169589866) (lf 918828891648401546) (lf 918828891648401546)) (lf 12013813906) (lf 53332555767837) (lf 3506491)) (node (lf 14228299922) (lf 56630151028807) (lf 128108608643271) (lf 3482023)) (node (lf 10671571086) (lf 15906611405) (lf 16040911023) (lf 86871887822876)) (node (lf 8633859947400709554314) (lf 1744981) (lf 1056863) (lf 138550143057966)))) (node (node (node (node (lf 2617368583) (lf 131953878499386) (lf 2617368583) (lf 2617368583)) (lf 26941189349415) (lf 47834326425623) (lf 3514795)) (node (lf 113810124972175) (lf 103366643826858) (lf 139103053652125) (lf 3490127)) (node (lf 10330573015638421454868) (lf 1035945575462789254) (lf 59930565173323) (lf 3473789)) (node (lf 1466531) (lf 131405532717199) (lf 132507057660081) (lf 113260301500446))) (node (node (node (lf 22541666230281) (lf 128656685744206) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688749) (lf 1108004270018969750) (lf 3522847)) (node (lf 114908697059469) (lf 139100906021021) (lf 106390194929469984315408416) (lf 3473761)) (node (lf 102815008776339) (lf 1663051) (lf 68726792478797) (lf 102264245534736)) (node (lf 95668720124038) (lf 62128917192721) (lf 16980549845) (lf 13825064995))) (node (node (node (lf 11476787339) (lf 15435874405) (lf 11476787339) (lf 11476787339)) (lf 1080961229026328720) (lf 14832787659) (lf 3178801)) (node (lf 12013707411) (lf 680003) (lf 1876195) (lf 3391851)) (node (lf 8117414155484147122316) (lf 6241755211) (lf 139104127393965) (lf 442392)) (node (lf 90068884478223274941366282) (lf 132506252353681) (lf 68726792364093) (lf 16912769148))) (node (node (lf 25840603766799) (lf 30239992635415) (lf 12839492372788570325020) (lf 3178821)) (node (lf 30238650343447) (lf 47834057990151) (lf 9076870068535266394310) (lf 3391859)) (node (lf 18144022470673) (lf 44535523139655) (lf 70926084186217) (lf 102265050841116)) (node (lf 4094009387) (lf 6241853525) (lf 2023663) (lf 14362001462))))) (node (node (node (node (node (lf 548875) (lf 15704342582) (lf 548875) (lf 548875)) (lf 11879686315) (lf 16443416787) (lf 3162371)) (node (lf 25840603750407) (lf 1531963) (lf 16980353237) (lf 3342661)) (node (lf 47832446984211) (lf 98531217821732469624815622) (lf 1908841) (lf 3178869)) (node (lf 18143888220177) (lf 100948774286038799349235726) (lf 62129454063665) (lf 15369207836))) (node (node (node (lf 9597689991) (lf 827459) (lf 9597689991) (lf 9597689991)) (lf 11142112670088899641358) (lf 12617996332616565440534) (lf 3490065)) (node (lf 96217938911367) (lf 33539064504349) (lf 6376054863) (lf 3359063)) (node (lf 32437539397643) (lf 7047094345) (lf 1630361895557480490) (lf 3441023)) (node (lf 15302230178) (lf 1071971074416623758) (lf 1085498367650955440) (lf 126454441230366))) (node (node (node (lf 1138699) (lf 15369683030) (lf 1138699) (lf 1138699)) (lf 11216124826914660876304) (lf 53332287348761) (lf 3326245)) (node (lf 936845489248256140) (lf 1135011022429847708) (lf 15101264080) (lf 3309923)) (node (lf 12550627475) (lf 13893214411) (lf 110016824868412175078228012) (lf 9664503824)) (node (lf 7046832169) (lf 132505178595529) (lf 2023669) (lf 15033720928))) (node (node (node (lf 7453250302387237781643) (lf 16108003440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3557187603) (lf 120960373571738) (lf 3473719)) (node (lf 12013756563) (lf 1876169) (lf 57731273482311) (lf 3244397)) (node (lf 86440483642843358226989070) (lf 14027432139) (lf 16175194343) (lf 15033171992)) (node (lf 129205167038635) (lf 5839167571) (lf 139104664527069) (lf 117659421818926)))) (node (node (node (node (lf 1335431) (lf 113262180548666) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 14564368533) (lf 3260675)) (node (lf 81605370723237347941498886) (lf 32439015923739) (lf 16980353181) (lf 3162443)) (node (lf 84023517546404981246148614) (lf 118210990497927) (lf 13282160193960214593576) (lf 3252619)) (node (lf 1335331) (lf 114912858300615) (lf 13577380161132188794928) (lf 138548935098396))) (node (node (node (lf 11208351879) (lf 16107044931) (lf 11208351879) (lf 11208351879)) (lf 1071953480082866342) (lf 135804116164807) (lf 3490073)) (node (lf 6420178585566483398790) (lf 68723570860061) (lf 53332555800657) (lf 3539287)) (node (lf 87421711769747) (lf 15638012103) (lf 1071986469458493610) (lf 9663873040)) (node (lf 56628540153895) (lf 62127843434573) (lf 203417436569650) (lf 11677319203))) (node (node (node (lf 2885902347) (lf 138552827412566) (lf 2885902347) (lf 2885902347)) (lf 11879702673) (lf 14564384981) (lf 3326251)) (node (lf 3422740499) (lf 4228309039) (lf 126459139874978) (lf 3424615)) (node (lf 51131384569883) (lf 15772278987) (lf 132507057873069) (lf 131951059927056)) (node (lf 58827026571307) (lf 132505178595473) (lf 2007273) (lf 15435874339))) (node (node (node (lf 112709673787531) (lf 131956831289446) (lf 112709673787531) (lf 112709673787531)) (lf 3959840787) (lf 14094516378) (lf 3391803)) (node (lf 46731190509587) (lf 125358554317000) (lf 1612345848116297766) (lf 3375473)) (node (lf 86441664369572064459407374) (lf 14832771277) (lf 16040943823) (lf 15704342552)) (node (lf 129205167022219) (lf 14430150867) (lf 139104597409980) (lf 126455514972206)))) (node (node (node (node (lf 89070240874630) (lf 15369453626) (lf 89070240874630) (lf 89070240874630)) (lf 15906349229) (lf 48934106587207) (lf 3416479)) (node (lf 96216999387271) (lf 11584834533905444192282) (lf 123709890863261) (lf 3408207)) (node (lf 117658348609682) (lf 127008023044231) (lf 16175145161) (lf 3375485)) (node (lf 811043) (lf 114912858267791) (lf 132507192074449) (lf 10603642910))) (node (node (node (lf 13356032135) (lf 13825253454) (lf 13356032135) (lf 13356032135)) (lf 1071952929991475342) (lf 1108004270019068102) (lf 3440927)) (node (lf 44533509398543) (lf 12685107357) (lf 106390194929471084095537184) (lf 3375457)) (node (lf 10537361555) (lf 15638143177) (lf 68727060930667) (lf 10939924496)) (node (lf 56628540137479) (lf 62127843434513) (lf 8389566549) (lf 12482723875))) (node (node (node (lf 10403029131) (lf 128657893703776) (lf 10403029131) (lf 10403029131)) (lf 16174686381) (lf 15101272277) (lf 3457327)) (node (lf 5570453523) (lf 1540272) (lf 860261) (lf 3309929)) (node (lf 990878240020267148) (lf 1053955576194228362) (lf 139104396091597) (lf 286744)) (node (lf 58827026554891) (lf 132506252353737) (lf 2072701) (lf 16107044899))) (node (node (node (lf 918828892453707914) (lf 138554572243056) (lf 918828892453707914) (lf 918828892453707914)) (lf 102266595197074) (lf 68725987057741) (lf 3522875)) (node (lf 1237015) (lf 43435608825863) (lf 128108608413863) (lf 3506545)) (node (lf 10671538318) (lf 14832738445) (lf 16040714415) (lf 10940022812)) (node (lf 8633913990596238000266) (lf 6241820755) (lf 1056831) (lf 12482723894)))) (node (node (node (node (lf 4764852231) (lf 138550948364346) (lf 4764852231) (lf 4764852231)) (lf 26941189349391) (lf 52232641372183) (lf 3547567)) (node (lf 113811198713999) (lf 103366643826842) (lf 9298167940976408625308) (lf 3539279)) (node (lf 10330573015638421454856) (lf 1646665) (lf 59930565173291) (lf 3539325)) (node (lf 1859747) (lf 131405532684431) (lf 1085498367919587536) (lf 117658348077086))) (node (node (node (lf 40133852274697) (lf 131955220676686) (lf 40133852274697) (lf 40133852274697)) (lf 26941189333009) (lf 1108003719927611542) (lf 3178789)) (node (lf 114910844559503) (lf 12684992669) (lf 123709890961617) (lf 3490145)) (node (lf 10671579283) (lf 58829174317131) (lf 68726792478765) (lf 9664225296)) (node (lf 126455515504802) (lf 123709085573325) (lf 138554908639444) (lf 13825761358))) (node (node (node (lf 13624270987) (lf 15436914790) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 14832787611) (lf 3211569)) (node (lf 14161191059) (lf 811075) (lf 1908965) (lf 3441003)) (node (lf 990895282651824268) (lf 7315497035) (lf 8855504637150434525356) (lf 12482723864)) (node (lf 90068884532266470469812234) (lf 8265082710607389065360) (lf 14020102025498824900700) (lf 11677384750))) (node (node (lf 43432789811215) (lf 1396149973036711974) (lf 15101305045) (lf 3195205)) (node (lf 47830836387863) (lf 56630151012359) (lf 9076870068535266394278) (lf 3424627)) (node (lf 53328528793629) (lf 44535523139599) (lf 62129722695761) (lf 113260167282716)) (node (lf 7315234859) (lf 7852466261) (lf 2015470) (lf 15033172022))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044918) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 14295916693) (lf 3187075)) (node (lf 43432789794823) (lf 33539064487979) (lf 14832803997) (lf 3162439)) (node (lf 30238650327047) (lf 118211393167559) (lf 62129454243913) (lf 3277173)) (node (lf 53328528777241) (lf 12322848423588720623630) (lf 70926083956785) (lf 126454307012636))) (node (node (node (lf 10134560903) (lf 1876035) (lf 10134560903) (lf 10134560903)) (lf 11142112669538808283150) (lf 119311441748167) (lf 3522833)) (node (lf 113810124955783) (lf 68723570860085) (lf 6376054815) (lf 3424599)) (node (lf 32437673615379) (lf 7047159881) (lf 131407411765419) (lf 3473791)) (node (lf 1368103) (lf 1071970524325265550) (lf 1085497268139327664) (lf 128653464518686))) (node (node (node (lf 1812062219) (lf 126458199326806) (lf 1812062219) (lf 1812062219)) (lf 11879702701) (lf 53332287332377) (lf 3309863)) (node (lf 936845489248256136) (lf 4228341815) (lf 1859683) (lf 3342691)) (node (lf 12550627467) (lf 129206509478091) (lf 110016824881924623227781164) (lf 15369109520)) (node (lf 7046766601) (lf 114912858284177) (lf 2023657) (lf 1876003))) (node (node (node (lf 1155085) (lf 16912449637) (lf 1155085) (lf 1155085)) (lf 32439284424723) (lf 14765670554) (lf 3506487)) (node (lf 14161240211) (lf 1745101) (lf 57731273482279) (lf 3309933)) (node (lf 86441664369572614550798358) (lf 14832738507) (lf 16175194319) (lf 827416)) (node (lf 102816082649227) (lf 5704933395) (lf 139104664395965) (lf 123156980039726)))) (node (node (node (node (lf 1204363) (lf 117660227125306) (lf 1204363) (lf 1204363)) (lf 11879686285) (lf 16443482325) (lf 3293443)) (node (lf 87420906365067) (lf 11584834534455804051498) (lf 139103322218709) (lf 3244363)) (node (lf 118208171532435) (lf 127008023109831) (lf 16175145191) (lf 3449251)) (node (lf 319523) (lf 131405666967755) (lf 13577380161131920359472) (lf 10603487262))) (node (node (node (lf 13355835527) (lf 16912449603) (lf 13355835527) (lf 13355835527)) (lf 8781442908838841073806) (lf 118211661586583) (lf 3244315)) (node (lf 7600842263877932630150) (lf 68723570810909) (lf 53332555800609) (lf 3244381)) (node (lf 87421711769739) (lf 13490512009) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 30239724199943) (lf 53331750412361) (lf 203417436438578) (lf 11678277678))) (node (node (node (lf 5033385995) (lf 15033213024) (lf 5033385995) (lf 5033385995)) (lf 16174686383) (lf 123709622509769) (lf 3359023)) (node (lf 5570224147) (lf 4228309023) (lf 128658163130530) (lf 3457383)) (node (lf 85837127663781805736280084) (lf 13893197963) (lf 139104127639757) (lf 138548129792016)) (node (lf 58827831877675) (lf 132506252353741) (lf 2007257) (lf 15436374118))) (node (node (node (lf 95118293082253) (lf 138553901154406) (lf 95118293082253) (lf 95118293082253)) (lf 92484965266054652776169490) (lf 1810525) (lf 3440955)) (node (lf 29139004497941) (lf 1630279) (lf 1612345848116068390) (lf 3408241)) (node (lf 87421577519247) (lf 15906513101) (lf 16040943791) (lf 16107044888)) (node (lf 6862972516324592599178) (lf 14430134419) (lf 139104597278908) (lf 128654538260526)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 48934106488855) (lf 3449251)) (node (lf 113809185431687) (lf 103916399583387) (lf 139103322218653) (lf 3440975)) (node (lf 117657878806662) (lf 963883583378350214) (lf 1080992019110461640) (lf 3391869)) (node (lf 1368227) (lf 131405666967695) (lf 132507057856721) (lf 102265185058846))) (node (node (node (lf 7305658333200028598407) (lf 15369617486) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 972895731106496662) (lf 3473695)) (node (lf 82209907429036952849072140) (lf 16980091067) (lf 106390194929471084095471648) (lf 3408225)) (node (lf 10537361547) (lf 14564270217) (lf 62129722712141) (lf 95667175669776)) (node (lf 88858040197222780681601030) (lf 62128917192781) (lf 8389566517) (lf 12483584058))) (node (node (node (lf 13624254603) (lf 131956428636256) (lf 13624254603) (lf 13624254603)) (lf 132503030833297) (lf 15101272265) (lf 3506479)) (node (lf 82814444134824463330082835) (lf 581699) (lf 893029) (lf 3342697)) (node (lf 990895282651873428) (lf 1679437) (lf 139104396091565) (lf 1335320)) (node (lf 58827831861259) (lf 123709085524113) (lf 68727329366109) (lf 16107462768))) (node (node (lf 1171471) (lf 7852171315) (lf 53332555702301) (lf 3350935)) (node (lf 17044108140563) (lf 56630687899719) (lf 135805190037703) (lf 3539313)) (node (lf 87421510402190) (lf 8707854109071898132620) (lf 8855513644349823500462) (lf 95667980976156)) (node (lf 1417261) (lf 7852433491) (lf 778303) (lf 548918)))) (node (node (node (node (lf 2617434119) (lf 13825065027) (lf 2617434119) (lf 2617434119)) (lf 25841409253391) (lf 12617996333166656897094) (lf 3383707)) (node (lf 96217938911371) (lf 103366643761306) (lf 6510338135) (lf 3162451)) (node (lf 1269787) (lf 5436416071) (lf 1630362445917470794) (lf 3359103)) (node (lf 10773348927599370633250) (lf 1071971074416656582) (lf 1085498367919587504) (lf 123155906297886))) (node (node (node (lf 110510650499207) (lf 138552290541646) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688745) (lf 1777753) (lf 3195173)) (node (lf 114910844559501) (lf 16980091053) (lf 123709823844560) (lf 3514795)) (node (lf 102815008776331) (lf 58829174300683) (lf 68727060930637) (lf 113259361976336)) (node (lf 126455045701766) (lf 132505178595533) (lf 2023655) (lf 14362001443))) (node (node (node (lf 11476885643) (lf 15704342629) (lf 11476885643) (lf 11476885643)) (lf 32439284441139) (lf 14832722075) (lf 3277107)) (node (lf 10403111059) (lf 11953940565911115726914) (lf 1941733) (lf 3457387)) (node (lf 1302559) (lf 6241787981) (lf 9298226494919463764140) (lf 548888)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 14020102025498824900668) (lf 102266258800686))) (node (node (lf 43433863553039) (lf 1396149973036711958) (lf 15101305037) (lf 3227973)) (node (lf 47832447000599) (lf 56630687883271) (lf 9076843046387410583718) (lf 3473779)) (node (lf 18144022437905) (lf 44535523106831) (lf 62129722695729) (lf 117658213859356)) (node (lf 4094042157) (lf 7852499029) (lf 8658067569) (lf 827446))))) (node (node (node (node (node (lf 1138823) (lf 16912449590) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 14832836821) (lf 3195139)) (node (lf 43433863667727) (lf 33539064487963) (lf 16980353229) (lf 3211591)) (node (lf 47830836371463) (lf 127007486189767) (lf 62129454243881) (lf 3309941)) (node (lf 53328528777233) (lf 12322848423588720590862) (lf 13577380161132188991568) (lf 128653330300956))) (node (node (node (lf 11208302727) (lf 15435874371) (lf 11208302727) (lf 11208302727)) (lf 97318524510351) (lf 119311441748119) (lf 3490067)) (node (lf 113811198697607) (lf 33539064438813) (lf 6375989279) (lf 3473751)) (node (lf 32437673615371) (lf 14027399367) (lf 1071986469458690250) (lf 3506559)) (node (lf 30239724216359) (lf 1712209) (lf 7852548179) (lf 131951999451166))) (node (node (node (lf 2885804043) (lf 128657222615126) (lf 2885804043) (lf 2885804043)) (lf 97318524526737) (lf 53332287234073) (lf 3162411)) (node (lf 936845489248239752) (lf 4228341807) (lf 7181492323) (lf 3359079)) (node (lf 6862900449933387776138) (lf 15772262603) (lf 139104396091627) (lf 126453501706256)) (node (lf 1400875) (lf 132506252353743) (lf 2023641) (lf 1335397))) (node (node (node (lf 15944059559947) (lf 16913309820) (lf 15944059559947) (lf 15944059559947)) (lf 3959873587) (lf 14765605018) (lf 3522871)) (node (lf 14161436819) (lf 1876173) (lf 56631493189671) (lf 3342701)) (node (lf 86441664369572614550798350) (lf 15906480331) (lf 16175194287) (lf 1875992)) (node (lf 129205167055019) (lf 5839151123) (lf 139104127525053) (lf 11677769774)))) (node (node (node (node (lf 1335435) (lf 123157785346106) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 14832803989) (lf 3326211)) (node (lf 113809185431691) (lf 11584834534455804051482) (lf 123709890928797) (lf 3342667)) (node (lf 118208171532423) (lf 118211393151111) (lf 132506789404873) (lf 3187075)) (node (lf 352291) (lf 114912858300559) (lf 132507192107241) (lf 10940039198))) (node (node (node (lf 11208417415) (lf 117661569302606) (lf 11208417415) (lf 11208417415)) (lf 1071953480082866318) (lf 135804116164759) (lf 3522845)) (node (lf 1187857) (lf 68723570745373) (lf 53332287299617) (lf 3342685)) (node (lf 102815008792731) (lf 14564335817) (lf 1071985919098699946) (lf 86871082516496)) (node (lf 56628540203047) (lf 62128917192783) (lf 203416228479026) (lf 442403))) (node (node (node (lf 5033517067) (lf 15369764960) (lf 5033517067) (lf 5033517067)) (lf 132503030849681) (lf 15101272279) (lf 3408175)) (node (lf 3422773267) (lf 4228243487) (lf 1876069) (lf 3539303)) (node (lf 85837127663781805736280076) (lf 129206509461643) (lf 139104127639725) (lf 10469212184)) (node (lf 32438747488267) (lf 123709085556881) (lf 1908953) (lf 15704342563))) (node (node (node (lf 112710479126669) (lf 131957099724906) (lf 112710479126669) (lf 112710479126669)) (lf 12483715234) (lf 68725987057749) (lf 3473723)) (node (lf 46731190542357) (lf 47834058006599) (lf 1612345298024710182) (lf 3457393)) (node (lf 10671571094) (lf 14027432077) (lf 16040911055) (lf 16912449560)) (node (lf 8633913991695816810658) (lf 117661972979858) (lf 139104060407996) (lf 131953073193006)))) (node (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 52232641470535) (lf 3482023)) (node (lf 96217938927759) (lf 846779546229620890) (lf 139103053717661) (lf 3457359)) (node (lf 117658348609670) (lf 1035941177416278150) (lf 1925227) (lf 3416479)) (node (lf 1400995) (lf 131405532717255) (lf 132507057856689) (lf 10603749406))) (node (node (node (lf 13745036271623) (lf 126457662455886) (lf 13745036271623) (lf 13745036271623)) (lf 26941189365777) (lf 1108004270019068054) (lf 3490079)) (node (lf 82209907429036952849072136) (lf 139100906021037) (lf 106390194929471083827036192) (lf 3440993)) (node (lf 12550643867) (lf 8560262142083443769480) (lf 62129722712109) (lf 9664118800)) (node (lf 127005338427527) (lf 62128917192777) (lf 13724936101521842143284) (lf 1335363))) (node (node (node (lf 10403045515) (lf 138553498501216) (lf 10403045515) (lf 10403045515)) (lf 16174686353) (lf 1008925627905638600) (lf 3522863)) (node (lf 10134659219) (lf 614467) (lf 958565) (lf 3359083)) (node (lf 990895282651873420) (lf 5436448843) (lf 132507057627309) (lf 11677319192)) (node (lf 90067113590792198824411146) (lf 132505178546321) (lf 68727329366077) (lf 16912449571))) (node (node (lf 25839664226311) (lf 7852236853) (lf 68725987057693) (lf 3547567)) (node (lf 17044108140551) (lf 56630687948871) (lf 135805189808295) (lf 3359091)) (node (lf 18144022470681) (lf 1695823) (lf 1974385) (lf 10469425180)) (node (lf 3288703019) (lf 5704933397) (lf 210015311609918) (lf 13825065014)))) (node (node (node (node (lf 4764917767) (lf 14362001475) (lf 4764917767) (lf 4764917767)) (lf 11142112670088899674150) (lf 12617996333166656897046) (lf 3211535)) (node (lf 113810124955787) (lf 102816283967642) (lf 6510338127) (lf 3277139)) (node (lf 32437673631771) (lf 5973286983) (lf 1630362445917470762) (lf 3383707)) (node (lf 1417379) (lf 936862535504150670) (lf 8892402629997261095088) (lf 10604027934))) (node (node (node (lf 13422895238) (lf 123159664394326) (lf 13422895238) (lf 13422895238)) (lf 62125695688721) (lf 53332287348821) (lf 3227941)) (node (lf 936828446616682632) (lf 16980091037) (lf 15101296856) (lf 3539297)) (node (lf 10671579275) (lf 12175202411205714526218) (lf 68727060930605) (lf 117657408552976)) (node (lf 3288670247) (lf 114912858316945) (lf 2023639) (lf 14362632278))) (node (node (node (lf 13624369291) (lf 15705350250) (lf 13624369291) (lf 13624369291)) (lf 3691421747) (lf 14161633435) (lf 3408183)) (node (lf 12013723795) (lf 1679561) (lf 2007269) (lf 3539307)) (node (lf 18144022421519) (lf 7315529805) (lf 9298240007367613317292) (lf 13825064984)) (node (lf 96218878664843) (lf 8855446076609772716176) (lf 14020102025498824769596) (lf 11677491246))) (node (node (lf 25840603750411) (lf 1396149973036613654) (lf 16980386013) (lf 3260741)) (node (lf 30238650327059) (lf 98530627489893313900199942) (lf 9076870068535266164902) (lf 3506547)) (node (lf 53328528793625) (lf 43435743043599) (lf 70926084186193) (lf 123155772080156)) (node (lf 7315267629) (lf 14564368595) (lf 8658067553) (lf 1876022))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d63a0823f0fc9 0x161c2c681ff0a85 0xebc24f838090ef 0x21de26a887690f3) (w 0xe8243dc32f05d5 0x88243ec3a5064e 0x1c7c363487f80f2 0x220e38686509103)) (q (w 0xefc1d048858d96 0x1932444c09b110f 0x1c742fb488b8e3e 0x1c7c359488d8c3a) (w 0x1acc38f871c911f 0x224e25b88918bee 0x1d1a44ac71f0cd1 0x1cba44bc86b0772))) (q (q (w 0x1b3244cc7a70772 0x2276277889b8c2e 0xe8a44fc34b08c1 0xd8c43d48a18052) (w 0x1baa452c3a31147 0x22a638e88a78e3e 0x22ae1df83c505d5 0x1b8a456c61b0c71)) (q (w 0xb742a1867d0e16 0x188e35e86228a87 0x87a457c1e70465 0x222c37548b1835e) (w 0x22d639385f69167 0x18e42fb861b0e51 0x194c37886348c73 0x22e617683a4916f)))) (q (q (q (w 0x882452c8a50749 0x1e443ca88bb83a2 0x9e013803e917b 0x22fe193832f0871) (w 0xbaa363c8a70d8d 0x229e1938317077a 0xb340bf80f902d1 0x230e2a3859a9183)) (q (w 0x55a462c3c70b35 0xffc45148c7857e 0x1194464c4bf0982 0x233623f88cb88ce) (w 0x1ad638a87170d69 0x17ea467c3c70985 0x2a40b848d18b82 0x23563df801291a7))) (q (q (w 0x235e3ed80a90fed 0x1f6c3d8809d0025 0x236e30e871291b3 0x1a5a46ec6bd0d75) (w 0xf4c26148df8de2 0x1a6635e869891c3 0x185433048e38caa 0x239e162879491cb)) (q (w 0x18c4474c7170cd5 0x23b63e1801291d7 0x1a0a477c7b50025 0x23c632182dd0c22) (w 0x1234479c3c105d5 0x23d625f84c30922 0x23ca47bc30d0739 0xfb400948f388fa))))) (q (q (q (q (w 0x1c8e39185f691f3 0x1236248848d05d5 0x17bc47dc20f05a5 0xd0c23348fd857a) (w 0x185c32948ff890e 0x20c2481c2231203 0x4a482c8ed013e 0x12743df882f013e)) (q (w 0x128c41f4905920a 0x24164828907893e 0x242630e864d0445 0x242e41880a90fc9) (w 0x1f8a47cc8f908d5 0x242c24e882f0152 0x24361dd82ea9217 0x243e3cc84a5105d))) (q (q (w 0x243c25384a30f35 0xbac3e48012921f 0x4a489c3c11223 0x245e09d8915827e) (w 0x199248cc4a30f7e 0x246e31b827f0c32 0x247626e84df0bd1 0x11fc26084611146)) (q (w 0x1a9638686a4923f 0x1c7c35149218c66 0x248e3d880128d47 0x17dc32986f10e49) (w 0x195a492c2230ca7 0x1aac11186578c36 0x249e35286948d57 0xb4a0efc1df045d)))) (q (q (q (w 0x24ae15e8929848a 0xa02496c48705d5 0x1c5c38a492f84ce 0x24ce30c86369263) (w 0x5d249ac2c5125d 0x11ec17549378152 0x210c3df81a29273 0x24f6054822e9277)) (q (w 0x18dc11186190ca9 0x18de33c82dc8c33 0x24fe26e84df0bd5 0x1f6643387d90345) (w 0x190a4a0c2bd05a5 0x16b2308c19d0c22 0x119a321c6130df2 0x3842324943869a))) (q (q (w 0x251e04e8170928b 0x2526252849d0f39 0xa724a5c2b50535 0x1274406494d856a) (w 0x79c115494f901e 0x254e04e817492a3 0x197a4aac5730bf5 0xa04147895791d2)) (q (w 0x256e35a84b892b3 0xa3a4aec26712b1 0x4ec0b7495f84ce 0x258e23f846492c3) (w 0x1a424b2c49d0969 0xc141d146918e3e 0x25a646f863492cf 0x1434422496b870e)))))) (q (q (q (q (q (w 0x18640b1496d9092 0x220e44186608c33 0x94c169496f8446 0x1db24b9c2bd12e3) (w 0x5a24bac76f0bfa 0x25ae3d3883b12d6 0x25de3d084a51085 0x25e63c882c90fb9)) (q (w 0x25e416782c70f29 0x25ee1a6846092f3 0x4a4bec7ad0025 0x12843cd47bb8f76) (w 0x1e8a4bfc949107e 0x1e924c0c8510942 0x131c4294983898e 0x261e4c184a1130b))) (q (q (w 0x26263d084a1109d 0x262e3e184a10f1d 0xb3c11188b702d1 0x1e8c08f8784916f) (w 0x1af4393498d902a 0x18e631c81688e4f 0x263e19783330b45 0x14aa377c6170ddd)) (q (w 0x157a4c8c2050426 0xf7a4c9c4dd06da 0x1b5a1efc2e105ca 0xc441d146d78e3e) (w 0xaac0e88290932b 0xbb41f08434932f 0xa7407182709333 0x1c3437d499b8532)))) (q (q (q (w 0x14cc2ce8854933b 0x1bda4cfc5f90a62 0x14c42ce471f8e3e 0x11ac1b283529343) (w 0x269605489a388ca 0x4a01ac30f0069 0x1b5c38949a7814a 0xfac17549a98a3a)) (q (w 0x1be438b865e9357 0x1bde46d86f6935b 0x5c246dc30f0749 0x43400949af8282) (w 0x5d41a689b1821e 0xe9c1d149b388d6 0x26de26e855c936b 0x5c406e810f1229))) (q (q (w 0x4344b0491582e6 0x5d421789b29373 0x26ee126859c9367 0x14cc0d788490fc6) (w 0x197c2f0827b0a62 0x19ac30e86130e26 0x99c23b828f0cd2 0x4c44a7877d0556)) (q (w 0x17c42fc811d0282 0x5c441f897f0bea 0x211442588470ff2 0x16fc4bf85c50b7a) (w 0x6bc11887e4937b 0x22e24dfc5f9034a 0x1b3428e84ef0672 0x198c30986170db2))))) (q (q (q (q (w 0x267c4df827f0cbe 0x25724cfc5f50bf2 0x203c0d7877f0556 0x266c3f2811d0262) (w 0xb44101824502e2 0x68c26380fd133e 0x1fec42888310ec6 0x1f0c427885710a6)) (q (w 0x16f42fa89bd093a 0x16fc4bf89070b8a 0x26f6441827a933f 0x71c12d89bf844a) (w 0x17d4158899b0536 0x99c0e889be9337 0x68c4cd894f137f 0x27c05280130276))) (q (q (w 0x211c41787f9035e 0x17d442288430f7e 0x241c48580750b7a 0x26fa4cdc5bf12fe) (w 0x105c27749bf8bea 0x185c37c86cd0b5e 0x9ec32f86630c26 0x7c24e0c5f5082f)) (q (w 0x270e14d829f040a 0x26fc40789c104b6 0x27c05288ed0276 0x214441884c7035e) (w 0x12743e188530ff6 0x1d448582171336 0x16fc483897f133e 0x27c4e1499b8b7a)))) (q (q (q (w 0x128c4a488310282 0x1c3c301499f8f86 0x674002863b1383 0x271e0e581d3138b) (w 0x202c3ca80990e71 0x272e2df897e9393 0x5ba4e6c7170df1 0x168442a49cf821a)) (q (w 0x99c4cf880e93a3 0x16f4428499f84b6 0x2756079816e93a7 0x16fc4ebc5bd1089) (w 0x276e0e8822493b3 0x17d42d589ad0501 0x85c4cf883e93bb 0x1fec4bf89071216))) (q (q (w 0x184c36484ee933f 0x16ac4ee86f90836 0x181430180048837 0x181619383188c07) (w 0x1b224eec13102e1 0x9140f949df91d2 0x25724f0c2310466 0x24c4376495d835e)) (q (w 0x279612685a293c7 0x5d24f3c0310745 0xa024a2c13b128a 0x4ec47649e992ae) (w 0xe9430283a093d7 0x27b626385228c0b 0x193a4f7c20303e5 0x27ce33589f18e2e))))))) (q (q (q (q (q (q (w 0x9f24fac4010935 0x65c11949f784ce 0x27824fcc5f9032a 0x24524f0c9f90bf2) (w 0x127c3fb49f98016 0x127c42b49fb8ff6 0x50423249fd907a 0x2806030846a93ff)) (q (w 0xbaa501c3430749 0xe742af8a058786 0x119c21583eb06e2 0xa4a503c5f908d6) (w 0x892504c5f504ce 0x186c3394a0b835e 0x149c29885e08c37 0x1df426584770556))) (q (q (w 0xc3c18888431096 0x12742f885f9074a 0x28362df882e8ce7 0x4ec09880130ce6) (w 0x272c24e849f1336 0x19cc1a58a0c8ce7 0x127424f899b00ba 0x19a430e8713032e)) (q (w 0x210c26585268ce7 0x138450689b30696 0xaac2f0853113b2 0x127c2f885f908ee) (w 0x26cc3be4a0d893a 0x26cc4254a0f8ef6 0x27745078a0d107a 0x272c24e849f1336)))) (q (q (q (w 0x187438981970ce6 0x29447c46738cd2 0x6bc4eb48f98696 0x127c2fa890b044a) (w 0x193c0e389cb093a 0x19cc03a866b0c26 0x4343dd46738b7e 0x16447c816f0052)) (q (w 0x272c0cb849f1336 0x10bc500801291f3 0x5d4087810d1367 0x23e60cb89cb11f2) (w 0x5bc500c0e107dd 0x283623584670802 0x47447c882f0696 0x127c4cd86731412))) (q (q (w 0x19ce0e389cb093a 0x283247cc0e102dd 0x20bc406834b0282 0x272c24e849f1336) (w 0x272c33989cf141b 0x28460b789ca941f 0x283c508810f1365 0x272c0cb8673141a)) (q (w 0xd2c05288da9367 0x17409d880b0026 0x266c2fc89b30282 0x19cc50689cb093e) (w 0x3cc0ba4673832e 0x4c05488da9367 0x50402e813b03da 0xd2c2938209140e))))) (q (q (q (q (w 0x17043ff87f70996 0x264a46dc1970bf2 0x1fe2506c231049a 0x127c4cd867311b6) (w 0x13ba339c9cb093a 0x13844eb48db835e 0x20bc1a5852f0996 0x266c2fc88430f7e)) (q (w 0x19ce339849d093e 0x275e0cd84d90995 0xa3c507c8950e25 0x19ce2df86729423) (w 0x198a509c0a502e5 0xa7c4074a158c2e 0x14ba50bc25b04ce 0x28662fc805d00be))) (q (q (w 0x149c1048a0d03d9 0xc4426585f90a5e 0xd2c1d283a10066 0x266c2fc89071062) (w 0x294339884f0f86 0x23b42df89071062 0x19cc0a0813b027e 0x8245034a0d9396)) (q (w 0x17e41a5852f0a4e 0x5ba503c5c113ae 0x129c3ce87c31362 0x213c5068a071062) (w 0x14ba50dc6731336 0x286c50ec05900b6 0x266c2fc85c113ae 0x23e647c846a9437)))) (q (q (q (w 0x20c4052834b120a 0x266c50d890712fe 0x280250dca0d0ce6 0x129c4184a01885e) (w 0x266c4bf879d140e 0x281e5068673109e 0x11ac23384011401 0x283450d8a0702ea)) (q (w 0x26c448388309403 0x5d450083510696 0x1f0c5068a1b140e 0x20ba339c99b0ce6) (w 0xd2c4cdc831093a 0x8fc2c64a01920e 0x14a2503c5f10772 0x16c42d54a0d8a8e))) (q (q (w 0x127c25087989437 0x20c4253879c943f 0x28861a58a1f943e 0x17a2500c5bf1401) (w 0x19ac5044a238b62 0x289e15085ec944b 0x255c13d4a298b62 0x1d4425087629457)) (q (w 0x28be2df87f8945b 0x1e4a518c7fb093a 0x4a519c7fb0942 0x50409d81ed0146) (w 0x245402c89b102de 0x14bc29381970a9e 0x28d62e085f913ae 0x5c251bc2670b5d)))))) (q (q (q (q (q (w 0x132a51cc05d00b2 0x66c2654a3b8b7a 0x24b6241892c8997 0x245c2354a3d88c2) (w 0x266e483899a947f 0x29060a183ed08d5 0xbaa505c5f51415 0xc142a684610906)) (q (w 0x132c1d285270856 0x25fc4c48a1f0b82 0x132e50086730bf2 0xc446a849d11d9) (w 0x28d44cd4a438862 0x4ec52183a5148b 0x132c0b88173027e 0x132e50086730bf2))) (q (q (w 0x29165008a450ce5 0x2414523c13b11f1 0x19cc52280a5146a 0x132e4e584cb1402) (w 0x26fa482c98b0025 0x27c437c498b835e 0x16a42988a228df3 0x1f9425087909403)) (q (w 0x29160a18464946b 0x25ea524c34d08d5 0xe942158305125a 0x24b2525c5f9069a) (w 0x1e92526c461060a 0x1b72527c8530942 0x294e3378a518de2 0x203c0e88a090a46)))) (q (q (q (w 0x814105822e94ab 0x8cc01781bc94af 0x1741194a598bf2 0x29762fc89e114b7) (w 0x1f92366ca150d99 0x28560d281af14ba 0x1b623dac7b51229 0x297e32f89158e2e)) (q (w 0x2986476849f0f75 0x184c36484c709dd 0x7442fa82930cd6 0x297442287e3035e) (w 0x253c019831104ce 0x47409f814111aa 0xbb44e5894508ce 0x17e41d284cb108e))) (q (q (w 0x147a531c5bf1336 0x744529c29114a6 0x24b453187f894cb 0xe8419386731086) (w 0x17e42df899b074a 0x1f942638a6494c7 0xa842988a5d10a2 0x17b42f480330622)) (q (w 0x5042018013129e 0x119c1f7811d027e 0x214c4968461128a 0x298c24e87c3109e) (w 0x17e41d283a1064e 0x272c26586730bea 0x272a52ec5bf1336 0x272c4a28a4302e6))))) (q (q (q (q (w 0x29742df899b069a 0x100c15a85ec9487 0x25140a0846507de 0xa3413387fa94c7) (w 0x148436e86170cde 0x166411787e503a2 0x14c410981f30ab6 0x17d42f685e90542)) (q (w 0xd341a183390ce6 0x214c42787c314ba 0x266c52183a30996 0x1f0e2df894f0bf2) (w 0x2952521c40307dd 0x106a52ac851098e 0x21441338a15098e 0x290c23285bd0ff6))) (q (q (w 0x298c4a787c30b62 0x16fc4e58673128a 0x106e265849d10a6 0x297420d845d02e1) (w 0xad42f5441b9396 0xa6c06f82708f87 0x272c3df814102ea 0x19cc15a85bf0836)) (q (w 0x1b644f689d8942b 0x2762531c65f0c26 0x7443f18a5909c2 0x211c19c8a63038e) (w 0x1efc50a894f0996 0x29662df841b14ba 0x2762531c1711395 0xa42497c92f035e)))) (q (q (q (w 0x299630982a10cd6 0x27843f18a59125d 0x298c09d8013005e 0x272c2fa80f30ff2) (w 0x132c4cd8a5d069a 0x28544a7841b0f7e 0x106e4e581730b7e 0x148c37d870d0db5)) (q (w 0x186c14646fb8b52 0x28563778a06925f 0x281c459c8b30441 0x291c0094a59847e) (w 0x266c04f87bf014a 0x1b62523c9cb0836 0x253440649f193e2 0x242c33981c703a2))) (q (q (w 0x4ec2658847120e 0x27c3df80a50026 0x19ce4e5841b1336 0x276426584c7108d) (w 0x193c50587f894bb 0x297429186d90c26 0x276452383390ce6 0x242c265884700ea)) (q (w 0x19ce4e5841b120e 0x1ec44fd809f134d 0x1ec60a0829e8db3 0x241e32786131449) (w 0x269e428849f106d 0x262c4d34a259416 0x26f60d789bc948f 0x1a72339c5bf0ce5)))))))) (q (q (q (q (q (q (q (w 0x131c20b469d8e1e 0x242c2fa81af133e 0x272c251841b0822 0x132c339849d10a6) (w 0x106e387868a882f 0x132e16e833f0cf2 0x12744e984171461 0x11ec47944178ce6)) (q (w 0x1a2e25f84c30ce7 0x23ce05280a912f9 0x23cc3f080a30f75 0x5cc0b780570276) (w 0x267e1a5846a9217 0x270e14f81971385 0x162a4e5c335018d 0x69413f49d3846a))) (q (q (w 0x297629985e09463 0x10ec21b8329062d 0x1134182843894c7 0x29a6299858a94cf) (w 0xe92365c70d0d95 0x23da386c56f061a 0x11f417548f78ade 0x29b623e846094d7)) (q (w 0xbaa537c47b08c1 0x22fc21b8a71880e 0xc141ce4a7386d6 0x29de09d817494eb) (w 0x17ea53cc36508c9 0xe342fd4a7b872e 0x112422682ea94fb 0x2a062b285fa94ff)))) (q (q (q (w 0x87a541c30f0875 0xbaa542c27f1106 0x15a44eb4a8788aa 0xbaa545c52d1513) (w 0x16ec2e84a8d8802 0x87c272851e951f 0x1bac32786dd0b12 0x19bc30e86130c2e)) (q (w 0x14cc14886690cd6 0x7442fa85f10556 0x185e23d8a6a89cb 0xa7a36ec5f514a5) (w 0x280428e4a5384b6 0x1b36366827e9403 0x2a4628185b10ba1 0xe72549c5150ba1))) (q (q (w 0x26a42f04a958696 0xc41cf49a98be2 0x28fa54bc91702da 0x8fc2724a3f8062) (w 0x217c40987e91533 0x216c3a2878310ce 0x15cc2b582eb10c6 0xf041e483c70ade)) (q (w 0x5040b68a97074a 0x11f451f846b023a 0x28fe230848108fe 0x5b423e8913073d) (w 0x2432489c46b08c2 0xca4489490d8782 0x1304261847d1222 0x3c00887c9121a))))) (q (q (q (q (w 0x162a489ca3f0016 0x29bc4894a3f9166 0x9642b2839c9227 0x244426182d30652) (w 0x11fc23e890d0586 0x67c3e4846108f6 0x4c40a0813b122e 0x294054809f0132)) (q (w 0x244e489817302de 0x23ee4c9821311f5 0x29be2b980a90749 0x10ca3aac7550025) (w 0x2a5e2fc84c30722 0xb7400289c10cf1 0x3a401d80370cf3 0x60c08c811b01de))) (q (q (w 0x97413289c4806f 0x70429b81ad1383 0x16342c5827f04fa 0x187430a86eb0cc2) (w 0x744110864d0ca2 0x12fa30ac5f50be2 0x198622d864d889e 0x2a3a54dc3d305d5)) (q (w 0x17e454ec5d109be 0x136c19882ea953f 0x12fc23f847d153e 0x19840b784270986) (w 0x2340b8466187d6 0x158c09f83dd1543 0x43419383171222 0x10dc2618433152e)))) (q (q (q (w 0x2a5e23e847b0bf2 0x5bc0b8805b1361 0x29fc3e4891708d6 0x1f26330847d152e) (w 0x4ec19784491221 0x130425f836300be 0x19843e4846108ca 0x1f260e886dc8cc3)) (q (w 0x5cc016844f0871 0x19862fc8661021e 0x2446261836b097d 0x5c448bc0dd02e5) (w 0xb4c0d082c2952f 0x2ee1ea80bb05d6 0x2a8e42184a31069 0xa7c05d84c3150e))) (q (q (w 0xd4c2b68525015a 0xe6423d848108fe 0x37c235846506ca 0x4ec0b7817101c2) (w 0x2ee3308009001a 0xb8426088a3097d 0x1eec25188d48a4b 0x149422e816f0052)) (q (w 0x198455180bb00b6 0x2a96158829c8a4b 0x11aa553c8f10339 0xb8433080bb07de) (w 0xecc51f45258a4a 0x212429981d1047e 0x17c42b48563108e 0x8d42d24a3f8bea)))))) (q (q (q (q (q (w 0x193c2f082210a62 0x19ac30e86130e26 0x11b419982910cd2 0x187626084c303a2) (w 0x17c42b083d3108e 0x6bc48446698bea 0x16c42ef87f90e26 0x12fc198846d0ba2)) (q (w 0x212411f84550986 0x1cfc51f88450cd2 0x28c04882ab0fc6 0x23543be884b101a) (w 0x17e42fa85f1105e 0x47403a80bb0cc2 0x14940988141027e 0xa3c13387f68cd3))) (q (q (w 0x17d432786130cd6 0x20dc0d787f68c27 0x74441c85690cd7 0x8fc30982210446) (w 0x202c08e80750bea 0x1cf405187e10282 0x4fc05d87bb0122 0x187441c46138946)) (q (w 0x184c41d856107a6 0x202c05182ab0fc2 0x128c3dd877b107a 0x2ec2fa85f10cd2) (w 0x50409f811d00ea 0x12fa292c5250262 0x11fc30ec4c1065e 0xa842f745258a4a)))) (q (q (q (w 0x20ec1ee861306da 0x1eec04884c10a4a 0x232c09f80bb0946 0x19a623f86611546) (w 0xbac204c4090bd1 0x247a2c8c3cd0b22 0x2441ee82e507de 0x4fc2c8866911aa)) (q (w 0x11fc26084bf1196 0x14943308aa30176 0xd8c1f784608b23 0x13041ee866985ca) (w 0x28fe1ff84609213 0xf342b082eb06a6 0x235404889089553 0x232c09f8aa90176))) (q (q (w 0x2a8c29284c1097e 0xaac30949098cc2 0x1dec41e880b1076 0x4c455489090946) (w 0x12fc465813f0282 0x14943308aa30982 0x2a8c29286170b22 0xffc1f745258cc2)) (q (w 0xe641ca89130986 0x149605d86610a4a 0x164622e845b1225 0x216c4318a9910bd) (w 0x219c3f487451026 0xffc4868783123a 0x12fc1e4838d1226 0x15942b585910982))))) (q (q (q (q (w 0x50408e856f0ae6 0xe3629281710262 0x164641c84a3108d 0x184e39f84a30e79) (w 0x24263f084a30fc5 0x244e42484a31075 0x198426080bb0cd1 0xaac4ae87f88177)) (q (w 0x1df4425880d108a 0x3cc08e85f50946 0x2ec22982ea8cd3 0x2a8c26084bf065e) (w 0x2a7a05dc661071a 0x6bc41b84550a22 0xaac3fb826712b2 0x202c3bd883d05d6))) (q (q (w 0x4c40a0811d0bea 0x14940b980f302e2 0x11ec330838d1546 0x256605d847d08fe) (w 0x13f419983310985 0xc42b482eb099a 0x246433487bf005e 0x5cc2fc89590946)) (q (w 0x14940b881310282 0x11ec330838d1546 0x19a605d847d08fe 0x1efe2f082671421) (w 0x203415585330ff2 0x17c4251877d1096 0x1fda48cc11d0bea 0x20f415585330f7e)))) (q (q (q (w 0x164448c880b0ef6 0x24242b3856d1226 0x2ec236847f0cd2 0x4740a08131071a) (w 0x17c4330852502e2 0x127c42940bb8bea 0x38408a438d9072 0x19861dc84b68a4b)) (q (w 0x1bca334c09f02e5 0xd1c23346f38d7a 0x15ac54a47bf890e 0x256603c87369233) (w 0x29e4235495d8fb6 0x129407d81649423 0x2a661e784c094f3 0x13fa554c8910965))) (q (q (w 0x10da555c331064e 0x17c1a94aad889e 0x1572557c46508c2 0xa2c2d7455d86e2) (w 0x14cc28e4ab18a46 0x2ad628685a29567 0x2a6a543c453150d 0x83c2ae4a9b879a)) (q (w 0x59255bc5a30b36 0x1d3a55cc2c9023e 0xfa55dc72b02f2 0x8e06380c30046) (w 0xe8201fc30d0875 0x1aea063c05f00ae 0xedc2c346bb8de6 0xfec47846f38a0a))))))) (q (q (q (q (q (q (w 0xebc2c348f1833a 0x12dc1d787ee957b 0x2b060bf8756957f 0x10842fb87270d51) (w 0x2b0e39085f68e4f 0x1c82562c4771551 0xb7238ac7150e2e 0x1c4c2ee46838d06)) (q (w 0x1c8616687da8e2f 0x1c7638e888f0961 0x223e2c386c709d1 0x1782354c6bd0d51) (w 0x1c9a38ac5f70e2a 0x1ca2393c109059a 0x17dc1498ac78c36 0x199e33b86669593))) (q (q (w 0x2b2e2fb827d0e52 0x2b362198031086d 0x2b3e1d0802d0739 0xe92568c0910e69) (w 0x2b4e541830f0052 0xa0256ac2ab051d 0xc5c2194ad78cce 0x2b3c18c4317959a)) (q (w 0x113c5494ad9873a 0x2b7622784bc95b7 0x59256fc6cb09d1 0xdb425e4ae18212) (w 0x22a42fb4ae386e2 0x1adc352841e9153 0x19f633e82dc8d6f 0x13e427d80330629)))) (q (q (q (w 0x2b9e28685d095cb 0x1e42574c4030ba1 0x1eb63d689b11582 0xb724d8c34714d9) (w 0x7fc2a146818d02 0x29b60bd84b28a87 0x13a427781c10a15 0x1c7638e85f695d7)) (q (w 0x17da576c14508d5 0x42413e4ac7958e 0x2bc616287dc95df 0x1e42563cac7051d) (w 0x11ec44f47218e42 0x2bd6159829a95e7 0x10ca57bc2f710f1 0x15c0b94af9861a))) (q (q (w 0x1ec0b34afb82de 0x2bfe176838695fb 0x3cc37884390d2e 0x1a5e2fb86390e4a) (w 0x6e2139c19904e5 0x137c2dd41b9832a 0x13360cd84cc8b77 0x7b2138c19904e1)) (q (w 0x65c0f741ed832e 0x7ce0cb81f283df 0x6f20f8c19703e1 0x66413741bd832a) (w 0x156e26e855a84df 0x157a28ac4db0a29 0x27c479455f89ba 0x6ee0ca81ba8de3))))) (q (q (q (q (w 0x27ba479c19b1475 0x16f457349ef832e 0xfe2e0803e9477 0xc0a0ecc18f03b1) (w 0xb5c1a0430385aa 0xcfe16b833e8683 0x14220edc18f03b5 0x134c285450989a6)) (q (w 0x16de26b85b68a17 0x6d2136c19104d9 0x13542a241b5831a 0x150626a85408a8b) (w 0x75a1f4c2d907d1 0xb5418041d7831e 0xbfe16a82fe8603 0x2302264c1930991))) (q (q (w 0x1b6451948c18942 0x22262b988888db3 0x2b82330c6010cc1 0x25e445e4ae1859a) (w 0x25e60c789c6917b 0x12306c60d0009 0x181c002460f8c1e 0x182630480048c0f)) (q (w 0x352002c60b0009 0x18ec0ce40d58c4e 0x189e31e819c8c17 0x67231dc63f0339) (w 0x19ec16e419d8c82 0xb7633f82dc8c7b 0x17da31fc7290bed 0x1af431545f78e4a)))) (q (q (q (w 0x35635e80d48c57 0x18ba312c6770c49 0x1c3c360462f8cee 0x19de38786848c83) (w 0x181a323c70f0c8d 0x1c4431346078e22 0x18f6388863c8c4f 0x18ea304c70b0c11)) (q (w 0x1c2c33e463b8e16 0x1637480048cf7 0x183216ec6e905b9 0x1ac4340460d8d62) (w 0x192e33a864a8cfb 0x4a307c6750c1d 0x66c0094195832a 0x62e0c580128337))) (q (q (w 0x4a0cbc1970025 0x67c00941998332 0x19d63db8012833f 0x4a33fc7c70025) (w 0x1f3400946818f1e 0x1ac63ea80128d0b 0x4a35ec7730025 0x1ccc00946c18fa2)) (q (w 0x2e00581a28027 0x68a007c00f0345 0xb6c26440118022 0x136426641a389a2) (w 0x13362528ae08993 0x1c9a268c2c7132d 0x2c0cc46e9894a 0x11b4260470b801e)))))) (q (q (q (q (q (w 0x1c462b283a08e1f 0x452392c3710b41 0x1740f847278052 0x3407289c28e53) (w 0x1dce176839e8e67 0x2b623c7c8a90b15 0x25a40b347b78686 0x4740b847c78712)) (q (w 0x1f462b785fa8f9b 0x1e423eac5630bf5 0x83c4db496982ce 0x17da4cbc59b0b46) (w 0x1fb43f78ab314a2 0x2b86109855a938f 0x4043074ae78bda 0x2c0e0b48b01820e))) (q (q (w 0x4b40b8805102a5 0x2c1e15d82d2960b 0x5bc0a980d701e1 0x2c2e2498a989613) (w 0xac4586c05903e1 0x2c3e0b8829b053e 0x3c008800b12f9 0x1fbc29987149623)) (q (w 0x143455b47158fda 0x2c4e29987ee956f 0x1e3a58ac2b50bdd 0x15c055478f8a66) (w 0x2c66027833e962f 0x119258dc1370fb9 0x2c7e08e8b1d87c2 0x1302590c36308c1)))) (q (q (q (w 0x24cc0b24b23878e 0xa841694b25916a 0x17ea594c235164f 0x3cc2114b2b8ad2) (w 0x2b6e2df8ada965b 0x24e2588c7e91621 0x2f416949398fd2 0x17ea05ec2b302ae)) (q (w 0x100c2f64b2f8ad6 0xae615c85ec9663 0x14bc599c2090abd 0xe2c4eb8b358a4e) (w 0x10e259bc43315f2 0x3f420f4b3981e6 0x2cf601581949677 0x1b4a59fc5b10b51))) (q (q (w 0x16c4be4b418cfa 0x24e649c84be9687 0x119a5a2c09102e5 0x3744be4b478282) (w 0xe925a4c437159a 0x25f25a5c34b0ad6 0x118423280dd00be 0x2d361f58437159a)) (q (w 0x117c0638acf12f9 0x2d460be8a78969f 0x2d4e03a80f302e5 0x25f24eac11d13a9) (w 0xb4a5aac13f0276 0x161a5abc2530562 0x14cc2c348a99152 0xbac229893896b3))))) (q (q (q (q (w 0x164c57449398fd2 0x2b9c2f44ae9955e 0x11925adc5b915cf 0x4742334b5d823a) (w 0x2d8626687da96bf 0x11825b1c5b90bd1 0xe041f08b658672 0x22d435286990846)) (q (w 0xd2c59a4b678e46 0x2da608e84cc966b 0xb4a5b5c54b0b39 0x1a1c1814b6d846a) (w 0x2dc6042867896df 0xbaa38ec3af0e39 0x17bc24bc4970932 0x1fa40bd8775057e))) (q (q (w 0x1b9e30886e696e7 0x2c42204c4070811 0x8042a04b7584aa 0xb4a100c5db0bbe) (w 0xcc42ce454184ae 0x95c2d14b778b42 0x108400b838896f3 0xd641c04b7b85f2)) (q (w 0x15845574b7d86ba 0x12400b860e96ff 0xd4a5c0c3870702 0x11925c1c05b06ce) (w 0x3844be4b858262 0x119c0b7805b0122 0x11e25c3c17108ca 0xfa2356c67b0d5a)))) (q (q (q (w 0x2e262d585a901a6 0x2e2e2a483470a4d 0x119c1f6813512f9 0x1241a04b8d88c2) (w 0x1d5a5c7c3870702 0x15844614b91830a 0x2e4e1f6897c9187 0x161c2c683610a85)) (q (w 0xd841ac851c8a87 0x2e5630886d486c3 0x80633e86e50401 0x2d92372c20503d9) (w 0xbb41848879125a 0x119a5b2c5c10866 0xa44be4b9786a2 0x140419584fa9733))) (q (q (w 0x1ade35b84b29737 0x1dd43c8847714d9 0x19e2536c1370282 0x17045954b9d8102) (w 0x17041898438973f 0x2e8e138829e9743 0x59c04084750cf1 0xccc46144ad895a)) (q (w 0x3941f74ba5865e 0xd1c4d88ba788ce 0x13024d8c2e508fa 0x274c1694ba99536) (w 0x1cce073873293a7 0x1ca25d5c2f70841 0x274a5d6c29b0406 0x1fb438a85330542))))))))) (q (q (q (q (q (q (q (q (w 0x274e2fb86ef0fde 0x2ebe15881e30539 0xeae1d5853d0b0d 0x14f65d48449097d) (w 0xb7c2b1850f132d 0x2ec619c84668a1f 0x3945d9c35308cd 0x2ed655783ef001a)) (q (w 0x25925d5c0f31755 0x16f42fd496591ba 0x1dd25dcc561176f 0xf845964bbb8262) (w 0x2b52596c46502de 0x4c43ee877504ce 0x1f6c596811d0282 0x1c8c56186a511d2))) (q (q (w 0x1faa596c79105ee 0x1fc42b08b2d176e 0x2ef62de8b2a965b 0xbdc5b38b53070d) (w 0x17dc46f8bbd0fd6 0x1f9459687ef075e 0x2445aa4b2d8f22 0x108c079816f02e6)) (q (w 0x1cd43698aeb0b4e 0xea41d8867d0402 0x237421f8441096a 0x2aa435286cb1262) (w 0xbdc3918ac3116a 0x1f9c2bb8bb90fd6 0x80628b87910fbe 0x1fbc1d789651169)))) (q (q (q (w 0x121417542018402 0x12bc21045a78912 0x5bc03a80f3070e 0x2e443ba813102e2) (w 0x1c8c2fb86a511be 0x1e445dc87eb05ee 0x8063f8846d0402 0x149c29783711665)) (q (w 0x2cce221875692cb 0x11b410087ef0e3a 0x17ea100c7e5165a 0x2d4e2df8b2d8ac2) (w 0x10e25dcc10f1741 0x26ac4be830b021e 0x119c1f6834706a2 0x10f43ba813108ca))) (q (q (w 0x237425a84b708ee 0x2d4c3f783af116a 0x16fc3f887910fd2 0x5bc1a887ac8617) (w 0x61c56849ab88ce 0x4c4087877502e6 0x1e4418589ab16aa 0x224644884b48617)) (q (w 0x16fc59687ef075e 0x8043f1830b08da 0x62439a49ab8fca 0x5c43d68757011a) (w 0x2b463f1879102de 0x2b4422d8acd16a9 0x2cb43f7871d087a 0x16fc185846d1356))))) (q (q (q (q (w 0x1e443f282010fc6 0x14a41028b108403 0xc2e2a385610bde 0x26ae5c7841b0c6d) (w 0x2bdc22082f706b2 0x2c425dfc3f9075e 0x144c4614bc191fa 0x230e1d383af0fde)) (q (w 0x23744618b910969 0x24b42458775116a 0x1fa41008bc108da 0x16f43ea42018fca) (w 0x14265a085088fab 0x70c192846f08e6 0x161c2c584b5096e 0x17dc45a86ef11ba))) (q (q (w 0x2f06098816e9187 0xebc5e1c5331185 0x1f9c27087d50fde 0x2f163f887ed0fbe) (w 0x2e1a5e3c5d50a39 0x144c0114b878262 0x2f2610982110b4a 0x1cd412b82d31622)) (q (w 0x16a25e5c3a70762 0x119c1f08339178e 0x11dc3ba813108ca 0xebc5e587ee979b) (w 0x245446e8bcd096a 0x1c8c56188b5133a 0x1e445e287eb098e 0x118a5e2c7f10fda)))) (q (q (q (w 0x1ad42f04bcb884a 0x1ad623b82ab096a 0xbdc4be810d0fc5 0x5c45758029011a) (w 0x11bc33e86d302de 0xebc1d687df0fce 0x2f3e1d887350752 0x4345e8cb330fc5)) (q (w 0x5c4014808d12fa 0x2f3c5548bd382de 0x1cd439186cb0fe2 0x10145844bcf8762) (w 0xce40288b0508c6 0x1d40148385015a 0xddc0b7817117a6 0x1f92582c7910262))) (q (q (w 0x1dd25e2c201178a 0xec439a8b91170e 0x16c5cc4b878f22 0x1194233817101c2) (w 0x1c525ccc1311782 0x2e643ba8477164e 0x17dc377858b046a 0x1fb43f785330f22)) (q (w 0x2c9e5c387f10faa 0x2c145cccb910ee9 0x237c46e8bcd0962 0x17dc45a899d122a) (w 0x1fac26387231586 0x1fb43c88b87164e 0x1d41c34b058fe2 0x4c41768171164f)))))) (q (q (q (q (q (w 0x2e44286877509f2 0x2f4e03a8170970f 0xbb4019838716aa 0x161c28184fb09f2) (w 0x1bbc5c387ef0a66 0x2c145e24b8791be 0x6e2582c2010fca 0x154c2f44bc58066)) (q (w 0x16ac1f085b1155e 0xce45004bd58b5e 0x2806232846707c2 0x1f745ebc2670fb5) (w 0x24545ea8a010282 0x131c3918ac3133a 0xebc3f787d50fd6 0x13e25eac7ed06ee))) (q (q (w 0xe125e2c4fb178a 0x2f4e233833917a6 0x162c0e18325154d 0xa8c2f785310b0e) (w 0x99c14782a1054e 0x1f743ba84750fb6 0x2f4c08e81410262 0xfe42fd85630fde)) (q (w 0x1bbc46e84b5096e 0x17dc45a88e911be 0x1eac3ef87e71586 0x28a42d54bd98b7a) (w 0x5043ee8bd7051e 0x23a448a8a01023a 0x131c3918ac3133a 0x1fb45ea8bd90fd6)))) (q (q (q (w 0x2e660988b9897ab 0x158c3f783af17a6 0x1e442fb88df0bf6 0x2e645004bd38b7a) (w 0x1c8c561899d122a 0x2f545e987eb098e 0x1fb43c887e5160a 0x158c55b4b058402)) (q (w 0x1fa41d383af0fde 0x2e1c2b189d2956f 0x17dc45a88dd096a 0x2adc2de87ed0f22) (w 0x2b524e9c7f108da 0x4c43ee877517ae 0x2f3c56ac11d0282 0x2b0c47487f1096a))) (q (q (w 0x5ba5c3c8b511ba 0x1dd40988ad11756 0x2e663c884af1722 0x2b440b882f7164d) (w 0x2e1c5cc8ad50f22 0x17dc35288e911be 0x1fac26387231586 0x1fb43c887f113a6)) (q (w 0x95c2d249d388da 0x2de22f1c5d10bc6 0x1cd428985e30bf2 0xebc1d8843d0fde) (w 0x11b425a8aa9074e 0x2e442f1c8b511ba 0x274c496848b0eea 0x1fa410084c9160a))))) (q (q (q (q (w 0x1d457f42018fca 0xf6a4e9c1750872 0x2b562ce859b16ea 0x2bfe1f381010845) (w 0x2e72582c51305d5 0xe241f183ad0752 0x2dec57f841d0702 0x112c1754b2785ee)) (q (w 0x2efc25a4b7588a2 0x2d9c1c3815f096e 0x17dc46f851705ee 0x2dee1d788b511ba) (w 0x18dc2d682690c05 0x12d422285d50fb6 0x1d5c1f087ad096e 0xbc404084330872))) (q (q (w 0x12da5c3c2ed05f6 0x10f45c8c75702fe 0x2e7602e81ec9733 0x1546293852f0aa2) (w 0x12c25d5c51109f1 0x2b92258c46f087e 0x13325dfc4f90652 0x108c25783e116ba)) (q (w 0x1f6c08486e916ce 0x24cc39186a505ee 0x2e1c1c04b5d916a 0x1f9c19c8351070a) (w 0x2c6a5c3c7ab0fbe 0x11dc2ec87750522 0x2b0425a4b1b823a 0x14b40e38b1b179f)))) (q (q (q (w 0xeac2988b8708ce 0x1fa454785030b0e 0x23a4391899d0fe2 0x17dc37788df1586) (w 0x1fbc1d788b511ba 0x2e642df8b4d165a 0x16fc59687ef075e 0x8043f28b5d0fc6)) (q (w 0x1fac45a88dd13ae 0x2045b843ab977a 0x2bfc5938389087e 0x2c6e1d483ad05ee) (w 0x28ec593c40d151d 0x2c425aec50d0b7a 0xdac43d4b718a96 0x2dc42cd487b880e))) (q (q (w 0x1fa42868b5d10f6 0x144c5474b718ac2 0x12bc31c4b8785c2 0x2c6c21084af86f6) (w 0x1f6c3f1810905ee 0x1f7c3f38b2d0b7e 0x237c39186a50f56 0x2f3c5b887eb0bee)) (q (w 0x2dc645a88dd08da 0x2a3a5ccc5490b35 0x47c1484bd38a22 0x22d446e8bce97ab) (w 0x1f945b887ef075e 0xeae10083ab08da 0x17ba5b8cba708c1 0x2e424c8c54f1322))))))) (q (q (q (q (q (q (w 0x10f41d788b511ba 0x138c59f85d09723 0x12d422285430a06 0x1d5c1f087ad096e) (w 0xbb417884330872 0x1f9c19c83510702 0x16fc1d785170fbe 0xc9443b86f289c7)) (q (w 0x1a3420d867b0dc2 0x10e41768b7d171e 0x59425a80f307f2 0x47456083af096e) (w 0x1f8c2df84e308ce 0x145c3ef87e716f6 0x237c391899d0ba6 0x237449985f70dde))) (q (q (w 0x2e4418587ef116a 0x1fac4eb830b0fde 0xeac10087e5177a 0x1dd40bd85e28617) (w 0xc2c271c92d0916 0x8043f287e90756 0xeae2868bc48617 0x178e2de85438ac6)) (q (w 0x1f7c3f38ac11185 0x2e4c219487789c2 0x2e3e099846496f7 0x2e341a4897d07da) (w 0x2e9e29988769727 0x1fc42f187ef075e 0x2f5e5c98774979f 0x2f3e3f684c9179d)))) (q (q (q (w 0x84c14c82850fb9 0x26dc104851f0bba 0x16ac56a825b0a62 0xb9420185b116fe) (w 0x1fc43f68a8f0ba2 0x180a56ac7e9170e 0x18e459280cf0102 0x5ec0038bd696ff)) (q (w 0x16cc31b8b7f0f5a 0x3cc2d485af06aa 0x2d3421c83e105d6 0xbec17887e30866) (w 0x140c27482ed05ee 0x1f9c3f48b8715aa 0x1fc41bb87ab0fbe 0x1b2c4468713098e))) (q (q (w 0x2b0c48a8723133a 0x1fb43f28bcf0fd6 0x2d9c2578b1a85e3 0x1f8c08482f70842) (w 0x1f9c17885bf0fb6 0x1aa434c87ab0fbe 0x1f945e787eb116a 0x16d413085aa85e3)) (q (w 0x1f9c325861103ae 0x16cc2ed44af8f56 0x141c257868308de 0x147c2c3858b03ee) (w 0x14cc19e833b0de6 0x1f9c3f789c7075e 0x1c4c37584c70fbe 0x2454391899d111a))))) (q (q (q (q (w 0x2e22257c7ed1586 0x2bac17b8379178e 0x18dc369869d15ab 0xeb41d4846f0cfa) (w 0x1acc26384b71552 0x1c8c4ce86cb111a 0x10f45608ac3122a 0x1fac257857705e2)) (q (w 0x1f7c3f387f1179e 0xc2c3f682010fca 0x1a6458d838085e3 0x2d8258dc2f70d52) (w 0x2c6c19c8469023a 0x17442d885a907c2 0x1f9c17b84e90a06 0x2d8649987ab0fbe))) (q (q (w 0xbb42d48a9109d1 0x3cc21b843907c2 0x1f8c500811d164a 0x267436588b516c2) (w 0x131c56189150e46 0x1f6c5b487e29523 0x24cc54885bf1402 0x2454391899d116a)) (q (w 0x1fac56084c71586 0x1f925b0c5e31523 0x1fbc1d784b717a2 0x80426482f116c2) (w 0xc2c3f6888d0d66 0x2f543ee4b678fca 0x146c16082b70eea 0x16c415085a91622)))) (q (q (q (w 0x161c29885e90bde 0xbc0dc451b8a06 0x12b25b4c43909fa 0x1dd4134811d064a) (w 0x2e4c3ed84670b0e 0x21e417583390a32 0x2da417683130612 0x17442d885a90b5a)) (q (w 0x2d9404283e10a36 0xfe45b38b4d0d2e 0x1f9c3f484b7096a 0x1bac35987ab0fbe) (w 0x22d434c8933111a 0x2b0c4748723133a 0xbc45b087ef075e 0x80418587ed0992))) (q (q (w 0x80456085bd0fca 0x8043f28a910fca 0xc4e178830b0fda 0x118423283491691) (w 0x154c451859a895b 0x10945ba844b08c2 0x158c28684f9177e 0xafc2f745198b7a)) (q (w 0x14645c887ee8a37 0x191228cc3770fd2 0x70400e81b50c1a 0x2bfc3748421067a) (w 0xbdc58d84e909de 0x131c3d587df0fce 0xfcc341401d8d52 0x2042d483ad0c1e)))))) (q (q (q (q (q (w 0x12dc55480f701ea 0x2dcc59281670b62 0x1eac3ef87e70bd2 0x22d4499888d0d66) (w 0x2afa0dac723133a 0x4740da817f0aa6 0x114450083550eae 0x245400e87e316ea)) (q (w 0x2b0c35986cb133a 0x131c44688b50e46 0xc4c21e85190fd6 0x8043f287e905e2) (w 0x6d618587ed0992 0x2adc2f18ba70fdd 0xbc63f887ed0992 0x10fc33e86d315d5))) (q (q (w 0x2c6c00e833b0882 0x1eac3ef87e705ee 0x3cc5bf401d898e 0x18dc17682fb0872) (w 0x140c1aa83ad09d2 0x2a3c17584b50b66 0x10040bd85a90b5e 0x169c18b877507c2)) (q (w 0x743f185bf170e 0x15dc35986cb133a 0x12bc44688b50e46 0x1fa417887eb098e) (w 0xddc3d587df0fce 0x763f8846d0fda 0x7421e8ac11551 0xc2c0da84e308da)))) (q (q (q (w 0x7610087e50fd2 0x15342f782950a59 0x9c20dac3470f7e 0x80614c829d01c6) (w 0xbc60da8a890bf5 0xbee1708331151d 0x2f4a185c4bf0039 0xbec26143138b7a)) (q (w 0xc2c23e8939095f 0x130a271c7e9003a 0x259419c8381074e 0x16fc3f182f711c2) (w 0x1a644eb84e30bf2 0x24e418987eb116a 0x74185847b08fa 0x191c0eb44e38fd2))) (q (q (w 0xcf428f85198c16 0x14cc15682ab055e 0x23843f78715138e 0xbdc27484ef0382) (w 0x11b43f887ab0fce 0x1c8c36584810eea 0x1fb42638ac3122a 0x11f449c83130fd6)) (q (w 0x1fa400e830b08f6 0x1f8c2df84ae8383 0xc2c23e89390382 0x70627187e9003a) (w 0x704156c47f097d 0x26742d441c1803a 0x228c260430b8e46 0x12be229831396e2))))) (q (q (q (q (w 0x1fa4271ca8708fa 0x7600e81c1089e 0x17440e0c50309d9 0x153c16085ee8c8b) (w 0xb8417289388c8f 0x1c5619c852c8d2f 0x2c4249cca9b1731 0x3e40b24a89857a)) (q (w 0xdc41b384609523 0x2afe1b582ea956f 0x5c2560c3af16b1 0xb945b84aff8132) (w 0x2b4258dcb3512ca 0x5fc0c287911776 0x15bc18684f895a3 0x1cd40988afe96b3))) (q (q (w 0x6140c487910eea 0x1f845b0c75702fe 0x2d9621e8aa9003a 0x16cc265c04f0995) (w 0x1f925b3c5db0a3e 0xca456c4b6596ca 0xffc44f4b69873a 0x1d4378896896e7)) (q (w 0x2e461a18b7096ff 0x11ac08e8b5512d1 0xbb403a841d07c2 0x25a61ce83a1159e) (w 0x13a25aac20903d9 0x23dc17687eb098e 0x228421c4b99873a 0x23c4be48a1861e)))) (q (q (q (w 0x275c2934ba7812a 0x16bc13a85b69777 0x16e41754bc78b52 0x743e887e0979f) (w 0x1034201889e97a7 0x2cee2218b3a97ab 0x2e425adcb5b05d5 0x265c5894bd785ca)) (q (w 0x2a3c2d882e50bb6 0x1fc43f687e90ba2 0xd341768b7a8bb7 0x22842638b9909d2) (w 0x24b425682ea9627 0x16a41f08433060a 0x17442ed85b10b72 0x131c3f48b130a06))) (q (q (w 0x2b443ab44ad8fda 0x14cc5b345db896a 0x743ef87e7138e 0x2b0c48a888d0e26) (w 0x2aa2568c7ef0fda 0xe7c1fd834d0f5a 0x1a1c2d48ba70c7a 0x10e417f83e107da)) (q (w 0x13ac17680210866 0x1f843ef87e709d2 0x267436587e3003a 0x293421943fb8e46) (w 0x16c419c85a907c2 0x140c2bd85d10a3a 0x1cd456887f107f6 0x1fbc1da83b70772)))))))) (q (q (q (q (q (q (q (w 0x176c1d384ad0aca 0x1c4c365899d122a 0x22343918ac30d66 0x1f8c59787ed098e) (w 0xed600e87e10fd2 0xfee4968b6305d5 0x1f845b08b331551 0x1fac1da84ad803a)) (q (w 0xed65b287e517a6 0x23dc4508b430745 0xd2c58d45db861a 0x2b4608e8b7e8f5b) (w 0x1f8a589c5a708cd 0x97c2d544ad895a 0x16fc2564b1b8b6a 0x10e21dac7e5076a))) (q (q (w 0x2be418685db01c2 0x14bc02c83a0895b 0x2dca2edc56b069e 0xfb45684b43880e) (w 0x2b461a5889f08ce 0x119c5a7c0e5169d 0x2d8e1a5856b113e 0x39420e8b7f1171)) (q (w 0x227c23383e1023a 0x6e245cc34b0ad6 0xc342b783a30056 0x2d9e1c5846096cb) (w 0xa625b9c63d0d0d 0x4240b44b7b856a 0x2f4e19c83a09733 0x29c25ecc01b0601)))) (q (q (q (w 0x50c5bf436586ca 0xd144434bdb823a 0x221e1b3859a868b 0x265a502c3bd1409) (w 0x159417583c30a26 0x29d61e18a7497bb 0xbaa5efc0cf0c05 0x10262a38ba50812)) (q (w 0x9b2443c887132d 0xef45ee426d8cba 0x1c1e33e87068cbb 0xe9c2c386bb096d) (w 0x2d64280850316ca 0x1bcc2654b65861a 0x271c48a86ef0a3e 0x1f9c2638ac30bee))) (q (q (w 0x1fbc299801d0fbe 0x2f6431c44cb8fda 0x271e39186a50842 0x49c290804902cd) (w 0x2c044e34ba583aa 0xedc34186370cee 0x271e239846f0956 0x265a580c50d16b1)) (q (w 0xbb41a184e90a06 0x2b425ecc3a30742 0xc3c35f83a5115a 0xd2c1d38b8d096e) (w 0x1dd4236856b16c6 0x1f843f283b508ee 0x17045b24ad1803a 0x132c29987eb0ade))))) (q (q (q (q (w 0x1f8456887ed0992 0xed4239846f003a 0x2cd2568c7ef0fca 0xa45d089d70aa2) (w 0x2e3409b830f074a 0x2d962b5834b08ce 0xcc40178b9305d5 0x2d3425684390a02)) (q (w 0x15bc2e0830d16b2 0x2d9426484cb0fd6 0x11b43f48ad1087a 0x11dc3ba847308de) (w 0x1f843f283b50fe2 0xc441d244ad803a 0x4d41ef897d174e 0x119c5b889d701ca))) (q (q (w 0x2d8c44f834b0f5a 0x29b458e43df8ad6 0x19dc18087dd083a 0x271c31b8001174a) (w 0x1f7c3f384b7076e 0x11cc237846d0f56 0x14cc00e87e5076a 0x1aa4499888d0d66)) (q (w 0x65618915116a 0x1fac00084ab10ed 0xf7c3f684cb0a66 0x1f843f784ad0fc6) (w 0x11cc237846d003a 0x1f941da84770eea 0x1a8c45c40018fe2 0x12dc35f86b3115a)))) (q (q (q (w 0x11b45b183a70fca 0xc0600e87e1076a 0x149c297854b03d9 0x2f545a18a3b13ae) (w 0x119c1758137026a 0x2d8c1a583bd0786 0x11dc3ba846d0fd2 0x1f842b287e5076a)) (q (w 0x170458043df803a 0xd0c1f58bdc8cef 0x59c08e846708ca 0x21de2b28bd900ea) (w 0x24cc36584b7074e 0x223445a87230d66 0x1fa433b87eb098e 0x1fb43f283b508da))) (q (q (w 0x22e600e87e10fc6 0x16fc43b8b4d0cb9 0x1c8c49986cb0fd2 0x19dc3f584c7116a) (w 0x11b43f188b9087a 0x1fb400e87e1076a 0x1f842b28bb68cbb 0x18da33bc001003a)) (q (w 0x11c27486030646 0x2c940b381070832 0x34c1f08465023a 0x14742ea85ab0b52) (w 0xe9c4b483390a46 0x24544e686cb096e 0x1c8c35989330d52 0x131c44688b51586)))))) (q (q (q (q (q (w 0x1f7c3f386770fd6 0x11cc237846d0f56 0x1f842b287e5076a 0x132432e87ed003a) (w 0x34e00087f107be 0x2f7a1d5c5bd0755 0x16bc31c8b25008a 0x2bac209841505fa)) (q (w 0x2b0c39189cd0d96 0x1b4c1d587eb098e 0x34c22086370cfa 0xf7c3f684c90cba) (w 0x1f9c00085770aca 0x11cc23787ab0fbe 0x743f087e5076a 0xee446140018fe2))) (q (q (w 0x1f9c3f784cb0a66 0x148a069c7ed0fbe 0xf0c4b343ab83aa 0xfb42b282eb0de2) (w 0x11943f484ad07d6 0x1e4409884670686 0x11b423b87750002 0xed43f8801d0fc2)) (q (w 0x26cc20f43df8fca 0x22d439a86a90132 0x4c400e87e101a6 0xf841ef87e30faa) (w 0x4c4233834b08ca 0x1e4400e87e108da 0x11cc23b87750002 0x1f943f883b508de)))) (q (q (q (w 0x24544e68bcc81a7 0xd2c3f684c71586 0x11dc3ba813108ce 0x1f843f283b508da) (w 0x2f0c3f743df803a 0x1fac06984ab0faa 0x119c1a587ed07be 0x1f9c00087910262)) (q (w 0x11dc3ba846d0fbe 0x1f843f283b50fe2 0x38457c4001803a 0x34e18685c10872) (w 0xfe07280dd007d 0xf7e2b783071755 0x2dfc0b3813b0f21 0x1f42209c075023a))) (q (q (w 0x743f084ab8b7a 0x15ec2cd87ee895b 0x14c417684e90a06 0x104c28e83a70746) (w 0x24cc48a86cb096e 0x22d456187230d66 0xce43f684c7111a 0x1f942308465113e)) (q (w 0x743f083b508da 0x2d3a265c4ad0fd6 0x273425b8a01074e 0x223456186b3122a) (w 0x1f7232ec7ed098e 0xf9c15a860f03aa 0x13ac2d880211712 0x15ec2f785e909d2))))) (q (q (q (q (w 0x1a74291851d0a62 0x118434186370672 0x1f7c3f383e107e6 0x131c1b0846d0f56) (w 0xff43838bc68cef 0xd841db86770b52 0x24544e686cb096e 0x223456187230d66)) (q (w 0x15943f687ef098e 0x1f943ef87e70ad6 0x1f8400085d3076a 0x19de25687eb003a) (w 0x7b41d288ad17b5 0x12dc50c842b0d7e 0xe9c233852f0fc6 0x2d8c1a583011322))) (q (q (w 0x1f841da846d0fca 0x12b44eb8001003a 0x197433b85fb0996 0x11b43f286770996) (w 0x743f08001076a 0x2d22180c4ad0fd6 0xdb4175442b92f6 0x2ccc2df87e28997)) (q (w 0x197618087e50bf6 0xe7c2d883051525 0x10ac1f0845f0b52 0x19de00e87e10fd2) (w 0x17b42f4836d15c1 0xf842d485b10e0f 0x104c5e8842b0cee 0x24cc48a89cd1402)))) (q (q (q (w 0x1fb426388b51586 0x19742fc856b0aca 0x12b43f58301087a 0x11b43f2801d0fc2) (w 0x1632000c001076a 0xc061dc86610d76 0x1f843f28b610001 0x11f42604001803a)) (q (w 0x104e23e8a86876b 0x243426087e90002 0x743f080010d2e 0x11f45c8442b8fd2) (w 0x243421584c2895b 0x743f080010d2e 0x3f413f40018fd2 0x113c23e8b70803b))) (q (q (w 0x11fc260442b950e 0x19de2aa8b108cbb 0xbac54483710bd5 0x101c3f483330b92) (w 0x17b42a98bce8d2f 0x1fa42898a890bde 0x1aee1298b108a27 0x17ba39ac6770b42)) (q (w 0x103417547759512 0x144c544836b0bd6 0x1e463f483310b2a 0x17aa3d5c6bb0b39) (w 0x172e2c78a890b96 0x1f9e2f4887b0ba1 0x130c26084550919 0x1fb630d82908fd7))))))) (q (q (q (q (q (w 0x169243bc5bf0bf5 0x144c45cc6bb0cee 0x230e35d898e8a27 0x1fbc28986971171) (w 0x1a5e2ff87f10c02 0x151c17583ff155d 0x17342f449678aa6 0x1a5c197887b12ce)) (q (w 0x18042ff87ef0fe2 0x2ea234bc0010fd2 0x1fbc543845308fa 0xfba4b3c7e90bfa) (w 0x19743f8496981ce 0x434b87e512ce 0x114c1b18b70931f 0x11fc4c78a87089e))) (q (q (w 0x1a5c3f289670fe2 0x2a1a34bc0010fd2 0x1fa42ff87e5076a 0x144c461892c876b) (w 0x1fa430087ef0aca 0x11fc5c845138fe2 0x230e543844f08a6 0xed43f885130fca)) (q (w 0xed634b80010fd2 0xfea289c3bb150d 0x1fbc3f883bd0cee 0x144c3f286010bfe) (w 0x43f483b5065e 0x11fc59143b58d2e 0x1cd42e588b887f7 0x18042ff87ef0fe2)))) (q (q (q (w 0x172c26187e48b97 0x12fa2e5c3b50002 0x1f943f78a9b08f6 0x1fa43f885ff0bfa) (w 0x1a5e2e583b50002 0xb4a39ac6770ee9 0x1e4435d85d10bca 0x172c34b83b50e6a)) (q (w 0x1f9400086010fde 0x17e433b87aa8e6b 0x18043f787910e6a 0x1a5c2e580010fca) (w 0xed415686968003 0x17242cd40018002 0x17aa156c5530bd2 0x4fc0b843b5841e))) (q (q (w 0x2bda2e4c08d0aa7 0x2640b945cb8672 0x1a5e1b480708cef 0x1cd601780e10329) (w 0x8c23bac1e7053d 0xaac2f047918496 0x7ae0f5829e8f57 0x4343ac84430ff1)) (q (w 0x494093860e8fdf 0x124c24782ea8fe3 0x259e0a0846a9173 0x1ffc008800f1245) (w 0x264609b829c931f 0x263a4e3c24d0455 0x4741484a198016 0x29b6127822e9477))))) (q (q (q (q (w 0xe92544c9d70a5d 0x6f41194ad18142 0x2c06019823295c3 0x8ca535c40714d5) (w 0x118258ec23113de 0x2a1a072c46701ca 0x8c249cc4531272 0x2a41d14b23849e)) (q (w 0xca401883189667 0x4f409c89229693 0x28663ff8a18969b 0x2c1a5a7c3c90981) (w 0x110c5174b0784a2 0x2d8e04d823096c3 0x6f25b2c2bb1431 0x83c2f74b7f89ee))) (q (q (w 0x10c408a4b8d8416 0x38c14c44318062 0x8440384b91853a 0x1cda038c15302aa) (w 0xbaa5c9c8050766 0x17e44a84307860e 0x2e9602b890492a3 0x1e9a5d3c24d0b41)) (q (w 0xd0c5ba4bab9502 0x26244bf8a1f1787 0x1e9c0e38a58979b 0x140c1de836d0a56) (w 0x1cbc51a82eb0992 0xfac45f850109fe 0xa40158095014e 0x1d402b890515a6)))) (w 0xfc47b830d074a 0x262420b85f50ade 0xfe2508a1f12fe 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(2,14794586003383372562438),(5,15302230151),(7,15302230155),(8,15302230163),(9,657604719695413264),(14,11437373172956054994969),(17,936858685468188812),(19,13423141001),(26,64987400504012844940984455),(27,381132868086438622483239765877504878977034),(31,69823731133903853268508767),(56,66498447057536491931697290),(93,131406740316255),(94,8117508747569197695121),(99,1071971074416271499),(105,1040450275608486035),(106,129660319644891343849947155),(114,14765605011),(197,80273610948643),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,95117554827398),(209,194620672491619),(218,9335110971469044752571),(220,11678310534),(221,15436464295),(222,15436406918),(224,1612416766616059942),(235,10994520702001000833034),(236,10994736874783114616842),(237,10994736881380184383498),(239,8781442908839042203787),(245,1058448728715903115),(246,837765199746654346),(247,1053944579064430763),(248,1053937981860438154),(249,1053944578930204810),(256,12617998506),(310,14757656497436332810258),(311,1523891),(312,1466514),(313,12483715218),(342,76473450493246495461605581),(348,1139544860908806301),(366,14794739153262386675778),(376,9335160516012748153019),(381,9298267024016769949897),(383,12027664488512367419398),(384,2596428235151942711924780267995153),(385,12027736550504451858438),(387,8523422699330979070151),(389,4722888954308798857278),(393,8412728728488557330644),(395,74357424381469331744735432),(415,1486230763086635018),(416,1486246156249423882),(418,8781708638811390615694),(432,1630361895557636173),(434,1026942225639629000),(454,1053965471932301407),(469,13355924648406880313355),(474,1139544858761240749),(495,1108012517094449353),(500,1522263958689046546),(509,139104395993295),(516,9335137998015148269772),(521,125359426871513),(523,16577724511),(525,3187019),(533,1026944424662958282),(536,135803041931410),(582,1139536065151606984),(587,1139536064882999453),(597,1892559),(598,1013427578131308749),(599,1026944424864325846),(600,871548477895258300936702566480),(612,1917155),(613,1067478470241165512),(614,10551929453568162258970),(616,94905289007684416478355482),(625,125359426838742),(626,20771479611374824904953459660200058906),(644,259998239548057189669654773800),(645,1621357445551554600),(647,9298244509318174605513),(649,1026944424662933711),(650,131957033582792),(652,2028384577127457100133599765872650),(653,139104060407965),(658,117661905379462),(670,1085492869623152855),(672,16174776465),(673,1108018014988288174),(674,13429788193594314162220),(680,589330491430595040619483480219),(681,10671472779),(685,1080994218401956012),(686,9298226494919463903404),(687,1135039063399170220),(712,1053959974374162527),(723,125359158263965),(731,1675407238955171892),(733,16913440980),(740,10671497355),(741,100952795824878851417890895),(749,1058470171206344843),(753,132506655146158),(763,233105055793214),(769,14351864145614343323654),(770,71939572733228475556675718),(771,14499438098204019736582),(772,14647012050793696149510),(773,14315123789751604543522),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,963883579619401744),(778,84566413636782950168437733493402932590893391889416202),(779,125359426871496),(780,1257628251876455439944846875475982),(781,3547451),(782,15101296841),(785,3514641),(786,3547409),(787,14499591230488700059682),(789,3514649),(791,3547421),(795,14315123807345938333762),(796,38689094494794762149871630),(797,14647165183078376472610),(798,14499591248083033849922),(799,237503102304318),(800,3187043),(801,229255959691314),(802,108207937752590639482585126),(803,1139539913106366621),(805,3350827),(806,15101296855),(809,166584602312766),(811,3547439),(814,16980386000),(816,106389641527148872540094481),(819,3547447),(820,113810125013131),(821,1035941169227751463),(825,1026944424931369167),(826,80273610948675),(827,113810125013137),(828,2028448957264014187361744988487686),(829,14647165200672710262850),(830,14942313105852063088706),(831,80273610948709),(832,711649014735487006),(833,15052993570294320398402),(834,1035908187906162790),(837,125359426830543),(840,3383631),(843,914325292021031050),(844,3514703),(846,3187027),(849,3383639),(850,3449175),(852,3514711),(853,12654745684133082873870),(854,307039356319737415769300418588),(856,1080944184179867760),(858,2596457946921811380661609713369117),(859,2596388618048186536256528225402902),(861,132503030841390),(862,702641815480746012),(864,1053922586415644778),(867,3023207),(869,3449191),(870,1616826354777767958),(875,3383659),(876,1008886590477164598),(878,267427390867306544109615136794),(882,851282595832750218),(883,13466573562360965169186),(884,4722762847470307696671),(887,3481969),(888,932332543839166510),(889,111225898279994892151955529),(891,3121523),(892,3039535),(893,4280126564142317912106),(899,9335151511563212128465),(901,125356339462290),(902,1040449725315760270),(903,15101198429),(904,1085481873298768014),(906,1062978719843696715),(907,15200693646216236204092),(910,316946805790553202896428195902),(911,3383667),(912,95668115333166),(913,230906032537662),(914,8892402621749313249456),(915,117657878806671),(916,1053937981860438171),(921,1053958323832209555),(922,116009685147786),(938,80273610948632),(953,936862535503691847),(954,1058448728716075162),(967,316950433158366405036788400176),(968,1071952929722867854),(981,114852675792881974466011165),(982,76171182144862937690063055),(984,102816283967647),(986,968376185137512506),(987,71939572733229025648550088),(989,927821796849270862),(991,139103993176218),(993,139104597409979),(995,1906742119637174596216205915406350),(996,267427390867306544109615177754),(998,10671472667),(1000,16510673103),(1002,1974503),(1004,16912842876),(1011,76473634987717627421163729),(1013,139103523578064),(1014,15975159623998677270554),(1015,5866744739803985289270),(1016,123615100291544634567647238),(1082,8264925050529462878257),(1083,1949911),(1084,12322934001327489499206),(1085,125359158403281),(1086,1071970524325290126),(1087,91276186993368266130579473),(1088,3383655),(1089,2548015),(1090,2941231),(1091,76171219038350535755956427),(1092,932357836364963985),(1093,3383599),(1094,227057741840446),(1095,316946806196426614562297086022),(1096,38689205319407381120532512),(1097,38689205319405182097276960),(1098,3383611),(1099,8855473062466563088465),(1100,8855148803293056737310),(1101,3481959),(1102,1914086473058533414),(1103,129207381934287),(1104,74357719529374510963351687),(1105,1026940026280878283),(1106,71939498959765728715653262),(1107,72846267160992591470190726),(1108,38689795678274732618809406),(1109,1026937277300465809),(1110,3547423),(1111,8781708627814261244046),(1112,91277699689437103546294314),(1113,13613976375965979590670),(1114,235304079048766),(1115,232747236229651964539936358414),(1116,1026944424931295389),(1117,91277847263391892245962766),(1118,747772005199160331514836926478),(1119,1108003719860527254),(1120,10551974489564368805902),(1121,1139536065151574223),(1122,8892402629997261234383),(1123,1139531662541144204),(1124,1026944424864276683),(1125,125359426863258),(1126,139103523578010),(1127,132506252411087),(1128,15973802199),(1129,113811198828698),(1130,963850593868234838),(1131,716150961068228654),(1132,5866722219609307922478),(1133,13208332681418425950255),(1134,3514721),(1135,3481935),(1136,132506252411081),(1137,2744623),(1138,3449143),(1139,837756396337815582),(1140,3416379),(1141,2580767),(1142,1008886590141939808),(1143,837749804301860922),(1144,19441987899691059048259352647929495586),(1145,16577757411),(1146,1139536065151566031),(1147,1040449725382910154),(1148,111061345976467),(1149,138554573168849),(1150,16980345005),(1151,139102114128026),(1152,3481903),(1153,15680011712221449338894),(1154,8264852994036614611039),(1155,11179154783071872827418),(1156,963883581632667694),(1157,87421241376814),(1158,1026944424327389391),(1159,117661569892447),(1160,15101264077),(1161,1080981572138434655),(1162,3416427),(1163,87421577486478),(1164,129206576603334),(1165,1292567181607092246),(1166,16980418780),(1167,1139534415347220690),(1168,2810143),(1169,80273610948662),(1170,38689094494803559316766734),(1171,2810191),(1172,12617900205),(1173,16979976365),(1174,139103523545288),(1175,15975159623998677336106),(1176,3416445),(1177,3514655),(1178,1396148323769171990),(1179,932341340804694166),(1180,72846562340433964606169305),(1181,14362706006),(1182,8781582520977380950175),(1183,16980418748),(1184,16979984557),(1185,120960171851915),(1186,120956950569102),(1187,96217939001483),(1188,123155906289751),(1189,139100771729562),(1190,139100771664026),(1191,1008923976758190138),(1192,9113750021141100355750),(1193,788217356300238987),(1194,16510476463),(1195,2580791),(1196,648548036309671951),(1197,115154907121676045832028192),(1198,783705503623798799),(1199,11584834534455804092442),(1200,10671538323),(1201,139103322128538),(1202,76171182144862937690120394),(1203,115462278439071),(1204,117661972979891),(1205,326705303069890430867039303613182866800654),(1206,1049456368438526038),(1207,11474154063415671570446),(1208,16174776493),(1209,16980517037),(1210,138554572283928),(1211,125908443971679),(1212,2170465435547780508135207559380998),(1213,120960373612683),(1214,783706608773414958),(1215,123159664902239),(1216,1035951070201561183),(1217,1053929181136314398),(1218,1053965465020031072),(1219,8634085119680932765791),(1220,125909115060319),(1221,32342566131844918475612174),(1222,8486340030308973068315),(1223,11543822390),(1224,103366643761309),(1225,1135039063399211180),(1226,8781690624962771140743),(1227,76171219038350535755956428),(1228,972895727079022663),(1229,123159665295455),(1230,3449203),(1231,129206710821018),(1232,1085498367650693229),(1233,1053957775351300234),(1234,70729908868184121032171658),(1235,1035951073422786655),(1236,309517654766519300482801418300),(1237,454634856505791655805331191643960242651202),(1238,3039543),(1239,12550660238),(1240,129207717511373),(1241,87421510336535),(1242,1071970524056371281),(1243,1135037413930401964),(1244,14429708435),(1245,1085498367919587503),(1246,11179190813518159298607),(1247,32342270821807952977248270),(1248,16616688732438838669006218255830958086),(1249,8633918497494601515146),(1250,2028404384168011861222355525255174),(1251,1085498363825438886),(1252,6862832853051513225232),(1253,8006823787225169404044),(1254,3416435),(1255,118208171557011),(1256,71939794139193904355737696),(1257,55500258831637818605505053117016309839),(1258,10670530583),(1259,1884387),(1260,16576725078),(1261,91277847263391892178780174),(1262,10671595662),(1263,2941243),(1264,74659803275195596707840138),(1265,3121521),(1266,1085498367650955439),(1267,8781587041617827709063),(1268,11621728019853840007190),(1269,8264857502584044306528),(1270,1630361895893024810),(1271,1053944579265749130),(1272,2973999),(1273,2580783),(1274,9298167940976341516444),(1275,1396149973305188374),(1276,118208171458695),(1277,123159127515190),(1278,1135030265225117791),(1279,120960373448863),(1280,111838994896594226715123810),(1281,1071970524526592142),(1282,1085492868750647503),(1283,111225344837134236367839249),(1284,11584983152693482962970),(1285,91277699838055891182370830),(1286,9335137999664885547178),(1287,3121467),(1288,14094540954),(1289,113810125013127),(1290,128452537766642702107402257),(1291,8264907041627370348595),(1292,1409078),(1293,203426093613106),(1294,1071985919098216587),(1295,123159128031327),(1296,1058469071358771295),(1297,139104060407925),(1298,6125857220428322127808329928753166),(1299,139104597278781),(1300,139102985822269),(1301,1418667971173564454),(1302,123155906289688),(1303,16576593974),(1304,1396207697866973206),(1305,123155906289718),(1306,1008901984646586414),(1307,1666385743700254775),(1308,11476918411),(1309,11585253370320728317994),(1310,1139536064144818376),(1311,120960843423946),(1312,118211057508499),(1313,134704537428114),(1314,120960373448851),(1315,4665508868241111789130602829438990),(1316,115462613713035),(1317,76473671809136634251821195),(1318,76472970774312289354465479),(1319,1053965468711075935),(1320,3481963),(1321,102815746965555),(1322,38219848599113586242198315562701283354),(1323,1071960626908471438),(1325,8781438400290404548747),(1326,114852675792884724251983932),(1327,2974007),(1328,8265069166818728394847),(1329,74357424376962983069401222),(1330,15385435771892159299610),(1331,9076811512392650924182),(1332,111225898334040836727767088),(1333,1026944424931434696),(1334,8892402596457995182222),(1335,932356186829086879),(1336,1026942225639637192),(1337,74357350617011035043405974),(1338,8892402618450711232713),(1339,87421241942158),(1340,86441406115155582617075737),(1341,135253823414471),(1342,135253957664971),(1343,1026944424662982860),(1344,16510755023),(1345,9076766473647597731975),(1346,18740379562073483714543638),(1347,125359426838732),(1348,1071985919367135402),(1349,1076490069085864106),(1350,1026942225236984008),(1351,9298267026216598569172),(1352,708130114515642441741661061145),(1353,74357940998398034214322376),(1354,1071985917890781382),(1355,10671513742),(1356,123709823754385),(1357,1085492869623087313),(1358,1135042361598607572),(1359,1135038513307910356),(1360,87421510361227),(1361,125908444364895),(1362,102815948423322),(1363,2028448957264014187371642338213922),(1364,38689205319407381657403424),(1365,9076870067984033980582),(1366,1108009217821393046),(1367,1053963273178300620),(1368,916185040805901156987932467227),(1369,13356005721448725102666),(1370,1085498367583846576),(1371,15906521293),(1372,86441664356061815668711446),(1373,702640708921843736),(1374,111225898279994892219064399),(1375,1026942225304133832),(1376,911162559152462534475478999119),(1377,228707009282110),(1378,316950432568012044583183843357),(1379,38689094494810157191938074),(1380,38689094494809606832078874),(1381,4722789855323169898518),(1382,1108004270019068039),(1383,1071971074416656519),(1384,8781582535272575656075),(1385,74357719524868162489761927),(1386,18582440459704435528984242761786196067314044094780686184603720),(1387,15975159621249294188566),(1388,71939572733229025648525512),(1389,73753330469601033963888840),(1390,123709823836368),(1391,1896072624640639046),(1392,8781686103218718883974),(1393,130307229155533),(1394,609138438975003871660595593416),(1395,9335151511563212128460),(1396,40878649522906712200763752663412752588),(1397,891425031278863905493223014470),(1398,115462278439051),(1399,11437373172956055093279),(1400,837765192430837806),(1401,1058469621786099919),(1402,102816283861146),(1403,100949475365906288218857546),(1404,9076838534540707905743),(1405,10671538315),(1406,708130115142863265445177409553),(1407,113810125045905),(1408,8781546491630270398599),(1409,556749474090266561228193417926154848944138),(1410,1085495618603483340),(1411,11611119761),(1412,8117522242974917017740),(1413,123708816728209),(1414,1053937981860438159),(1415,8633918497494601556122),(1416,11678351406),(1417,1026931779137937562),(1418,139104060407995),(1419,6420178591613864501382),(1420,1486230763086635051),(1421,1666400588180938805),(1422,71939720181062681064751242),(1423,14764630043),(1424,120960373629133),(1425,8892402596457726746766),(1426,38689094494794762149904406),(1427,76171403537315370463109336),(1428,499761),(1429,16510705895),(1430,16510755051),(1431,16510705871),(1432,1139531666299707580),(1433,8781587041620982096031),(1434,76171182144862937690005708),(1435,343045504485543992701636003305207442825420),(1436,1108004270018969623),(1437,103366736668787293322403865),(1438,91819019985034),(1439,203426093613138),(1440,13318999627365622546498),(1441,129207180632271),(1442,87421241925767),(1443,120959836577951),(1444,1035947225669755031),(1445,129206509420686),(1446,842260551895662646),(1447,123709823770769),(1448,86441406115155032525709329),(1449,16175161559),(1450,1067455377946534026),(1451,16174768301),(1452,9076843046387410723023),(1453,76473413581748347780825288),(1454,9298244507668705943768),(1455,14765604891),(1456,1112442440247590937),(1457,8781582520977380917393),(1458,12684861494),(1459,990907380769874119),(1460,71939572746743123132670154),(1461,8892402629447505019053),(1462,1540145),(1463,14462706768234112671750),(1464,120960642089162),(1465,12064621030353373036610),(1466,125358889951436),(1467,1085498367919333552),(1468,1085498367650955409),(1469,139100771729578),(1470,12322848430735546228806),(1471,135803042062470),(1472,67963555842068352477073370509482319890),(1473,1067481768373346447),(1474,120960373219485),(1475,9298267031164400894153),(1476,13652112894997371207764),(1477,1085498367852429517),(1478,139102986313901),(1479,120960373203091),(1480,103366643761299),(1481,1080943080842584118),(1482,13318999609771288756258),(1483,129207381475467),(1484,708130115438011183268981104654),(1485,9076870067985174831270),(1486,837765199746654363),(1487,15772475607),(1488,1040450275608019079),(1489,102815746965650),(1490,67705675767684742190776415),(1491,1085498367919390895),(1492,1085492869623152852),(1493,1107999318390734878),(1494,70729097265498520244568235),(1495,129205167038618),(1496,14765211723),(1497,8634067131677480796298),(1498,8634067136076064604364),(1499,1949927),(1500,1040450275608092807),(1501,1071986469458723018),(1502,1925351),(1503,609138438975003871660796985550),(1504,10671595670),(1505,1026940026482188491),(1506,9076870068535266394286),(1507,13726043990878331764818),(1508,8892267496166158344337),(1509,8117544791762399715482),(1510,1008925627166998623),(1513,1071971074416164939),(1514,134705946730703),(1515,120960642048205),(1516,59488064575354144189225652619689386082),(1518,76171219020332837369405644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5429388bf0995 0x105c2fd4a598ad6 0x25fc0208034979f 0x6ea01aca1f072a) (w 0xd450f856f0ae6 0x16a451187a8806b 0x10637a870114d2 0xb7c50f83bf0069)) (q (w 0x1062f88040806b 0x4dc0ddc1870ee1 0x195c31288bd016a 0xee41ba80650082) (w 0x2d60d78a3280cb 0x17d437a86570446 0x24b403288fe8c4b 0x29a42c587a90a62))) (q (q (w 0x1cbc1dc823f0c4a 0xd41cf8075012a 0x1e744c485f105be 0x15943d383e1061e) (w 0x261c5278573146a 0x25fc20b8a830ad6 0x2dd450f856f1302 0x105c18784391312)) (q (w 0xd65e7897f143e 0x186c032c2a10521 0x1062fa80410bde 0x288e21d8a7316cd) (w 0x29ce2198391166d 0x28d40d282350459 0x1bbc26884ef14d2 0x1c644c388951102)))) (q (q (q (w 0x29cc5278a5d0e26 0x51402e87950556 0x241417683930722 0x2b343d487711302) (w 0x47401f80dd0866 0x11b4203892d0b4e 0x1e742f8846108d6 0xfac51187a7074e)) (q (w 0x26244bf8a1f05d6 0x2f342194393882e 0x105c1c9838b14e7 0x262417583eb143e) (w 0xefc1e283cb12fe 0x3744824393943e 0x2a4a5b3c463166f 0x23dc4c48461081a))) (q (q (w 0xe4c20b897f143e 0x11825e8c98905d6 0x26241758bd1080e 0x1f2615587c897a3) (w 0xc3c5418029073d 0x1e544c387c897b7 0x2f7e28b811d0286 0xaac2688a0f14b9)) (q (w 0x24140a28795141f 0x26042f8853317be 0x275c4b24bdf823a 0x11ac5ef8a4f0ad6) (w 0x118423685a70ee2 0x1ea45e88889146a 0x1e9c47b8989147a 0x25fc50f839317b6))))) (q (q (q (q (w 0x2cdc2354bd1882e 0xc1421d839f011e 0x25fc20b8bdb17a2 0x2cfa5e8c393143e) (w 0xa8436d85ed133a 0x1b7428f87a917c3 0x1dc429881d10f92 0x51409a83750f2a)) (q (w 0x2f8e1f0811d08b6 0x2a7c36d850315bd 0x71c3d485330a3e 0x1ac5f1806311fe) (w 0xbac51a8a4f130e 0xc1421285730ad6 0x23c1cf83a105da 0x287c47b89811312))) (q (q (w 0x2f441f587a70726 0x2541cf406b92fe 0x140c2cf4adf861e 0x261c11084e9046a) (w 0x134433789011136 0x15942fa851703a2 0x15422cfc981143e 0xdc42cf8a4f13ae)) (q (w 0x1dc4230840705d6 0x50c09984370f2a 0x1ea4235811d01ba 0x1d404d8a3d146a) (w 0xe741d082ed060a 0x105c1f68bd10aca 0xe4c50f88f71312 0x1c44035455192fe)))) (q (q (q (w 0x2b7c2a88905011e 0x1ae1c98a1f12fe 0x154618780950745 0x167e20b8a81143d) (w 0x9fa388c92d08c9 0x2dd42194bd194be 0x2f9e4bf841717cb 0x262450f806b0686)) (q (w 0x2fa64bf8a1f060a 0x280648a89cd1401 0x2fae2818b75066d 0x1b245f580b509d5) (w 0x260451a89871402 0x154401e856f0ae6 0xfb422f8459120a 0x25fc4c4830517d2))) (q (q (w 0x287c1a683430726 0xf60358a21149e 0x29ce4bf841714e5 0x241406e844b086d) (w 0xfac2328a73061e 0x105c01e82eb125a 0xd341a1897f1312 0x10da01eca1f00d6)) (q (w 0x29ea5f4c0dd16ea 0x29ee0358a1f082e 0x13aa5f6c3ed17c9 0x2acc0d786db0d96) (w 0x261c1758a3317d6 0x10cc21c83eb004a 0x15442b98a3516ea 0x262420b8bed120a)))))) (q (q (q (q (q (w 0xd0c19c839312fe 0x28845278a1f069a 0x1ea42cf87a700d6 0x34a01eca7b007a) (w 0x15444828a7b96ea 0x287c4bf89890ade 0x154401e89808aa3 0xe4c0358343069a)) (q (w 0xa6c3ca403d943e 0x105c5698b6680d7 0x2f9a1c9ca1f12fe 0x15c23145519312) (w 0xd341ce83a510f6 0xe7c5ed8b1696cf 0x15cc230846b10f6 0x21ec1c94b178866))) (q (q (w 0xd0c58b839d16ce 0x105c219843b0aa2 0xf450f897f1312 0xee44ad8a5c8727) (w 0x256e59385d08aa3 0x11b42d38bdf0ee1 0x118423587a7146a 0x26245e785650ae6)) (q (w 0xc3c52787a909c2 0x25fc50f8393060a 0xa84155806a964f 0x1ea43d385331352) (w 0x10dc4c380df1502 0x11742d384070ee2 0xbac19c8a4f08da 0x24144c483050686)))) (q (q (q (w 0xe4c1878b27069a 0x1ae20b8a1f12fe 0x105c0358be908c9 0xd3448289890686) (w 0x25fc1c9830f164e 0x1454547406b943e 0x28405389048727 0xbac5ba82fa8a2b)) (q (w 0x2a3e01480349353 0x1dc415584770aa1 0x6240a281350f2a 0x109c01a8a2d120a) (w 0xdac2338393087a 0x17c44d482df0686 0x1e7450f8989082e 0xfb43d4803d0e5e))) (q (q (w 0x15463d3897f07d6 0x28d411f862514d1 0xe741cf857300ea 0x189650f85f10686) (w 0x28d40d481cb0c21 0xbfc1ce86890ae6 0x16a401083390b6a 0x1c7c2758ab30a3e)) (q (w 0x161c37588810dae 0xddc4a485f1111e 0xee43cf878d143e 0x14cc3ce803d0e5e) (w 0xe741a68904911f 0x140c5f58a9f004a 0x2dd418d8439111e 0x105c2a8862505d6))))) (q (q (q (q (w 0xfb42708a1f1312 0xf439783b907d6 0x1e9c52787a90f3a 0xf844bf89870b3e) (w 0x10941c9455180d6 0xfac2cf8551060a 0x25fc4c4841700d6 0x176a035c4e1143e)) (q (w 0xc1448282eb06da 0x149c4bf8989061e 0x15465108a1f0ad6 0xdb44c98a7505d5) (w 0x14bc1048551152a 0xfb41f589d70a4e 0x287c2b5897f1312 0x21ec21945db9442))) (q (q (w 0x189644f856b152a 0x374482805d1511 0x11ac2b58ad31446 0x287c4bf84171442) (w 0x2adc5dd488f9312 0x37421b840705d6 0xc1444780c7120a 0x227c569846b0c4a)) (q (w 0x1ac2b58a210bb6 0x287c4bf8989082e 0x2934312406b89c2 0xa402c8904911f) (w 0x14bc2a88a59074a 0x223c1f683eb13ae 0x262420b856b1442 0x23c22a8ca1f12fe)))) (q (q (q (w 0x14d429b8275038a 0x16bc05b84b9140e 0x2374375851f0b52 0x222c48a89cd0c46) (w 0x17c445e864f0caa 0xee43cf87970f1a 0x2de3ca81d1047e 0x3ac090826b01a9)) (q (w 0xcfc34686090cf6 0x16c42d486fb0dfe 0x17c42c585350fce 0xee43cf87970f1a) (w 0x1a32075c1d1047e 0x14dc19f82750c76 0x16a42d781a90a6a 0x1c7c10f851f0a46))) (q (q (w 0x1bd437586570dae 0x3cc45f41c58bea 0xe7c0e2833101d6 0x74405b807500ee) (w 0x1e7c3c683770f2a 0x1de0c3831b047e 0x179405bc2710535 0x3ae2818b750ba2)) (q (w 0x1c7c0e38a530b5d 0x3ac50386eb038a 0x3ae11f879f0f1a 0x71629881c50b15) (w 0x3ac3ca807703a2 0x24b4243848b0ee2 0xddc2f8846d08b6 0xfb41f0879f0f1a))))))) (q (q (q (q (q (q (w 0x162a03bc23f0772 0x71402040eb8a62 0x4740a2879503a2 0x17c4021807708ce) (w 0xf843cf878d06ee 0x9fa03bc23f0772 0x17442d885a9135a 0x281c36384ea838b)) (q (w 0x28cc0d781c50a06 0x241401a80f3084e 0x15cc3d38a3500ee 0x105c2fa8bcf0aca) (w 0x1cbc3ce8a1f1312 0xfb41f08a4f007a 0x1ac2a8897f130e 0x8fc020403589c2))) (q (q (w 0xe9c453836d0f4e 0x14c08e83e117c6 0x119c0a2879503a2 0x261c527803d0e5e) (w 0xc3c48284e10aa2 0xbac035892d07da 0xfac50f8035060a 0x28d201ac98912fe)) (q (w 0x105c01a804192aa 0x105c4aa4035943e 0xad43ca4077943e 0x17bc2d886fb03a2) (w 0x8fc2c585310bd2 0x1bb45d585f10772 0x116403b8a351402 0x261c01a833908be)))) (q (q (q (w 0x1e7450f841707c2 0x1544527803d0e5e 0x10da01ac4e100d6 0x29cc5e6830f166e) (w 0x105c4bd846108ca 0x2d6a03bca1f12fe 0x11841a18a73060a 0x154450f897f1312)) (q (w 0x188e01a84e100d6 0x12e45f58a150d71 0x61c21e887b066a 0x122c18287710866) (w 0x188c236892d090e 0x17c42cf87a70772 0x287c4bf8989082e 0x1ac01e872f0f3a))) (q (q (w 0x287c20b8041006a 0xccc2648b58806b 0x2be43128077125a 0x1e8c1868989082e) (w 0x1064bf8a1f006a 0x23dc01f887b08cd 0x287c4bf8989179a 0x1ae01a87a30f3a)) (q (w 0x222c29586eb01d5 0x2d6411f82230992 0x28d40d280778f4e 0x2845558a750662) (w 0x23fc48282eb00b2 0xfc54783a700ea 0x17d42f888f7074a 0x1cbc3ce8989082e))))) (q (q (q (q (w 0x1e8c186856f007a 0xfac1f68a1f006a 0x2e6a25cc97f0082 0xd3426482eb0e6a) (w 0x10e425c8a210686 0x105c02083eb00d6 0x1e8c186856f1312 0x1064bf8a1f006a)) (q (w 0x1ae21987350871 0x105c264850116ea 0x1e8c186856f1312 0xd0c510897f006a) (w 0x118a25cca1f069a 0xac43d890507da 0x23dc4c4841700d6 0x15bc4bf830d074a))) (q (q (w 0x1e8c25c803f143e 0x2412311c79d006a 0x13243128a8f07da 0x262420b86230a02) (w 0x287c2b7830d074a 0x25fc25c80350f46 0xdc42d3849a8c47 0x1894295846707d6)) (q (w 0x105c55585010992 0xfc47b80411312 0xe9431180590f3a 0x15bc4bf830d0972) (w 0x10650f80350f46 0xbac53a833100ed 0x23dc1d3846706d6 0x15bc18683a500ea)))) (q (q (q (w 0x262420b85f50be2 0x1e7401f803d0e5e 0x188c0508a3500b2 0x25fc18684b9074a) (w 0x287c01a87a30ade 0x2be201ec041034a 0x188c01e83eb16ce 0xd43d1856f061a)) (q (w 0x287c4bf8989082e 0x37c0148198806b 0xfe2038464807b 0x203c0a281431209) (w 0x11b42d3877f141e 0x11ac2308857023a 0x2a0c1828397147a 0x262420b85f10876))) (q (q (w 0x12842b2885512fe 0x293c2b98a35006a 0x10650f8bcf0ad6 0x24145ed887b1599) (w 0x105c22e80dd028a 0x10450f897f1312 0x11ac1cb8be480ef 0x25fc4c484171422)) (q (w 0x24121cbca1f179e 0x2c5c1cf8bdb011e 0x262420b842910f6 0x3745e78a1f12fe) (w 0x12e61cb845d0082 0x24b43bf8a0f10ad 0x12e421983050b4e 0x17c42368077101e)))))) (q (q (q (q (q (w 0x21544bf8989082e 0x28d401a84a10aca 0x2f3c2b58a4f0ae6 0x1de1cb811d143e) (w 0x24141a18b751599 0x37403b897b08c2 0x262420b8041072e 0x2a020ca1f12fe)) (q (w 0x26245ba85e90ab2 0x98c06a407792fe 0x18ec30480ef01ea 0x4dc346877f0cf6) (w 0x74c0e5880f067e 0xddc28e851f03a2 0xf843e0884d1042 0x28d408e80350942))) (q (q (w 0x15ac4c38a4f0ae6 0x287c2b789810082 0x35637e8a510dfe 0x260203bc5cd00ed) (w 0x15cc51a856f016a 0xe9c56f40b5943e 0x1bac2c4858710ea 0x17c405a84eb1102)) (q (w 0x261c2b980350942 0x15bc4c0897f0ad6 0x27c410f4397943e 0x184411c81cb0a3e) (w 0x9d42d980b50d06 0x141406a85af0b52 0x215c29983970a0e 0x2dd41aa8a2d00ee)))) (q (q (q (w 0x20844c485f5002a 0x12841f087c1109a 0x15cc51a845f006a 0x1042b58987149e) (w 0x287c2b7898112fe 0x193c53285ee80ef 0x1e4272822110ae 0xdb41df874110ea)) (q (w 0x1dfc19781d105d6 0x51409a839f101e 0x293c03b890500ae 0x15cc2b58981146a) (w 0x287c4c485f50ade 0xfac1f680350942 0x117c08e897f084a 0x119a03bcbcf0082))) (q (q (w 0x287c4c480771786 0x167c42a407792fe 0x1de01a84a100ee 0x2d653481d11165) (w 0x14c42d885eb10ad 0x147c2d48a690542 0x24544e686eb0522 0x884327888b11d2)) (q (w 0xf842fa85f103a2 0x35601a84a10082 0xcc451981af0389 0x28d402083e10bea) (w 0x287c182843901e6 0x2e921cbc41712fe 0xe5c25cc39f0052 0x287c20b83050872))))) (q (q (q (q (w 0xe5e4bf804107da 0xfb450f842d0971 0x215a25cc97f0082 0x1f2428f86dd17c2) (w 0x203c3bf853103a2 0x14c0a2813506ea 0x12e421c830f120a 0x28d41f683e1082e)) (q (w 0x261c1cb82eb023a 0x15bc4c0856b149e 0x2f3c50f857308ce 0x25fc02083eb00ee) (w 0x14e01a84a11312 0x28cc0bc81af0c31 0x35440781370efe 0x1d0443a80f300f2))) (q (q (w 0xe9c1c883bf0872 0x261c1cb82eb00a6 0x260451a8a4f023a 0x15cc2b5846710aa) (w 0x17d45e785650ade 0x128450f8989082e 0x25fc02083eb006a 0x29f450f405380ee)) (q (w 0x215a06ac053082e 0x1b2448a8a011566 0x28d44c381af09d6 0x15cc28188551302) (w 0x228419b85650ade 0x10e40128a3301aa 0x293c1758905060a 0x28841a1834d08be)))) (q (q (q (w 0x105c03b80530672 0xfac1f68a1f1312 0xd4250897f0082 0x7445d1880e80a7) (w 0x128450f8573146a 0x116c4bf83ed006a 0x1de0e3804100a6 0x88c11a887513a1)) (q (w 0x6bc27786cf0cae 0x23c1758a3506e2 0xbb418280750142 0x2b3c1ce83a1120a) (w 0xd425089890bea 0x23dc4c083eb07da 0x1040298459143e 0x2dd42e840d592fe))) (q (q (w 0x16a427585b10a06 0x193c32889cd0d96 0xc141cf80751416 0x262420b88ff125a) (w 0x28d40d7845b07c2 0x23dc4c080d50ae6 0x1040298459143e 0x1d43b9439192fe)) (q (w 0x195c365822509de 0x14cc28f86df0db6 0x17d403b839110ae 0xd4250856510aa) (w 0x3542b98a35035e 0x116450f88f71302 0xe464bf804100a6 0x3541c8856b10a5)))))))) (q (q (q (q (q (q (q (w 0x35601a84a1143e 0x28ca1c8c5510bb5 0x26041c8898701aa 0x14c22c8a1f11ee) (w 0x17ea06ac97f0082 0x105c06a8a1f072a 0x195c03b82208723 0x17442d885a90e02)) (q (w 0x21ec1f084170bea 0xf0c42a88750662 0xf143a08a3500f2 0x26042b58987149e) (w 0x11641c883a50ade 0x3541b582eb060a 0x262402083eb00a6 0x287c4bf80350942))) (q (q (w 0x15cc28a83a4806b 0xdac1758305006a 0xfac029845901aa 0x25fc50f804107da) (w 0x4ec23540359312 0xfe01f82ea8083 0x23b2029c10d14ed 0x26bc01a4077821e)) (q (w 0x37c0cc40d5901e 0x119c2008abe8723 0xe5e193839588d6 0xefe119805d1639) (w 0x5c4087813f14c1 0x266c01a805302e6 0x28c4dc8a60878b 0x266c01a83c5013a)))) (q (q (q (w 0x2e8a250cbcf0ae6 0x4ec53044b983ca 0xfa272c035027e 0x159c2fd403f9422) (w 0x65c0ca82328a2b 0xc340308ae08aa3 0x167e2b983a30742 0x9ea2d9c1b90a01)) (q (w 0x19416945db84ce 0x1962fa82350436 0x282a30cc9f30521 0x744429406580ca) (w 0x18962fa8a848c47 0x203a35cc13f13d5 0x15bc4ca46238c46 0xf842628a368d8f))) (q (q (w 0xa3a364c46b0a5e 0x15a442846cf9456 0x1c7c11186c9035e 0x12843f285f51116) (w 0x14b41d980ea8d93 0x15a42b089d710aa 0x1b2437585fb0be2 0x1b264f9828c81d7)) (q (w 0x291c1c646d78442 0x21542fd85610ac6 0x12843f2841710ea 0x203c04689fb00ea) (w 0x43c53080591746 0x266c0b7810d078a 0x239413e46db806a 0x74411086dd8ca2))))) (q (q (q (q (w 0x12843f285f5071a 0x203c36d8a1701e6 0x43453080591746 0x266c0b789fb021e) (w 0x3ac01a83c500ea 0x1d441884170db6 0x203c4fd808d0e82 0x298402c805b1746)) (q (w 0x5bc08683c5021e 0x27ea075c0351336 0x17ec2b189a71316 0x12843f2887510aa) (w 0x2440a0880f00ea 0xf14075841709ca 0x28244fd46db806a 0x1b6c110864f11d2))) (q (q (w 0x12843f285f503a2 0x504407811d00ea 0x1b6e01a83c501d6 0x1b7e2fa89070441) (w 0x23f4169856104b1 0xa8415589fd0bf6 0x88a376c4a1082e 0x21544d38875035e)) (q (w 0x1f942fa85610ad2 0x2d5429346f58942 0x131437a86fb8a5e 0x19b4480899d0b5e) (w 0x99c376828f0cde 0x116c36d885313f6 0xb421d83e108be 0x5b4407877f0122)))) (q (q (q (w 0x504098813f09ca 0xf1403a80eb023a 0x128420b85f51336 0x1ae447c40eb806a) (w 0xd404f80a511da 0x1ae236dc0eb0696 0x5c40b983a50062 0xd42b5834b0db6)) (q (w 0x27a450446db81d6 0x21440d786f584ce 0x1fec2fa83a50ade 0x3540e8811d01d6) (w 0x1b6c42984a10fca 0x5c435c803101e6 0x295206ac03502e6 0x1fec25087e50ade))) (q (q (w 0x47436d885301d6 0x5c406a83390282 0x35620b85fb006a 0x3845e7839908d5) (w 0x29447686b902de 0xd407580d5013e 0x6bc4df88ee81ab 0x6643608685161e)) (q (w 0x27c378856b0ade 0x3ae0b7802900ea 0x6bc50588830501 0xee430a46db8bea) (w 0x269c2b1883b047e 0x207441981d10db6 0x127c25087e10f72 0x25bc140461581aa)))))) (q (q (q (q (q (w 0x20ec4d3823f035e 0x18541c685610ad2 0x1cf45d1880b04ce 0x1eec021808d00b2) (w 0x38436c80eb0fc2 0x127c25085f508d6 0xa4079807501aa 0x2982046c03502de)) (q (w 0xe6402d882f021a 0xd40b78029011a 0x23606a849f093a 0x8fc0d789030cdd) (w 0x1bb441d89a7051e 0x1f842fa85610ad2 0x35424f873d0942 0x24042b18a2481d7))) (q (q (w 0x282411f866f1076 0x3ac1c681d10dbe 0x10ec22d86d904ce 0x1dec048802d0e7a) (w 0x20bc3f084e51016 0x127c24e84a1082e 0x50408e807501aa 0x2340b6813b0262)) (q (w 0x8fc36f40eb806a 0x1b0435886d903a2 0x15ac2b2801311de 0x3ac3788099014a) (w 0x4740a0813f0276 0x2f3c03a8035011a 0x3ae13388ee811b 0xd21c6c30d0a01)))) (q (q (q (w 0x1921ccc08d02e6 0x197c312890111d2 0x253c13f81d10cc6 0x211408e8141035e) (w 0x15ac2b78171108e 0x23401a85f5179e 0x127425087e31336 0xe82032c0f301aa)) (q (w 0x1fe21cbc3a5072e 0xe6406a849d00ca 0x23bc0e886f480cb 0x1a1408e8141035e) (w 0x15ac2b781710d82 0x154c4be89230bf6 0xf1408780f30bea 0xd420b839900ca))) (q (q (w 0x23454b808d0942 0xc342d94035806a 0x2361f085ae80cb 0x3560d881a91389) (w 0xbfa1ccc23f0e71 0x87a1e2c2d516e6 0x2d6442d44178cae 0x10e2250c4d909b6)) (q (w 0x1bea272c3330656 0x1b2411245b38ac2 0xac01685008c2b 0x1b2628185888c4b) (w 0x5d236bc5f50dad 0x119a36cc13b01c2 0xfba36dc1310916 0x2bb436fc4670802))))) (q (q (q (q (w 0x1c00681148ddb 0x1b7e36f846a8deb 0x1c4237ec1af10a1 0x1bfe17084831662) (w 0xb1412e82a50519 0x130c247890c8e03 0x18ac01b471f897e 0x1f2628984c0806f)) (q (w 0xc623f0c035097e 0x4b40b843198652 0x19c03489c49103 0x1a626385aa80cf) (w 0x220e29483670a5d 0x222e03e80870e5d 0x222c3cc80790e79 0x229e17b8386911f))) (q (q (w 0x1e4a459c3b30b19 0x18e2478c2cf0596 0x1bf43fd48f9810e 0x1e6408f877a8dfb) (w 0x47c3c449039016 0x12ca482c8190f4e 0x152c294490788ee 0xebc1c2454b8ac2)) (q (w 0x253e3008abc9293 0x1922497c92f0c7d 0x2a0ebc1d70c1a 0x8140f9497d848a) (w 0x3c00588ee92ff 0xb1447749819026 0x26260518172930f 0x4fc4c3c9871245)))) (q (q (q (w 0x239e47387929317 0x6f24c9c2cb15e1 0x265611782290ae2 0x2c0cb81950455) (w 0x774100499b801e 0x8ac02b8b3c934f 0xb243f949a9845e 0x444c042c9859a)) (q (w 0x1c864788720935b 0x65a4d7c271052d 0xb2447349bf83ca 0x27465c889a891cf) (w 0xa724cdc0111335 0x3c34049d193a2 0x1e8400887a10016 0x27ae2b3822a93d3))) (q (q (w 0x16742d1836d136d 0x27ee0a0829c93e7 0x80218acb9b0629 0x78458e42b7856e) (w 0x28c0ba49fd8466 0x13f42b484c89403 0xee441d44ff89fe 0x4fc4774a078762)) (q (w 0x1d6c0c287789413 0x28562b885fa941f 0x261e051809d130d 0x26064c082c51431) (w 0x4450c82c51025 0x287e0178172942f 0x43c4c54a21932a 0x262e0b98171021a))))))) (q (q (q (q (q (q (w 0x2362511c5470b39 0x1f6c4c580a31372 0x6f246cc2c5058e 0x262e117822b0146) (w 0x273a512c9b9130d 0x28943da49cf8256 0x1ed646c87f31326 0x14a46cc10f1401)) (q (w 0x23640cb83ed134a 0x26960f381e50282 0xe4414c4a018f6a 0x43c09e899505a2) (w 0x1ed4500817302e2 0x28960a087b4932b 0x28940b78391053d 0x28044ca80a3013a))) (q (q (w 0x50446c49958f6a 0x28641658b109403 0xb4c10189fa944b 0x2654515ca250562) (w 0x16414e4a2d8f6a 0x1f8a519c13d02e2 0xa6a51ac7f90596 0x26ba01ec171007a)) (q (w 0x200214bc29701be 0x28ac3904a47898e 0xf6519803c9457 0x156a519c07d0e6d) (w 0x3844d1437186e2 0xa7c0f38a4d82de 0x294e09c8170949f 0x29564f482cd1431)))) (q (q (q (w 0x28c0b789950229 0x22ba4cac1711456 0x5044ca48af8ada 0x29660f3852e932b) (w 0x2652530c2b11335 0x345274a5394a6 0x2a44ca8139149f 0x2932529ca2b14a6)) (q (w 0x37c0b74a4d801a 0x265409c8a5314cb 0x294e11382d2932b 0x265416982b114a9) (w 0x29d629987a494e7 0xdc62f583710bd9 0x28ac539824514a9 0xac44f44995932a))) (q (q (w 0x29ce04982289457 0xbaa53bc9151565 0x8c253ec3cf07aa 0x17ba541c029005e) (w 0xb941ed4a85925a 0x23c04a86809513 0x2a561d784b4951f 0x2af6118805903e5)) (q (w 0x143a55fc25513d1 0x1672287c2e11536 0x8ba569c50d0ac6 0x26742d74adf80ea) (w 0x2bc654d84bc95db 0x11921ebc3d705d5 0x14cc4544b0f826e 0x74428f48a98bfa))))) (q (q (q (q (w 0x2c9e4718222962f 0x2cc601d8039154d 0x168a59bc34b0741 0x22742fb4b3d8aca) (w 0x27f4005489d898e 0x1bd406e8551005e 0x16fc2fc817302e2 0x7844c749fd8ffe)) (q (w 0x268c54d88fb0a52 0x5b4070847b08fe 0x27405184bf0ffe 0x239c16280a9130e) (w 0x27f44c389610506 0x239c5b087fb0986 0x1f6c2de89d70eb2 0xb1c141843d0bf2))) (q (q (w 0x24a450c498f858a 0x4740a749fd96ca 0xe1c03a80b102e2 0x200c4008a6905ee) (w 0x15c431786910dde 0x1c6c38987190ada 0x179440385df0bf6 0x286412282d30542)) (q (w 0x60c51685b10ff2 0x1cdc3fb88050ba2 0xf541e083d30662 0x11b41d385f50be6) (w 0x130c25f89fd0eee 0x164c2b88a928163 0x25c1ee45938ba2 0x262c52b850d0152)))) (q (q (q (w 0x91416982050b26 0xbac20685d11432 0x244426184bf0162 0x1ed43fc40b18ffe) (w 0x10f405887fb0886 0xa0c16387db11ce 0x263c1628759058a 0x177e2b685fa8b27)) (q (w 0x179617082e507b9 0x1c663af8443105d 0xc5a2eec6f70bb9 0x1daa195c4330656) (w 0x266a37bc8530886 0x164115471b8426 0x263e15d89e88f6b 0x8c22cfc0a10b3d))) (q (q (w 0x94c4f447b58f6a 0xf1c1ec888e93fb 0x2a460bb8a9096ab 0x2c00780110d81) (w 0x115c2e84b5990be 0xb8c26f82e909b6 0x2dce236846496cf 0x134c16a82ef0a11)) (q (w 0x14261298a1885df 0x2e6e40283af0fed 0x232a5d2c2511431 0x11244864bab8902) (w 0x29fc2614bbb8982 0x2a6c53e82589787 0x2f3e04387f6979b 0xd2479c4d911e5)))))) (q (q (q (q (q (w 0x265416440bb8176 0x15602a86968593 0x2e2a2aec4dd0ab9 0x16f41ef46978ac2) (w 0x2dfe0198b7e87bf 0x29a2547c099151d 0x443854a698bfa 0x29762fe8a5c8e17)) (q (w 0x288a4c3c98711cd 0x15bc1c64a238ac2 0x260650b8980871b 0x12c250bc4a715f9) (w 0xb8c5c344b1893a 0x2e1e2528b9895fb 0x2b0254ac6011529 0x158449c4ac18c02))) (q (q (w 0x2e2e2b98ae09273 0x75a2cfc0070b3d 0x15bc03241d7831e 0x1bfe17486fe80cb) (w 0xbba526c13b1499 0xb7c3db42ef85ee 0x1c76300871c8f6f 0x3523d6c56b0f59)) (q (w 0x129458140d5831a 0x10ae229842a894b 0x45a581c56517b1 0x2be2089c1130012) (w 0x17041c641178b82 0x1bce30086f2871b 0x2cea258c5ff0961 0xb345c34af9893a)))) (q (q (q (w 0x252624f89489677 0x2cd254ac49f1529 0x121c0da4b358ad6 0x12e600684b8836b) (w 0x1c72032c5c100c9 0x17fc35a449f893e 0x1aee12686ba8d6b 0x2d2178c48705e1)) (q (w 0x1f41c340b58bfa 0x127624e82f70762 0x1c7630486210115 0x1024d6c8131359) (w 0x239c2fa841f07c2 0x108407989608083 0x17d41c386950d4a 0x200417b869591ce))) (q (q (w 0x1d42c985bd145e 0x1f6c4c388e711ae 0x20025c3c2c5058e 0x164c34a82f7142a) (w 0x1f6c4c388d700ea 0xa0c47382c5058e 0x113c05887588d2b 0xb1c3ed86950ff2)) (q (w 0x2c614188e7058a 0x12dc34ac1890eb1 0x1cdc2c985f50be6 0x239c16387db012e) (w 0x2c25ccc2c50506 0xb145cc87fb170e 0x2602058c2830d66 0xb1c3ed8b87848a))))) (q (q (q (q (w 0x4525ccc283058a 0x8a25edc231005e 0x2f6c017856d12fe 0xb4c51681150dea) (w 0x239c0b9817101ba 0xb1c3ed8b8712ff 0x2c4516c283058a 0x288651082288163)) (q (w 0xce435185930081 0x2c434885f5070a 0x239c08687f901e6 0x2c72020c2c50506) (w 0x1044c340b18696 0x2e644bf88d700ea 0xb1c3ed828311ce 0x25fc4c38961058a))) (q (q (w 0x239c16387db1732 0x26ca020c2c50506 0x15c4468459380ea 0x234626384ea8d47) (w 0x2e4a4bfc34b072d 0x6f25c9c24b049a 0x1682279c03309e6 0x201416985670e36)) (q (w 0x25c5c987370766 0x1041d38a2d11ae 0xa0c47387db0ffe 0x2c42020c2c5058e) (w 0x168426d82131336 0xec43a642c58b46 0xec43bd42c7907a 0x8240f9471b8e5a)))) (q (q (q (w 0x239e1f0846291af 0x235e11587b511ad 0x28b603a81a50461 0x2e6626d84dd0b39) (w 0x2f6e41e82f710d9 0x11aa5efc05d1351 0x2744404be18672 0x2f8e09d89369103)) (q (w 0x14a4293806103d9 0x2f9e16885ea97cb 0x2fa6451844f16e1 0xecc4184beb897e) (w 0x25c0b94bed8e82 0x29c050868097df 0x15cc05389e697e3 0x1841a589ee93cf))) (q (q (w 0x220c2af49ef8466 0x442a8455f8a52 0x2fce122897d001e 0x154a18ac3150a01) (w 0x26543ca4501813a 0x2fde1648bf58082 0x17ba5fcc92d0bd9 0x15ac2944bfb8aaa)) (q (w 0x3c008819a97fb 0x6525ffc4d90016 0x100c2dd4c018022 0x300e20683928b77) (w 0x30160f3856d13a1 0x19a4c8c2b31321 0x53c0a680e901da 0x3a607b860e80cf))))))))) (q (q (q (q (q (q (q (q (w 0x29a207bc13708cd 0x29b20a6ca5d13c6 0x2a2c295414f8ace 0x29b602b868093c7) (w 0x10dc21d832914e1 0x29b60148a6c8877 0x29c62af820f0a51 0x2dca545c23f0e5d)) (q (w 0x50c4d44b7387c2 0x302617b8798980f 0x1d6a2eec5dd0b55 0x17ea605c041132a) (w 0x443aa4c0d8176 0x1d9c0058767001e 0x440058196981f 0x3c00587ba9823))) (q (q (w 0x1f723ddc8350022 0x87a609c0010082 0x271a37cc5ab0df2 0x10642d749c78bf2) (w 0x23944ce84ef0502 0xa34337866d1136 0x271c58881d1035e 0x1a145068b59098e)) (q (w 0x2ffc1508195032e 0x26b413385f90082 0x1fca20cc2b5057a 0x2f4260ac0410596) (w 0x28944d68b17035e 0x271c26382991622 0x1a140cb841901fa 0x2864607893b032a)))) (q (q (q (w 0x1c2c008800b16b2 0x14c42a38555001e 0x10662de85bf09ba 0x170c20c8be70b39) (w 0x12fa20cc5f90b8a 0x297c13d45c3891a 0x99c4e3c1af162e 0xad44c089ad058a)) (q (w 0x163c2cb8a190a62 0x143434284c70b2a 0x137400780110016 0xb162a3855516b2) (w 0xb16162859705a5 0x65458886bb13d5 0x44007800b032e 0x271a0cac4dd0aaa))) (q (q (w 0x163e13382cb098e 0x26b22cac5631789 0x1654342858f16f6 0x65c1628195042e) (w 0x1c2c008800b16b2 0x155450c8bff001e 0x106426e85310a8e 0xd6c1fa8b40832b)) (q (w 0x16ac19081c30a16 0x13ac27785230b5e 0x131c0e8858f043e 0x198c528889b1202) (w 0x99c13d865f139a 0x2832162c2cb035e 0xb145ac85558ac2 0x1a145bd89ad0b1f))))) (q (q (q (q (w 0x6640cb867f0cea 0x19fe5ff8a190aee 0x15dc14181ed0b1d 0x163e10b8bff1432) (w 0x216c2c787c31025 0x2c26f84cf104a 0x288a2c7c1950cfe 0x26b41628b5917ce)) (q (w 0x136c412885b0f86 0x163c00784df099e 0x163e50c81950aee 0xb4451182c516b1) (w 0x20942678a190aee 0x1f0c4d684db10b6 0x6542c7801109be 0x163c00884df0bd6))) (q (q (w 0x106410b8543032a 0x2e644cd419597fe 0x1066588824d0ace 0x6f43da4195832a) (w 0x25cc0ca4543833e 0x42407c8760832b 0x1fcc0e888028b1f 0x4400588ec8cff)) (q (w 0x61439547c3801e 0x1042ed49c7830e 0x28360f9822e8bb7 0x1fe2511c0070056) (w 0x28962c7875901f6 0x297e0be817f0e81 0x1f0a588c00f0025 0x2c34247c3909e)))) (q (q (q (w 0x2d0642d800f0022 0x238e11088e30709 0x2f4629883390a41 0x16ba20bc4170c7d) (w 0xf2c59e4be781a2 0x1f1e25387c6967b 0x305e02085fd0bed 0x2a4260cc10904fd)) (q (w 0x1045634c1b823e 0x3076014816e958f 0x307e26f84db0ba1 0x22ec40181af10d1) (w 0x14cc58b4c218446 0x309612582d29847 0x14b40da856d1739 0x265440541b58a4e))) (q (q (w 0x9441694b9d8082 0x17f41d9878e984f 0x2cde2b58b369853 0x85610a820f0185) (w 0x1e6a615c2670ff1 0x11bc33e4c2d80f2 0xf601e816e8cfb 0x30be239846f0d05)) (q (w 0x19f2618c3510a5d 0x175c2d5467d88e6 0x30ce03a8b368baf 0x1b1a61ac3e10b51) (w 0x1d45e94095812a 0x162c2ec84b48d8f 0x2f4e04b81708bb3 0x39261bca510a3d)))))) (q (q (q (q (q (w 0x31c46a4c398696 0x4b60968aa0818f 0xe8246ac34b159d 0xf261dc08f069a) (w 0x30f6159803d825e 0x305a61fc1270c05 0x18fa620c533186e 0x140c4d047ed8fda)) (q (w 0x310e1a5890e9343 0x29f2622c3c90985 0x130c623c4bf091e 0x312e15d893a9893) (w 0x47408f8bab0ef9 0xeec3db4c4d9086 0xa444ab89348f6f 0x8bc11881c7034a))) (q (q (w 0x6941154c4f8082 0x312e62582d298a3 0x14fc341864b03b1 0xa341fc8473064a) (w 0x2244534858d0b16 0x49c377861b1126 0x2b1c60b863f0772 0x210440f8035107e)) (q (w 0x12b2192c5fd0082 0x2a1c34544ad85ca 0x3134563890f095a 0x212439f85fd064a) (w 0x210c11a824d0496 0x1fe43cd8267042e 0x6941144325901a 0x2894460828100ea)))) (q (q (q (w 0x186c14681c70ec2 0x17fc31f88ad0cce 0x99c0208035107e 0x28940b2453f8ff2) (w 0x10414786711266 0x313c03a81628c97 0x192c4878573144a 0x313414786711266)) (q (w 0x99c02083250a7e 0x58e40687f90f36 0xee437788dd0bb1 0xd441f8c17116a) (w 0x24ea192c5fd0082 0x1766169853f848a 0x1df20b1c1630542 0x14fc3b081771896))) (q (q (w 0x262a0b1c79b02c6 0x312c1618205176e 0x58c29f82d30ba6 0x2b1c4ea8aca8c97) (w 0x2ec2b388490bfa 0x99c16982a10c96 0x58c40687f90082 0x29f426141638a7e)) (q (w 0x192e08286028a7f 0x2232015c02b0379 0xa1c5654c4f8082 0x6944f542878082) (w 0xfd42db4c53838e 0x315e23f803498ab 0x12fa628cc510bb5 0x56a62ccba908a6))))) (q (q (q (q (w 0x1044af4c5b8816 0x1194014852492bf 0x149608e816f02e2 0x182a62ec267158d) (w 0xaf449d42a7854e 0x58c42585d918bf 0x4fc50e839682c7 0x2772630c34b0df6)) (q (w 0xc842854c6380ea 0x2cf2632c4eb09de 0x11ec54d4c678a06 0x319e12b8c6698d3) (w 0xa0259ec2571679 0x211a635c22502c2 0x15ac4bf4c6d83a2 0x30fe0928c3e98df))) (q (q (w 0x182a638c8c10ec1 0xaa40d681a7187e 0x2b24146870118d6 0x18fc30d86670cae) (w 0x8742ed4c738082 0x24cc3338c7318e2 0x17fc13388b50c7e 0x210440f8035107e)) (q (w 0x1f8c3fc80410f7a 0x1e6c406884b02c6 0x192e07f864a98e3 0x31d662284130fc1) (w 0x311263bc4810fc1 0x1cfc2b58345150e 0x1d40438079105e 0x28944fb43459086)))) (q (q (q (w 0x10433688e518f3 0x120462c4c7b8ff2 0x31f6421811f0efa 0x212463e8c7b0525) (w 0x1fe4133879b0082 0x1e411f86d698f7 0x31d43be873f0556 0x17f4639890f18ee)) (q (w 0x210c420881f18f6 0x99c3cd884b0f7a 0x313456346d78ff2 0x28940b54c7b8f36) (w 0x24cc63d828918ff 0x99c3cd8041116a 0x10463c4c7b8ff2 0x31fc31988e50ff2))) (q (q (w 0x31ec2fe884918fa 0x211c1a2884b0082 0x1f8c3cd86d703a2 0x25b411f85888c67) (w 0x19bc2e886ef0a06 0x1774270895f0b62 0x131447989d70556 0x14bc3be873f0a62)) (q (w 0x31d44f18a87189a 0x310c2b589b118ee 0x211c31985f1121e 0x99c36b81c703a2) (w 0x2034421879b18e2 0x212c0b187e30ff2 0x1776129893a8b13 0x2b4c1298bff0b29))))))) (q (q (q (q (q (q (w 0x2974298884912da 0x24ba2cac8450bc2 0x312a2f0c04103a2 0x2b5c31f45dd8bba) (w 0x2ef40798845035e 0x211c020811d02de 0x20fc2ff82670bc2 0x17fc01a8ac7006a)) (q (w 0xc92319c267107e 0x1d84128873f0312 0xb4c42482351276 0xa84155877d0bba) (w 0x1fe4406883f0c66 0x162442581630fc6 0x18ce079827e864b 0x10436746d782de))) (q (q (w 0x1d431981728d9f 0x24be0d78a0b0c67 0x2f02319c6330449 0x1944472827f01e6) (w 0x310e54388e09417 0x197c0b888e91475 0x104112863300ea 0x2a1c261463383a2)) (q (w 0x1cfc11f8a689477 0xe9c1e683cf1092 0x11b425f84c1150e 0x225437787130b2a) (w 0xf3e3f188430cde 0x13042618493150d 0x23944978ac28b2b 0x19bc33688e91202)))) (q (q (q (w 0x1b5a377c041051a 0x18fc5638667023a 0xa0236bc1af0082 0x23a4472895f13aa) (w 0x23ea44ac64f0ca2 0x2a1c25f84c318d2 0x220e42185291106 0x225613380411129)) (q (w 0x1b5c0e380bb1105 0x6bc31988470dde 0x2b41ec84c28daf 0x318450e8029150e) (w 0x4740b8816f1362 0x212436785611086 0x18cc42386d70bfa 0x13840d789d7112a))) (q (q (w 0x1f8c3fc82671096 0x58c2c48325101a 0x1bbe5de88468daf 0x2112319c8950c66) (w 0x220e36b86ef8dde 0x220c0e883cf0519 0x1fe4133884b0082 0x1f8c19286d713b2)) (q (w 0x12fa1e7c80d02c6 0x13ec264893912b6 0x17f4424896d0ac6 0x276431981a5079e) (w 0x212c42186d7108a 0xc9440687e30ff2 0x20ba1e7c1630b12 0x88c31f807d18ee))))) (q (q (q (q (w 0x210c2ed8a0b0cce 0x318c05a46338082 0x1cfc31981af0dde 0x21241d382510bfa) (w 0x8d42ee85951276 0xa8415582d30efa 0x212c2c48325079e 0x1fe440680411086)) (q (w 0x16ba192c1630fc6 0x1c240d185ab18aa 0xf3e30586110c82 0x3cc0b081750f35) (w 0x176a2c4c075023a 0x184631f85dd8cce 0x18043fc8041035e 0x1842319c1951092))) (q (q (w 0x190602086118c02 0x317c2f5854f17fd 0x211c26285ab0b62 0x13ec29886c88daf) (w 0x69410c86d70a52 0xa342b481c70c82 0x23a44e686eb108e 0x99c561888d0bc2)) (q (w 0x104319884513b2 0x1f8c01a87f9101a 0x654424860102c6 0x212210cc83f064a) (w 0x1040d781950c22 0x58c3f187f9101a 0x13ee41f8035064a 0x10431f866704f5)))) (q (q (q (w 0x2db411045698c02 0x2b2414380410b12 0x18fc32b82a10ff2 0x27da143c0411856) (w 0x68c362860f019a 0xf3c13b85ab0b5a 0xa1c0e881cf0392 0x30ac2b481ad034e)) (q (w 0x2b0c31f89cd0cce 0x1043de8841103e 0xd42e987f9101a 0x58c3f184fb0432) (w 0xc940ca88490c02 0x28943cd41c9907e 0x1b3c23f8524839f 0x315c3f042198ff2))) (q (q (w 0x210c5128acb121e 0x1e6c3fc82670082 0xa4c1a28c6c850f 0x197c49988e902d6) (w 0x28944fb80410cca 0x1e6c62682870be2 0xa1e3fc82670082 0x17b41a2c5cd097d)) (q (w 0xcc419384fe879f 0x276462f83cf091a 0x8640d281af108a 0xa1c42187eb04ce) (w 0x25bc2ed42198ff2 0x276427f42878082 0xa1c0d281af108a 0xc9c39f882f00fa)))))) (q (q (q (q (q (w 0x123412883c10662 0xb4c11a83cf1276 0x210c3f582190542 0x58c3f1880d0ff2) (w 0xe5a0b1c1c9064a 0x7262978a1d00ba 0x16842d185571609 0x8641e883d68433)) (q (w 0xa1e0e8828c8433 0x1512192c2551275 0x245429143d78dce 0x319227dc4c71586) (w 0x1b1c29045258daa 0x15a654384be8aaf 0x16522c4c3d50919 0x22ea2f8c48f1536))) (q (q (w 0x4a2308c1d10c32 0x108a094c6090c5a 0x236a30cc2d505b2 0x82c569462d85ee) (w 0x29c11946338426 0x1b1e03c872c8c83 0x1b26400850d1009 0x281c39e83af0e95)) (q (w 0x1b5e5f9899a8d9f 0x9c2373c5fd10a9 0x2f3c3c940d981b2 0x289407e87508ddf) (w 0x21c0b447098822 0x21060078c108f7b 0x2272441c1af1249 0x224a44ac1af05ee)))) (q (q (q (w 0x11c43414925875e 0x2c9c453492f88ea 0x240c5924939835e 0xb045fd495b91f2) (w 0x25b6036815692bf 0x25be00580111621 0x42a160c2c112d9 0x194c112410b8c52)) (q (w 0xb5416b87c68c53 0x1f1e12d827a8ca7 0x20ea4b6c2f709dd 0x54a503c8390a66) (w 0x4435e415390f6 0x1ac2505c00f0016 0x2c16007800b0022 0x1f4c430882b154d))) (q (q (w 0x2c461f18678954f 0x21022cec2130b39 0x6bc4684b278406 0x21c40ca886e979f) (w 0x127624e873897f7 0x30460bd81810e59 0x59c545ca8b0f4d 0x30ae32b88ad0446)) (q (w 0x312e30085ff10e5 0x313640c81d110dd 0x6ee60881bb0e5d 0x304640580870f29) (w 0x1e9a62aca690f51 0x2d63ca87a9016a 0x206230ac1d10c29 0x305460943998732))))) (q (q (q (q (w 0x5e43bf4c15932a 0x1ce408f872c98af 0x31861588c2698bf 0x5fc3958251181d) (w 0x5ec3a74c638302 0x6143b84c6582fe 0x2c12632cc650ea2 0xbdc4354b0590c6)) (q (w 0x31c64208b7a98db 0x1cb24b7c74512dd 0x271e4e3874f0312 0x31d660781851415) (w 0x1ce263bc2bd184d 0x6243a84c7980f2 0x5fc3954c7b8302 0x1da263dcc7b0e5e))) (q (q (w 0x281c41e4c7d8886 0x303c0c2878298ff 0x103c0784c7598ea 0x256a0abc15102ae) (w 0x151c5f2440f91e2 0x4d4231495b8ac2 0x206c0e888709903 0x321618684389907)) (q (w 0x3006007800b1801 0x22921dac3b506e1 0x25c2452c30d0ade 0x65c2974c878576) (w 0x282e3c18a0a9913 0x27d623389f508d5 0xb1e16384770e35 0x203237bc6f7108d)))) (q (q (q (w 0x7b238dc75b0886 0x167416941ed9472 0x2a45f8459d84a6 0x28e60b68a6c901b) (w 0xa42147c041051d 0x10414942918082 0xa36020828c8527 0x22ea287c2e30a1d)) (q (w 0x128c45348bb8082 0x19062b98640914f 0x306a536c2cd1521 0x1043084a91859a) (w 0xbee17182fa8c23 0x220a28cc18f0a31 0x13541eb48838596 0x2b260208ac887af))) (q (q (w 0xc025f8c0411841 0x6444e043018c02 0x8660d082188323 0x1fb247cc4a711f1) (w 0x128c44a47ed8082 0x2d65fa80b4912b 0x30aa4e0c2cf18d5 0x2cdc5814c1b91e2)) (q (w 0x19e0c180669607 0x305251cc0dd1471 0x15cc59945f58bea 0x30561668c189667) (w 0x2bba4fbc04113ed 0x1041434aef859a 0xbee19782fa850f 0x8623c7c5fd0f1d)))))))) (q (q (q (q (q (q (q (w 0xb3c47c421984aa 0x2256165889491f3 0x24e20dac54d0369 0xb8454449398596) (w 0x10041728bb29513 0x1d525d9c9a307de 0x31c260cc6bd030a 0x6243ad470b8e16)) (q (w 0x14cc4294c218e72 0x302660487a29857 0x229a5f2c56b17c9 0x8fc3a44c6b91be) (w 0x12fa638c1d1189a 0x1cb2247c48f18b6 0x2aec3a8472d82fa 0x1e9c0bb87889577))) (q (q (w 0x2aec0bb872c98b7 0x322e1d988a68e5b 0x8a646c619103d 0x157a011c4c31396) (w 0x1413649cb8426 0x1d0462b879c84db 0x15b429441bb8376 0x24a615d892898af)) (q (w 0x12fa62dcc5b0ed9 0x21d442a4c8f8902 0x13ac01083c49923 0x324e0bb877e8043) (w 0x3256435823f0e8d 0xbfa59cc2ed1671 0x13c28c46898d12 0xaac08f828e809f)))) (q (q (q (w 0x1dc40c1872e992f 0x8aa396c72d1576 0x69458e4abb957a 0x3266030822e957b) (w 0x229a64dc1970abd 0x4fc2334c9d875e 0xe9c3b94c9f869a 0x328609a8b128ee7)) (q (w 0x328e18288ff05d5 0x119c1f0846d0d6d 0x15ac37d46b788d6 0x7a461846fb8696) (w 0x15cc1d24c318ada 0x329e2458464994b 0x256a654c5650749 0xe72655c555040a))) (q (q (w 0xd0c2314cad940a 0x2c461f38b10995f 0x30ee2b283cb1875 0x2a1a658c68b0069) (w 0x129c41a4cb38686 0x2a42a844a78f42 0x77c00745518ae6 0x25dc54341df97e6)) (q (w 0x12b601a890f095a 0x243c25689771961 0x340a286ec895b 0x32c623d83ee8ddb) (w 0x32d601a846b08ce 0x118265bc44f183d 0x6943da4cb98692 0x32f622780349977))))) (q (q (q (q (w 0x2dc265fc2fb05d5 0xf721b3c2e506ce 0x13742cd4cc185f6 0x66c1c64cc389b6) (w 0x34e18680d300d6 0x2aba662c3ed1489 0x193401a4cb99972 0x32fa487c90f198f)) (q (w 0x32fe23f847d08f6 0x129e01a84a7121e 0x2aba664c3eb1219 0x3cc4fb4b219642) (w 0x33361a686ec9997 0x243c66389770fc1 0x73e38481ce921f 0x25de01a8cbd0985))) (q (q (w 0x19ca253c5bf094e 0x16fc01a84bb183e 0x12b44bb890f094e 0x12b61298840894f) (w 0x2a4a487c459073d 0x43c5a249779806 0x300e60684a6968b 0x326a65ec4a31079)) (q (w 0x2e5a64dc19b033e 0x32f44254b97827e 0x1df4251877a997b 0x31410680728ef7) (w 0x11741cf4073817e 0x2cc2062c171017f 0x2cc608c811b01da 0x200c3bb84d10fe5)))) (q (q (q (w 0x333e299852089a3 0x27825eeccc317b9 0x1ccc65a4cd196fe 0x32d6253814108d6) (w 0xd426185c71805 0x335625f803499a7 0x2b6a66bc8b9097d 0x307c200840d022e)) (q (w 0x10ca56dc5bf089e 0xd8c1a94cd9864e 0x307c65f8cd299b7 0x32fe2df8035089e) (w 0x337601a844f19aa 0x1f8266fc86305d5 0xd41e388630ce6 0x2a0c2a147e199a6))) (q (q (w 0x16f4484890b0f76 0x30345268235047e 0x244c30982ab029a 0x120454d8a7d0ef6) (w 0x334c1d3846d08f6 0x164401a84a70176 0x262a05dccdd1546 0x12bc25f4543840a)) (q (w 0x2a8c65e880b0176 0xd466e81630946 0xb4c11a814c8177 0x204c3c182c30556) (w 0x1a2c0d0885f10ce 0xe9c23684bb0902 0x53601a87e119a6 0x53425f85c71819)))))) (q (q (q (q (q (w 0x2ee01a84a70176 0x5c40b78a4d0e4d 0x536253814119ba 0x5c41c780a91969) (w 0x129c0a08cdd19a6 0x10aa05dc0bb029a 0x2c8446584bf08be 0x2ec23f891d19a6)) (q (w 0xf045ad414d806a 0x247466983bb078e 0x2ec0a6803508fe 0x89c0f0899a8177) (w 0x5c42948029015a 0x11741a888fb02de 0x300c2fc88f312ca 0x32fc5518a9b14fa))) (q (q (w 0x334c253803508f6 0x2a1c66a414d8176 0x2ec113ccc71362 0x16fc2e8438f806a) (w 0x137c26d8aa3089e 0x5360a6838f006a 0x2d2a1c7ca1d02e1 0x39464d80a50622)) (q (w 0x13644eb8617193e 0x15ac253834b166a 0xf041e383bb0176 0x5366698035029a) (w 0x89a188c36d0a4d 0x53405d847f123a 0x2ee4468035806a 0x10e20a6c8d70b41)))) (q (q (q (w 0x1d9a113c02d0052 0x1e721ddc7ff01f2 0x128e63d876314be 0x162c253cb2914b9) (w 0x12be29986eb0e26 0x29a22c8c07b1181 0x43c1c844a7894e 0xd40d786288c27)) (q (w 0x1a2e1b587248c53 0x7b2392c0df04e5 0x307c54941ed840a 0x1dee53a87a68e4f) (w 0x2d023f0cc2b10a9 0xf54261488d960e 0x136426d8bc49197 0xd448d816491af))) (q (q (w 0x151c2b08b7691f7 0x1e641d787a69213 0x246e61284a29227 0x18a250ec44d0919) (w 0x6bc39b4a5f810e 0x17fc41e4a698e8e 0x281c28f4a759062 0x215a503c83d1072)) (q (w 0x101c18b47e18fc2 0x6bc4024a938802 0x297c3d34aa390d6 0x215a52fc86b100a) (w 0x1c9a373cc4b0dce 0x151c542440d881a 0x59601a8164950b 0x10720b4c03502d1))))) (q (q (q (q (w 0xd425b441d806a 0x12ce01a84b2896f 0x5aa0b3c03502cd 0xd425a416b806a) (w 0x108601a8420896b 0x107a211c0350845 0xd41c2441f806a 0xe1e01a8386870b)) (q (w 0xe021c1c0350705 0xd41c44381806a 0x18e601a86388713 0x22da4b5c03512d5) (w 0xd455448b7806a 0x198601a86609553 0x2b2a55cc0351571 0xd431f4acb806a))) (q (q (w 0x1c8e01a87228c7f 0x22d2561c0351585 0xd42fb48b5806a 0x2c8601a8b808bef) (w 0x2c92564c0351591 0xd45be4b25806a 0x274e01a89d296ef 0x26aa35ac0350d69)) (q (w 0xd462749ab806a 0x601a800096fb 0x22a2449c0351125 0xd444e48a9806a) (w 0xc2e01a830a913b 0x29b2448c0351121 0xd44714a6d806a 0x2e0601a8c1291c7)))) (q (q (q (w 0x2b1a180c0350601 0xd45484ac7806a 0x300e01a8c289523 0x3102606c035182d) (w 0xd42f04c13806a 0x1e3e01a878e8bc3 0x13ea60bc03518e5 0xd420b44fb806a)) (q (w 0x220e01a8882882f 0x1fb249cc0351271 0xd430c47ed806a 0x306e01a8c1a8c33) (w 0x241a614c03518b9 0xd42074907806a 0x2b1601a8ac4881f 0x2492615c0351919))) (q (q (w 0xd43de4925806a 0xd601a86b68f7b 0x1e4a35bc6a90841 0x32ca0e7ca25039e) (w 0x15941e38b691986 0x1aac2104c41889e 0x1aae2f980fd035e 0x1d12490c9210845)) (q (w 0x8d412b86ab00fa 0x20d42d282f70ffe 0x137442d88430ece 0x115425d8a6b09b6) (w 0x158c2b2843d089e 0x1aae2f985670002 0x307c535cafd0c2d 0x1aae2fc81950d56))))))) (q (q (q (q (q (w 0x2bc425e82e515d1 0x15842b285f9183e 0x2ed4173831295d3 0x1aac5748453089e) (w 0x17ec189c5650ac2 0x2ba630b84bc8d57 0x171c62c88e10c2d 0x1f449c4bb58d56)) (q (w 0xf1c3a28001106a 0x8d412b824d074e 0x2e6466188430ffe 0x16fc2de8bb510b6) (w 0xc4e2f983130d56 0x1aae4f5802b045d 0x1f624f5cc2d0e7d 0x8025dacb050bfa))) (q (q (w 0x77449d4c2d856a 0x31764258c2d189f 0x5a2639c07b02d1 0xd0c47b4c7b80f2) (w 0x327e11380d2991b 0x1a0a59ccb39070d 0x2432659c445088e 0xe1a56dc3c115b6)) (q (w 0x47c0b34cb5810e 0x32fe07a860e997b 0x3461f980d10cf1 0x5aa33cc5631569) (w 0x22b431f4ab5823a 0x8a0b5c16b198f 0x4f40f54cd38422 0x33561b689e283d7)))) (q (q (q (w 0x2b225efc00d17bd 0xca448c4cdd83a2 0x8fc43f4ce1865e 0x2eda43fc15d11e2) (w 0x16f45df4ce38ae2 0x20625dfc50d0ac6 0x99c37c4ce584ce 0x2aba37cc5f3035e)) (q (w 0x170a673c3ff0812 0xcac2e84ce99196 0x170e47085c28657 0x2e8a675c47f1239) (w 0x59a676c00d00c2 0x1e40b34cef823a 0x205444187f299e3 0x2ec3754cf397e2))) (q (q (w 0xc9c27c458d8b1a 0xbd427444f995ca 0x33de2fe883c99eb 0x2b0a67cc6a90845) (w 0xbb427f46438c86 0x33f61598c2499f7 0x168267fc8df0bed 0x13e2680c3cb0aca)) (q (w 0x29844e84d038992 0x29862b081e7049a 0x185a682c8430c2d 0x27ac0b343d587aa) (w 0x318449d49eb8f36 0xacc4d74d0782c6 0x34260a08162935f 0x1e6c097829702dd))))) (q (q (q (w 0x2c9c0c1817d0efa 0x341c39f88430ec2 0x24ea14bc2d302c6 0x58c14b87618562) (w 0x2e605c8152852f 0x27420a9c2b30539 0x27460ee82b1048a 0x17da27ec2ed09f9)) (q (w 0x2ec38b4d0794a2 0x1cfa38bc5330bfa 0x1f444178c0318c2 0x8bc015822a9a17) (w 0xe8c1a183069a1b 0x9c2183c8ab0742 0xee425a4d0f81ce 0x344e59382d29a23))) (w 0x58c15a82011086 0x1a2b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677450286),(2,14794586003383372562438),(5,15302230151),(7,15302230155),(8,15302230163),(9,657604719695413264),(14,11437373172956054994969),(16,487301631484064890391735115939970007236679),(17,1013424277179998348),(19,13423141001),(21,15436406927),(26,500174324238152174700322881558),(27,583941158771317946707411031906838733004810),(30,103366643671197),(31,1026940026146586778),(32,516155),(39,247610677356250354299502420008),(41,118208171499662),(42,111611974123661),(50,8523413693780991524998),(51,3166841946425577600608726120151796729356886022),(52,1666395640982986802),(53,9076770979995400331402),(56,66498447057536491931697290),(57,62871669594184056575180936),(59,67707778714526292569571424),(70,203423811911730),(74,1040445877024596103),(88,589322028101221927586951708810),(90,41875550106091177529371455989481717774),(91,103366643630226),(92,564566249851293671611146838159),(93,27717009470),(94,8117508747569197695121),(95,8154397743114857177230),(98,8154397743114857209998),(99,589324143905968258520819220566),(104,16617236416925606785221221818539524102),(105,74357461274957478961954950),(106,2089335797133173826439968242941962),(108,1466517),(114,14765605011),(116,1012654900665982928595003260938),(117,6862846396840844648499),(123,120959836577949),(133,118477903405421912725274630),(137,14362591383),(139,1040450275608510671),(148,163425615864559321056148537350),(150,87421711687819),(166,596759038655833440422230089894),(167,1085463728873414798),(169,102815746990234),(171,846763051944394892),(177,14362820694),(178,10551816850933027127318),(179,10551816850933027127310),(180,10551816850933027094542),(181,4722645723090717425678),(197,80273610948643),(200,2028404386284037923462673126735878),(202,2072817),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,95117554827398),(209,194620672491619),(218,76473229078266168074403995),(220,11678310534),(221,1008893188419747873),(222,15436406918),(224,1612416766616059942),(226,4990047231962149531096257512390678),(228,71939757263730053131878539),(231,14362591255),(235,163425616307353245215308726278),(236,10994736874783114616842),(237,10994736881380184383498),(239,1071982067384959115),(245,1058448728715944075),(246,851282595832750239),(247,1053944579064430763),(248,1053937981860438154),(249,1053944578930204810),(256,12617998506),(266,1067467472507117710),(268,1085498366308491409),(275,1108004270018519175),(310,1338782651207984607975840436797446),(311,1523891),(312,1466514),(313,12483715218),(323,11585037196439035723823),(326,1414163272303001642),(327,1414163272303001626),(328,1414163272302936090),(329,1414162721943142426),(331,14362001441),(339,960671695881713977011655163933),(342,76473450493246495461605581),(347,139100771688618),(348,1139544860908806301),(352,9335043388333347782801),(354,277330911366079548342575489071),(355,76169927396920719559073873),(356,516127),(366,14794739153262386675778),(375,31737512876698645807292456),(376,1139545961427214523),(381,138554975592649),(383,12027664488512367419398),(384,34155991763778151360233489),(385,12027736550504451858438),(387,71939609689769766873604238),(389,576524530555174974),(392,8781708649257020006602),(393,16175079553),(394,609138438938087858917432672390),(395,74357424381469331744735432),(396,1035947225669755014),(402,1085485169819918422),(405,74357940953354340486758606),(415,1486230763086635018),(416,1486246156249423882),(418,16443515100),(432,1630361895557636173),(434,1026942225639629000),(435,130306893594829),(440,9335151511563211866284),(448,1504246261309063238),(449,12322785372643846045710),(450,1504246261309063182),(451,1504246261309030414),(452,1504245711217672206),(454,1040455773166624934),(455,8781708649253664145547),(456,98416425255046),(457,623996137593211066897105846472),(458,1026935627563204762),(459,8781677113613797769358),(460,8855274904080005603375),(469,13355924648406880313355),(474,9335151511563211866289),(477,15368183831),(479,71939720181062681064857742),(482,247614002861602096447494873094),(487,139103322210492),(490,1026944424931369105),(491,307042983687456028022492430370),(495,127008761307337),(500,1522263958689046546),(509,139104395993295),(516,9335137998015148269772),(518,74357793379404499656548552),(519,4178636939805184104210838994542614),(521,125359426871513),(523,4722645732437975711782),(524,16174645294),(525,3187019),(526,1540279456911474758),(527,1540279456911474710),(528,1540279456911376406),(529,1540278906820018198),(533,125359426838730),(536,135803041931410),(541,74357350617011035043365014),(582,1139536065151606984),(583,1013427026764472460),(587,1139536064882999453),(590,6774785364839402055363476773617711),(591,4169401060405654708286),(592,1108011416844623974),(593,123155906691105),(594,67962582269071984779177599206112215050),(595,114861530230040104836759632),(597,1892559),(598,132506453418155),(599,124524082349801757649633360),(600,12987070831177098764368),(601,12987084341976316444704),(602,12987084341976316379168),(603,12987084341976047943712),(604,102816082509963),(612,1917155),(613,1067478470241165512),(614,10551929453568162258970),(616,777497073694557694128294322202),(625,125359426838742),(626,1108013615867830422),(633,15637995687),(636,609138438975003871660595617998),(637,4722848424659589251114),(638,9076843046387410321479),(639,1108013067185733798),(640,11745353867),(644,16174686262),(645,1621357445551554600),(647,9298244509318174744777),(649,1026944424662933711),(650,16510754991),(652,247605539200129040543652315146),(653,139104060407965),(658,123323641973908741550309414),(670,1085492869623152855),(671,1026944424595849361),(672,16174776465),(673,71939572620621440630497439),(674,13429788193594314162220),(677,1085496717980573866),(680,7637740263871517638790),(681,10671472779),(682,1139543212648317098),(683,896340527203660228629709013007),(685,1080994218401956012),(686,1135037413930541228),(687,76171182144862937689718954),(692,125359426863308),(708,9335079445721964486801),(710,4722875446807511941168),(711,117651435413527),(712,86441775126610894857117713),(713,87421509361679),(714,125359426764957),(718,132507124957357),(719,968388282986913931),(723,125359158263965),(729,72846451619420630209118346),(731,1675407238955171892),(733,16913440979),(737,1139543212178546904),(740,10671497355),(741,100952795824878851417890895),(747,13651153624428450390066),(748,117660362072150),(749,170428262178854),(750,238048227287078),(751,16510705839),(752,4722848401019082522671),(753,132506655146158),(754,1080981022584717456),(760,1085492869623160989),(762,1425471),(763,28455206974),(769,14351864145614343323654),(770,71939572733228475556675718),(771,14499438098204019736582),(772,14647012050793696149510),(773,14315123789751604543522),(774,14942159955973048975366),(775,15089733908562725388294),(776,32340979549718945017839630),(777,968372336846889098),(778,264937908971150434294726705166),(779,125359426871496),(780,188022327369750),(781,3547451),(782,15101296841),(785,8634085135073625366571),(786,9076870067985174356103),(787,14499591230488700059682),(788,38689426536200734379425806),(789,3514649),(790,108202661326189092844003375),(791,3547421),(793,132506654843053),(795,14315123807345938333762),(796,4722645723640808783886),(797,14647165183078376472610),(798,14499591248083033849922),(799,28992077886),(800,932341341542989959),(801,576524529481269298),(802,108207937752590639482585126),(803,1139539913106366621),(805,117570471175457090184601610),(806,15101296855),(809,23878757080335574443966478),(811,3547439),(814,16980386000),(816,12987016787981636993041),(819,3547447),(820,113810125013131),(821,1035941169227751463),(825,1026944424931369167),(826,80273610948675),(827,113810125013137),(828,132506654998704),(829,14647165200672710262850),(830,122408351372412926619615298),(831,1053944571010342955),(832,711649014735487006),(833,15052993570294320398402),(834,1035908187906162790),(836,15052930516600733884422),(837,1085498366912733360),(840,3383631),(842,53329938096145),(843,132506923581645),(844,3514703),(846,3187027),(849,15503909039),(850,3449175),(852,3514711),(853,8892402626694967845034),(854,307039356319737415769300418588),(856,1080944184179867760),(858,37782916796570231252451357),(859,1932092624492609558),(860,1008893738108371040),(861,16174686254),(862,702641815480746012),(864,1053922586415644778),(867,5756032695184325312527),(868,128100621664310),(869,3449191),(870,1616826354777767958),(871,1080977169931051089),(875,1071982067385204878),(876,116009148244110),(877,139101778206877),(878,1364624775645118486),(879,117661301424274),(882,851282595832750218),(883,138554573062273),(884,4722762847470307696671),(886,117661301694603),(887,927828388281180175),(888,932332543839166510),(889,13577312604388663763017),(890,14362534027),(891,1053965472469172313),(892,2616718072093635375570738139750442),(893,8670987641971212140682),(894,1035951066040360999),(895,139102516641946),(896,11585118260682304167978),(899,9335151511563212128465),(900,86867257516055),(901,139103523266732),(902,1040449725315760270),(903,15101198429),(904,1139536064144801946),(906,1062978719843696715),(907,4612208498113751007292),(908,963883576465236046),(909,963872581348958266),(910,1582191371073917348503010435743750),(911,1026944424595808413),(912,11678236735),(913,28186771518),(914,12483715223),(915,9076897094531009937608),(916,1053937981860438171),(918,86871888756769),(921,1053958323832209555),(922,116009685147786),(938,80273610948632),(944,117660429279318),(953,932356183070220359),(954,1058448728716075162),(957,8855491084563197567006),(967,4612194984014522073136),(968,1071952929722867854),(981,114852675792881974466011165),(982,9298240006267967553743),(984,102816283967647),(986,1071953480082833547),(987,8781686130709462900941),(989,13825835086),(990,86441110967258649668608022),(991,139103993176218),(993,15033794656),(995,1396214294936739878),(996,1026944424864325839),(998,10671472667),(1000,16510673103),(1002,1974503),(1004,16912842876),(1008,9298240005718076661856),(1011,76473634987717627421163729),(1013,139103523578064),(1014,576493741612023834),(1015,5866744739803985289270),(1016,123615100291544634567647238),(1030,932341339932188702),(1056,15302230187),(1082,8264925050529462878257),(1083,1949911),(1084,12322934001327489499206),(1085,125359158403281),(1086,1071970524325290126),(1087,11142342353119804121105),(1088,96217939026059),(1089,4722830383871055749134),(1090,2941231),(1091,76171219038350535755956427),(1092,932357836364963985),(1093,711647911263723535),(1094,126454374473830),(1095,927828394320977935),(1096,4722803382616404246560),(1097,4722803380417380991008),(1098,38689574294818503111663663),(1099,8855473062466563088465),(1100,8855148803293056737310),(1101,3481959),(1102,4722848424659320815654),(1103,129207381934287),(1104,74357719529374510963351687),(1105,1026940026280878283),(1106,69823878775441777262977166),(1107,12322888959833724805134),(1108,4612194984016132833342),(1109,1026937277300465809),(1110,3547423),(1111,1058448728514674830),(1112,91277699689437103546294314),(1113,111225898279992691517685777),(1114,28723642430),(1115,14508844000472858901004302),(1116,1026944424931295389),(1117,11142315338119512449038),(1118,747772005199160331514836926478),(1119,1108003719860527254),(1120,10551974489564368805902),(1121,1139536065151574223),(1122,8892402629997261234383),(1123,1139531662541144204),(1124,1026944424864276683),(1125,123709555286161),(1126,139103523578010),(1127,132506252411087),(1128,1612347497450889254),(1129,113811198828698),(1130,1071985917890781319),(1131,1108016365720871086),(1132,968370137823658119),(1133,13208332681418425950255),(1134,3514721),(1135,3481935),(1136,132506252411081),(1137,198094285300995605387404460046),(1138,3449143),(1139,120959836307539),(1140,3416379),(1141,2580767),(1142,1008886590141939808),(1143,837749804301860922),(1144,10603716655),(1145,2023651),(1146,1139536065151566031),(1147,1040449725382910154),(1148,4722722293080878473238),(1149,18740379517029240365334550),(1150,16980345005),(1151,139102114128026),(1152,3481903),(1153,7600896314770914394139),(1154,8855274911783164182555),(1155,106390195055573522660458525),(1156,1139543212648112304),(1157,87421241376814),(1158,1026944424327389391),(1159,8154411254464099434638),(1160,15101264077),(1161,8855364983771751915550),(1162,3416427),(1163,87421577486478),(1164,129206576603334),(1165,1008909682369347617),(1166,16980418780),(1167,1139534415347220690),(1168,1292580927314640918),(1169,80273610948662),(1170,38689795628726339617931296),(1171,2810191),(1172,11745468573),(1173,16979976365),(1174,139103523545288),(1175,123314123386407213708361757),(1176,3416445),(1177,3514655),(1178,1396148323769171990),(1179,932341340804694166),(1180,255041945181199821217651351566),(1181,14362706006),(1182,8781582520977380950175),(1183,16980418748),(1184,16979984557),(1185,120960171851915),(1186,120956950569102),(1187,96217939001483),(1188,12322934001327489499150),(1189,139100771729562),(1190,139100771664026),(1191,13577312604388730871887),(1192,9113750021141100355750),(1193,788217356300238987),(1194,16510476463),(1195,2580791),(1196,648548036309671951),(1197,76473450479738993033724076),(1198,783705503623798799),(1199,1139543211641249949),(1200,10671538323),(1201,139103322128538),(1202,76171182144862937690120394),(1203,115462278439071),(1204,117661972979891),(1205,39881018441148733720145259281642602510),(1206,13208332681419566997542),(1207,11543904272),(1208,16174776493),(1209,16980517037),(1210,138554572283928),(1211,623996137593211066897441423560),(1212,2170465435547780508135207559380998),(1213,120960373612683),(1214,125356205269127),(1215,8781708650356396998798),(1216,12483657791),(1217,1053929181136314398),(1218,1053965465020031072),(1219,837765747757408319),(1220,96217938968711),(1221,8781686103768810471583),(1222,8486340030308973068315),(1223,103914453311518),(1224,12550750365),(1225,102266258841655),(1226,1531967),(1227,76171219038350535755956428),(1228,972895727079022663),(1229,1071982067452338348),(1230,3449203),(1231,129206710821018),(1232,1085498363892047977),(1233,1053957775351300234),(1234,968376735967305887),(1235,103366643802285),(1236,8781442908838840983698),(1237,55497419007051623021921723318199173186),(1238,12483657786),(1239,842266599343997074),(1240,129207717511373),(1241,87421510336535),(1242,1071970524056371281),(1243,1135037413930401964),(1244,14429708435),(1245,1085498367919587503),(1246,11179190813518159298607),(1247,842269349062525062),(1248,6288294709540321106910483858055195),(1249,8633918497494601515146),(1250,2028404384168011861222355525255174),(1251,85771571437601),(1252,6862832853051513225232),(1253,623994324130726197704858771626),(1254,3416435),(1255,118208171581587),(1256,130854434496685),(1257,6774933939408913403992316054208591),(1258,10670530583),(1259,1884387),(1260,16576725078),(1261,91277847263391892178780174),(1262,10671595662),(1263,2941243),(1264,74659803275195596707840138),(1265,129758144315562),(1266,1085498367650955439),(1267,936862533691826311),(1268,11544018974),(1269,5801299032739074808421307413430298),(1270,1630361895893024810),(1271,589322028101221928687067512974),(1272,2973999),(1273,76171219038350535755694252),(1274,9298167931629888307354),(1275,170428262178838),(1276,118208171458695),(1277,103366643761311),(1278,132503030710302),(1279,120960373448863),(1280,968376735967207559),(1281,1071970524526592142),(1282,1085492868750647503),(1283,896344759624742151614636867626),(1284,6862904952982655254586),(1285,11544002588),(1286,589330187723269991831885168778),(1287,837755299107913761),(1288,14094540954),(1289,113810125013127),(1290,16510673071),(1291,86441110967250403264249873),(1292,1409078),(1293,203426093613106),(1294,9335079445721964552407),(1295,91819892392071),(1296,792729753094447246),(1297,589330187723269991831885373575),(1298,14361550871),(1299,139104597278781),(1300,139102985822269),(1301,103916399476766),(1302,1071953480081793039),(1303,16576593974),(1304,1396207697866973206),(1305,648561780674912271),(1306,117659421818943),(1307,1666385743700254775),(1308,85222285762590),(1309,125359426765004),(1310,1139536064144818376),(1311,120960843423946),(1312,118211057508499),(1313,134704537428114),(1314,120960373448851),(1315,126451018653750),(1316,115462613713035),(1317,76473671809136634251821195),(1318,128656686178451),(1319,62266579594173921480622227),(1320,3481963),(1321,103365838463119),(1322,11544019007),(1323,1071960626908471438),(1324,8781708649256550097071),(1325,8781438400290404548747),(1326,14020088508102268911676),(1327,4868347805051764922381109087821866),(1328,1085496718114906287),(1329,74357424376962983069401222),(1330,98416962257043),(1331,9076811512392650924182),(1332,1035907082286850064),(1333,76171403519298772729045208),(1334,10551785325185745502233),(1335,932356186829086879),(1336,76171182144862937689759914),(1337,6494042137350181625991),(1338,1135030265225158734),(1339,15385147569556775780426),(1340,86441406115155582617075737),(1341,8523422700980246511763),(1342,1026944424327389329),(1343,1026944424662982860),(1344,16510755023),(1345,1071953480082710663),(1346,9335137998015148130492),(1347,125359426838732),(1348,1008923428546789520),(1349,8855148803289835233310),(1350,1026942225236984008),(1351,932325396946477086),(1352,10551803352778528759833),(1353,74357424403987330082914504),(1354,12987016787981905813536),(1355,10671513742),(1356,123709823754385),(1357,1085492869623087313),(1358,1135042361598607572),(1359,1135038513307910356),(1360,87421510361227),(1361,1080990361922691111),(1362,102815948423322),(1363,594245071879327059109264850984),(1364,4722803382616941117472),(1365,9076870067984033980582),(1366,1108009217821393046),(1367,1053963273178300620),(1368,916185040805901156987932467227),(1369,13356005721448725102666),(1370,10552235702191046967310),(1371,15906521293),(1372,10551803340134145040406),(1373,71939720181063231424790694),(1374,71939720181062679454105639),(1375,1085464827579736094),(1376,111225787599529900205940815),(1377,27918336062),(1378,38690238350584107506073629),(1379,576493741612089370),(1380,576493191252230170),(1381,576494840855281686),(1382,1108004270019068039),(1383,1071971074416656519),(1384,8781582535272575656075),(1385,132506990731440),(1386,18582440459704435528984242761786196067314044094780686184603720),(1387,15975159621249294188566),(1388,71939572733229025648525512),(1389,72543961905606788661256399),(1390,123709823836368),(1391,1071953480082866191),(1392,8781686103218718883974),(1393,130307229155533),(1394,609138438975003871660595593416),(1395,9335151511563212128460),(1396,1026944424595816648),(1397,891425031278863905493223014470),(1398,231453774987314),(1399,1396163716932059167),(1400,8892357587952868196564),(1401,1058469621786099919),(1402,102816283861146),(1403,100949475365906288218857546),(1404,12618009843415447429145),(1405,10671538315),(1406,1135042362202587337),(1407,113810125045905),(1408,8781546491630270398599),(1409,886441239347235504525260152930),(1410,16107536496),(1411,11611119761),(1412,8117522242974917017740),(1413,123708816728209),(1414,1053937981860438159),(1415,120960373448861),(1416,2028456387020017684960776139390982),(1417,1026931779137937562),(1418,139104060407995),(1419,13355929156955920621615),(1420,1486230763086635051),(1421,1666400588180938805),(1422,71939720181062681064751242),(1423,14764630043),(1424,8296332496021207130562548075782162),(1425,8892402596457726746766),(1426,4722645723640808816662),(1427,15302271147),(1428,499761),(1429,16510705895),(1430,16510755051),(1431,16510705871),(1432,25577393810344079191474193376373097957513098346513),(1433,936862535235526815),(1434,9298240006267967496396),(1435,129206576603278),(1436,827018303150502081075037265934),(1437,10551929453568162258958),(1438,132506722099345),(1439,203426093613138),(1440,15436447846),(1441,129207180632271),(1442,118208171483271),(1443,120959836577951),(1444,1035947225669755031),(1445,129206509420686),(1446,842260551895662646),(1447,123709823770769),(1448,86441406115155032525709329),(1449,16175161559),(1450,8892344068353730928655),(1451,16174768301),(1452,15704883306),(1453,76473413581748347780825288),(1454,9298244507668705943768),(1455,14765604891),(1456,1112442440247590937),(1457,8781582520977380917393),(1458,12684861494),(1459,135255299981526),(1460,71939572746743123132670154),(1461,8892402629447505019053),(1462,1540145),(1463,14462706768234112671750),(1464,120960642089162),(1465,10335526995),(1466,125358889951436),(1467,1504253408134668358),(1468,1085498367650955409),(1469,139100771729578),(1470,27717009467),(1471,16577519783),(1472,12483674158),(1473,1067481768373346447),(1474,120960373219485),(1475,102266461085759),(1476,13652112894997371207764),(1477,8486434615247936536710),(1478,139102986313901),(1479,120960373203091),(1480,103366643761299),(1481,797233346748473398),(1482,13318999609771288756258),(1483,129207381516427),(1484,132507124932784),(1485,1080977166776803382),(1486,13825065023),(1487,15772475607),(1488,1040450275608019079),(1489,102815746965650),(1490,11879456822),(1491,1085498367919390895),(1492,1085492869623152852),(1493,125359426347162),(1494,70729097265498520244568235),(1495,129205167038618),(1496,14765211723),(1497,8634040110076361064586),(1498,138554572636289),(1499,1949927),(1500,1040450275608092807),(1501,8412728728488557338831),(1502,1925351),(1503,8892371099301304778958),(1504,10671595670),(1505,1026944424528707788),(1506,9076870068535266394286),(1507,13726043990878331764818),(1508,8892267496166158344337),(1509,8117544791762399715482),(1510,68917073707745064103821484),(1511,13208350699117684908079),(1512,1630433370859986986),(1513,96217939001489),(1514,134705946730703),(1515,120960642048205),(1516,59488064575354144189225652619689386082),(1517,9298194954321929101383),(1518,623994626362167577917678805196),(1519,1071953480082743435),(1520,14094123083),(1521,932341340804661395),(1522,71335294344905092519805100),(1523,1666385741552508947),(1524,8412728728488557314257),(1525,1026944424864284881),(1526,8265069165717538734161),(1527,96217938968721),(1528,91282533492991351870316558),(1529,1071982067519447182),(1530,10603716638),(1531,1294399),(1532,1139544861445783740),(1533,128651182866538),(1534,1062978719843999914),(1535,1859756),(1536,15302230183),(1537,37783101309046415067316241),(1538,1058449279075877039),(1539,8781492448984833540251),(1540,8486430102296889712670),(1541,516120),(1542,233104854622267),(1543,1409048),(1544,7600896314764337471503),(1545,4612194984015730008106),(1546,1396163716931960863),(1547,174245343079359018887799839951105105870879),(1548,5756041752418271895585),(1549,8782877617357913024862267493269518),(1550,87421510344839),(1551,16510656728),(1552,837748702038147105),(1553,109412398870107956040917039),(1554,12617900177),(1555,12617883793),(1556,576493741612130330),(1557,188030850195478),(1558,16980074666),(1559,123315045737123898500644930),(1560,129207784300683),(1561,129206576603151),(1562,203423812059234),(1563,1914089222441812010),(1564,129207381909651),(1565,132505043869835),(1566,12550660253),(1567,117570471193471488694116358),(1568,1085493969134756047),(1569,1085492869623021769),(1570,123709555335313),(1571,8412728726288996737169),(1572,1026944424595398801),(1573,138554572284001),(1574,8855491099955487432747),(1575,963873136339935318),(1576,93700532463042599879925815),(1577,1085464278963937319),(1578,911200037070355696843114283038),(1579,1062978719843737770),(1580,132506453811420),(1581,1080950782457413665),(1582,963873136339550294),(1583,6862891436128740794384),(1584,12550774929),(1585,97313288888351),(1586,86871888371745),(1587,132505043869801),(1588,1085492869623161041),(1589,15680196381248863199246),(1590,8855473044873370263623),(1591,1058471270650429582),(1592,594281947880267333963476230187),(1593,86441110967250403264217105),(1594,94568469766177),(1595,16979959953),(1596,6862837345655286128655),(1597,86440483710397902728904721),(1598,1035883995898519639),(1599,9298240005716868702286),(1600,990907380299702411),(1601,9298212957725321977899),(1602,9076838534540707881110),(1603,16174653597),(1604,71939757254709655643439238),(1605,100949475365900790123339790),(1606,1040449725382910157),(1607,15101264029),(1608,8855446057364291846193),(1609,8264843959342521901081),(1610,8855473062466562695215),(1611,11585118260681968443421),(1612,8781564506578871238795),(1613,76171182144862932320731270),(1614,100949475365906288218857486),(1615,74357461274957478961995914),(1616,1026931779137937547),(1617,76472970774313388866068634),(1618,932356186829086862),(1619,139102315061402),(1620,1085481323207377038),(1621,76473450479738993235148974),(1622,72846562308897770688823494),(1623,990907380635639962),(1624,1013431426556256402),(1625,123314123386405014953541657),(1626,12322785372643577421855),(1627,135255299989719),(1628,1053963273178300555),(1629,1071953480082612263),(1630,86440483764441098257408014),(1631,1012654900665982928595003195398),(1632,76171403514784726466003088),(1633,132507124932816),(1634,120960708993171),(1635,19261292606),(1636,8412728725739375567055),(1637,170434436227127),(1638,117661637238923),(1639,13356005721448724906026),(1640,74659803333748439781589130),(1641,8301971685807452692625),(1642,1058460825156141226),(1643,1026944424595751069),(1644,9076770979996205981897),(1645,1053957225595887754),(1646,4722848400468722704410),(1647,1080980472493310064),(1648,129207180583113),(1649,1892527),(1650,1080966172666945587),(1651,626470506071740409347617439948),(1652,1139536065151565969),(1653,16980418785),(1654,111612980838539),(1655,10552235702191114149902),(1656,86440483710397902728937489),(1657,747786514375157155654841786382),(1658,13208337187768711700553),(1659,1135020364452995150),(1660,1932092074401251350),(1661,1108013067185471559),(1662,102816082534545),(1663,22482518078),(1664,1085497266461343889),(1665,609138439048795354303840264398),(1666,1013431426556166230),(1667,24361566270),(1668,117658415751254),(1669,334876234849480434540594807405976293457968),(1670,1071983166963966122),(1671,1728691),(1672,106390195001530327400448017),(1673,15302361259),(1674,16980295766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8c51a8b6d082d 0x345e68a884b0bfa 0x211a68cc20102c5 0x276442081e31a16) (w 0x6bc4228b6d0402 0x1f8c51a88430ff2 0x345c0b18d151096 0x342c0e38d189a17)) (q (w 0x12da685c1630ec2 0x6dc3204d17875e 0x342c2fe8c5c8c83 0x1d842ec4c5d82c6) (w 0x31740e78b248bb3 0x1fe414b879b059a 0xa7262ecd09023a 0x11b44734c4f989e))) (q (q (w 0x342c62e8c4e91cf 0x313e0b1876102c6 0x2d8a034c5b100d1 0x17640b14b638ae6) (w 0x317608e89ea8bb3 0x34264eb8bbd0991 0x11dc3be81370179 0x224423681951096)) (q (w 0xa5c0b183d9107e 0xe9c51a8c4f1092 0x25a423440bd8bb2 0x1df415981370536) (w 0x2a24448846d08ee 0xf661d38297107e 0xa5c2338b4718b9 0x212c1ec83d31a0a)))) (q (q (q (w 0xce431f88ad1092 0x1a6439f807d070a 0x65441783a7116a 0x313c0b180bd1092) (w 0xf662ec87e3146a 0xa5c5a38c5d0729 0x5044f544699086 0x1bfa4b4c297023a)) (q (w 0x346237fc163056a 0xacc0ac8055040e 0x212c20284770efa 0x11a44b486ff08ca) (w 0x18fc44888ad08da 0x1f8c51a829702c6 0x210c50283a70bb2 0xf1c41f83cb0786))) (q (q (w 0x156627884907b2 0x1f444185e31089 0x1fe411a82570e7e 0x1f8c6848c4f1092) (w 0x82410041598bb2 0x5642d0893b0426 0x20bc02a8c4f1092 0x2e44063420782c6)) (q (w 0xe845678b0d053a 0x17640b188870ec2 0x168c2cd820f040e 0x145c02a8c4f1092) (w 0x30cc44140c79a2a 0x1f8c3fc85e3108a 0x168c11a82071a12 0x31c4238c4f1092))))) (q (q (q (q (w 0x1434063c5d900aa 0x1c8a104cc4f1092 0xa764238bcf0d96 0x24621e1c0990745) (w 0x17dc44d84ed05da 0x31c281829d040e 0x82442287f9035e 0x176451a87e300aa)) (q (w 0x26dc2ae836680ab 0x31c1098200818f 0x58c298851f038e 0x158c4228847098e) (w 0x21242b085f714a2 0x1542ec8a35189e 0x31c0ac85a4818f 0xa742818565105e))) (q (q (w 0x1fe43f18563108a 0x28d462788490ac2 0x1cfa063c0550bb2 0x8d4441807d064a) (w 0x158c4228565105e 0x119c677879a82b3 0x20fa103c297168e 0x81c236847f1122)) (q (w 0x147419c837f06f2 0x31c0ac85a50a62 0x1594417829702c6 0x6bc423889d098e) (w 0x158c422829d0a06 0x18fc45687f90fc6 0x21242b085f714a2 0x1542ec8a35189e)))) (q (q (q (w 0xb841e9849a818f 0xdac1ca8153129a 0x71c19c820712d2 0x1cfc03e8629070a) (w 0x1a6406383a7017a 0x20bc31f88b5115a 0x1542b18565108a 0x212442187f902c6)) (q (w 0x17643f18a35189e 0x17fc189883e80ab 0x2f40ca884a817b 0x156627884900aa) (w 0x2f614d87290531 0x31e02089950fe5 0x88c1128c710731 0x5c0e689c482a7))) (q (q (w 0x2c940b38291008e 0x2b0c47488b51266 0x110434141598082 0x6544034163887e) (w 0x8262ff8805040f 0x234a14eccc702cd 0x17e45db4325969a 0x17e40a080b086cf)) (q (w 0xbc01883a50152 0x234c00380a90bf2 0x2242058c0a902e6 0x8ca1bcc5ff08ee) (w 0x2a42fc8b8b09ee 0xf640308cd087b3 0x2a42fc83a30742 0x334402e8394880b)))))) (q (q (q (q (q (w 0x1ffc19383d90716 0x2c419284050152 0x2c741b381bc864f 0x17e419383a500c2) (w 0xc9605883250152 0x2a419283671715 0xf645a543258162 0xc9e19280b10152)) (q (w 0x7a41b3c13b1245 0x25fc0588325064e 0xc9405485f90ffe 0x2a5c2a989228163) (w 0x240038bb2864b 0x1ffc4be8a82864f 0xc960b983250bf2 0xb4c2de85431335))) (q (q (w 0xd9a1c5c5f90ffe 0xd9e19280a3013a 0xbdc1ecc6b71169 0xe440588a4e880b) (w 0x28c04e892302de 0x229c5c9838a88d3 0x2c43fb86a711be 0x201446f8c0c8717)) (q (w 0xe9c1e98807070e 0x12fc261847f0c2e 0x1fcc1c58421087a 0x16f440082f708d2) (w 0x5bc079810d00aa 0x1d405887f70ffe 0xc94051809d1246 0x1804104432586ce)))) (q (q (q (w 0x93c49288048413 0x1d640c28a8316c2 0x277406e87771246 0x25c5e985c902e6) (w 0x82405887f70bf2 0xd9e06383250ff6 0xec406382091125 0x2c43fb83670e6e)) (q (w 0x1fea058c3250ff6 0x1d62104c3250d2a 0x1cdc10480b116c2 0x2c619287fb06ce) (w 0x1302104c0a313f1 0x130c5a480c5818a 0x312192c56f02e6 0x130c0b983250852))) (q (q (w 0xe8c1948364818b 0x218c30b43258742 0xe9c26084c308aa 0x139454f432990aa) (w 0xd9e22a84c286cb 0x7aa1c5cd070a45 0x179c2ae41eb84e2 0x2b5c31f44298426)) (q (w 0x13961338ac888d3 0x99c54888eb192d 0xb6c28e88288a87 0xb345fa455385ae) (w 0x7261a581c88abb 0x340a187331345 0xd2c2b5887c8bb3 0x1a562e08c848bcf))))) (q (q (q (q (w 0x1ade2fc88f30a51 0x296237fc079116d 0xebc3c747298ada 0x1e9c300879c8e67) (w 0x1d864c288508e7f 0x1a945548b73083d 0x2c2c2b4477d8e46 0x230c47a45699172)) (q (w 0x1f8e1b18cd48f37 0x215228cc5370a31 0x315a29bc6cf17da 0x9345cc46cf83ce) (w 0x21d425186fe8ff3 0x1ea237fc15d0e82 0x307c29f482f8bfe 0x20fe1d983868a7f))) (q (q (w 0x210e3fb890d0b29 0x5ae0ae855d02d5 0x157647780311425 0x11ac4b3813f0276) (w 0x157245cca6f0082 0x1044098397027e 0x15cc45c86d9132a 0x10822aec0a914de)) (q (w 0x2fd236cc44301fa 0xbc477455d8aba 0x234c0b9805f1173 0x15cc4f780a90082) (w 0x245c46948c38152 0x251446148eb8152 0x22e458e48c38152 0x15cc020834b069a)))) (q (q (q (w 0x117447580a9126e 0xbc50948b99186 0x184118804111de 0x2a42b988b9045e) (w 0x2fd42ae899511d6 0x26543ee4061973a 0x31c03082cb0082 0x157609e894680c3)) (q (w 0x20ea030c2c900c1 0x11fc47e42c999ee 0x22e61e38cc28fbb 0x29c18783431949) (w 0xb842dc8bf8814f 0x245e2b28cac9187 0x24f24a2c5c90d81 0xf041b3493d8ae6))) (q (q (w 0x259e0f1854a86cf 0x1ef2483c5ff120d 0x15cc56842cf859e 0x22c616588b08f7b) (w 0x32f24b4c6011a21 0xba4461497d8082 0x25fe3008d169187 0x32e230ac0410c29)) (q (w 0x170464f497b92f6 0x6d61a381b4930b 0x2a4a166c2cd11f5 0x159c35548fb85c2) (w 0x17e02f8cec8d57 0x2b120e4c56b0391 0x159c0a649b78bfe 0x34616c80d0829b))))))) (q (q (q (q (q (q (w 0x7aa4f5c2d91621 0x1ffc42141eb801a 0xe4e60f83929087 0x25da4f7c56517b9) (w 0x17f42574977983e 0xd962288364895f 0x8ba4fcc1831661 0x34a51ac1e70ada)) (q (w 0xb2c31440d38b82 0x249630089248c53 0x1aa478c8f114bd 0x18941868007114a) (w 0xe82035c065071a 0x339a265c87d0996 0x197448e8ba9079a 0x25bc03d89e88c4b))) (q (q (w 0x91452b82d2949f 0xad449f870a94af 0x55e02881568e17 0x1e2e3c585fd0f11) (w 0x2f6c64589270841 0x1d34425886d00fa 0x1ad2425c3770bfa 0x322a493c3af0a66)) (q (w 0x224c4074a5999fe 0x224c1638aa894bf 0x15c02d8394858f 0x319464987629507) (w 0x7860f08d0c9513 0x20ea417c82f0f39 0x1072549c7a7010e 0xd34650441d85ee)))) (q (q (q (w 0x13b617684ec952f 0x1e8a54fcc6d1075 0x2dd2562c8010212 0x1745b889e30a9a) (w 0xd44230846707fe 0x17bc37289e295a3 0x121c56883470a9a 0x200407e87688a9b)) (q (w 0x1032372c41d083e 0xebc40c4407880e 0xd6416b89aa881b 0x21aa56bc38115a3) (w 0x30ba586c83b1272 0x12ce25984b7075a 0x311a588c1371755 0x2c2e5858bc314fe))) (q (q (w 0x185a574cc4115d1 0x8fc49c4b318f42 0x11fc5c64b4980fa 0x2dce0e887ec969b) (w 0x34a5c6c8e513ed 0x228447b83a300b6 0x8427440d38b82 0xd5c1af851c8043)) (q (w 0x2b4c1b6867886af 0x205c263881486db 0x291e52388029143 0xbaa569c1d11161) (w 0x142a5a1cb4319c2 0x1a641c446d58daa 0x76e32481da9727 0x1ef25cec8971121))))) (q (q (q (q (w 0x624449434f869e 0x30744ee4ba98762 0x30fc53c4bdb8262 0x23562b588d494f3) (w 0x37607080dd133d 0x1af25eec5ff17f5 0x272c2944bed8b92 0x2fd650182ea9397)) (q (w 0xc5a5fcc44f0985 0x2a44524c1d99b2 0x15bc03548a58942 0x12845fa406b8942) (w 0xaec0084bf5861a 0x311e63e88509867 0x5c44a380a311dd 0x264e4c980c6989f))) (q (q (w 0x25c62bc1bd0461 0x3432004c0090496 0x1aaa62ec5f90b7a 0x266a636c2050c66) (w 0x31c62b38b9916ae 0x14f629e8c691785 0xfde4fc83f70231 0x15b44e58a711809)) (q (w 0x2a6454349cb83ce 0xacc2a04bc3897e 0x2bd609b8af4980b 0x316423e8c430c2d) (w 0x1bee0e486fa9887 0x17dc31c8a510aad 0x316623f8b4e8aaf 0x2522634c0f9059d)))) (q (q (q (w 0x2c8a5d8c46d1762 0xd8c0604b238ace 0xde21b1c35306d2 0xc942614369875e) (w 0x24264848a84864b 0xe8a542ccbf1965 0x13ce2d1823109e6 0xae4a8802b1469)) (q (w 0x13ca2d1c5f90871 0x165c35544f38ace 0x1aae0be8c728b2f 0x16ba0abc15702e1) (w 0x180c33d826307ca 0x15141eb86e10dc6 0x6c0ff81c30afa 0x89420b83210092))) (q (q (w 0x226c31f865711a2 0xd6c56189cd0bee 0x30720ffc4c70716 0x1d9c56e8af107d6) (w 0x1d9c53585bf089e 0x2bf2131c5bf089e 0x98c1e38ae90b7e 0x34a131c44f0ece)) (q (w 0xf5e2b183c7061a 0x12f430b8b9f0a1d 0xf9622782630ece 0x185c1f58b9f155d) (w 0x2a6c227826307ae 0xf941e683d30ece 0x98c3b385c284c7 0x2ce46394263889e)))))) (q (q (q (q (q (w 0x11fc66043cd80f6 0x185a1b5c36b0b7e 0x1d9c326836b1196 0x113c2618263089e) (w 0x17f41558ac687a7 0x2fe456d84be87af 0x113c3b3826307a6 0x176c629828c84c7)) (q (w 0xf4e13386670c36 0x4b45a289cf0ea9 0xf9624588c6825b 0x99c287c1d1182d) (w 0x18040ca876c8a8b 0x139458f86428afb 0x318c169467b84ce 0x4b63b1812d0ea2))) (q (q (w 0x4b609682bb181d 0x170427f85111625 0x6940d782ed0ed2 0x199c34c8281070e) (w 0x1d6c31f88b504ce 0xec43b78ba30bfe 0x1d7c079875707ca 0x5bc4a3805100b6)) (q (w 0x1d5403a809f00b2 0x2f6c4dc89dd0262 0x1d9c09684a30e56 0x14660587590ec6) (w 0x17245a289b90ea9 0x1d8c0288c65138e 0x17fc2be876e80a3 0x1cdc03d87f6825b)))) (q (q (q (w 0x201430087fa87cb 0x4b609687628afb 0xad449f8d130401 0x21545a488308dc3) (w 0x1f9442887fb0e82 0x3f440246e38a6e 0x47c63c47578eda 0x18e43638b250c72)) (q (w 0x313430086228d8f 0x2f72311cb81032a 0xc4c42947e58c02 0x1892463c86f0fca) (w 0xfee1fd85c308fe 0x17f443887dd16b1 0x170e3f28853118e 0x188c40785ff1905))) (q (q (w 0x188e2e181d1042e 0x5c437a80290159 0x17945f4462582de 0x1fac23f8bc3097e) (w 0x204c0ca88c78f36 0x71c61685c303a2 0x71c1688200928f 0x10a42d28bb492a3)) (q (w 0x173c4a882d30562 0x1eea214c9470976 0x198c44d862d1882 0x2d040d784c704fe) (w 0x303c50c85e301fa 0x85c2f98b5717fe 0x1f263e482c88cc7 0x20143a5807d1619))))) (q (q (q (q (w 0x3f43b7495186ee 0x1542fe884b100e 0x212c19489509097 0xdc3c5484b80aa) (w 0x3c413e815b0cca 0xd5414c8b9104b6 0x1db43a58757006f 0x337c430882b100a)) (q (w 0x3f401b415b8be6 0x201c3b7874d150e 0x56c2fe8865105a 0xac463082d3041a) (w 0x114c3318bb50342 0x74c0c785f308aa 0x154214843d0b86 0xde0e38947089e))) (q (q (w 0x6bc07e86cd0c59 0x28645a08c0f098e 0x178c3dd8b570be6 0x2d5c2e182170992) (w 0x185a0adc037119e 0x2384214c5bf183e 0xdc0ad8055097e 0x2ed41588200806f)) (q (w 0x1d342fe874a82b7 0x201c2fe88048c5b 0xdc0e3815a8cc7 0x310c40c4037928e) (w 0xdc4098c830bfa 0xde2e181d1128e 0x56e3e185ff0fb1 0x1b365ab85c3832a)))) (q (q (q (w 0x188c3668c2d0dcd 0x219201bc1c7006e 0x1e9a311c8610bfa 0x21b2366c7a90bfa) (w 0x178a432c8510bfe 0x17fc3a048cf8992 0xac40ad48e18e9a 0x28d619c8ca8928f)) (q (w 0x2f3a3f2c7e510a5 0x201a442c8b1110a 0xe8a535c7fb0bfe 0x1d44478a9b8aca) (w 0x2d044de88b0955f 0x17cc2848bff0bc6 0x8d412d8037042e 0x17f43b7450984a6))) (q (q (w 0x1b340bb8c5b137b 0x3e41314ac78f16 0x2bbc13e805515b7 0x1e4110865111ca) (w 0x38c0b74add8be6 0x1b344fd872504e6 0x80c128862d15ba 0x198c11a825b176a)) (q (w 0x142628486e7006e 0xb4c28486e104dd 0x8e53e80228a13 0x2ed2392c2b504dd) (w 0x1c9413789fb8562 0x21b42fe886a94fb 0x29f653e850895bb 0x29f2574c7250a11)))))))) (q (q (q (q (q (q (q (w 0x84c0ad4a7d8626 0x29d447082571a02 0x2ba4417808700f2 0x2192109ca7d0a12) (w 0x185416181af0c66 0x20be53582a10506 0x17fe40785ff1035 0x238653e89470a11)) (q (w 0x17fc41782bb02b5 0x96c1098ae911c2 0x84e53e87e50a12 0xa02417c7250dcd) (w 0x164e2f986150b26 0x164a470c63302b5 0x17fc071828d12ae 0x29ac150825b04e6))) (q (q (w 0x238443281af128e 0x20bc109872514d6 0xdc2848a7d0fca 0x19b447285da81c7) (w 0x84e0d78267051a 0x17fc1508a6b006e 0x23844324273928e 0x25c40ad427384e6)) (q (w 0x3e445b427384e6 0x9ca096c12d0946 0xf1c1d042738626 0x24741fd45098aca) (w 0x23444ef828c87f7 0x654139459384ce 0x8944f8851e84e7 0x17fe2f981af098e)))) (q (q (q (w 0x1d221fdc47f07f5 0x2dea392c86f10fe 0x1804407482f975a 0x18043bf48659032) (w 0x1b742be48b78f12 0xdc2f9822104e6 0x47c65388b68dbb 0xf8436e89d50e7e)) (q (w 0x99c14985ad023a 0xed42d8857d10ca 0x193c4e688e904e6 0xdc2f982350442) (w 0x85c07182d3105e 0x5de0bb875a8b5b 0x17342618b4d1799 0xb4c1da85ad0b72))) (q (q (w 0xed61398217127e 0x21ba2d6c2731769 0x6422dcc8710bfa 0xbe413f827d034e) (w 0xbe62f9875704fb 0x130c1b5c36b097d 0xbe402a86dd889e 0xddc40c8329070e)) (q (w 0x22de36e86e685f3 0x22dc02a80fd04f9 0x17f441f876f1036 0x198c2f982d705f2) (w 0x18b462586e70c46 0xca213ec37704e6 0xbe61c285210afe 0xbe413ec33d04f9))))) (q (q (q (q (w 0x9cc2dc8c4b006e 0x17fc2bc881885f3 0x2b740d788d10bb6 0xa6417c82c90ade) (w 0x16b40fa820304a2 0x245447286cb0d32 0x88432786510caa 0x38c01b85f3046a)) (q (w 0x9cc1da85b90cc6 0xac4582429985a6 0xed63318ce505f3 0xed414682f91031) (w 0x9cc47482a1006e 0x64414642f98532 0x206c15887d88323 0x7d45d582c2876b))) (q (q (w 0xa0c1488191023a 0x219c471833d076a 0x17f411f83b3105a 0xdc2f988e905f2) (w 0x16e431182990542 0x1f4416481ad034e 0x1b9c33181af15ba 0x646139862d0bf2)) (q (w 0x27ec139827d0b71 0x8fc11b8329070a 0x193c32f86930442 0xdc2f9862d0322) (w 0x1f441648c4b0532 0x17e433181af15ba 0xb4414c419184e6 0x8e23d8022846f)))) (q (q (q (w 0x2ed40d082111786 0x1b9c14c8191046e 0x3f44de419184e6 0x9fc11bc6630eae) (w 0x198c261844f00aa 0x194447282730dce 0x64401b85f3044a 0x198c2f9827e84fb)) (q (w 0x244460f8a8c85a3 0x113c55688bf097e 0xb44079823700aa 0x89432888e504fa) (w 0x17e401b85f30322 0x1f0a0c8c2730dce 0x9cc13ecb050c02 0xa640c882d1857a))) (q (q (w 0xbb42c2838685f3 0x240446f84ff0442 0xa3430a866f034a 0x28645ac87bb04ce) (w 0x17cc3e889ad160a 0xa842fc8273006e 0xa640c882bd056a 0x99c0d786148653)) (q (w 0x26b450c8b591682 0xad41508329076b 0xca614c8191057a 0xaf415a82a10769) (w 0x244214cc2990322 0x14442468b5b0b9e 0xbe419484db0532 0x23320c8c19104e6)))))) (q (q (q (q (q (w 0x1e43664299823a 0xa8410942f98c5a 0x15bc3cd8b41127e 0x28644f480870f76) (w 0x64401b870b135a 0x19b2194c273176a 0x28641338293171a 0x3cc5da870b135a)) (q (w 0xca40b88173023a 0x64403a8273006e 0x144c20384be8653 0x15bc06283c1121a) (w 0x84401140c58bf2 0x2f0c011cc2704a2 0x314164807d0c5a 0x64403a82730fba))) (q (q (w 0x334a062c3290342 0x94416482d30792 0x84636682f9010e 0x64419480c51282) (w 0x3141088b4d04e6 0x3160c882730652 0x9f2108c25104f9 0xca616982f9857a)) (q (w 0x1b9a1dac6e70422 0x15e428f43298652 0x193c3b08885122a 0x20c42b788511162) (w 0x180443a874100fa 0x1f940c88037042e 0x9cc06283b50afa 0x9cc06283288783)))) (q (q (q (w 0x206415a882e8653 0xe7c3f385b10df2 0x13bc19c853105da 0x245436585230a3e) (w 0x221432786510a06 0x131c1948235043e 0x20ec2b78aa310d6 0xf04431874b00fa)) (q (w 0x1f942be86e7076a 0x17e40c88075018a 0x38c01b82170be6 0x15e416240c584e6) (w 0x2454291851f05ae 0x131c442864f09a6 0x180443541919162 0x16f45e2432990a2))) (q (q (w 0x6445db8328876b 0x8d4062803710ca 0x85c071882f04e6 0x9665a682588783) (w 0xf0610b82730782 0x26b40c88bb71681 0x8d441783c104a2 0x3140718037042e)) (q (w 0x96416940e385a6 0x123454388cb0783 0x9cc42f82170922 0x962203c0e30fca) (w 0x1f9420382d31786 0x9cc10b80e310be 0x1fac2c48bc281c7 0x96410b83c084b3))))) (q (q (q (q (w 0x38c3ff82730afa 0x1f414c861081c7 0x1cdc11f879b0fee 0x200c40287f304b2) (w 0xa8413987ff0afa 0x2faa14cc0e3056a 0x1e6c3f585e508fe 0x16f446b43c184e6)) (q (w 0x1d1411f819110b6 0x85c42f88631026 0xad40628273006e 0x9f41e0829901c6) (w 0xf0607182bd04e6 0x164a168c2d101c5 0x216c0d781910b02 0x96442f88631026))) (q (q (w 0xad41508273006e 0xb441e0829901c6 0x16f446b825881c7 0xf04062821701c6) (w 0x13241da40e385a2 0x31410b82351096 0x64613980e31896 0x2b7442582130731)) (q (w 0xa8415884c915ca 0x144c3e4819105a6 0x10f422785c70b9e 0xdc30e84bf0982) (w 0x1b9c6258663018a 0x38c5da81a1015e 0xb1456e403784e6 0x198c06285fb0b7a)))) (q (q (q (w 0x20ac07185b90c46 0x2bc11f839904e6 0x104c373419184e6 0x2b72109c27301c6) (w 0x1542fd89390b7a 0x19cc164807d116e 0x84c26183a70533 0x198c06282b10322)) (q (w 0x2ed40d080af0dce 0x64601b827301c6 0x2bc33180c50531 0x8d401b8bb50342) (w 0x130c1d3819105a6 0x84c13980e30dce 0x9cc01b8bb50342 0x6845da403781c6))) (q (q (w 0x9cc0718bb4818b 0x18b40628bc30046 0x38c13986e7006e 0x20642fe881a8047) (w 0x185c1988a9c806f 0x12fc2618b2f11f6 0x38e2df844f177a 0x1374062847f0bd1)) (q (w 0x84e463819189be 0x108403e8c6b0d4d 0x10f41d382f70c5a 0x12fc26087c91786) (w 0x54155806684e7 0x47435880370c5e 0x4ec0a0869b0476 0x20ac4398625027e))))))) (q (q (q (q (q (q (w 0x25ac45389390fa6 0xb2417b807d1692 0x18b41d3890d0306 0x1e2c22a88cb1476) (w 0x120430b847d08f6 0x15411b827308da 0x198c3118add01c6 0x17cc5de81910426)) (q (w 0x19e1898023042e 0x38e03387671885 0xe9c3958b490ebd 0x1fac12c879b0ed2) (w 0x38c3b68975177a 0x1d9c3ac826300aa 0xa3a033c02300ce 0x2002071c2a304c2))) (q (q (w 0x95c6804191977a 0x15841298b6a846f 0x94e03385c28477 0x2cb2096c88f0259) (w 0x8c129823b0b8a 0x8c2a7827c8477 0x94e033823b0dce 0x1b9a0dac1b50f7d)) (q (w 0x9ce033823b05f2 0x67c029812d0e7d 0x11641a88acd015a 0x114413e820313c6) (w 0x94c2f7892d0422 0x9cc49f82d3046a 0x2ef45978329035e 0x1b9c2be82170b7e)))) (q (q (q (w 0x14e01180670476 0x1b8c30089511075 0x85c11a82510a6e 0x14c02a823b00ce) (w 0x85c4eb86fb05a6 0xaf401181a10dc2 0x2ef411d80670dce 0x19c11d827d0046)) (q (w 0x14e56d858e8047 0x24ac0ca821304f9 0x19e2f980230002 0x2ed2056c07b1915) (w 0x4126812d848a 0x84603385f30046 0x17cc0118a210001 0x2a9c2fe87d68427))) (q (q (w 0xec07680ef07ee 0x46420f83550072 0x1b9c21e8a870236 0x60c03380c50c46) (w 0xe635486190c56 0xe44888cc10985 0x198c0d2827f0cca 0x25c316878b0dce)) (q (w 0x19c2f980230002 0x8ac2b68a4c8073 0x3cc08680550072 0x24a40fa8c5d127a) (w 0x84c051809d033e 0x17cc0118001176a 0x2740cf896100ce 0x1b345da82130146))))) (q (q (q (q (w 0x17cc011800112ea 0x343201cc21100ce 0xb4c4cd803b8c66 0xe42b382111732) (w 0xe62f980230002 0x19c169803b02b5 0x8c0008567049a 0x271201dc3130be6)) (q (w 0x6ac0d981d50ca6 0x1d456e85b90592 0x9942b8856d0ae6 0xa3c115822904ba) (w 0x23a40d2818d0522 0x2a4408f8631059a 0xac43c58ac7006e 0x25d402981f51252))) (q (q (w 0x41698bb50542 0xe40ae85f30046 0xec31186630dce 0x401d812d00ce) (w 0xde03385f30046 0xdc16982051335 0x42b3824d1732 0x344a011c5f30046)) (q (w 0x8c0628bb5040a 0x28ca011c03700ce 0x1ec201bc7f7174a 0xa7201cc9a301ce) (w 0x2a2201dc023010e 0x1d52033c15d1252 0x16744f940c58312 0x202c399881881db)))) (q (q (q (w 0x22d2077c81b102e 0x8c2c641198046 0xd342d38c808237 0x99c10e8468825b) (w 0x56e01182cb09ca 0x5c40b9811d01e6 0x80439c821180ea 0xdc105820300fa)) (q (w 0x202a109c251111e 0x80c44782010422 0x94410980370416 0x84e01184b6806f) (w 0x161a11dc0230b15 0x8c25a42518046 0x976011863884a7 0x2b2a132c0231551))) (q (q (w 0x8c37442738046 0x2ee01180ba84fb 0x1c8a14cc0230c7d 0x8c561429d8046) (w 0xb1601185f6857b 0x2c92164c0231591 0x8c5be42cd8046 0xbe6011889285a3)) (q (w 0xc2a189c0231139 0x8c459430b8046 0xcc601188908653 0x13ea1a8c0230bc1) (w 0x8c20b43b58046 0xfde01188828783 0x1fb2203c02311f1 0x8c44a44138046)))))) (q (q (q (q (q (w 0x11a60118c28882f 0x103a23dc0230f55 0x8c01a440f8046 0x12460118628806b) (w 0x33ca25ac02311e1 0x8c27244b78046 0x566011815889cb 0xe2a202c0230809)) (q (w 0x8c3be438b8046 0x5ae011816a89f7 0xb1a1ecc02307b1 0x8c52f42c78046) (w 0x1446011864289ff 0x33722a7c02314b1 0x8c25945798046 0x15f60118b728967))) (q (q (w 0x2ea22bfc0231739 0x8c2ab45818046 0x7fe01181fe8aaf 0x1512287c0230a1d) (w 0x8c33d45458046 0x8e01186c68b0b 0x272a2c3c8e50539 0x6640cd824d16f6)) (q (w 0x15b409c813d1352 0x27445ff413983ce 0x1374530413d8ada 0x253409e86cf1396) (w 0x4e650081e70272 0xe209ec24d18e1 0x4e44d28ba30972 0xa0201cc14111a6)))) (q (q (q (w 0x7a457041398b0e 0x6662b68007013a 0x30da0f4c26704e5 0x20e42c3c2c5098e) (w 0x20522c4c061106e 0x8ea2c5c8170626 0x16363d3879d1132 0x1e8c3d28983162d)) (q (w 0x164e16886ea8b1f 0x1fca2cec0751369 0x16b640b8815179e 0x202a2dcc46d04c9) (w 0x170e40c880f124a 0x15e22e2c9250fed 0x61413245c784ce 0x11b422787590ff6))) (q (q (w 0x26dc40345cf887a 0x173e2e787768bc3 0x248a2f2c185136d 0xe9c2cf80a7198a) (w 0x10f449282f90fee 0x1ffc5ba80c70b9e 0x1fec01c87931512 0x1454402459f889e)) (q (w 0x2f22cfc5bf0b3e 0x9c415a8b150ab2 0x2dd42df8cc505e2 0x31c2cf85cf0ffe) (w 0x1d643fd81850bc2 0x31c3bb843d089e 0x15660e3838a85e3 0x2f1a2cfc9251009))))) (q (q (q (q (w 0x11842a68a4707c2 0xd0c444870511ee 0xedc3fb873705ba 0x65440289250cc2) (w 0x201c2368471074e 0x99417c86b3133a 0x1ff4168829d0bca 0x1fcc063843d0fea)) (q (w 0x113c3fd818505e2 0x1ffc5ba83550eee 0x173457342f18eb2 0x24943fb8bd71686) (w 0x11b406387ff0aee 0x2dc2238c2f1087a 0x654402454d947e 0x6143ac447188e2))) (q (q (w 0x11c63bb84710b9f 0x1ddc21e85cf04c9 0x2322238c471018e 0x1fec23f854d0ffe) (w 0x247a2f0c2f108e2 0x11c43fd85e108a6 0xbc43ff84e288e3 0x1fec2f2875885e3)) (q (w 0x201c3bb843d05e2 0x1fda178c0c708e2 0x2d44355811d195e 0x107c1f085690e6e) (w 0x1d6408c89330d52 0x115402a8a250926 0x1ffc5fb844f150e 0x124e3c982f1087a)))) (q (q (q (w 0xdbe175836f1611 0x102c37a80b900e1 0x5bc1b782e50892 0x120430e84c102e2) (w 0x124c17887ff0262 0x55406d80f080e3 0xacc1ff82f1026e 0x5fc2dc82f1161e)) (q (w 0x1c43fd843d0eb2 0xb4a05cc793018e 0x6143fd40db96ca 0x1ffc24b848d0eee) (w 0xafc5d282d281e3 0x61439b877706df 0x11c4465440b8312 0x12543bb81830e6e))) (q (q (w 0x1d64078840b0ff6 0x1fec2388ce881e3 0x1d643ff8777030a 0xafc1e7436f86de) (w 0x3c43ac81890ff6 0x12fa1e7c36f0e6e 0x1ddc0c387fb08e2 0x3c41b78737079e)) (q (w 0xdbe038891081e3 0xdbc1e7c5cf0ff5 0x2f0c3fd436f8eee 0x1ddc3ff8759030a) (w 0x1cdc0c187588817 0x102e3bb840b08e3 0x28ea1e7c3cf0eed 0x102c3ff836f07aa))))))))) (q (q (q (q (q (q (q (q (w 0xdbe3bb8471079e 0x335a1e7c071097d 0x2c9c35b84c305f6 0x1c450c820f0ffe) (w 0x210a107c0f106de 0x31c10788031806 0x82c2478235100e 0x1cdc0788a19041a)) (q (w 0x1c43ff836f1892 0x3c42f8880481e3 0x1c41b787ff097e 0x3c406d836e81e3) (w 0x1cdc5d280da81e3 0x1d6407887fb0312 0x12041e740f186de 0x12045dd84be8417))) (q (q (w 0x3cc34a81ce841b 0x1654289871e841f 0xf3e2ea833086df 0x21421eac07d07ed) (w 0x1e41fb440b95a6 0x159c0ee8d0c88e3 0x123e0ad816a891b 0x1d12249cc21101d)) (q (w 0x125642787670312 0x1e7203bc10d00ed 0x31dc63a449798ca 0x31dc3e144e38916) (w 0x23b2271c47f09c6 0x16565a285c91372 0x1d043b181830efd 0x122c23f84e3138e)))) (q (q (q (w 0x25bc0c38a0a89c7 0x69c11e8222830f 0x16e60af864b0c16 0x15bc29985871001) (w 0x235456788030cfe 0x2a5c07289228b9f 0xb7c2e785e18ffe 0x122407b88070fb6)) (q (w 0x178207bc34305e2 0x12241a183bd159e 0xef62b282f105be 0x2c3a2e7c7ff16e9) (w 0x147433f85d5186a 0x173c5b48339076a 0xaf4236899d122a 0x20045238265053a))) (q (q (w 0x1fec178843d01e2 0x2d0c401856500e2 0x20122e7c7ff077a 0xbe22eac4c90bc6) (w 0x17542e785e1874e 0x3c440283bd1686 0x1c43fd843d0ffe 0x3c42f043bd842e)) (q (w 0x173e03887fb087a 0x173c04a8b8f1245 0x4b417c83b90e6e 0xbc43ff82eb07fe) (w 0x1c43fd826508da 0xddc03080f1087a 0x14740ea833e812b 0x2544008a470b0e))))) (q (q (q (q (w 0xbac1ff8b0f0fe6 0x2d0c401853305e2 0xaf448a846d0ffe 0x11bc1db86370836) (w 0x3c417c826506ba 0x1fec1bb8061087a 0x2563fa87fd00e2 0x291c2c38b190a39)) (q (w 0x14cc40180611002 0x27bc31b88050836 0x1ff4170831b07be 0x200c3fb85d30fea) (w 0x29e431b412d8992 0x2a417a82fd0f26 0x1b245238b0309d2 0x1fcc4cb85030a1a))) (q (q (w 0xef458785650fb6 0xbac04a83ff100a 0x1ff43fb8b43025a 0x173c17887f50f5e) (w 0x1b2c17c835d08da 0x24cc15e8915053a 0x1d645ba80550232 0x99423785d30ffe)) (q (w 0x3c421e80710ff6 0x73c098803e812b 0xbc43ff8801080a 0x19e201fc43d00aa) (w 0xbac1ff803f04ae 0x20143ff8b750b9e 0x2541d88737075e 0x1fec21e80f105f2)))) (q (q (q (w 0x158c5bc403f80e2 0xf845c281ce825b 0x4b440086e5080a 0x201439b803f0666) (w 0xbc404a83af0762 0xbe4132846d0b9e 0x1c43fd843d01e2 0x2dd402a829d0d4a)) (q (w 0xf8c356403f8ffe 0x2efc3fa87fd0dca 0xeb440284090992 0x52421e8377075e) (w 0xd7403887fb05e2 0x201c3ff8b7500aa 0x4b601f8206812b 0x2d0c26483df16b5))) (q (q (w 0x201c3ff846d025a 0x1a9401f80950fee 0x1fec13282f9053a 0x4b6078843d00e2) (w 0x2543fb87ff1685 0xbe414e86a5007e 0x10f403887fb04ca 0xff4185409581e2)) (q (w 0x291c356820787c6 0x1fd43fe83b7012a 0x9941ae82f10292 0x1fec21e80f105f2) (w 0x1ffc5ba805500e2 0x33d204ac12d007e 0x291c10386ad0646 0x200404a88050812)))))) (q (q (q (q (q (w 0x15401f8807025a 0x1ffc3fa87fd16ea 0x9941ae82f10292 0x1fec21e80f105f2) (w 0xfe14e86cb00e2 0x175404ac24f06d9 0x201417c83b10e6e 0x1c43fd80f1124a)) (q (w 0xfa096c03f087a 0x1c422b403f818e 0x81e01f82e505be 0x131c096806b0fed) (w 0xfc1728803148e 0x191c0da406b898a 0xfcc2d484c500d6 0x1fd43fe86ad07fa))) (q (q (w 0xbc424c83550292 0x201c10385bf007e 0x10f403887fb04ca 0x1ae14e899d01e2) (w 0x20143fb85650559 0xe9c03583b7075a 0x1fec078843d05f2 0xbc4403849900e2)) (q (w 0x2862035c993007e 0x1fec1d7880512be 0xfc178849900e2 0x12642e682b8825b) (w 0xfc178880700d6 0xfc07b85c480d7 0xbe41d3806b0ba6 0x1c43fd843d01e2)))) (q (q (q (w 0x1a5c2ea8a4681ef 0x3dc402803f098a 0x175456a88008293 0xa744ce86cb1006) (w 0x1b4c0a482bd122a 0xeb416e869f0cfa 0x1f6c07b83bd0fee 0x99423787fd05f2)) (q (w 0x1c43fd80f1087a 0x1fd401f835500d6 0xd1c2a483748293 0xec439b806f0292) (w 0x3dc40283bd0fee 0x99417c846d074e 0x1fec17880f1087a 0x1ac3ed803f00e2))) (q (q (w 0x264c61e872080d7 0x2222035c2f100d6 0x25439b40f78686 0x1fdc1d783b1100a) (w 0x4cc09a8922812b 0xe9c64680948293 0x183c2598806812b 0x3d43fb8081025a)) (q (w 0x59c0b28015014e 0x1ebc3fe811d0292 0x1ac01f82f10fea 0xbe410387590f26) (w 0x1c43fd843d01e2 0x46449980bb0d66 0x9c060412d818e 0x93c10c81f3045a))))) (q (q (q (q (w 0x1bc04985670d2e 0x16044928737100a 0xb7c00380a70fee 0xbe41d3875905ca) (w 0x6f40a6402781e2 0x1fda037c697049e 0x1bc402892501ee 0x2f2c1ce406f81e2)) (q (w 0xec43fb85730686 0x4b4013806f0e6e 0xbe41d3809513ae 0x3c421e82070912) (w 0xfc03887fb05e2 0x9e05c80c700d6 0x248a037c06b0412 0xbc40378881139e))) (q (q (w 0x1c422b806b004e 0x9e01f82e505be 0xfe14d80d902a9 0x3c43fb859f0ff5) (w 0x1be07e89f680d7 0xa72049c7fb101e 0x6dc1194095933a 0x1c6c2e140a78146)) (q (w 0x33e408c40b9901e 0x31e68789a28183 0x282206cc5f50001 0x93433c40f78276) (w 0x297449882bc825b 0x110c2028b408293 0x6845b3884f0b7a 0x17e445c414d8ece)))) (q (q (q (w 0xabc027858682ab 0x24540a485331566 0x218a027c4c7057a 0x1b3c42f804f0ff2) (w 0x9fc0d781ab0002 0xa64139866704be 0x12043c181e91026 0x2d0426e84cf09b2)) (q (w 0x13e23681a10fb2 0x2cf41d3849505f1 0x213c26e84db0b36 0x99c57a881282cb) (w 0x13c24d827304b6 0x16f42fc82e905ce 0x29da027c76701fa 0x218c42f82bd098e))) (q (q (w 0x110c41a81650696 0x17e4208884f029a 0x6843ec85bd1682 0x2dc425f83390ece) (w 0xba43b380fd009e 0x16fc02a804f8822 0x26544c0414d8ffe 0x33ac0a641658342)) (q (w 0x12ec56c414d82ca 0x131c28e833908c2 0xf84431885f0a66 0x20d420f8155166a) (w 0xaf420286a5122a 0x3f467587d9053a 0x5940a6843d0ece 0x16fc5a080550ffe))))))) (q (q (q (q (q (q (w 0x68417184d90b7a 0x31d20a6c5f905ce 0x17ac15f884f0342 0x5560a684dd09be) (w 0x20d41a888d30001 0x218c2948a9510be 0xa343d08cc3038e 0x186c08e811f074e)) (q (w 0xa6423483310d66 0x213c2fc84d905a2 0x247423682a1029a 0x137c2f582bf0f06) (w 0x1ffc133815509ba 0x5560d0870b1026 0x13a0dac5330b0d 0x16fc49d87ff08ae))) (q (q (w 0xba40d082e302aa 0xd4c5a3404f829a 0x1fa424d86cf0aba 0x1ffc52a82cb187a) (w 0xb9c0d084d90e16 0x204c0a684dd05d2 0x13c03083770082 0xba42278a9c809f)) (q (w 0x32da0a6c04f09b6 0x15944624155809e 0x17ea0dbc4dd09b6 0xd440004207809e) (w 0x13645fe857310be 0x99c0d0898109ba 0x2a5210cc8130ffe 0x11b42b3886309c6)))) (q (q (q (w 0x218c2e58b40845b 0x217c5968b2b0a5a 0x20d4116800106a2 0xa340e385fb0432) (w 0xb14359861b11be 0x99c16882a10532 0x137426c893f123a 0x260440987ff009e)) (q (w 0x93e0d0893b0e16 0x116424f843d062d 0x2cb45cf852d10c6 0x8b4000835110be) (w 0x71c2fd8219106a 0xa64359861b051a 0x137417184d905a2 0x1ffc1338981009e))) (q (q (w 0xa840d0870b1026 0x93c48e893f08da 0x99421e8c1e8433 0xf43d0422d809e) (w 0x1d9c63a817f0566 0x4dc01f403d8342 0x11b423b87830566 0x8643ec803d045a)) (q (w 0x21da01ec9950342 0x308c000803f8ae6 0x294402784a1098e 0x86440987d9181a) (w 0x68401e898110c6 0x12a40278b66845b 0xab65e087a0849f 0x25fc07983bb18ea))))) (q (q (q (q (w 0x20d460f843d13ee 0x2374333824f045a 0x1ffc02781190532 0x6844c0881310c6) (w 0x3cc156422d807a 0x2494139817f18ea 0x99c0d0898110c6 0x1d9c01e88130ffe)) (q (w 0xf60278c1f087a 0x13c01e8b2f1069 0xf6a01ec22d10be 0xb8c2cd8b9904ae) (w 0x12a426e84db05ce 0x8d41fb422d807a 0x1d141ed807d0b4a 0x137426d82e705c6))) (q (q (w 0x158c5a084a90ffe 0x8b42b387e90342 0x204a127c03d06ee 0x176c16987830566) (w 0x13c60f843d0bca 0x199c1278257035e 0x2d0410c87d90532 0x1fa416581a10ac6)) (q (w 0xf41bb822d0ace 0x2a0210cc7670ffe 0x86441a803d009e 0x86611f8470807b) (w 0x52415087c70179 0x8644b78b4f08da 0xa642a286671026 0x81c2b78b41035e)))) (q (q (q (w 0x1f1426781a1042e 0x218c0b287ff104a 0x6dc2e98b3510be 0x1364173803d109e) (w 0x2f44aa8000817b 0x2f1205ec165009e 0x13c26d84d90ade 0x68405e89e8836f)) (q (w 0x13642ef8be4817b 0x684385804f09ba 0x2f46758866840f 0x5ca05ec03d109e) (w 0x1ffc05482199996 0x199c0d0870b1026 0x8b60b280bd0532 0x74410884911681))) (q (q (w 0x217c1168001036e 0x68438582071026 0x2f605e81650ffe 0x53449d801d0ecd) (w 0xa645a08667035e 0x1ffc0d08217036e 0x2f401e884f02ca 0x40278954803b)) (q (w 0x24ea00ec165003a 0x68413f815501fa 0xf442781650ffe 0xa6433380bd8ece) (w 0x59400087ff035e 0x69427e8420829b 0x2f449d843d01fa 0x13640aa8c1f0ece)))))) (q (q (q (q (q (w 0x1ffc02784db0342 0x199c352803d109e 0x2f60b28299053a 0x213a0a6c14d10b6) (w 0x14520aac03d02aa 0x2fba0dbc14d009e 0x10843d0820781e6 0x25bc261843d04fa)) (q (w 0x1ffc0db88631916 0xbdc14e86a5029a 0x2f45a088a7074e 0x237c41a81a11276) (w 0xf44278165058a 0x1012116c01d02aa 0x5cc26180f3087a 0xb9c1718a4f07ba))) (q (q (w 0x20d401e884f02ca 0x2d040aa893b003a 0x1d40db81a1017a 0x5044094165845a) (w 0x1ffc5e9811d08d2 0x5340b28c250542 0x9f421e853e829b 0xbdc0b2814d13d2)) (q (w 0x55449d80bd1682 0xf4427801d106a 0x684174804f0ffe 0x3cc55a8a38803b) (w 0x1244491403d80ea 0x1bc404f802900ea 0x2d041c686de809f 0x1bec36081d1009e)))) (q (q (q (w 0x67c0cd829f135a 0x1bc439a8391032e 0x38401480a9013e 0xe7a027c01d08b2) (w 0x97205ec08f1156 0x243c25e414d80f2 0x2f600e80bc82ab 0xddc0308b5f0599)) (q (w 0x68613889c282cb 0x6de3d28c7b0e91 0x1bfa116c4030e4d 0x1d6a127c8550dfa) (w 0x1632156c79502fe 0x6e455542af9516 0x7241a78a8313ae 0x7448c8b4b0ad6))) (q (q (w 0x65c0cd852e8373 0x2d2c1a580290372 0x10b421780e10ad6 0x2e8c07541b98226) (w 0x248c34284c70b5e 0xa401e86c1032e 0xcc201ec0e107c2 0x4127816508da)) (q (w 0x712075c37700c2 0x46c26381af0a06 0x1e9c08dca8b0f46 0x128c0db80eb0f26) (w 0x32941d388ab0002 0x24cc4ce803d073e 0x1cd41c68119053a 0xf84079837700c2))))) (q (q (q (q (w 0x6e4264842f084e 0x44c21683eb122e 0x226408d40eb803a 0x1e4c3d2879d0f4e) (w 0x199c0d7827e8237 0x6040a641658532 0x9720a6c74710a2 0x59407881b792ba)) (q (w 0x4032811b029a 0x3ac00380bd0f7a 0x3cc1bb8061122e 0x10b4217842707c2) (w 0x6e408984c907d6 0x128c0db4065803a 0x3cc000814d02ca 0x9d4067826c81d7))) (q (q (w 0xc2c2d78ab1008a 0x291c00a825d059a 0x1fd449180f11006 0x245414e899d0f5e) (w 0xfc07540cf857a 0x1cd41c6837700c2 0x6e42648065069a 0x2ac42e3403f8226)) (q (w 0x1b0434288ef098e 0x140c4fb85ac81d7 0x40758025066e 0xf41d185730342) (w 0x199c365899d122a 0xa7415e80cf1266 0xfc45581190532 0xf84079837700c2)))) (q (q (q (w 0xce4216842701c2 0xfac1a182eb08be 0x1941a68735071a 0x7408981b90992) (w 0x71c5d18794807b 0x24542d7852304ce 0xa7415e8983133a 0xf43c987a50f46)) (q (w 0x117c1a68735071a 0x18426480650672 0x44c07083e106ee 0x2aac5fa403d8372) (w 0x13842178735130a 0x15bc216842701a6 0xa741338aec807f 0x1b0434288ef098e))) (q (q (w 0x1d242a2874c80cb 0x1ce439d87430e62 0x5e410686bc819f 0x26c406801304ba) (w 0xddc03080750052 0xf408980e101e6 0x33241d140d3803a 0x44c216857301a6)) (q (w 0x552069c01d007a 0x3ae00e83eb121a 0x3ac0148c450155 0x44c216842701a6) (w 0x1c088403d807a 0x332201ec0e1007a 0x7463740ab803a 0xfbc170822c81a7)))))))) (q (q (q (q (q (q (w 0x29422f817081d7 0x44e01e80e1022a 0x154449189c300c9 0xd3422f803f0c26) (w 0xf841bb806107d6 0x44c01e810f01c2 0x8fc569403f8696 0x1d04428880f10aa)) (q (w 0xcc432b87fb10a6 0x5c401e41138532 0xfc01e8467009e 0x3dc2e386c0809f) (w 0x408e80e11246 0x4fc537837700c2 0x5b401f8b4b0282 0x3aa08ac03d009e))) (q (q (w 0x464354841f087a 0x15bc08a810f00aa 0x1841d28ca90bf2 0x3841f080f306ee) (w 0x13c01e816d007e 0x10b40608054807b 0xddc030803d05da 0x2a8a01ec3e101e6)) (q (w 0x6bc189403f8772 0x248c34286c1009f 0x45602d8c9881d7 0xbaa08dc01d1615) (w 0x74451414d803a 0x59600e88f482ab 0x292a0b6c01d1259 0x744864179803a)))) (q (q (q (w 0x6de00e8a7e8343 0x420dcc01d150d 0x740074011803a 0x71600e8b5c801f) (w 0x21ea106c01d16e9 0x742d3422d803a 0x93e00e842a847f 0xe52136c01d0a25)) (q (w 0x741cb4275803a 0xb7e00e8a3c8573 0x19ca171c01d0e21 0x7450242e7803a) (w 0x2e00e800a85d3 0x2fca175c01d1335 0x7421d42f5803a 0xcce00e88408647))) (q (q (w 0x328a19bc01d122d 0x740ef4343803a 0xd1e00e8a1c83bf 0x12b21a7c01d0c2d) (w 0x7436b4353803a 0xdd600e8ce886db 0x29821c6c01d1755 0x746894395803a)) (q (w 0xeee00e88aa872f 0x15a20e4c01d0391 0x7460043bd803a 0xfbe00e879a87b7) (w 0x2c421f9c01d0995 0x7454b43ff803a 0xc1e00e83068807 0x2422192c01d0649))))) (q (q (q (q (w 0x746194409803a 0x109e00e86fa8837 0x2d0a215c01d1885 0x7429e442d803a) (w 0x10ee00e8bc2885f 0x28ea12cc01d04b1 0x7453d4457803a 0x7600e836e88b3)) (q (w 0x171a1b7c26706a1 0x195c11080750f9a 0x93400081d10532 0x1fec0208853046a) (w 0xa8c1534221901e 0x48c09083510c06 0x69c0d685c704ce 0xa8408e857c8243))) (q (q (w 0xb4c150836e8247 0x1fec02088530002 0x159c64382ea8547 0x1041e98298854f) (w 0x25cc42b82ab0ff6 0x26cc518436f8546 0x7cc5ef87b500b2 0xdbc14e88e518a2)) (q (w 0x1dfc2b387fb0082 0x88440782a3054e 0x1d8c049805483e7 0x27405188ed1372) (w 0x203c020829d11ca 0x203c10c87fa8443 0x203c020829d11ca 0x23b210cc1410442)))) (q (q (q (w 0x234c04e80a3149a 0x1040f4409d8432 0x86404e817083d3 0xac42a1880e813b) (w 0x91449482d30efe 0x215c3fd87630f86 0x1f0a04ec09d0f3a 0x27a204ec09d1256)) (q (w 0x8663ca8a2b134e 0x30aa110c4250631 0xbaa151c81f0212 0xf434a42a79252) (w 0x2b7c1c44117822e 0x4641c58699038e 0xc6616d82d705aa 0x25416c82db146d))) (q (q (w 0x20a21e9c04106df 0x165c4f2446f977a 0xdbc40481e70d9e 0x11c63ea89d70ac2) (w 0xaa244c36f1011 0x275c36785150b32 0xae3ea84710912 0x6bc277889b0589)) (q (w 0xb6c16a802b0fbe 0x1f7a015c7d5104e 0x1041658809072a 0x10418c402b8056) (w 0x20a4126813d1012 0x26ea18cc5670056 0x13a428e85030a62 0xa7416286cb14a2)))))) (q (q (q (q (q (w 0xb542b3831900c2 0xac41482db05ae 0x13a18cc7d5104e 0x20a418c87df0596) (w 0xb543ea88270056 0xb6c16a88da8057 0x2acc2378826809f 0xb143658a51009e)) (q (w 0xb2c16d82d7053a 0x1b84416802b1056 0xb2c1b7404f8fbe 0x13e02788090fbe) (w 0x20a42a985190715 0x9e461585bf165e 0x13bc2d7850704be 0x1b2c4ce8a5109d2))) (q (q (w 0xa0c14e82c50d4a 0x208c16d82d705aa 0x13c10b82d90006 0xddc030802b1056) (w 0x209c1bb80610912 0x30ac10387968007 0x2022103c04f0546 0x22bc2a942cb87a6)) (q (w 0xe040d280750af6 0x294427484ef0712 0xa7416286cb11be 0x13c16d82d705aa) (w 0x2074015882b104e 0xb2c4ca82cb0006 0x1044ca88088007 0x19d21b7c1190633)))) (q (q (q (w 0x79c3ba8641028a 0x20b415b800e87a7 0x29443208ab30cea 0x20a41c582c5038e) (w 0x20ac16d82d707a6 0x13c00183190056 0x96c04a85ae801f 0xc6416c82db001e)) (q (w 0x3cc5f1400f8596 0x13c1518c2b0f2e 0x1e5a04ac36f0d52 0x1d7445280751182) (w 0x113c2258a031042 0x170408b830d08b2 0x15c4270800f012a 0xdbc499804f0006))) (q (q (w 0x1cec3518206801f 0x3c40e83810766 0xac41582d705aa 0x1aa434c804f0006) (w 0x23da001c7f506de 0x3a2007c117045a 0x29ca015c00301ea 0x26642d7404f848e)) (q (w 0xc4446a409589d2 0x3a62b58b350696 0x3d61f588fb08c9 0x504087809102e9) (w 0x119c07281468123 0x5d619a8072828f 0xcca103c5bf0645 0x9f402a422d840a))))) (q (q (q (w 0x6da123c2ed061a 0x6cc13f42a39532 0x11fc32642b7820a 0xb565c389928597) (w 0x261c07b8a1f0451 0xb4c1028a4d189e 0x1841bb82d51302 0x1065fb80411326)) (q (w 0x2edc16a81e11301 0x26544c980410ada 0x64c4b687ca8083 0x311c4224061831a) (w 0xb5602081188453 0x2ea14cc0410531 0x110c10940bb8082 0xb6602082f885af))) (w 0xe2430383ad16dd 0x97434c8105070a 0xb6e02080030232 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(1,67),(2,14794586003383372562438),(4,8781686103217980727441),(5,1409159),(7,1040453024387555530),(8,1409171),(9,657604719695413264),(14,15101190301),(16,59485062437019639940397353020015870024),(17,460560848034067975046206578710),(19,1777718),(21,15089589791725851959306),(26,61056435924611024069853206),(27,927838841627598863),(28,118210050777247),(29,2914864812663677116442),(30,14161666199),(31,72544035116045354106413073),(32,63),(39,6457139642003507781767),(40,123159730987032),(41,123698749366295),(42,1753174),(47,13624631435),(48,1612415116274950179),(50,4746653355892999837050311570604087),(51,1008902535408525343),(52,1666466559482978354),(53,8855446074952719515702),(55,1396163717200535577),(56,15101272118),(57,62871669594184056575180936),(59,8265109706363072757856),(70,203423811911730),(72,968376734893351047),(73,11437990234277477539865),(74,7505377983709173423876106913333298),(78,128657894269024),(83,8781690606818346393735),(85,1013428127820030159),(86,100949475365900790123454481),(88,135801431384118),(90,41875550106091177529371455989481717774),(91,103366643630226),(92,594278926599015258515032195104),(93,413),(94,7822351843439678726283),(95,8154397743114857177230),(96,391858252256100374),(98,5387070839945555091473),(99,1053955574516105354),(103,623992508823116458361897607184),(104,2028471242300489109506482273075206),(105,129206509060238),(106,2089335797133173826439968242941962),(108,1425454),(109,11812446262),(110,129206509035667),(113,1414162722144362522),(114,14765605011),(116,9298240006267967496327),(117,579425457007256649774079131695),(118,9298244511517399384240),(119,5111761502068839273103695125364784),(120,442401),(122,9076834030391190470810),(123,837756952268292154),(133,118477903405421912725274630),(137,326709956828486495911969796110668605546528),(138,1071968323556991115),(139,127008090284239),(140,3506238),(141,123709487816849),(144,2170465435548038798583235468345373),(145,851265548905308207),(148,163425615864559321056148537350),(150,132506654998703),(156,279253416822489110),(158,16174768303),(163,8117477221822117413002),(164,4612194984015327379516),(166,14228750536),(167,1085463728873414798),(169,6125881982250684735367682497757198),(170,119311240405195),(171,6936691930377542058123),(172,1193225992035504769351963476334033625973735442),(173,2176963524517500731407),(177,123314123386405015691821122),(178,139103322177743),(179,10551816850933027127310),(180,10551816850933027094542),(181,247715023680618510),(182,16980353224),(186,537328848719651891393542078602),(187,837701418742964253),(188,9335165008616386314379),(195,774704907479162913),(197,80273610948643),(200,15771418678),(202,2072817),(203,94018043199622),(204,1058472368014614667),(205,124804368777350),(206,14905419600110310195234),(207,95117554827398),(208,123709286916303),(209,194620672491619),(218,4612194984016065577002),(219,123709622509772),(220,15101272268),(221,1008893188419747873),(222,15436406918),(224,1612416766616059942),(226,1135039612752470232),(228,129207784562827),(231,14362591255),(235,163425616307353245215308726278),(236,10994736874783114616842),(237,14905446625006609326090),(239,130853628919947),(240,8781708651453828423853),(244,3959873558),(245,129205166923915),(246,851282595832750239),(247,1053944579064430763),(248,1053937981860438154),(249,8892384608998594437216),(255,1382794583201389943367179211998806058018848802),(256,12617998506),(259,995413729243398294),(260,118209245339783),(261,15100780598),(262,14564384972),(263,1040450275071213591),(264,716104780036300815),(265,1585320401054597152),(266,1067467472507117710),(268,96217871106078),(272,1035947225468428422),(275,1108004270018519175),(276,1035951073959657561),(278,1548459),(283,132506990534801),(285,1657386792527724592),(287,14832697501),(291,8523328116583991533599),(295,15101272266),(296,1657386792527921232),(297,1585320401323032608),(300,16980385937),(302,279240771163570190),(305,15101255704),(306,436899747295903776),(310,123709622460623),(311,1523891),(312,1466514),(313,34088551858198),(314,114912522731674),(318,396364600662482975),(323,11585037196439035723823),(326,1414163272303001642),(327,1414163272303001626),(328,1414163272302936090),(329,1414162721943142426),(331,14362001441),(332,432),(334,3440702),(337,1013430877001801873),(339,130853696299165),(342,837756398619541537),(343,911196412728069753011326803998),(347,11437445230550092865543),(348,1071970524324905102),(350,3407934),(352,9335043388333347782801),(354,3473470),(355,623984045235574534627597467680),(356,32438948806682),(357,16980386007),(358,279240771163602966),(359,10551893420373096783894),(360,3383355),(362,428),(363,12986944724889504055321),(364,53332220182560),(365,1137470048974230552620429335710878773922611210),(366,14794739153262386675778),(367,139102315430088),(369,139102315413658),(371,123709890896079),(372,132505379938511),(373,130853696299180),(375,31737512876698645807292456),(376,14563901494),(378,130853763408014),(380,436897547735777312),(381,138554975592649),(383,12027664488512367419398),(384,34155991763778151360233489),(385,12027736550504451858438),(387,8781690627161794420878),(389,63778251751486),(393,481941789675601958),(394,609138438938087858917432672390),(395,74357424381469331744735432),(402,8781663610511900139662),(403,1053959974374555783),(404,13577312602188029493265),(405,74357940953354340486758606),(408,436899746759032864),(409,1409195),(411,1085484072322023622),(415,1486230763086635018),(416,1486246156249423882),(417,9335020891779043483802),(418,16443515100),(419,1139534415615697111),(423,15101305032),(424,481918149437308975),(425,16174686379),(427,1630361895557537869),(432,1630361895557636173),(433,579418205555438929239906271368),(434,76171403510284425776144534),(435,15101190345),(436,37783101264010418793480221),(437,72543851184606650820051088),(438,130853629165710),(440,9335151511563211866284),(442,139103322177681),(444,4612122911575868964893),(448,1504246261309063238),(449,12322785372643846045710),(450,1504246261309063182),(451,1504246261309030414),(453,481939041164967978),(454,15100780698),(455,8781708649253664145547),(456,98416425255046),(457,76171403514796272009248968),(458,132506923262127),(459,1540267),(460,8855274904080005603375),(469,13355924648406880313355),(474,481941789944037418),(477,116562259992721),(478,123708481183889),(479,71939720181062681064857742),(480,279249568330498086),(481,8781587041620981964945),(482,247614002861602096447494873094),(486,454664767097230715507521634357596830031889),(487,37783248892016100811194400),(490,3800385093794521276433),(491,4612194957624229470234),(492,396364600662540310),(493,1409191),(495,127008761307337),(498,927820691699654671),(500,1522263958689046546),(503,16980385999),(505,8781717648759559110798),(507,463901001410535438),(509,16980517089),(511,15101026461),(513,113812876533899),(514,3800425643785434152982),(515,355810211233259542),(516,1139543212648005808),(517,6125857220424669676987534625079343),(518,8855274878243026100282),(519,510087517066062468189822115862),(521,32989308600346),(523,3948067150369521066031),(524,16174645294),(525,12684861587),(526,12618036865563303231567),(527,1540279456911474710),(528,1540279456911376406),(529,1540278906820018198),(531,1058470171139063982),(532,1013431426690506952),(533,1974497),(534,129207180583116),(535,132506252402892),(536,135803041931410),(541,15101296785),(555,15101198540),(564,32989308706842),(573,14020088505352482938909),(582,8892366574258448883885),(583,2176963524517836308502),(584,463901001343385614),(585,1008908580776525857),(587,1008893188418838558),(590,6774785364839402055363476773617711),(593,123155906691105),(594,67962582269071984779177599206112215050),(595,114861530230040104836759632),(597,1892559),(599,15200680128819680215120),(600,12987070831177098764368),(601,8276094665860160089353458796740640),(602,72544035390781975953793066),(603,91282533493061170858680334),(604,102816082509963),(612,1917155),(614,10551929453568162258970),(616,777497073694557694128294322202),(625,16980353057),(626,32439284351002),(630,1612398074985766950),(633,8892267506061763010702),(636,609138438975003871660595617998),(637,46547223119878123004624918),(639,67706708483575405571686432),(640,11745353867),(644,1085491219147604110),(645,1621357445551554600),(647,20771357899574858552920570202153041951),(648,63777177845810),(650,16510754991),(653,139104060407965),(658,123323641973908741550309414),(667,1080987069696835665),(672,16174776465),(674,2535566149850446600698311590821919),(677,1085496717980573866),(678,120960843432138),(679,34155954825249060804501518),(680,7637740263871517638790),(682,1139543212648317098),(683,39548752128338627975495947910195175446),(684,770174366729715774),(685,1080994218401956012),(687,76171182144862937689718954),(700,481917599077490714),(702,481918149437284378),(703,594280737404732086851956359200),(704,3579064710501731868689),(706,8117089844077798023210),(707,486447590540820522),(708,8634112167667311427626),(709,70730646787437730873163814),(710,911196412728069753011326812190),(711,896339319089276676858792239134),(712,86441775126610894857117713),(713,3022907),(714,1008924524702474336),(718,1071970524055871503),(721,1076479072627376278),(726,108207494967665983062753327),(729,72846451619420630209118346),(731,1675407238955171892),(732,225993552141094287100217290550463293313346611754229770),(733,16913440979),(737,594278926303777227467062198304),(739,481917599413035034),(740,10671497355),(747,13651153624428450390066),(748,1053955575053140115),(749,170428262178854),(750,238048227287078),(751,16510705839),(753,132506655146158),(754,4612122915973915451417),(755,129206509445262),(769,14351864145614343323654),(770,71939572733228475556675718),(771,14499438098204019736582),(772,14647012050793696149510),(773,14315123789751604543522),(774,14942159955973048975366),(775,15089733908562725388294),(781,3547451),(782,15101296841),(786,7896134300739109601424),(787,14499591230488700059682),(789,3514649),(795,14315123807345938333762),(797,14647165183078376472610),(798,14499591248083033849922),(802,108207937752590639482585126),(805,117570471175457090184601610),(806,15101296855),(811,3547439),(814,16980386000),(816,12987016787981636993041),(819,3547447),(820,113810125013131),(821,1035941169227751463),(827,113810125013137),(830,122408351372412926619615298),(831,1053944571010342955),(832,711649014735487006),(833,15052993570294320398402),(834,1035908187906162790),(836,15052930516600733884422),(837,1085498366912733360),(840,3383631),(843,132506923581645),(844,3514703),(846,3187027),(849,15503909039),(850,3449175),(852,3514711),(856,1080944184179867760),(858,37782916796570231252451357),(860,1008893738108371040),(861,16174686254),(864,1053922586415644778),(869,3449191),(874,1837530227665338408),(876,12618009843414642122777),(877,139101778206877),(878,1080987620057137296),(879,117661301424274),(880,2072763),(881,594280740356679555341418758231),(886,117661301694603),(887,927828388281180175),(889,13577312604388663763017),(891,1053965472469172313),(894,1035951066040360999),(896,11585118260682304167978),(899,9335151511563212128465),(900,86867257516055),(902,1040449725315760270),(903,15101198429),(906,1062978719843696715),(907,4612208498113751007292),(908,963883576465236046),(909,963872581348958266),(910,1582191371073917348503010435743750),(914,747788327911271366909235642399),(915,9076897094531009937608),(916,1058470170803527855),(918,86871888756769),(921,37783101309056311812931632),(944,1053968771675086944),(953,932356183070220359),(954,1058448728716075162),(957,8855491084563197567006),(967,4612194984014522073136),(968,1071952929722867854),(982,9298240006267967553743),(984,102816283967647),(987,8781686130709462900941),(989,13825835086),(990,932356186829086859),(993,15033794656),(1002,1974503),(1006,16980385965),(1008,9298240005718076661856),(1009,129206643695786),(1015,5866744739803985289270),(1016,123615100291544634567647238),(1055,12322933991431280402446),(1083,1949911),(1084,12322934001327489499206),(1086,1071970524325290126),(1087,11142342353119804121105),(1091,76171219038350535755956427),(1093,711647911263723535),(1094,126454374473830),(1095,927828394320977935),(1099,8855473062466563088465),(1100,8855148803293056737310),(1101,3481959),(1103,129207381934287),(1104,1053968769124950074),(1107,12322888959833724805134),(1108,4612194984016132833342),(1110,3547423),(1117,11142315338119512449038),(1118,747772005199160331514836926478),(1120,10551974489564368805902),(1121,16980287676),(1125,123709555286161),(1127,132506856513710),(1128,1612347497450889254),(1129,113811198828698),(1130,129206576603271),(1132,968370137823658119),(1133,13208332681418425950255),(1134,3514721),(1135,3481935),(1138,3449143),(1139,111061009932371),(1141,113811198828691),(1142,1008886590141939808),(1143,837749804301860922),(1145,2023651),(1150,16980345005),(1151,139102114128026),(1152,3481903),(1153,7600896314770914394139),(1154,8855274911783164182555),(1155,12987070831177165439005),(1157,87421241376814),(1161,8855364983771751915550),(1162,3416427),(1164,129206576603334),(1165,1008909682369347617),(1168,1292580927314640918),(1169,80273610948662),(1170,4169401058206027333664),(1171,309519165923789306371334471709),(1173,16979976365),(1175,123314123386407213708361757),(1177,3514655),(1178,1396148323769171990),(1179,932341340804694166),(1185,120960171851915),(1186,8633792379110902775914),(1188,12322934001327489499150),(1189,139100771729562),(1190,139100771664026),(1191,13577312604388730871887),(1193,788217356300238987),(1194,16510476463),(1196,648548036309671951),(1197,76473450479738993033724076),(1198,783705503623798799),(1201,139103322128538),(1202,76171182144862937690120394),(1203,1085496717980688557),(1204,12987016787981905428497),(1207,11543904272),(1209,16980517037),(1211,76171403514796272344826056),(1212,2170465435547780508135207559380998),(1213,128657626120331),(1214,10551803340134145040398),(1215,12987016787981637378080),(1217,1053929181136314398),(1220,96217938968711),(1221,8781686103768810471583),(1222,8486340030308973068315),(1223,103914453311518),(1224,12550750365),(1230,3449203),(1231,129206710821018),(1232,1085498363892047977),(1233,1053957775351300234),(1237,55497419007051623021921723318199173186),(1238,12483657786),(1239,842266599343997074),(1240,129207717511373),(1244,14429708435),(1247,842269349062525062),(1248,6288294709540321106910483858055195),(1249,8633918497494601515146),(1251,85771571437601),(1252,6862832853051513225232),(1253,9298240006267967332527),(1254,3416435),(1255,118208171581587),(1257,6774933939408913403992316054208591),(1259,1884387),(1260,16576725078),(1261,91277847263391892178780174),(1262,10671595662),(1264,74659803275195596707840138),(1267,936862533691826311),(1268,11544018974),(1269,247614305056154502556540813318),(1270,1630361895893024810),(1274,9298167931629888307354),(1275,170428262178838),(1276,3122240455364267479428002121139292534730833937),(1278,132503030710302),(1279,120960373448863),(1283,896344759624742151614636867626),(1286,589330187723269991831885168778),(1287,837755299107913761),(1288,14094540954),(1289,113810125013127),(1290,16510673071),(1291,86441110967250403264249873),(1292,1409078),(1293,203426093613106),(1295,91819892392071),(1297,589330187723269991831885373575),(1298,14361550871),(1299,139104597278781),(1300,139102985822269),(1302,1071953480081793039),(1303,16576593974),(1306,1085481322938482763),(1312,118211057508499),(1313,134704537428114),(1314,120960373448851),(1315,128658296299574),(1316,115462613713035),(1318,128656686178451),(1320,3481963),(1321,103365838463119),(1323,130853629173902),(1325,8781438400290404548747),(1326,14020088508102268911676),(1329,74357424376962983069401222),(1330,98416962257043),(1331,9076811512392650924182),(1332,1035907082286850064),(1334,10551785325185745502233),(1335,932356186829086879),(1336,76171182144862937689759914),(1346,136129065463146919049809389030130734678022),(1348,1008893188418838559),(1349,8855148803289835233310),(1351,932325396946477086),(1353,8855364983772758269967),(1354,12987016787981905813536),(1356,123709823754385),(1357,1085481873298735246),(1358,1135042361598607572),(1359,8855473096552094556231),(1360,87421510361227),(1361,1080990361922691111),(1362,102815948423322),(1367,72845455369115668251533327),(1369,13356005721448725102666),(1371,15906521293),(1372,10551803340134145040406),(1373,71939720181063231424790694),(1374,71939720181062679454105639),(1375,1085464827579736094),(1376,111225787599529900205940815),(1378,1035914782559625239),(1383,1071971074416656519),(1384,55497419007054343252594314072614830150),(1387,6774587281134563385326454354542662),(1393,130307229155533),(1397,891425031278863905493223014470),(1399,1396163716932059167),(1401,1058469621786099919),(1402,12550815901),(1403,100949475365906288218857546),(1404,12618009843415447429145),(1405,10671538315),(1406,1135042362202587337),(1407,113810125045905),(1408,8781546491630270398599),(1410,16107536496),(1411,11611119761),(1415,120960373448861),(1419,13355929156955920621615),(1421,1666400588180938805),(1422,71939720181062681064751242),(1424,8296332496021207130562548075782162),(1425,1085463728604979342),(1428,499761),(1430,16510755051),(1431,16510705871),(1432,1013431425616298014),(1433,936862535235526815),(1434,9298240006267967496396),(1435,129206576603278),(1436,827018303150502081075037265934),(1437,10551929453568162258958),(1438,132506722099345),(1439,203426093613138),(1440,15436447846),(1442,118208171483271),(1445,129206509420686),(1447,123709823770769),(1449,16175161559),(1450,8892344068353730928655),(1451,16174768301),(1452,15704883306),(1455,14765604891),(1456,1112442440247590937),(1457,932341891634348177),(1458,12684861494),(1462,1540145),(1467,1504253408134668358),(1468,1085498367650955409),(1471,16577519783),(1473,1067481768373346447),(1476,13652112894997371207764),(1477,8486434615247936536710),(1480,103366643761299),(1481,1932087675817869326),(1482,13318999609771288756258),(1483,129207381516427),(1485,1080977166776803382),(1488,1040450275608019079),(1489,102815746965650),(1491,1085498367919390895),(1495,129205167038618),(1496,100950988043956329078448142),(1497,8634040110076361064586),(1499,1949927),(1500,1040450275608092807),(1502,1925351),(1507,13726043990878331764818),(1508,8892267496166158344337),(1511,13208350699117684908079),(1512,1630433370859986986),(1513,96217939001489),(1514,134705946730703),(1515,120960642048205),(1516,59488064575354144189225652619689386082),(1517,10671595655),(1519,1071953480082743435),(1520,14094123083),(1523,1666385741552508947),(1526,5866767257255587921948),(1528,91282533492991351870316558),(1530,4990062091780409902875339624923238),(1532,15101255888),(1533,128651182866538),(1537,37783101309046415067316241),(1538,132503701790865),(1539,8781492448984833540251),(1540,8486430102296889712670),(1543,1409048),(1544,7600896314764337471503),(1545,4612194984015730008106),(1546,1396163716931960863),(1548,5756041752418271895585),(1549,8782877617357913024862267493269518),(1553,109412398870107956040917039),(1554,12617900177),(1558,16980074666),(1559,123315045737123898500644930),(1560,129207784300683),(1564,129207381909651),(1565,132505043869835),(1566,12550660253),(1567,117570471193471488694116358),(1570,123709555335313),(1575,6862977012776253407290),(1578,911200037070355696843114283038),(1579,8781686103768810242182),(1580,139103322103953),(1581,1080950782457413665),(1583,6862891436128740794384),(1584,12550774929),(1586,86871888371745),(1587,132505043869801),(1588,86441110935733452277014553),(1590,1085471425857708205),(1593,86441110967250403264217105),(1594,94568469766177),(1595,16979959953),(1599,9298240005716868702286),(1604,71939757254709655643439238),(1606,1040449725382910157),(1607,15101264029),(1608,8855446057364291846193),(1610,8855473062466562695215),(1613,76171182144862932320731270),(1614,100949475365906288218857486),(1618,932356186829086862),(1619,139102315061402),(1620,1085481323207377038),(1621,76473450479738993235148974),(1624,1013431426556256402),(1625,123314123386405014953541657),(1626,12322785372643577421855),(1629,1071953480082612263),(1637,170434436227127),(1638,117661637238923),(1639,13356005721448724906026),(1645,1053957225595887754),(1649,1892527),(1656,86440483710397902728937489),(1661,1108013067185471559),(1662,102816082534545),(1665,609138439048795354303840264398),(1670,1071983166963966122),(1671,1728691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1562188c1c70591 0xc660208b91098e 0x4644998a6d0ed9 0x1e2409d87a7023a) (w 0x4ce02088050266 0xbe2191c04104e5 0xbe602083d906fa 0x21aa19ac04106f1)) (q (w 0x2c1415883190956 0xce4099899f10de 0x39c099826f08d6 0x268c5d78b048633) (w 0xc6409980e7001a 0x2bd462d40e784de 0x34c0b88a9284df 0x21ac402849100ea))) (q (q (w 0x71c3ba8bbd0002 0x10409980e7053e 0xc4c13c84228003 0x9bc59d43198082) (w 0x15cc3d382b900ea 0x16bc18c8a9f126e 0x11ac42483e101c2 0x1aa44e683391482)) (q (w 0x46415e838b1266 0x2014671886b098e 0x34000886f1386 0x4cc073829f038e) (w 0x10415e40018082 0x39e263886e81c3 0x9ca08cc2a10519 0x99c3d3876d01f2)))) (q (q (q (w 0x440c8041100a 0x5bc079827284df 0x206440282670266 0x4ce020826f0002) (w 0x88a132c04104c9 0x10410f42238082 0x8960208224843f 0x59a0b4c04102d1)) (q (w 0x10413f41678082 0x9ce020827a84df 0x97213dc0410501 0xc4bc425d8082) (w 0xa06020829c84ff 0x182214ec0410589 0xc00242bd8006 0xb16001860c800b))) (q (q (w 0x12921b7c0030c1d 0xb721bcc0410006 0xc31b42dd8006 0xf4e00186828713) (w 0x180a211c0030c79 0xc30344598006 0x11c60018b2088df 0x285a166c0410599)) (q (w 0xc4d544898082 0x126600187f0892b 0x3520ebc00303ad 0x10445440d58006) (w 0xc4e02083128937 0xcc2185c0410615 0xc33e43318082 0x12860018c2e893f))))) (q (q (q (q (w 0x1e3a252c0411805 0xc32544ad8082 0x12f60018c3e8977 0xf021dac0410769) (w 0xc49743c18082 0x4a600181288997 0x27e2267c0411249 0x10463944d98006)) (q (w 0x13760018cb289b7 0x5620a9c04102a5 0x10420241598006 0x137e0208716880b) (w 0xe2a0b1c00302c5 0x10427d438b8082 0xf6602083d889f7 0xb1a27ec0030e39))) (q (q (w 0x10427f42c78082 0x1446020851089ff 0x12ca289c0410a9d 0x1042bf44b38006) (w 0x14a60208cf08a33 0x155a296c0410b01 0x1041b4453d8082 0x14fe001854486d3)) (q (w 0x8a2a1c0410e65 0x1040ff40238082 0x10407741ff8006 0xee020803a81df) (w 0x16122a2c0031509 0x1041e645498082 0x143e001850e879b 0x2e2075c04101d5)))) (q (q (q (w 0x1040da40b98082 0x153e02085e4836b 0x302032c04100c9 0x10408940c18082) (w 0x154e02085c28227 0x161a0a4c0410291 0x1044ed45578082 0x1576020858a8ab3)) (q (w 0x16e209cc0410271 0x1aa2b4c0030082 0x1041e7406b8082 0xe0018120879f) (w 0x2a22020c041056d 0x782090c49702ba 0x288c55d41e18ada 0xd962fc8364856f))) (q (q (w 0x2fd2207c15d081d 0x340ab44978ade 0x12b61d384ac82af 0x15fe1a6800d0dbd) (w 0x54e03a808f02a5 0x10ca2c0ca67069d 0x5b418280bf065e 0x1745c540bf88b6)) (q (w 0x284003834d0e1a 0x2841a685730572 0x13dc52d82b8865f 0x28419786050f7a) (w 0x25542b9834d000e 0x42449084cc8143 0x1fec4b48736865f 0x33c397445b900a)))))) (q (q (q (q (q (w 0x8841a18976819f 0x44c1d3839f060a 0x17e405080d9000e 0x34c00686df0802) (w 0x119c236846b0ade 0x13de1a682b90aca 0x146426387251305 0xe7a28cc0d90ec2)) (q (w 0xd941c98275084a 0x119c20085650bf2 0x15bc00686df007a 0x252c1a6846b0572) (w 0x71c28c85af04b6 0x195c4ce84f71746 0x28400682990502 0x11b41f0856501a6))) (q (q (w 0x19a415c856f08ce 0xd961a6846b007a 0x1e94545889918a9 0xd920c0c1810f4e) (w 0x11ac01e86690946 0x160436f4365869a 0x119c2fc803d06ca 0xd3400682b908d6)) (q (w 0xe4e1d3833086cb 0x215c3bf847b101d 0x80c06144018fc2 0x27d41b9806303de) (w 0x250c11f816d04ea 0x34c0508365069a 0xd341a7846680c7 0xe7c11089768187)))) (q (q (q (w 0x9d438685f902da 0x18c66682b908ce 0xd340038a490186 0x1b7a031c3651876) (w 0x18c17080bd060a 0x18e1b2834d001a 0x18c04f808f0945 0x30e240872c817b)) (q (w 0x30c23180ab0981 0x23c1a6857f017a 0x250a055c063013e 0xd34235800d1962) (w 0x11ac01e8580817b 0x2f4182839d0bf2 0xd344a1834f05ce 0x54c13286fc817b))) (q (q (w 0xe6c21c8ba3087a 0x16400685f90aca 0x44a0f7c2990cae 0xcdc1ce83a71746) (w 0xfac02c808f001a 0x3c4eb81c903de 0xd3401e846708da 0x36403180ab017a)) (q (w 0xfc06742218142 0x2e8c08981530802 0x164047800d08b6 0x2f40558063013e) (w 0xa6432b82d511ba 0x275c0e480bb0e26 0x1a2a01fc0a101b2 0xa6432b84b7046a))))) (q (q (q (q (w 0x100c0a6803f1746 0x7bc1108343060a 0x11b400789d70392 0x28406c800d08ce) (w 0x2ac031805900ea 0xfac01e834d017a 0x3436f834d08d6 0x275c0e4400f869a)) (q (w 0x1dc419a87a8807f 0xc4c3a340638f3a 0x18c294874914d2 0xfac16f82d51266) (w 0x181417683a705d2 0x14240dd887d0742 0x1c61d85651952 0x15c09a811d069a))) (q (q (w 0x36401f800f027e 0x171c39c408f8142 0x59c294895d0e92 0x27e06c82d51266) (w 0xe2c3478535067d 0x19fc3f9836f162e 0x1ebc5238803100a 0x38448a81090202)) (q (w 0x5e405f85ee8157 0xa4440385310542 0x19fc26887f3162e 0x4d408e8a471006) (w 0x245414c861b00ae 0xfc007814501c2 0xc4a05ec0a101b2 0x6bc1b785050d12)))) (q (q (q (w 0x206440a87b30b5a 0x3e43b580bf8b8e 0x2ac02a80bd01fe 0x24cc3658167002e) (w 0xddc16a8281059a 0x28406c811d0086 0x3c0a2803f011e 0x2f62e387948157)) (q (w 0x1de2089c7930f4a 0x424247815382ee 0x44c05580f100aa 0x4fc05080d9023a) (w 0x3c0a2803f026a 0x2fc134827a82ef 0x205440b8083035e 0xa64333848f02d6))) (q (q (w 0x15a20bcc2810d96 0x205c3c3823901c6 0x2fc25b87cf10ba 0x5e407f810502be) (w 0x186c36581770822 0x316c14c82810cae 0x23c08980ab01e2 0x3640218377007e)) (q (w 0x51409a811d0142 0x203a01fc00f027e 0x1de439c817b0792 0x10e0b5815b00f2) (w 0xd3461d85090375 0x3c09f8057026a 0x51408e8042811f 0x36409a856f0742))))))) (q (q (q (q (q (q (w 0x15407881090142 0x15c1a6803f0e1a 0x23416f4043801e 0x26740e487a9098a) (w 0x99c14087a507ae 0x10c3b887950b8e 0x364078808f18b6 0x51409a811d0142)) (q (w 0xfc2b7887d027e 0x10e0078057069a 0x1e72046c9cd01c1 0xb7c57987a90d6a) (w 0xfcc04685af07c2 0x72429584c50a62 0x3642e382670f4a 0x21f402e811d0142))) (q (q (w 0x10c2b783a1074e 0x15c1a6803f0f26 0x4fc3ca81350ee2 0x104a046c00f028a) (w 0xcbc33f87f3144e 0xb7c0b683e11486 0x47405080d9001a 0x15bc1d282ed10fa)) (q (w 0x1c3402a808d0086 0x51402b834d007e 0xaac209408f801e 0x19fc3bb87f3100e) (w 0x42416640ab81b2 0x474050808f0156 0x2340218145026a 0xd3401f870d00aa)))) (q (q (q (w 0x1742021c00f00ae 0x13c41f9842d17aa 0x72429587e309ea 0x15bc1d283a10086) (w 0x3c02e8057007e 0x30e4644400f869a 0x394007819b001e 0x10e0fd81d6807f)) (q (w 0x15e468889b0539 0x58a02ec11d0599 0x40c20a847116ee 0x12fc17384c2811b) (w 0xc741ae80d0811f 0x994022801b0143 0x5fc46084cd05ae 0x107c49980bb0d66))) (q (q (w 0x2fe16a86a901fa 0x11a2068c2f904b9 0x29c411540e38542 0xcf41d541038ada) (w 0x1d1c0c487688227 0x4e062801282b7 0x1542062c4590c15 0xaec4b7415f943e)) (q (w 0x5de0ff855682d7 0x315a0bcc1bd1639 0x2e4c16a417b8496 0xa8452941bb85ee) (w 0x99c08e828d02e2 0x9ca0dec1c709ca 0xa4c0e3822b034a 0x72613386650ce2))))) (q (q (q (q (w 0xea41c283590661 0x42a0ebc2d50d32 0x26e45f6410b88de 0x2c1c4f441ef968a) (w 0xa62110c4a303f7 0x884632422b8bba 0x8e607981e88443 0x8fe3bc8c6118e9)) (q (w 0xccc4d6812f135d 0x61411f89cf160e 0x4c411c816e825f 0x7ba097c12f01e2) (w 0x55a097c12f030a 0x4c45ed801302d6 0x62409789c7139e 0x144254817f0442))) (q (q (w 0x98c3b140138952 0x4be37e822a80a3 0x3cc07881e9101d 0x26bc009813102de) (w 0x5bc0b8807700b2 0x1de00989cf0262 0x1dfc0c185950e81 0x1de009805100ee)) (q (w 0x55e1ba83470545 0x2fe40d08449011d 0x16fc17d842882d7 0x12fc26184e30307) (w 0x1de03b844f00ee 0x68621d88cb069d 0x2c1c3e141ef889e 0x1bf409c40138026)))) (q (q (q (w 0x4e08d80128273 0x11340db8b311531 0x12fc4658b30836f 0x7bc09041b7836e) (w 0x128a009c0770026 0x30e03b80130186 0x19320f7c46f0d0d 0x1dc00984a30186)) (q (w 0x1de184814c8027 0xe5a061c181019d 0x47407140cf83da 0x6065ed894481c7) (w 0x5bc06b841b02a1 0x1dac0bf87a50256 0x1dac0bf87a50302 0x35c0368b5881af))) (q (q (w 0x1d240c4876a80db 0x6143b5406d80da 0x20e2036c06d0f0e 0x139c43c40d7899e) (w 0x3cc2d7833904f6 0x4fc4a983e108ce 0x11d424a412b92f6 0x4c421c878705da)) (q (w 0x54642e88d9021e 0x6061f6810d086d 0x99c09581510d82 0xb5434c8039102e) (w 0xa6433380e1139a 0xebc036833108da 0x1c01283628257 0x21e417684390222)))))) (q (q (q (q (q (w 0x119c232833907da 0x1d43a4811d0496 0x3e44608591059a 0x1a64236812b0f4a) (w 0xebc16a83311266 0x15cc434886f1072 0x1b443b86a30a2a 0x111c222843d1006)) (q (w 0x1dac25486f70b7e 0x4ae0428498800f 0x199c03a8abd04f5 0x4b20a8c29904ba) (w 0x21a42b3850d1a06 0x1b4267840510de 0x4b64238839000e 0x9345ef81150dbd))) (q (q (w 0x1c03684cf10de 0x17e40078839001a 0x1454267886e822b 0x20e4003806d0b7e) (w 0x4540964189801e 0x62442380fd001e 0x1e9208ac8030ed6 0x54417683a71666)) (q (w 0x15cc03683d905b2 0x4b20c4c81704ce 0x1dac42380fd12aa 0x5043d2412d9006) (w 0xf6427d8189017e 0x1c036885d0f9e 0x200c3b580fd022a 0x16f443484051072)))) (q (q (q (w 0x200c42380fd025a 0x21ba08ac0070ed6 0x21dc28a857301ae 0x45400385bf00da) (w 0x2fe05f827c800f 0x1b0206bc0f304dd 0x10dc21c83ed061e 0x106c5b64115801e)) (q (w 0x14343c389ff096e 0x2fec0ca88870a9e 0x1d2436083b910de 0xf0c02d8075014a) (w 0xbb41f0839d0746 0x11b43d286d915f2 0x2fc3548657074e 0xb5414c82d904ca))) (q (q (w 0x200c036885d0f9e 0x211c00380d90ed6 0x16e25488770dee 0x45205fcc7716b1) (w 0x35e21e86f701ae 0x35c33080bf0e91 0x3640d782990cce 0x200c2fc8869000e)) (q (w 0x1594437806d0952 0x16c2b780bb0d66 0x1e1c5838b58817f 0x1d2405f88710a9e) (w 0x1acc33380d70cc2 0x1b425480bb0532 0x159443785f90ed6 0x16c2b78869035e))))) (q (q (q (q (w 0x16e401800701b2 0x133c43488cf10dd 0x211c37b80fd080a 0x1dac401806d0952) (w 0x2fe003805b1072 0x2fec23b8c050f0d 0x133c132874910de 0x20e43b5806d0a5a)) (q (w 0x17c23340d780b6 0x21bc3608a9508da 0x1acc43b85631772 0x31a43d281410176) (w 0x35c21e82d51266 0x16c41c88030bb2 0x1c06c876b00da 0x2444a2405f817e))) (q (q (w 0x2fec19a83b10e92 0x1e1c02f85750aee 0x24cc63487a5187a 0x1b443b85d905aa) (w 0x16c41c876b1006 0x17e05f800701b2 0x21a4048c1af0bb5 0x17c40b880301af)) (q (w 0x1c06c82990cce 0x4fc66589d2822b 0x10f40c08bb90d82 0x233c437897f075e) (w 0x199c63487a5022a 0xa6435989330d32 0x200c03680bb05aa 0x36402d88390ed6)))) (q (q (q (w 0x205c05f85bf000e 0x6c189400780be 0x1341c5405b8032 0x1054238405f8096) (w 0x77406c406d8202 0x456245877e817f 0xb6441987b90141 0x11400d80d104ca)) (q (w 0x1aa420f82cd04ba 0x1aa4418842105aa 0x214200dc2d5080a 0x6e00d883701a2) (w 0x6e00d8c0907b1 0x214a050c37f1565 0x9140f04007800e 0x6061d382d8825b))) (q (q (w 0x2040b3804d0375 0x2ddc1d6841d13d6 0x41c45686a511be 0xa0414e826505b2) (w 0x62617b84050532 0x24d20eec72901b1 0x110456841e18212 0xbdc54a83af087e)) (q (w 0x202c408855315ee 0x1fda0f6c819102a 0x1ff408487af0312 0x92424642218212) (w 0x20dc267886a8457 0x6e110801a847f 0x6942ab89a100ad 0x14141e94221838e)))))))) (q (q (q (q (q (q (q (w 0x63c0c682248493 0x98e1058776844b 0xbaa060c9eb0181 0x249c4024273840a) (w 0x1fdc3f987771006 0x9f611780d884eb 0x94a148c5df01b1 0x1922149c3a908e6)) (q (w 0xf320ecc1d9058a 0xb644568699087a 0xe0a151c29905aa 0x127c04283ad05e6) (w 0x16bc0d186c3058a 0x119423383e10672 0x58a170c51708da 0x21435984990526))) (q (q (w 0x97406880bb059a 0xbce0b184b285cf 0x253a151c3b10545 0x36217cc4d309aa) (w 0x4140b443058ae2 0x97409582cc8613 0x41407f836e8257 0x46c447412b8256)) (q (w 0x24cc0ae8169081e 0x323c207411b85aa 0xd14383865c863b 0x336a197c47f07f6) (w 0x12fc1c6854d026a 0x34a09ac4810982 0x14ec28f4337823a 0x14d41284343839a)))) (q (q (q (w 0xba41d1425186ae 0x258c653877e868b 0x45623f8114868f 0xd3635781d708f1) (w 0x5a21abc59305f1 0x49c24c802b010a 0xd8e206880a86bb 0x5a2184c0850611)) (q (w 0x1a4435f88ad1672 0x259423341698d66 0x41c24c82f286cb 0x218443982e70526) (w 0x2bf40a641078fa6 0x275c34b80f5041a 0x256c101840881eb 0xc5a101ccab0aaa))) (q (q (w 0x2bf2173c3eb0896 0x58c0c442f388a2 0xdd667180d886e7 0xc5c39383e1167d) (w 0xfe41a643178b7e 0x1f3c60987d6869b 0x3620c9c18f0326 0x170408d8383942a)) (q (w 0x6841f2411b80a6 0x1ddc499839b92fa 0x82c03887f305aa 0x223c22a83bc873b) (w 0xe0c0ae831d081e 0x46c02a81091676 0xe742de82d51266 0xc7604e80d88237))))) (q (q (q (q (w 0x158c2868b790e6d 0x1fdc1d38b9b0762 0x2a541fc8478873b 0x90c1ab853f099e) (w 0x156445d81a703fa 0x196416d834106a2 0x12f4093868f0d5e 0xec0eb897d0932)) (q (w 0x1da0d3c087044a 0x170421b843907d6 0x338c0d380d880ef 0x2ec35984e104ce) (w 0x24cc18482990cae 0x16f402a82a305aa 0x3fc07c87630eb6 0xe0a0d3c11b0212))) (q (q (w 0x69e2de81a7080e 0x27dc151c0f90ebd 0xa0447281a71016 0x11b45af8166834f) (w 0x5a434d8253115a 0x1a8c06c86ef196a 0xbb41f689230692 0x2e8403b8439086e)) (q (w 0xe742de87f702ba 0x1b45bb83d280ef 0x1a6421f8441082a 0x15416a833105b2) (w 0x1ff43fb80f300ee 0x1fec1ce80270f5e 0x3092036c1a70236 0x5408842db96ca)))) (q (q (q (w 0x108c1f686870606 0xbb418f83590866 0x237c1fc8cb5070a 0x5a431a82530426) (w 0x1a8c06c86ef059e 0x13840ae841100ee 0x16f401387fd0fee 0x69c08d87fb073a)) (q (w 0x110c3ac401580da 0x5402a80d100ef 0x1fdc08d87fb00da 0x167416c4015834e) (w 0x346123806d84ba 0x8343b181811919 0x15408b843d089e 0x44600a810901f2))) (q (q (w 0x138408b844b092d 0x230c183411b8b7a 0xd443a088570542 0x36413380790a1e) (w 0x27440787c1109a 0x5a62b78075000e 0xd3c5a7802306e9 0x34c26483df003a)) (q (w 0x97403a82cd023a 0x3420c0c0150222 0x27dc38d40d18ade 0x46c0c0816901a2) (w 0x47406984c907be 0x44412e82cd00ea 0x34600a828111ca 0x1b61ec82ed00d9)))))) (q (q (q (q (q (w 0x9c00a815d041d 0x110c036411181a2 0x1ddc10587fb0eb2 0xb5449981111572) (w 0x1fcc013811700aa 0x5600a856f01a2 0x16f426485150bc5 0x34608481e880db)) (q (w 0x4c4d8842d011d 0x4c06882968223 0x46e00a811781e2 0x57408d82ad101d) (w 0x9b42604169802a 0xd9c0c0c08f069e 0x19e0338c0e834f 0x83e5a783c90649))) (q (q (w 0x1ce40bec17d0eb5 0x91e2d885108427 0x68421d8455069d 0x6942818cfa84db) (w 0x1ce41118329107e 0xf72167c8190732 0x1ce2181c4c10c3a 0x5a408d817d04da)) (q (w 0x4241914015802a 0x201a08dc013052e 0x200c402867f1826 0x143c4364169948e) (w 0x27040c681af10b2 0x7440b482670b8e 0xa6432b828111ca 0x5f6245851a82d3)))) (q (q (q (w 0xeec039832d073d 0x120c0b6848700ea 0x5f43bb814712fa 0x21fc29883390e6e) (w 0x291c40285570a46 0xb5449981d11002 0x38448a82990cae 0x3c0ae801502d2)) (q (w 0x1d1c160855a828f 0x1e1443f848b02fa 0x47c55181af11fe 0x99c2e389c1023a) (w 0xa0447281d1028e 0x540b482990cae 0x5f43bb4147800e 0x1bbc2ab897d0a62))) (q (q (w 0x5b60e8815d1002 0x8fc54a80870699 0x2a8c0d7866b0256 0x47c093818d0dfa) (w 0x5b413385c71382 0xb4435981d1028e 0xa0447282d51266 0x5a42e982990cae)) (q (w 0x4ae08b8015000e 0x122c0be8bd108cd 0x4ae09580d8828f 0xce42d788e714b9) (w 0x6d4559828b0512 0x1c08e8801148e 0x267405d8713100a 0x5407089150502))))) (q (q (q (q (w 0x2c045c54169900e 0x1d620b6c573194a 0x1fdc03582930a8a 0x71c0ea833902da) (w 0x1c52381b51566 0x1ff4400812b013a 0x2ec35988050f5e 0x1d400a80e1122a)) (q (w 0x5a41668167002e 0x5a616a8933100e 0x17b41f0828b048d 0x122c15f8ca7028e) (w 0x47408f877702db 0x992144c0e1122a 0x17bc1b7846d02c6 0x14c41ad82a10092))) (q (q (w 0xa4e2ab8413076a 0x16ac1f182770b6d 0x13f2160c28f0b5e 0x6fc1b981630602) (w 0x182c283805704a2 0xdbc38182c104c2 0xa4c0ea81cd08b2 0x267405d86eb0202)) (q (w 0x245414c861b0502 0x59c00b85d301c2 0x40616682d51266 0x42c236854504c9) (w 0x32c15080490bde 0x104c291853106b6 0x1ebc3fe85570592 0x59c00b80e1122a)))) (q (q (q (w 0x58e16682d51266 0x33413b85070189 0xa3c2d785ab012a 0x186c140899d0d96) (w 0x8ca04ac0f30532 0x13a40d282ed0b46 0xa140ac850700ae 0x73404a80cb04c2)) (q (w 0x1540b181c703aa 0x85c52380270202 0x1ebc3fe80151002 0x1d407982810d96) (w 0xb544998167002e 0x1c0b48289059a 0x9e402812b013a 0xfa204ac0150ed1))) (q (q (w 0x4062d785ab07ea 0x12643508095098e 0x2674084810501f2 0x64c13381250502) (w 0x25614088e513ee 0xfa434f80410009 0x16bc2d58aef07ea 0x25443587d3098e)) (q (w 0xa044ce88e504ce 0x1c0928127002a 0x131c3b44041804e 0x1434f80958202) (w 0x99c272818f03aa 0x22a0acc281133a 0x18842508a9512d2 0x562045c2bd06de))))))) (q (q (q (q (q (q (w 0xb3407f810501f2 0x1c0208159899a 0x5401382d51266 0xf8412385ec8083) (w 0x5740b6898c82c7 0x47400a80e1122a 0x15ec577802082d3 0x14741988a9506be)) (q (w 0x119418d833908da 0x135c1fa82e308d6 0x131c2d785ab07c2 0x239405d86b304ce) (w 0x2454140899d0d96 0x2412010c11d01c2 0x5740b4802102da 0x56408e80e1122a))) (q (q (w 0x9c16a89330082 0x4ac04e8007002a 0x9e19c83b48043 0xcfa010c1170041) (w 0xb8454a404186b6 0x99c1b2834b106e 0x494093811d13ae 0x1acc43587cb10b2)) (q (w 0x267416a86990176 0x329a095c86d0502 0x4ac15f848b02c6 0x263408e856d04ce) (w 0x214400a880102ba 0x22a095c021002a 0x6441e88330882 0x78457b801b031a)))) (q (q (q (w 0x57443b80551676 0x4ac0928127042e 0x1a6449982d10d66 0xce414088e505aa) (w 0x15b408e83650696 0x66010801513ae 0x41c00dc87700a9 0xd941a580191076)) (q (w 0x275c08e80210ada 0x6600a82d10d66 0x21443c831f0115 0xd2c3fb806b1292) (w 0x201440383650672 0x1a6400c87fd0f5e 0x275c16882d50d66 0x842b68217002a))) (q (q (w 0x660928127023a 0x2bbc010856d0035 0x21614088e504ce 0xee43fb83e50709) (w 0x119c39b83390696 0x1ddc15f848b184a 0x47c08e8085100a 0x8400c82d50d32)) (q (w 0x182c0d585da8033 0xa3418482a9097a 0xd2c0e388310e02 0x15b442b83650abe) (w 0x99c3e0884d023a 0xafc0b140858ff6 0x99c0428115068e 0x1fec08e812d13ae))))) (q (q (q (q (w 0xb54499811f0efe 0xa6430d828111ca 0x4ac01080150032 0x11c0fc81d88033) (w 0x11a427280ff031e 0x10440e74085802e 0x59c04285df145e 0x57416a82cd1266)) (q (w 0x6401082170a2e 0xd044a4876c8033 0x8940eb84990d1e 0x58408280f90546) (w 0xa6432b82d50d32 0x19ac13d4085824e 0x145c0424107880e 0x844eb8427020e))) (q (q (w 0x36414088e504ce 0x1d7a042c0150032 0x41c07c80850076 0x239406c8021084e) (w 0x544eb80190502 0x3e4028408584ce 0x78402a82670272 0xa0447280d90dfa)) (q (w 0x21600c8085002a 0x1fdc3778bb11529 0x3640ae811d084e 0xec21387f6822b) (w 0x1acc34c81150257 0x3644eb82d105aa 0x116a08ac805002a 0x4543fd413988da)))) (q (q (q (w 0x45c00c8021010a 0x126435080948033 0x42408280f90ea6 0x860928267002a) (w 0x840a88cbb04f5 0x159c14088e5133a 0x1c010c267049a 0xc4411740858032)) (q (w 0x724499816700ea 0x9342b38267010a 0xd7426e40858032 0x1fdc1f281d70a5a) (w 0x24cc39b87af0ffa 0x1041c5409585aa 0x40414580418aae 0x3ec015868f0d42))) (q (q (w 0x4940938281133a 0xcc51a838a8057 0x8bc1188179038e 0x3c015825d00ea) (w 0x159c3ac809506ee 0x291c3d78801049a 0x10541e2402b802a 0xb641f8835b0642)) (q (w 0x155c1c5831311a2 0x71c0d283a705d2 0xf94117823109e6 0x59c2448075002e) (w 0x24cc365802b059a 0x291c39b82d50502 0x5404288010ffa 0x641268567000e)))))) (q (q (q (q (q (w 0x1d4188814e8057 0x840e4893302ce 0x86126856704ce 0x53a019c9a10aad) (w 0x25f403a8b230442 0xb5449982db0eee 0x159c00a80211002 0x1c00c802b049a)) (q (w 0x143c0a3886c8043 0x6340d78859131a 0x171c133811d1382 0xa0447281d102ba) (w 0x38448a82990cae 0xd42015c0d9002a 0x2572042c261054a 0x156446886ef18ce))) (q (q (w 0x42a04ac0d902ba 0x101c25983730a8a 0x1a3c0a3833f100e 0x49c09284990eee) (w 0x1ebc3fe811d023e 0x155c1ad82d10d66 0x38448a81d11002 0x8dc3fb40fb802a)) (q (w 0x6c407d803b013e 0x14c43658657012a 0x155c14082990716 0x200406c81d1148e) (w 0x1c01080150056 0x2d4c02a40218032 0x25601080190212 0x239412e8a2d04f5)))) (q (q (q (w 0x99c04a809f8502 0x6412680210ac2 0xd41a587f681f7 0x2d4c02a81cf0312) (w 0x1ff400a880102ba 0x1d645b0811d0f5e 0x3ec00c80210bbe 0x845a98018806b)) (q (w 0x3ec51282cc81f7 0x2440d14035806a 0x126436286a10202 0x99c0828161044a) (w 0xa044ce88e5024a 0x41a07dc2990cae 0x3ea085c0d9084e 0xa04472810b0212))) (q (q (w 0x99c4eb80d90a2e 0x3ec04a82cc81f7 0x25600a80350042 0x3d62088a2f01e9) (w 0x3d402a837906e5 0x109c3fb86ef03ae 0x1ff40ae811d024e 0x24cc4eb82030f5e)) (q (w 0x4ac06c880105aa 0xd404a80d913ae 0x8600c80150042 0x1fec003809d0055) (w 0x1d8c07c809e8057 0xd62b087fb049a 0x5401a812f01b1 0x8401587fb04ce))))) (q (q (q (q (w 0x46c07840198032 0x6407882670032 0xb4c1398d0c8033 0x8600a8567049a) (w 0x4a41c3831f0995 0x202c1b18553152a 0x2ec359880f1022 0x58440c82d50d32)) (q (w 0x1fcc07f810506de 0x1ecc40b88a100be 0x234419082fe8057 0xd640b88150aba) (w 0xddc01a82790201 0x11bc34f86870056 0x42408280ff000a 0x267436587f30f66))) (q (q (w 0x205c450805f0502 0x14741348042800b 0xf8419c85af0716 0x2a54236846508ce) (w 0x1acc40787f31016 0x2454140899d0176 0x16c450881901c2 0x6440a881704ba)) (q (w 0xc84265402b802a 0x4a42ae88d112d2 0x9a40d284fd06de 0x20440078151163a) (w 0x1b2c05d86b30f66 0x228402f82170502 0x205c12e805b00ea 0xac2b98377102a)))) (q (q (q (w 0x1fcc450805f000a 0x206400a8817101e 0x1608e82170032 0xb34015c0f90eb5) (w 0x1600c87f3000a 0x41407f81ef05fd 0x6d40bb40358212 0x9a412f827e8087)) (q (w 0x239412e827b0106 0x141c021802b0502 0x1ecc40885ad0aba 0x6bc14086cb102e) (w 0x36400a88150fe6 0xab400c8819000a 0x1600c880f02ba 0x64015c02b0fe5))) (q (q (w 0x140c59e87388087 0x5742d68c1100f2 0xcc4684083802a 0x8c411781a5038e) (w 0x20c06c8567049a 0x2054021825d00ea 0x6414086cb102e 0x9ba019c005002a)) (q (w 0x42406c8083835e 0xcc00982970042 0x205414088e5000a 0x1600c87f3002a) (w 0x12c0fb82c503b5 0x4140b0849107ee 0x109c608402181fe 0x57410b802102ce))))))))) (q (q (q (q (q (q (q (q (w 0x1428b88150f66 0x5416a893313ae 0x6a019c0190fe6 0x15b400c87f30212) (w 0xce002803301b2 0x2040b3804d1291 0x47406980048097 0xcc166825d00ea)) (q (w 0x15b40f6801a8103 0x9740408c1101b2 0x145c407815d0066 0x1a6405d86b3000a) (w 0xab400a801905aa 0x6e00c815d101e 0x97403a83370599 0x2060d2826e8067))) (q (q (w 0x15843f9824d0462 0xa0447280050036 0x64021825d00ea 0x140c27683a2812b) (w 0x1e439c8b3d0796 0x25406c81af1822 0x1b2c021825d00ea 0x5440a815d0502)) (q (w 0x6c2b080190fe6 0x203c0ae82ad000a 0x6602980058032 0xbaa00dc02b0065) (w 0x1ce42b6824b025a 0xac20384db01b2 0xb54499801b1016 0x2b8c59a401b802a)))) (q (q (q (w 0x15ac1a5852702ca 0x275c002834b049e 0xe6c3bb4033802a 0x1400c80710416) (w 0xcc16a89330036 0x47c0f482628067 0xcc021c005059a 0x10bc0e740338036)) (q (w 0x1a5c00d804302ba 0x14019801513ae 0x6c08880048037 0x10f40d087388067) (w 0x20644058405015a 0xa5c0848005102a 0x4c16a869901e2 0x4244fb8043802a))) (q (q (w 0xa6433380f1052e 0x6e00d80130066 0x6e00d842b0009 0x15ac04787b70859) (w 0x1d40408b1c8067 0x199c007801904ba 0x14e00d87f30532 0x92c0bd8a57056d)) (q (w 0x97439c80750103 0x14c405801909b6 0x5416a89330fe6 0x640f440538036) (w 0x14c002820b012b 0x641338150813f 0x23c038800f0036 0x14a056c053000a))))) (q (q (q (q (w 0x2041f24095812a 0x2543bb897d00ea 0x24cc029809f015a 0x14e00d801505aa) (w 0x4c04787b70371 0x256136872c8103 0x3c404080d10085 0x140298013052e)) (q (w 0x740024053802a 0x8c03a820e813f 0x1c2056c00504ba 0x1404780ad0032) (w 0x1c602980d9013e 0x1c2047c1170425 0x1c600a80050102 0x97408382671821))) (q (q (w 0xa64333815d0032 0x1c402980d9002a 0x1ddc08f803a802b 0x543f9820b0fee) (w 0x1c402980d9000a 0x5408b8042802b 0x5d41a7401580e2 0xf246228b4f08fa)) (q (w 0x1412e802300ea 0x2aa011c09f001e 0x21fc08f873718b2 0x64402867f0eee) (w 0x195c04f80230056 0x36400d80050532 0x23a00ac0150ae6 0x540028481169e)))) (q (q (q (w 0x8c08b81528047 0x6402e4015802a 0x8e002820b071a 0x240c03d826d18bd) (w 0x140ae82cd04ba 0xf92015c023002a 0x1fcc3bb897d04da 0x24cc011802b0032)) (q (w 0x6600a800505aa 0x54002801b0269 0x1200ac0190026 0x6400a872d04da) (w 0x16002842b02ba 0x5c044846f0c3d 0x1e544e48170802b 0x13142134019800a))) (q (q (w 0x34c1f0809b0b5e 0xa044ce8267133e 0x4741bb80af0032 0x92c52b8a0c8037) (w 0x52011c5730136 0x333a00ac0450192 0x196c1628243009a 0xae3808627033a)) (q (w 0x1ea40a380030ee1 0x9e414381fd0056 0x22f42ac81bf035a 0x195c1bb80c9002a) (w 0x38448a82990c36 0x1e343cf811d015e 0x5606c81d1000a 0x2bc08e81e90031)))))) (q (q (q (q (q (w 0x3c011801506ee 0x1e941bb80af0032 0x6c08e8aff000a 0x2d8c5bf8b4a802b) (w 0x662ef809b0496 0x30e400dc46d0661 0x2d2c48c8a8f074e 0x10e36c87508057)) (q (w 0x236c3d1830d00aa 0x1aa406c8427098a 0x1414086cb05aa 0x1e74015801905da) (w 0xc464d4019800a 0x179c5a582df0796 0x26401e80dd166e 0x3c1a580190cee))) (q (q (w 0x233c3bd40198ad6 0x1405e402b8f52 0x8c06c8007002a 0x1ca022c019001e) (w 0x9941d3846d17ae 0x2d14012871b09fe 0x264007880f01ee 0x8c06c80070b8e)) (q (w 0x2644ee8677001e 0x6400a804515fe 0x26c0ef8022802b 0xc8a00cc0d90ae6) (w 0xfb413380550e12 0xcc41d388d50d02 0x3c4cf846708da 0x8e1a580050f2a)))) (q (q (q (w 0xcc444c85470389 0x227c55b846d085a 0x13144eb85af07c2 0x13940e3852f0a56) (w 0x1e54140899d04ce 0x8c08e834b0ad6 0x2e9c44c4023800a 0x14741988531074e)) (q (w 0x11ac232833908da 0xa044ce85af07c2 0x1e8a012c0e1122a 0x15cc0128983176e) (w 0x143ca826701b2 0x87c0598330804b 0x1dc4001814b0ab2 0x940e88287028e))) (q (q (w 0x245414c861b0cae 0x1cbc3c6879f01c2 0x143ca8267023a 0x14c41d38ba68007) (w 0x2acc28e83310f4e 0x11ac232833908da 0x16bc1f080e1122a 0xa044ce87a3098e)) (q (w 0x3642b980050f52 0x18c11a82a6804b 0x1b444c877b0b1a 0x1bac06c8573004a) (w 0x99c003879d0176 0x9600287a90f2a 0x1e8c2c784c70bad 0x1b401582ae808b))))) (q (q (q (q (w 0x9410b8287008a 0x186c13380030f52 0x267405d86eb0532 0x1e5407089150502) (w 0x47400380050f3a 0x54002879d0046 0xb4c12289e88007 0x171c23480d90542)) (q (w 0x1e7401180070006 0xe00a80050f2a 0x242c475843114dd 0x5ba011c37701b2) (w 0x2d2a012c13b01ba 0x66c50980a50862 0x8c10b8427004a 0x8e007834b165e))) (q (q (w 0x2a4475815f077d 0x2062012c57311a6 0xb5c33083a71536 0x43c3ad80550e36) (w 0x3dc50980a50062 0x324420540538e72 0x15202ec80f03e6 0x23bc4dc871b09f6)) (q (w 0x5bc0b880f3014a 0x3c16a88dd00a6 0x474665816e80a7 0x14c40740718b8e) (w 0x1c14c866700e2 0x3c011802501b2 0x152001c0150006 0x7fc46d40158886)))) (q (q (q (w 0x163c26381af00a7 0x245414086cb0f46 0x7443c6879f01c2 0x36402e800680e7) (w 0x5c409182d280bb 0x15641e08075046a 0x1ee0e882990cae 0x4ec0728aff0271)) (q (w 0x1541d382d68103 0xc40878759073e 0x2044918a13014a 0x3c00287930ff6) (w 0xce4523838a8063 0x1c16a88dd0062 0x3c01280d90cfe 0x12ac00287930046))) (q (q (w 0x15f45948bf08063 0x1a3419f804d0092 0xd0c291863b0a72 0x1ff452380850aae) (w 0x245414c86570f5e 0x654403880101c2 0x19fc1bb88010352 0x3c01280d900f6)) (q (w 0x143c980230fe6 0x8c003803100da 0xe00180050f26 0x177c2df80150ea1) (w 0x24406c4015800a 0xa643338795002a 0x1e8c3d384cf000a 0x56002879d0f32))))))) (q (q (q (q (q (q (w 0x2a5423688fd1359 0xb5446e880b1032 0xbdc17c8ad68063 0x110421f83af152a) (w 0x1c643b687690093 0x25c1b6404d8886 0x15402682d90a6e 0x145c495856d10ee)) (q (w 0x1bac16a88dd0d32 0x89a026c0030176 0x1a14087817313b2 0x133c21e84111372) (w 0x2a542368b970452 0x19ac55181af099e 0xc42ed804d01b2 0xb5414c88dd0cce))) (q (q (w 0x1ae2018c003002a 0xc8c079816f1312 0x199c2ed86fd01b2 0xc440782670532) (w 0x326a018c003002a 0x1362b689b90412 0x1b61cb82670231 0x71c026805503da)) (q (w 0x30c4096856d0abe 0x1a6400a89d70a2e 0xa6430d82d511ba 0x23ba040c0030062) (w 0x89a044c6850122 0x2d140b982c7087a 0x6a047cbdb021e 0x6e2e48b970a6e)))) (q (q (q (w 0x26e404485bf011d 0xc400d82990cce 0x20406c8003002a 0x6bc114823e802b) (w 0x5402a81ed0bb6 0x1a6428b808101b2 0xa6433382d511ba 0x4641cb40158006)) (q (w 0x1bf406c8103038e 0x199c4eb85db034a 0x203c13382990c36 0x10a00ac031002a) (w 0x2d4c02a80319812 0x143ce82d50d52 0xb0c5ed81968087 0x4b412682d31316))) (q (q (w 0x10d2040c5611862 0x5cc21e845f005a 0x43c5a282c702de 0x3642d9808917b6) (w 0xa6433389b90102 0xe3a016c9d7032a 0x15840168081827e 0x934175402d93ae)) (q (w 0x8a2048c561025a 0x199c38d85db035e 0x2f24161409b8532 0xb1c1d3854104ae) (w 0x26e5ed809b05b2 0x13ec38c81bb0451 0x5bc0b880f300ea 0x199c04d80890276))))) (q (q (q (q (w 0x16cc19c80550532 0x654016809101b2 0x275c2b080430102 0x20604880d8805b) (w 0xa6433385db0dfa 0xc00a802d101e 0xb604b8790802b 0x3da044c1fb0ee1)) (q (w 0x52048c16f1312 0x8e457d4015977a 0x27e03880d88137 0x27aa052c5bf0655) (w 0x15464e844100b6 0x16bc2d883e1014a 0x10f408983610b56 0x99c2678a951306))) (q (q (w 0x1e543cc87a30f4e 0x237434c879f0f1a 0x2454140899d05aa 0x8e453140ab81c2) (w 0x3642d7820907c2 0x20dc1338071098e 0x267414c86671016 0x16fc00280ab0502)) (q (w 0x140c24d8bc6815b 0x16fc05285d107c2 0x2bc2d88b88815f 0xe2416e869d0e0a) (w 0xfe41b083170636 0x154c1b18a95087a 0x237440888191142 0x2454140899d05aa)))) (q (q (q (w 0x292057c41101c2 0x1a141f084c71436 0x8244dc850100ca 0xa044ce84cf087a) (w 0x1ac2032c0050156 0x82403281330136 0x2bc133807101b2 0x2ac14c8667015a)) (q (w 0x140018015000e 0x29340718bb280cb 0x26e280892b06e2 0xd0c2da81d50189) (w 0xf9c04d883d140e 0x3642d585af0b62 0x176c26381ab0366 0x20cc3dc826700e2))) (q (q (w 0xa64333880b106e 0x38448a8281133a 0x16c06040a580aa 0x11040468b77067a) (w 0xbdc57b8c9d152a 0x205440c855306c6 0xb5446e86991022 0x16e14086cb00c2)) (q (w 0xbe454a808d13ed 0x237434c84cf075e 0x1bac14c866705aa 0x1b643b6408d8176) (w 0x18402d808d153e 0x2ac0328055014a 0xb543548007000a 0x5400182810d96)))))) (q (q (q (q (q (w 0x308c0298b1680b7 0x1d8406c86fd03a2 0x1f0442a809d10a2 0x1b2c003884d101e) (w 0x16c07089150502 0xb3c06c4053802a 0x5c462785c900ea 0x2ee44dc80f711de)) (q (w 0xa6432b82d50d32 0x2e440580bb0dd6 0x143ca8553087a 0xdc05a405b8b7a) (w 0x1dc411a89e9028e 0xa840a5811d05a6 0x36414381d10b8e 0xa6430d800719c6))) (q (q (w 0x16c13380e1122a 0x23743d38a951226 0xde002879905aa 0x199c003807106e9) (w 0xc02d80370532 0x27a01bc053002a 0xdc3ce880f013a 0x1c00282990cce)) (q (w 0x82407b4037802a 0x262a029c9b9189e 0x27a202dc24d0ace 0x19612682d318da) (w 0x19406c8045050d 0x143ca87a904ce 0x8b41694065832a 0x1ce202dc24d00b6)))) (q (q (q (w 0x172421e875b0a5a 0x26e417388ef153a 0xbcc2df880b011e 0x16b402a85030b7e) (w 0x1b2c4058815082e 0x19402d80d9032a 0xa044ce80e1122a 0x36403882990c36)) (q (w 0x245403281f300b6 0x384333861b133a 0x1f5400382990502 0x5601b80150006) (w 0x99c1a8804500e5 0x38448a8281133a 0x1160d7807a806f 0x196405866b00f5))) (q (q (w 0x248a039c0b10bbd 0x11b447e89b90016 0x1240c8400b8662 0x2374375800b00aa) (w 0xb5405d801b0d32 0x143c987f700d6 0x1fec5cd88050a2e 0x5ba005c0150006)) (q (w 0x2f6c09889230fde 0x1ac1b4801b0eee 0x201c40287f70ff6 0x5400287930016) (w 0x152c50c400b8006 0x1e4c59680b1019e 0x2c59688f3000a 0x23f450c400b802a))))) (q (q (q (q (w 0x1fec5cd833108da 0x6e0018015032a 0x1fdc2a1823501b5 0x1fec13a87fb100a) (w 0x201c001800b000e 0x15e2024c0150036 0x21406a826b17ce 0x3641a1811300f6)) (q (w 0x1f5402d8801148e 0x2454140899d0ffa 0x6c403804901c2 0x143c987f70fe6) (w 0xc00a800b000e 0x2e23b847a8007 0x56114889705b1 0x7441a88a290a91))) (q (q (w 0x99c2de8a1501b2 0x12621e89068037 0x16bc1f08be10715 0x35a035c281133a) (w 0x1ee14c866700e2 0x216545888f07ed 0x11fc16589b10605 0x55c1b5408d84da)) (q (w 0x232047cbf9089e 0x132046c32f07de 0x92c06c404d8a02 0xce0b58032813b) (w 0x21406c812d13d1 0x1401987a304da 0xe5c24082c2810b 0x4b44d8855f0606)))) (q (q (q (w 0x275c136856d009a 0x1ce41cc83d4809b 0x6bc2ed809f9016 0xa64333804d01b2) (w 0x2ae042826d0066 0x8ec1c285310e29 0x3640678c950422 0xb5434c89d7009a)) (q (w 0xecc40a80bb0dd6 0x9b43a38033106e 0xce055886b010a 0x11ec236861d0301) (w 0x136200ec01d0ee2 0x10f422783fd039e 0x12fc26f877106aa 0x11b4150898f0606))) (q (q (w 0x8d412084a705a6 0x1e7c39784a50766 0x1e643a887a70f1a 0x1e9400e826d010b) (w 0x143ca87a90ef6 0x1c4c37582d50c56 0x101200ec0330176 0x15407984bf087a)) (q (w 0x129c029809108da 0x1ce404f83b301b2 0x206440d880b102e 0x246052883880a7) (w 0x130422981550a99 0x1d44f040a5897e 0x115c1d382fb114e 0x244052834f08fa)))))))) (q (q (q (q (q (w 0x3640d280550a02 0x1a6403d85db0dba 0x14c14c866705aa 0x1c4c00e826d034e) (w 0x7601980bb0dd6 0x15440a806f0ed1 0x9b40d386dd003a 0x33a00ec2990cce)) (q (w 0x15b406c4053837a 0x1ee0f380d880df 0x7c2051c0a301b1 0x79406c40a5842e) (w 0x25e04b80d88157 0x15d2054c0a901b1 0x15cc06c40ad842e 0x2c65c580d8815f))) (q (q (w 0x362059c4b901b1 0xbd406c40b585d6 0x2f649b80d88173 0x362060c9e701b1) (w 0x85c21340c5980e 0x33e49580d88193 0x362068c2170bc5 0x309406c40d39236)) (q (w 0x36e10b89c281af 0x36206ecbd301b1 0x1dd406c40e386da 0x3d667e80d881cb) (w 0x36207bc39501b1 0x85c2ec40fb91a6 0x40e52b80d88203 0x362004c00901b1)))) (q (q (q (w 0x85c37141079396 0x43e10b86248217 0x362088c9bf01b1 0x66406c41158456) (w 0x29e05380d8822f 0x36201cc03901b1 0x86406c4119827a 0x13e02780d88237)) (q (w 0x36208fc12d01b1 0x85c015407380e6 0x17610b805c8057 0x362016c02d01b1) (w 0x26c06c4025804a 0x19e03380d88137 0x36202dc05b01b1 0x13406c41238a02))) (q (q (w 0x3660098296809b 0x1e52092c0cf13d1 0x143d181af0bb6 0x1414c8667024a) (w 0x275c3d68030824b 0x1e7414086a50026 0xc002812501b2 0x275c0648042824b)) (q (w 0x128a021c1250102 0x10c3d280370032 0xc400280030f2a 0x143ce82810d4a) (w 0x8c00cc00301b2 0xde04e80b48063 0x6bc14c85dd013d 0x25c50f8c9a8087))))) (q (q (q (q (w 0x45c0378009005a 0x31dc03780368013 0x199c2ed89ac806f 0x1da204ec1af0532) (w 0x21444468785030a 0x31dc01b809d013f 0x1d407140378006 0x27606c87bb114e)) (q (w 0x24e06c80930ec5 0x47c049809d02b5 0x24e0ca853700de 0x24c085804302b5) (w 0x1a6414c8667006e 0x3640ca803105aa 0x71c03640318006 0xa642af84930c36))) (q (q (w 0x204148800911e6 0xc018806f023e 0x1b643ad40098032 0xc6407880b05ee) (w 0x1a9414c86670bb6 0x6bc00180d90502 0xc004809f0046 0x127440540378032)) (q (w 0x199c0d785db101e 0x2416a86990532 0xc06c80190046 0x56c4284009806e) (w 0x2600180370012 0x205201bc00f0049 0x4c45d940318062 0x1a45a04043938e)))) (q (q (q (w 0x16c067809b04ce 0x1a601b8281133a 0x3064102802f009d 0x4ec09881730586) (w 0x48c06e809701ae 0xcec1b78248805f 0x135c1fa83e70eda 0x16bc27486d90702)) (q (w 0xbdc0d981130b56 0x267436586a5098e 0x1a6407089150502 0x176c030826705aa) (w 0x1b2c14c86670122 0x14dc0ad80370502 0x1a940188069005e 0x364009828100b6))) (w 0x6401b831d000e 0x17c0090006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131953945895024),(1,15033909280),(2,1523743),(3,15705309290),(4,1058472371303170103),(5,14020088505352818483229),(7,1695883),(8,1409171),(9,1761313),(10,594280740356715567642944741408),(12,1035951072081068087),(13,9335092953764415889463),(14,9298240003519121145911),(16,2150190451166623591223145204506647),(17,129206509322399),(18,8634008573884188672046),(19,111607611711530),(21,76170960752366516733075486),(22,1071947981450780718),(23,1035951072080224302),(25,76171182131349389961543735),(26,193140409412957761349448032266),(28,118210050646062),(29,355810211233259546),(30,14161666199),(31,8781708645958350880902),(32,99740328185363323681062922),(33,4746613747856851454334875455987745),(34,5866546557228574761007),(36,12987485177736650293277),(37,827030388608137522873677111307),(38,5111761502371956347423207651008558),(40,14429192216),(41,11585393041839204294711),(42,1753174),(43,58830852251686),(46,50183103494247953473076212801749835823),(47,58830448975883),(49,76170591488721168286089246),(50,69520835524156494927478831),(51,1008831607513276440),(53,693613173064220714),(55,16040943662),(56,11437697456868505870383),(57,129203287015470),(59,53332287348790),(61,129205167022126),(65,1396172513025056790),(66,517290347887301538845485803187416280686622),(68,86871149625372),(69,32154429971679019530210918059777461275238670090246),(70,16980508897),(71,1139542662221324494),(74,123705662603297),(75,87420906364974),(80,896306371543924375888534757391),(81,87420772081710),(82,1053936882281431087),(83,8781690604068828930094),(84,113810124955694),(85,102815813951534),(86,8855513644349823500335),(87,16040714286),(88,8486434612497278353454),(89,102814673100846),(91,103366643630226),(92,130853763137582),(93,413),(94,932332544376094766),(95,102815948431406),(96,936862532081082414),(97,500937519657846360103750783557179925717025),(98,8781492448984497872942),(99,1053955574516105354),(104,132506655146031),(105,1008909681227579425),(106,255045873156951779398740230154),(108,704545),(109,8633918497493259206703),(110,87421510361134),(112,416),(114,1058448728715903022),(115,1080992560946405475),(116,9298240006267967496327),(117,70730646607331134005624879),(118,9298244511517399384240),(119,623994323983012606580040876080),(120,442401),(122,102814874476590),(123,132506923261998),(125,113810125045806),(128,1053955575052918831),(129,130853494702126),(131,9298240006267967332398),(135,7896134292492436766767),(136,842267148361449518),(138,1085493966584258606),(140,16174768174),(141,86865311285278),(144,123155906789409),(145,10671448110),(164,563012083009683516),(166,14228750536),(173,1035907085978312737),(179,1288047087694594062),(187,2515283741154743727621145616498722),(190,16980476061),(193,9298172444576304521425),(195,774704907479162913),(197,80273610948643),(203,94018043199622),(206,14905419600110310195234),(207,95117554827398),(211,1843407),(218,563012083009773610),(219,1013428124262735902),(224,1612416766616059942),(231,14362591255),(238,1058470170803527726),(245,129205166923915),(256,12617998506),(259,995413729243398294),(261,15100780598),(262,14564384972),(266,1067467472507117710),(273,1360113478899384334),(274,166029410197518),(276,1035951073959657561),(285,1657386792527724592),(297,1585320401323032608),(300,16980385937),(302,17594266599438),(310,1843345),(311,170427993604118),(312,1466514),(317,1396146124410372118),(318,1071953479747092526),(319,264949393471234821048244518918),(320,420),(332,432),(334,424),(348,1071970524324905102),(350,1787947744971800582),(358,17594266632214),(360,3383355),(362,428),(371,9076834030391190470856),(372,132505379938511),(375,31737512876698645807292456),(376,14563901494),(381,138554975592649),(386,16040910894),(389,7785431122),(393,58830784872486),(394,609138438938087858917432672390),(396,846783329437295936797848035379),(398,128657893621806),(401,3691397142),(403,1053959974374555783),(407,16980459745),(409,1409195),(410,563003285104230429),(418,8892402616801443758222),(425,16174686379),(433,8855364999164914704442),(436,4612194978516896579613),(439,1841990940500246534),(442,1892398),(451,1504246261309030414),(453,58830449360938),(456,98416425255046),(457,114905475416096),(459,1540267),(460,8855274904080005603375),(474,58830784905258),(487,4612212999513684181024),(493,1409191),(503,16980385999),(507,463901001410535438),(511,15101026461),(516,1139543212648005808),(523,3948067150369521066031),(524,16174645294),(533,1974497),(584,463901001343385614),(585,1008908580776525857),(589,563012083009781840),(591,14942425704640249831496),(594,4612194984014454849553),(595,114861530230040104836759632),(597,1892559),(598,941321049181347888),(599,15200680128819680215120),(600,12987070831177098764368),(602,72544035390781975953793066),(605,14351814606019314769930),(612,1917155),(614,10551929453568162258970),(615,508960090113040416),(625,16980353057),(636,609138438975003871660595617998),(637,5682034072250747191318),(645,1621357445551554600),(649,4169428079254035374094),(658,123323641973908741550309414),(660,10551749296938616569873),(670,4827728531291336422779036916506646),(708,8634112167667311427626),(733,16913440979),(749,170428262178854),(781,3547451),(789,3514649),(802,108207937752590639482585126),(811,3547439),(819,3547447),(843,132506923581645),(844,3514703),(852,3514711),(856,1080944184179867760),(861,16174686254),(864,1053922586415644778),(869,3449191),(874,1837530227665338408),(877,139101778206877),(878,1080987620057137296),(880,2072763),(886,117661301694603),(887,927828388281180175),(889,13577312604388663763017),(891,1053965472469172313),(903,15101198429),(944,1053968771675086944),(953,932356183070220359),(984,102816283967647),(989,13825835086),(1002,1974503),(1006,16980385965),(1083,1949911),(1091,76171219038350535755956427),(1093,711647911263723535),(1095,927828394320977935),(1101,3481959),(1110,3547423),(1120,10551974489564368805902),(1133,13208332681418425950255),(1134,3514721),(1135,3481935),(1138,3449143),(1142,1008886590141939808),(1152,3481903),(1155,12987070831177165439005),(1162,3416427),(1177,3514655),(1188,12322934001327489499150),(1189,139100771729562),(1190,139100771664026),(1196,648548036309671951),(1202,76171182144862937690120394),(1203,1085496717980688557),(1209,16980517037),(1211,76171403514796272344826056),(1217,1053929181136314398),(1224,12550750365),(1230,3449203),(1233,1053957775351300234),(1259,1884387),(1262,10671595662),(1268,11544018974),(1270,1630361895893024810),(1278,132503030710302),(1287,837755299107913761),(1288,14094540954),(1292,1409078),(1314,120960373448851),(1315,128658296299574),(1318,128656686178451),(1320,3481963),(1330,98416962257043),(1349,8855148803289835233310),(1354,12987016787981905813536),(1360,87421510361227),(1362,102815948423322),(1367,72845455369115668251533327),(1369,13356005721448725102666),(1375,1085464827579736094),(1376,111225787599529900205940815),(1378,1035914782559625239),(1383,1071971074416656519),(1397,891425031278863905493223014470),(1399,1396163716932059167),(1402,12550815901),(1406,1135042362202587337),(1407,113810125045905),(1415,120960373448861),(1419,13355929156955920621615),(1421,1666400588180938805),(1437,10551929453568162258958),(1438,132506722099345),(1440,15436447846),(1450,8892344068353730928655),(1451,16174768301),(1473,1067481768373346447),(1482,13318999609771288756258),(1489,102815746965650),(1495,129205167038618),(1497,8634040110076361064586),(1502,1925351),(1507,13726043990878331764818),(1511,13208350699117684908079),(1516,59488064575354144189225652619689386082),(1532,15101255888),(1538,132503701790865),(1540,8486430102296889712670),(1546,1396163716931960863),(1549,8782877617357913024862267493269518),(1558,16980074666),(1584,12550774929),(1599,9298240005716868702286),(1620,1085481323207377038),(1671,1728691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521676 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x199c20b80711029 0x203a018c0650532 0x277401bc071141e 0xa6433380190132) (w 0xc0048007005e 0x24003802f0062 0xc600180d90032 0x174249804502b5)) (q (w 0xc14c86570062 0x24003802f0032 0x48415d80d28013 0x66001800513d2) (w 0x25c016810307b5 0x2ef4004402d860a 0x4c5268042805f 0x640168123004a))) (q (q (w 0x24001802f063a 0x24271801a8027 0xc00280070f2a 0xac00580888033) (w 0x1e543d480bb0e26 0x131406880c3000a 0x1e7400c802b162e 0x2ec3758795000e)) (q (w 0xbc00980e1122a 0x2e0048003000a 0x1b6c0be856f1705 0x1c424940198bf6) (w 0x199c003800b15fe 0xc009802f0532 0x8f41ac82ee8037 0x252425884a7070e)))) (q (q (q (w 0x202c1b180ef1582 0x1c407881b1032 0x1bac35980090faa 0xb5434c80bb0e26) (w 0xc009802f01b2 0x1d400c801b00e2 0x1c00589dd0262 0xa6433380090b7a)) (q (w 0x2a004c013005e 0xa643338007006e 0x240018013005e 0x2407880028013) (w 0xca004c1a70007 0x2ef4001842b011a 0x1ce41cc84a48017 0x29c18a40139032))) (q (q (w 0x2340014019860a 0x12fc22781ce8037 0x99c257846d0646 0x9b439783b305a2) (w 0x1e643d487a70f4a 0x2c00480050f2a 0x1c3a012c0030036 0x140c18284a709f2)) (q (w 0x126c00986eb0e26 0x16f426486dd0176 0xecc00588170006 0x2440588190e72) (w 0x206c001801d04da 0x3f419140138036 0x1dac13386dd00aa 0x9b4009800b0012))))) (q (q (q (q (w 0x69400c402b8006 0x186c2ed807100a6 0x132436e82990cce 0xc2de800b0012) (w 0x6c00e826d0056 0x10ac0098003004a 0x1f428940098006 0x23c005c73700aa)) (q (w 0xfbc12c80730fee 0x200400180050f26 0x2a009c009100a 0x9b402687f70306) (w 0xbc425f84c30046 0xc00287930416 0x2400988051002 0xa002c0030856))) (q (q (w 0x522005c005065e 0x82c17884bf08da 0x82c3bb87f30556 0x200c402800b100e) (w 0x10ac0018009000a 0x2e5de80058006 0x522009c7dd1431 0x11b400988070556)) (q (w 0x82c3bb82f1097e 0x2c40187d5100a 0xc00487f3000a 0x3a44b2803e8007) (w 0xbec4bb40058696 0x113c2df8bf9097e 0x2bf4173814c8013 0x21aa005c5bf041a)))) (q (q (q (w 0x2e54285401381ce 0xbb40e088868033 0x159417483450742 0xe9c0138ace8037) (w 0x8e1418002803b 0x772012cc2d0005 0x9e001834b13ae 0x1ec4eb8025020d)) (q (w 0x2644001402b8006 0x54263806a805b 0x4dc57a80f504b6 0x1d415c40158006) (w 0x201c2668b3b023a 0x1541da81b50672 0xcd41d3853c805f 0x21b456287850a66))) (q (q (w 0xa644568015005e 0xac18e80070236 0x2bc43b86e100aa 0x19a017c0230006) (w 0x7419a403182fe 0x443588730d62 0x1c00a802f0f12 0x46c015831d0062)) (q (w 0x2bc43b86e1001e 0x9f2000c0230006 0x7659d80750172 0x201c3bb8077120d) (w 0x40e3802d003a 0x2bc43b80550dc2 0xa6445680bb0d66 0x46c015831d0062)))))) (q (q (q (q (q (w 0xa000c0230006 0xfb405b401d8dc2 0x4dc15980151346 0x2ac0e3831d000e) (w 0xa541cb40158006 0x11b41c5833908ce 0x20f44368a95098e 0xc0e380bb0d66)) (q (w 0x20dc1b48784805f 0x71c0178033836a 0xdec460876c805f 0x4c3c4838b066a) (w 0xbc402883b10e6 0x22b40e3801d002a 0xc7401880070532 0x8c000811b0056))) (q (q (w 0x2f1c25d87028027 0x118408e83e1059a 0xfe41c5833908ce 0x2a5402584c708da) (w 0x1f5c41e886d099e 0x22b405d86b3100e 0x267414e88df0532 0x31a00ac0330502)) (q (w 0xbe001829f0166 0xce40380f90edd 0x1e0401bc0ff0115 0xda01fc0170eee) (w 0xfc1b487f71066 0xcd43c24037802e 0x14cc01b86f3076e 0x1acc00a818f008e)))) (q (q (q (w 0x1db200ac0bb0dd6 0xcc00a880501f2 0xbc08e8167059a 0x4009802d003a) (w 0x46c003831d0062 0x8c0158299115a 0x1e0da87a88003 0xa009c1e30005)) (q (w 0x514001401580f6 0xce0a180028063 0xa01bc1370005 0xacc001403f8282) (w 0x11614d80028087 0xa023c0bf0005 0xac4001404b856a 0x13e5ab8002809b))) (q (q (w 0xa029cbaf0005 0x2e8c001405b948a 0x1864a6800280bb 0xa032caa50005) (w 0x3140014067961e 0x1b6630800280d3 0xa038c6ed0005 0x804001407381b6)) (q (w 0x1ee072800280ef 0xa03ec0f70005 0x7ac00140818202 0x22e4b380028113) (w 0xa046c3ff0005 0x252c001408f980a 0x24e3d880028123 0xa04bc1110005))))) (q (q (q (q (w 0xe40014099822a 0xe08c80028073 0x16ba010c0230041 0x3fc06580cd148e) (w 0x600180008047 0x1a2001c01100b9 0x6d440340698d76 0x1b44575409b9002)) (q (w 0x162204ec4bb006a 0x131c5ec409f98fe 0x67c0168186814f 0x2934051819711da) (w 0x1bdc4f682288147 0x15414e84fb14a2 0x9c01c80b1038e 0x2a415c833901e6))) (q (q (w 0x401f80bd015e 0x2a41c980c08153 0x2f401e846508da 0x17201ec001007e) (w 0xfc00a807b14ca 0x293404b407b8002 0x1ec000803f005e 0xf403d8327007a)) (q (w 0xf6000803f0072 0xc62013c0270639 0x71c03589a307c2 0xfc01787610246) (w 0x20c417b88530ff6 0xb54354885100aa 0x4013807b0072 0x1ec0514027807a)))) (q (q (q (w 0x48c07d80dd02e2 0x60138001007e 0x1e3d180070f49 0x9e401809b1009) (w 0x1a2003c0070f4d 0xb3200ac06f002a 0x1f40154039839e 0x11e0238332807b)) (q (w 0x402381a7005d 0x54015402f807a 0xae0d38000802b 0xe43d280850f51) (w 0x474000800904da 0x1bac16a862b003a 0x5401580bb0e26 0x26420c4009805e))) (q (q (w 0x23404a40098012 0xba000c0010012 0xb32000c001007e 0xb544998167002e) (w 0x61ba80008013 0xcca002c56b0009 0x81c02a40138026 0x37c577805b1422)) (q (w 0x1cc12d82711a1e 0x71c0038027001e 0x4c14088e5003a 0x1c45d940158002) (w 0x148419c88770102 0x1244434886d0a66 0x2b404f84b5010e 0x1c14e8a51002a))))))) (q (q (q (q (q (q (w 0x71c00e8013004e 0x19400140158002 0x840b34003802a 0x34052401584ba) (w 0x25cc1a982710812 0x403080910096 0x89400a400d8006 0xa7448082d51266)) (q (w 0x74c1b78524802b 0x124401181050386 0xa044ce825d07ee 0xa7444d81af09d6) (w 0x21dc60a8054802f 0x8614088e5035e 0x10e42dd82ed0c89 0x1542df820d086e))) (q (q (w 0x40d780f30212 0x42b080208057 0x275c001808b1682 0xc4eb808b13d2) (w 0x5426380168043 0x5614e8901044a 0x6c172802b04dd 0xa04472829d1136)) (q (w 0x5e0008075035e 0xc4c190809d04dd 0x20cc3dc84c7179e 0x21c03f80171072) (w 0x226c2bb81af002a 0x414088e5053a 0x5e07c8768802b 0x1682017c01504ba)))) (q (q (q (w 0x15941e58255042a 0x1e441b87471682 0x540178075010e 0x72c00c40158002) (w 0x661fb84910386 0xf3c23283e10615 0x1e74031851d090a 0x32a41d38b550672)) (q (w 0x226c2b2801b014e 0x1e94000829d14a2 0x1d43d189830f52 0x16941e8800a8037) (w 0xdfc02a851d0a62 0x223c3cc8c09157e 0xc8458d80190036 0x2f3c46d850305da))) (q (q (w 0x1e943d48983035e 0x543c6879f0f46 0xa0444d8a51133a 0x15dc0008021053a) (w 0x2862005c003001a 0x13402240158116 0x16d42d5825b0037 0x26743fe81f501aa)) (q (w 0xdbc36a40218502 0x88c00f83210386 0x286200fc31300ae 0x8c02f801f0042) (w 0x1ebc2bb825d02ce 0x240416a8933100e 0x2004140899d053a 0x29a00fc803148e))))) (q (q (q (q (w 0x1bbc4ac85650796 0x54401801f00ea 0x20043c9829d1136 0x275c000800d0016) (w 0x424041400b8006 0xa0447280d901e2 0x13c5a0400d8002 0x360058003001a)) (q (w 0x275c00ac08b13d1 0x744fe80ec803f 0x105c28187990aca 0x226c00f87a5179e) (w 0x3c400687a3053a 0xc000800b01b2 0x2e19080348007 0x364eb808b1681))) (q (q (w 0x226c4eb86970055 0x47400682cd053a 0x275c0458a190006 0x1fda006c9d7002a) (w 0x15ac43b4005800a 0x7e03687ba802b 0x133402a80150e7a 0xb5449985290076)) (q (w 0x140008003023a 0xc08e89d70076 0x27a2002c001001a 0x140098077009a) (w 0x360db879c800b 0xb32002c01d0009 0x1d3a009c11d002e 0x10e43b780510092)))) (q (q (q (w 0x62c01a4015861e 0x1b040758bcf0642 0x5200bc29d1136 0xcc01880170b7e) (w 0x3cc01d88dd006e 0x59c03f82cd01f2 0xb5449984cd00aa 0xc0028013023a)) (q (w 0x2c18940158002 0x5441c87b9179e 0xa7444d8013035e 0x59c03f82cd0076) (w 0x47400282d51266 0x9fa005c0010006 0x2c6c00c401384d2 0xc4c1908281133a))) (q (q (w 0xa7444d8bcf035e 0x18a00bc577002b 0xf1c22e845f00ce 0x1d45578ca9074e) (w 0x1e7c3c68b3d002e 0x2f3c28187a91306 0xc4c176829d1136 0x9ea00bc1af0f4a)) (q (w 0x1540e782fd0026 0x94a009c1af0626 0x160c009800d093e 0xc08e83f71836) (w 0x239416a88dd0532 0x6740d783130642 0x2c6c3cf80070396 0xa044ce87a91306)))))) (q (q (q (q (q (w 0x2f3c3d385070f1a 0x1414e889b0f4a 0x4e000800b0f46 0x1d410d84ad073d) (w 0x1c55983390026 0x294400180170f4e 0xbb43d48983053a 0x6bc00287a50626)) (q (w 0x1e000800b0f46 0x3404783350ee1 0x15dc00a888b06fa 0x6bc189879f0f1a) (w 0x284009400d8002 0x302402a800d0f4e 0xa7452880070f32 0x1e9418987a91306))) (q (q (w 0x2c3d181af000a 0x5dc18940078002 0x1dac3b287530017 0x174c0258077038e) (w 0x3e43b481af01f2 0x36000811d059a 0x6bc00581c70049 0x1e8c3c6879f0f4a)) (q (w 0xc00385d3001a 0x102003c0050002 0x291c0258077038e 0x1a3401d88031002) (w 0x26741668023057a 0x22b40b3807f0502 0x1e4c00487af0532 0xc08e8001000e)))) (q (q (q (w 0x1dcc2774009800a 0x87410d823b0672 0x201401385331566 0xa0436580bb0dd6) (w 0x200452380e1122a 0x2e40380751006 0x2c2b283cb17b1 0x1cdc3fb80750012)) (q (w 0x2004294803b02ce 0x1b2c0038a470f26 0x47414c8281115a 0xe0008003000a) (w 0x6c1994005977a 0x1e040805d04e2 0xb544998167023a 0x7a004c001000a))) (q (q (w 0x4004888f010e 0x1cbc54584a48013 0x9b43ce400b8f4e 0x1c01b877106d2) (w 0x1ea43cc800b0f4e 0x1400087a5003a 0x132400180d10012 0xc25580050002)) (q (w 0xb402183968007 0xc04a8120800b 0x65c02e4003800a 0x1e1388072800b) (w 0x1600180890009 0x4007839100e5 0x1c02c805c8013 0x140298010800f))))) (q (q (w 0xc0b781710052 0xe440528092800b 0xa40008aa100da 0x14001816f02e2) (w 0x5bc08680068017 0x14001800102e2 0x1c004810e800f 0xa400080050016)) (w 0xfc001816f02e2 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h55 h57 h59 h61 h80 h92 h95 h96 h97 h109 h111 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4044 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1094 18),(R u98 Z2148 98),(R u63 Z3272 63)⟩,⟨Z315,(R Z1367 u59 59),(R u109 Z2359 109),Z3639⟩,⟨Z525,Z1769,Z2646,Z3841⟩,⟨Z786,(R Z1979 u55 55),Z2877,Z3953⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4085,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1153 u55 55),(R Z2195 u59 59),Z3385⟩,⟨Z342,Z1500,(R u63 Z2392 63),Z3706⟩,⟨Z624,(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨(R u82 Z912 82),(R Z2008 u111 111),(R Z2909 u128 128),Z3974⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z4116,(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,Z1198,Z2228,Z3495⟩,⟨Z402,Z1546,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3765⟩,⟨(R u109 Z660 109),(R Z1877 u45 45),Z2776,Z3909⟩,⟨(R u18 Z974 18),Z2042,(R u127 Z3061 127),Z3999⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4145,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u57 Z1242 57),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3575⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),Z2594,Z3810⟩,⟨Z735,(R u34 Z1922 34),(R u127 Z2834 127),(R Z3929 u76 76)⟩,⟨Z1053,Z2064,(R Z3201 u61 61),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),(R u98 Z2157 98),Z3321⟩,⟨Z322,Z1455,(R u109 Z2364 109),Z3651⟩,⟨Z531,Z1780,(R Z2671 u60 60),Z3849⟩,⟨Z795,(R Z1984 u55 55),(R Z2881 u55 55),Z3957⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4093,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1176 u95 95),Z2205,Z3424⟩,⟨Z346,Z1509,Z2435,Z3722⟩,⟨(R Z643 u45 45),(R u98 Z1827 98),(R Z2748 u125 125),Z3886⟩,⟨Z924,Z2013,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3980⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4120,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1212,Z2250,Z3524⟩,⟨(R u1 Z417 1),(R u63 Z1569 63),Z2511,Z3786⟩,⟨Z671,(R u109 Z1887 109),Z2782,Z3913⟩,⟨Z1025,Z2046,(R u124 Z3111 124),Z4004⟩⟩,⟨⟨⟨Z261,Z4153,Z261,Z261⟩,(R u57 Z1251 57),(R (R u109 Z2327 109) u125 125),Z3589⟩,⟨Z460,(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨Z749,(R u98 Z1938 98),(R u127 Z2843 127),(R Z3934 u76 76)⟩,⟨Z1065,(R Z2086 u45 45),(R (R Z3224 u125 125) u128 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1119 82),Z2170,Z3328⟩,⟨Z331,(R Z1471 u61 61),Z2369,Z3680⟩,⟨(R (R Z559 u76 76) u91 91),Z1791,(R u124 Z2681 124),Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),Z1990,Z2888,Z3963⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4105,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1180 u95 95),Z2216,Z3462⟩,⟨Z356,(R u96 Z1528 96),Z2456,Z3756⟩,⟨(R u109 Z648 109),(R u98 Z1837 98),Z2753,Z3898⟩,⟨Z936,Z2020,Z2965,(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4135,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1222 96),(R u124 Z2257 124),Z3539⟩,⟨(R u1 Z424 1),(R u96 (R u92 Z1643 92) 96),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨(R Z718 u80 80),(R u109 Z1898 109),Z2789,(R Z3919 u76 76)⟩,⟨Z1038,Z2053,(R (R u124 Z3118 124) u128 128),Z4008⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4161,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R (R Z1285 u90 90) u91 91) u121 121),Z2342,Z3595⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),Z1752,Z2623,Z3830⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1948 98),(R u127 Z2850 127),Z3940⟩,⟨Z1072,Z2117,(R u63 Z3235 63),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4061,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1130,Z2185,Z3337⟩,⟨Z335,(R (R Z1495 u95 95) u125 125),Z2375,Z3686⟩,⟨(R Z588 u28 28),(R Z1796 u97 97),Z2706,Z3877⟩,⟨(R u82 (R u65 Z864 65) 82),Z2000,Z2901,Z3969⟩⟩,⟨⟨⟨Z158,Z4109,Z158,Z158⟩,Z1186,(R Z2221 u111 111),Z3467⟩,⟨Z383,Z1536,Z2461,Z3761⟩,⟨Z656,Z1852,Z2761,Z3902⟩,⟨(R (R Z964 u84 84) u91 91),Z2031,(R u124 Z3003 124),Z3993⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4141,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1231 u84 84),(R u109 Z2307 109),Z3545⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3803⟩,⟨Z722,(R u34 Z1910 34),Z2799,(R (R Z3923 u76 76) u91 91)⟩,⟨Z1046,Z2057,Z3197,Z4016⟩⟩,⟨⟨Z308,Z1355,(R Z2354 u45 45),Z3632⟩,⟨Z518,Z1764,Z2641,Z3835⟩,⟨Z779,Z1959,Z2870,Z3945⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),(R u127 Z3257 127),(R Z4039 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4045 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1103 82),(R u98 Z2151 98),Z3317⟩,⟨Z317,Z1447,(R u109 Z2361 109),Z3641⟩,⟨Z528,Z1770,Z2647,Z3842⟩,⟨Z788,Z1980,Z2878,Z3954⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4087,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1154 u55 55),(R Z2196 u59 59),Z3397⟩,⟨Z343,Z1506,(R u63 Z2399 63),Z3716⟩,⟨Z626,(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R Z2009 u111 111),(R Z2910 u128 128),Z3975⟩⟩,⟨⟨⟨Z194,Z4117,Z194,Z194⟩,(R Z1208 u32 32),Z2230,Z3496⟩,⟨(R Z403 u80 80),(R Z1551 u90 90),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3773⟩,⟨(R u109 Z663 109),(R u109 Z1880 109),Z2778,Z3910⟩,⟨(R u18 Z983 18),Z2043,(R u124 (R u92 Z3101 92) 124),Z4000⟩⟩,⟨⟨⟨Z244,Z4146,Z244,Z244⟩,(R u57 Z1245 57),(R (R u109 Z2324 109) u111 111),Z3577⟩,⟨(R u65 Z449 65),(R u98 Z1737 98),Z2597,Z3813⟩,⟨Z745,(R u98 Z1932 98),(R u127 Z2837 127),(R Z3931 u76 76)⟩,⟨Z1058,(R u57 Z2067 57),Z3220,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4053,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1113 82),(R u98 Z2158 98),Z3323⟩,⟨Z323,Z1464,(R u109 Z2365 109),Z3661⟩,⟨Z536,Z1781,(R Z2673 u60 60),Z3854⟩,⟨Z830,Z1985,(R Z2883 u55 55),Z3960⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4095,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1177 u95 95),Z2210,Z3437⟩,⟨Z347,Z1510,Z2446,Z3724⟩,⟨Z645,(R u98 Z1828 98),(R Z2750 u125 125),(R Z3895 u76 76)⟩,⟨Z926,Z2014,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4123,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1216 96),(R u124 Z2252 124),Z3525⟩,⟨(R u1 Z420 1),(R u63 Z1571 63),(R (R Z2538 u97 97) u121 121),Z3787⟩,⟨Z681,(R u109 Z1892 109),Z2783,Z3914⟩,⟨Z1027,Z2047,(R u124 (R u92 Z3112 92) 124),Z4005⟩⟩,⟨⟨⟨Z277,Z4154,Z277,Z277⟩,(R u57 Z1254 57),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3591⟩,⟨Z466,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨Z750,(R u98 Z1942 98),(R u127 Z2846 127),(R Z3935 u76 76)⟩,⟨Z1069,(R u109 Z2091 109),(R (R Z3225 u125 125) u128 128),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4058,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1120 82),Z2172,Z3331⟩,⟨Z332,(R Z1473 u61 61),Z2370,Z3682⟩,⟨(R (R Z561 u76 76) u91 91),Z1792,(R u124 Z2690 124),Z3873⟩,⟨(R u18 (R u1 Z840 1) 18),Z1991,Z2891,(R Z3964 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4106,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1181 u95 95),(R Z2217 u111 111),Z3463⟩,⟨Z363,(R u96 Z1529 96),Z2458,Z3758⟩,⟨(R u109 Z651 109),(R u98 Z1839 98),Z2755,Z3899⟩,⟨Z937,Z2021,(R u57 Z2971 57),Z3985⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4136,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1223 96),(R u124 Z2261 124),Z3540⟩,⟨(R u1 Z426 1),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨(R Z719 u80 80),(R Z1901 u97 97),Z2793,(R Z3920 u76 76)⟩,⟨Z1039,Z2054,Z3177,Z4009⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4164,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1286 u90 90) u121 121),Z2343,Z3596⟩,⟨Z512,Z1753,Z2630,Z3831⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1949 98),(R u127 Z2852 127),Z3942⟩,⟨Z1074,(R u34 Z2122 34),(R u63 Z3236 63),(R Z4034 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4064,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1132,Z2188,Z3339⟩,⟨Z336,(R (R Z1496 u95 95) u125 125),Z2381,Z3688⟩,⟨(R Z590 u28 28),Z1799,Z2707,Z3879⟩,⟨(R u82 (R u65 Z866 65) 82),Z2003,(R Z2906 u128 128),Z3970⟩⟩,⟨⟨⟨Z159,Z4110,Z159,Z159⟩,Z1188,(R Z2222 u111 111),Z3488⟩,⟨Z389,(R u96 Z1540 96),Z2472,Z3762⟩,⟨(R u109 Z657 109),Z1855,Z2762,Z3904⟩,⟨(R (R Z965 u84 84) u91 91),Z2039,(R (R Z3016 u90 90) u121 121),Z3994⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4142,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,(R u109 Z2309 109),Z3546⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3805⟩,⟨(R Z723 u80 80),(R u34 Z1911 34),Z2802,(R Z3924 u76 76)⟩,⟨Z1048,Z2059,(R Z3198 u61 61),(R Z4017 u91 91)⟩⟩,⟨⟨Z309,(R (R Z1363 u28 28) u59 59),(R u109 Z2356 109),Z3633⟩,⟨Z519,Z1765,Z2642,Z3837⟩,⟨Z781,Z1962,Z2871,Z3949⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R Z4041 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4046 u91 91),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),(R u98 Z2152 98),Z3318⟩,⟨Z318,Z1452,(R u109 Z2362 109),Z3642⟩,⟨Z529,Z1777,Z2653,Z3847⟩,⟨Z790,(R Z1982 u55 55),Z2879,Z3955⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1155 u55 55),Z2198,Z3399⟩,⟨Z344,Z1507,(R u63 Z2401 63),Z3719⟩,⟨Z630,(R u34 Z1813 34),Z2742,Z3884⟩,⟨Z917,(R Z2010 u111 111),(R Z2911 u128 128),Z3976⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4118,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1210 96),Z2236,Z3505⟩,⟨(R Z404 u80 80),(R u63 Z1566 63),Z2488,Z3774⟩,⟨(R u109 Z664 109),Z1881,Z2779,Z3911⟩,⟨(R u18 Z986 18),Z2044,(R u124 (R u92 Z3106 92) 124),Z4002⟩⟩,⟨⟨⟨Z247,Z4151,Z247,Z247⟩,Z1247,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3578⟩,⟨(R u65 Z450 65),(R u98 Z1739 98),Z2598,Z3816⟩,⟨Z747,(R u98 Z1936 98),(R u127 Z2840 127),(R Z3932 u76 76)⟩,⟨Z1063,(R u57 Z2074 57),Z3222,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4054,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1114 82),(R u98 Z2160 98),Z3325⟩,⟨Z328,(R Z1469 u61 61),Z2367,Z3665⟩,⟨Z551,Z1789,(R u124 Z2678 124),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),Z1987,(R Z2884 u55 55),Z3961⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4101,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1178,Z2211,Z3445⟩,⟨Z349,Z1519,Z2448,Z3745⟩,⟨Z646,(R u98 Z1829 98),(R Z2751 u125 125),Z3896⟩,⟨Z934,Z2016,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4133,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1217 96),Z2254,Z3536⟩,⟨(R u1 Z421 1),(R u63 Z1572 63),(R (R Z2539 u97 97) u121 121),Z3789⟩,⟨Z694,(R u109 Z1893 109),Z2787,Z3917⟩,⟨Z1032,Z2051,(R u124 (R u92 Z3113 92) 124),Z4006⟩⟩,⟨⟨⟨Z287,Z4157,Z287,Z287⟩,Z1256,Z2329,Z3593⟩,⟨Z471,Z1746,(R (R Z2619 u55 55) u59 59),Z3827⟩,⟨Z761,(R u98 Z1943 98),(R u127 Z2847 127),(R Z3936 u76 76)⟩,⟨Z1070,(R u109 Z2103 109),(R (R Z3226 u125 125) u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,(R u82 Z1121 82),Z2179,Z3333⟩,⟨Z333,Z1481,Z2371,Z3683⟩,⟨(R (R Z562 u76 76) u91 91),(R Z1794 u97 97),(R Z2696 u84 84),Z3874⟩,⟨(R u82 (R u65 Z859 65) 82),Z1994,Z2897,Z3965⟩⟩,⟨⟨⟨Z139,Z4107,Z139,Z139⟩,Z1182,(R Z2218 u111 111),Z3464⟩,⟨Z377,(R u96 Z1530 96),Z2459,Z3759⟩,⟨(R u109 Z653 109),(R u98 Z1840 98),Z2756,Z3900⟩,⟨Z938,Z2025,(R u57 Z2972 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4137,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1224,(R u124 Z2266 124),Z3542⟩,⟨Z429,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨(R Z720 u80 80),Z1905,Z2794,(R Z3921 u76 76)⟩,⟨Z1043,Z2055,Z3194,Z4010⟩⟩,⟨⟨Z300,(R u18 Z1297 18),Z2344,Z3613⟩,⟨Z513,Z1754,Z2634,Z3832⟩,⟨(R (R Z776 u95 95) u111 111),Z1955,Z2855,Z3943⟩,⟨Z1076,(R u34 Z2125 34),(R u63 Z3246 63),(R Z4036 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4079,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1141,(R Z2191 u59 59),Z3341⟩,⟨Z340,(R (R Z1497 u95 95) u125 125),(R u63 Z2388 63),Z3697⟩,⟨Z618,(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2005 u111 111),(R Z2907 u128 128),Z3972⟩⟩,⟨⟨⟨Z174,Z4113,Z174,Z174⟩,Z1189,Z2223,Z3489⟩,⟨Z395,(R u96 Z1541 96),(R (R Z2482 u111 111) u128 128),Z3763⟩,⟨Z658,Z1868,Z2767,Z3906⟩,⟨(R (R Z967 u84 84) u91 91),Z2040,(R u127 (R u124 Z3049 124) 127),Z3995⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4143,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1236,(R u109 Z2311 109),Z3559⟩,⟨(R u65 Z443 65),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨Z724,(R u34 Z1916 34),Z2804,(R Z3926 u76 76)⟩,⟨Z1051,Z2060,(R Z3199 u61 61),Z4018⟩⟩,⟨⟨Z310,(R (R Z1364 u28 28) u59 59),(R u109 Z2357 109),Z3635⟩,⟨Z522,Z1766,Z2644,Z3839⟩,⟨Z782,Z1965,Z2872,Z3950⟩,⟨(R u18 Z1087 18),(R u34 Z2134 34),(R u63 Z3266 63),(R Z4042 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4049 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),(R u98 Z2154 98),Z3319⟩,⟨Z320,Z1453,(R u109 Z2363 109),Z3644⟩,⟨Z530,Z1778,Z2654,Z3848⟩,⟨Z792,(R Z1983 u55 55),(R Z2880 u55 55),Z3956⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4091,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1158,Z2200,Z3408⟩,⟨Z345,Z1508,(R u63 Z2402 63),Z3721⟩,⟨Z632,(R u98 Z1826 98),(R Z2747 u125 125),Z3885⟩,⟨Z922,Z2011,(R u57 Z2920 57),Z3977⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4119,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1211,Z2241,Z3517⟩,⟨(R Z405 u80 80),(R u63 Z1568 63),(R u57 Z2499 57),Z3784⟩,⟨Z665,(R u109 Z1886 109),Z2781,Z3912⟩,⟨Z1023,Z2045,(R u124 (R u92 Z3107 92) 124),Z4003⟩⟩,⟨⟨⟨Z249,Z4152,Z249,Z249⟩,(R u57 Z1248 57),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3579⟩,⟨(R u65 Z452 65),(R u98 Z1740 98),Z2610,Z3817⟩,⟨Z748,(R u98 Z1937 98),(R u127 Z2841 127),(R Z3933 u76 76)⟩,⟨Z1064,(R u57 Z2080 57),Z3223,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),(R u98 Z2161 98),Z3327⟩,⟨Z330,(R Z1470 u61 61),Z2368,Z3670⟩,⟨Z556,Z1790,Z2679,Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),Z1988,Z2886,Z3962⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4103,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1179 u95 95),Z2212,Z3458⟩,⟨Z353,Z1520,Z2453,Z3749⟩,⟨Z647,(R u98 Z1836 98),(R Z2752 u125 125),Z3897⟩,⟨Z935,Z2019,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4134,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1218,(R u124 Z2255 124),Z3538⟩,⟨(R u1 Z423 1),(R u63 Z1573 63),Z2541,Z3792⟩,⟨Z695,Z1894,Z2788,(R Z3918 u76 76)⟩,⟨Z1037,Z2052,(R u124 (R u92 Z3117 92) 124),Z4007⟩⟩,⟨⟨⟨Z288,Z4158,Z288,Z288⟩,(R (R (R Z1283 u90 90) u91 91) u121 121),Z2341,Z3594⟩,⟨Z472,Z1751,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1944 98),(R u127 Z2849 127),(R Z3939 u76 76)⟩,⟨Z1071,(R (R Z2114 u97 97) u121 121),(R (R Z3227 u125 125) u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1129,Z2181,Z3335⟩,⟨Z334,(R Z1494 u95 95),Z2374,Z3684⟩,⟨(R (R Z563 u76 76) u91 91),(R Z1795 u97 97),Z2700,Z3875⟩,⟨(R u82 (R u65 Z862 65) 82),Z1996,Z2898,Z3967⟩⟩,⟨⟨⟨Z146,Z4108,Z146,Z146⟩,Z1185,(R Z2219 u111 111),Z3465⟩,⟨Z378,Z1535,Z2460,Z3760⟩,⟨(R u109 Z654 109),Z1850,Z2757,(R Z3901 u91 91)⟩,⟨Z962,Z2028,(R Z2991 u60 60),Z3991⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4140,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1228 96),(R Z2271 u76 76),Z3543⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨(R Z721 u80 80),(R u34 Z1906 34),Z2795,(R Z3922 u76 76)⟩,⟨Z1044,Z2056,Z3195,Z4015⟩⟩,⟨⟨Z306,(R u18 Z1306 18),Z2345,Z3620⟩,⟨Z517,Z1763,Z2640,Z3833⟩,⟨Z778,Z1958,Z2859,(R Z3944 u91 91)⟩,⟨(R u18 Z1077 18),(R u34 Z2126 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4038 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4081,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1151 u55 55),(R Z2193 u59 59),Z3384⟩,⟨Z341,(R (R Z1499 u95 95) u125 125),(R u63 Z2390 63),Z3703⟩,⟨Z621,(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨(R u82 Z902 82),(R Z2006 u111 111),Z2908,Z3973⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4115,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,Z1192,Z2224,Z3491⟩,⟨(R Z401 u80 80),(R u96 Z1542 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3764⟩,⟨(R u109 Z659 109),(R Z1874 u45 45),Z2768,Z3907⟩,⟨(R u18 Z971 18),Z2041,(R u127 (R u124 Z3050 124) 127),Z3996⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4144,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u57 Z1239 57),(R u109 Z2320 109),Z3574⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3809⟩,⟨Z729,(R u34 Z1917 34),Z2805,(R Z3928 u76 76)⟩,⟨Z1052,Z2063,(R Z3200 u61 61),Z4020⟩⟩,⟨⟨Z314,(R (R Z1366 u28 28) u59 59),(R u109 Z2358 109),Z3637⟩,⟨Z524,Z1768,Z2645,Z3840⟩,⟨Z784,Z1971,Z2873,Z3952⟩,⟨(R u18 Z1089 18),(R u98 Z2145 98),(R u63 Z3267 63),(R Z4043 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
