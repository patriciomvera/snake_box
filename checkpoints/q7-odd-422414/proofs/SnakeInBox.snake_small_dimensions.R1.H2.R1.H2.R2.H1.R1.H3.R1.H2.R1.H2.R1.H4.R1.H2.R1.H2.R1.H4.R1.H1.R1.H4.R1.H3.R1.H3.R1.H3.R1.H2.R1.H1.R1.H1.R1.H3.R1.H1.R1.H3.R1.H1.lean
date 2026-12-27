import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2387089 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 131953275011240) (lf 14698561690) (lf 3424615)) (node (lf 113259295359110) (lf 4094107681) (lf 127558852591782) (lf 126454038577176)) (node (lf 6107160603) (lf 99740291233316286277107722) (lf 8389566517) (lf 119860592590926)) (node (lf 1876141) (lf 8855446076609772716176) (lf 3178789) (lf 1876141))) (node (node (lf 10134610055) (lf 12685090997) (lf 105181121531399715324264476) (lf 3539315)) (node (lf 10403094675) (lf 1679561) (lf 9150666052578913616040) (lf 16107405340)) (node (lf 846763051944411276) (lf 6241787981) (lf 136905641238713) (lf 136353804124246)) (node (lf 7046897705) (lf 119861130453138) (lf 3375425) (lf 7046897705))) (node (node (lf 2885804043) (lf 11511308765289616048152) (lf 106390194929471083827036192) (lf 3408255)) (node (lf 17044108140551) (lf 127007486189767) (lf 13429720636300764741676) (lf 16912449566)) (node (lf 6509830175) (lf 114912858300615) (lf 139104597409980) (lf 138553498501216)) (node (lf 876587) (lf 12617996333166656897046) (lf 3293515) (lf 876587))) (node (node (lf 95118293082253) (lf 1548349) (lf 1876195) (lf 15369109520)) (node (lf 48932092846101) (lf 14027399367) (lf 132506990739632) (lf 1966115)) (node (lf 319523) (lf 123709085573321) (lf 3416479) (lf 136355146301546)) (node (lf 15906250925) (lf 66526963769429) (lf 3391835) (lf 15906250925)))) (node (node (node (lf 1204363) (lf 98968060313746) (lf 53332555817037) (lf 3211625)) (node (lf 114909770817677) (lf 1441222253529727024) (lf 66527500754985) (lf 138548666662936)) (node (lf 85772310036618) (lf 129207314784459) (lf 136905641074869) (lf 126457662455886)) (node (lf 6912548903) (lf 6107603027) (lf 3309861) (lf 6912548903))) (node (node (lf 13355901063) (lf 16443154581) (lf 6510338079) (lf 3408249)) (node (lf 12013756563) (lf 1876173) (lf 1630362445917470794) (lf 1335326)) (node (lf 18144022421519) (lf 7315496973) (lf 136905574121656) (lf 15369715802)) (node (lf 12416589993) (lf 7852433491) (lf 3506497) (lf 12416589993))) (node (node (lf 9597722763) (lf 16711622825) (lf 15101198496) (lf 3539327)) (node (lf 10256524826167014998022) (lf 127008023109831) (lf 132507057873069) (lf 14362001443)) (node (lf 2214797329) (lf 114363102445710) (lf 1056893) (lf 15705350250)) (node (lf 1417261) (lf 14430126278) (lf 3457359) (lf 1417261))) (node (node (lf 2080514063) (lf 1024061) (lf 1892455) (lf 136349106503696)) (node (lf 828750302635278484) (lf 14027399305) (lf 1085497268139327664) (lf 16912449571)) (node (lf 1368227) (lf 123709085573265) (lf 3383707) (lf 138555109113976)) (node (lf 3288653839) (lf 66526963769369) (lf 3195229) (lf 3288653839)))) (node (node (node (lf 1105927) (lf 7852171315) (lf 68725718605853) (lf 3178861)) (node (lf 7674638256168252833928) (lf 581699) (lf 132506789404873) (lf 10469531676)) (node (lf 1286173) (lf 129206509461643) (lf 1135041811574325428) (lf 138552290541646)) (node (lf 15503532199) (lf 6107586579) (lf 3309863) (lf 15503532199))) (node (node (lf 92919001325703) (lf 1368215) (lf 6376054863) (lf 3219847)) (node (lf 10182981059645284720658) (lf 47834058006599) (lf 129758144512202) (lf 14630469662)) (node (lf 10551960966121102950414) (lf 14027432077) (lf 14020102025498824900700) (lf 136354072559706)) (node (lf 15637881001) (lf 16443416787) (lf 3195205) (lf 15637881001))) (node (node (lf 11476787339) (lf 4094058539) (lf 7181492323) (lf 9663963152)) (node (lf 10268893319) (lf 963883583378350214) (lf 139104396091565) (lf 15033172003)) (node (lf 123705863938201) (lf 53331750412361) (lf 3162371) (lf 16644874360)) (node (lf 4094042157) (lf 53332287348821) (lf 3211601) (lf 4094042157))) (node (node (lf 43432789794827) (lf 8389107765) (lf 1612345848116297766) (lf 10200834072)) (node (lf 1269787) (lf 50033081294923) (lf 203417436569682) (lf 14630469699)) (node (lf 10773348927599370633250) (lf 132505178579089) (lf 3391773) (lf 10773348927599370633250)) (node (lf 166029074677774) (lf 51133398212635) (lf 3375457) (lf 166029074677774)))) (node (node (node (lf 2617434119) (lf 7852236853) (lf 53332555702301) (lf 3285391)) (node (lf 3422740499) (lf 630857) (lf 136905372803273) (lf 123155772080156)) (node (lf 6936696433977169445004) (lf 1053962173263995018) (lf 13872528070710125199448) (lf 15369683030)) (node (lf 3825541159) (lf 120410953375891) (lf 3211577) (lf 3825541159))) (node (node (lf 900812294115631238) (lf 8120639541) (lf 53332555800657) (lf 3441021)) (node (lf 954862087250813074) (lf 47834057990151) (lf 129207784521898) (lf 15435874334)) (node (lf 2214846493) (lf 12322848423588720623686) (lf 16980541676) (lf 126458870415456)) (node (lf 368683) (lf 48934106587207) (lf 3162439) (lf 368683))) (node (node (lf 13624500363) (lf 172627352502314) (lf 827491) (lf 117657408552976)) (node (lf 14429642887) (lf 5973286983) (lf 132507057856721) (lf 15435874339)) (node (lf 123156108116120) (lf 12396644407632368042000) (lf 3260675) (lf 16108011622)) (node (lf 11879686315) (lf 66526963769431) (lf 3539287) (lf 11879686315))) (node (node (lf 5301854223) (lf 139100905906333) (lf 128108608413863) (lf 117657945423896)) (node (lf 2080595987) (lf 58829174300683) (lf 2007157) (lf 1966147)) (node (lf 1417385) (lf 132506252353681) (lf 3440927) (lf 1417385)) (node (lf 401425) (lf 12765570287405265141786) (lf 3514795) (lf 401425))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 14698496154) (lf 3457383)) (node (lf 44533509398543) (lf 4094042145) (lf 127008761233574) (lf 128653061865496)) (node (lf 6107127827) (lf 120410416455883) (lf 112434676557187076642734132) (lf 123159127523406)) (node (lf 1876149) (lf 1728595) (lf 3195173) (lf 1876149))) (node (node (lf 11208351879) (lf 12416622741) (lf 6510338139) (lf 3342709)) (node (lf 14161191059) (lf 1745097) (lf 1925227) (lf 136349911810076)) (node (lf 846764701413179532) (lf 7315529805) (lf 16712106216) (lf 138552827412566)) (node (lf 11879653543) (lf 1744981) (lf 3408193) (lf 11879653543))) (node (node (lf 5033287691) (lf 12416622745) (lf 1843408) (lf 3441023)) (node (lf 47830836387863) (lf 113812943986823) (lf 13429788191944442740780) (lf 1335363)) (node (lf 2214830105) (lf 114363102478534) (lf 25636634718) (lf 15435874405)) (node (lf 7181000715) (lf 12617996333166656798742) (lf 3342667) (lf 7181000715))) (node (node (lf 112710479126669) (lf 499765) (lf 1908965) (lf 126453501706256)) (node (lf 101715631349911) (lf 15638012103) (lf 1085497268139327664) (lf 1966243)) (node (lf 352291) (lf 132505178595529) (lf 3482023) (lf 138554169589866)) (node (lf 12684992653) (lf 53332287332377) (lf 3440987) (lf 12684992653)))) (node (node (node (lf 1335435) (lf 1482805) (lf 68725987057755) (lf 3391851)) (node (lf 6493974569610265067656) (lf 1441222253529727008) (lf 13282128667113555558440) (lf 10469228572)) (node (lf 119857237680274) (lf 120410282221707) (lf 139104664330421) (lf 128656685744206)) (node (lf 6912532487) (lf 6107619411) (lf 3326245) (lf 6912532487))) (node (node (lf 13356032135) (lf 9002857885867424759956) (lf 6376087639) (lf 3424633)) (node (lf 14161240211) (lf 1876181) (lf 1630362445917470762) (lf 548894)) (node (lf 17044242358287) (lf 14027432139) (lf 16712007864) (lf 126458467762266)) (node (lf 11879653513) (lf 6241853525) (lf 3522881) (lf 11879653513))) (node (node (lf 10403029131) (lf 16711622809) (lf 15101198496) (lf 83572547584016)) (node (lf 10256777027746147745798) (lf 118211393151111) (lf 139104127639757) (lf 14362632278)) (node (lf 6509830169) (lf 113813011087502) (lf 8658034785) (lf 1966181)) (node (lf 3288703019) (lf 14430126230) (lf 3490127) (lf 3288703019))) (node (node (lf 43432789811215) (lf 8389107765) (lf 57731273482279) (lf 138548129792016)) (node (lf 828746454143238280) (lf 15638012041) (lf 7852548179) (lf 16912769148)) (node (lf 1400995) (lf 132505178595473) (lf 3277077) (lf 1400995)) (node (lf 166029477363750) (lf 103972048106303450790821912) (lf 3244381) (lf 166029477363750)))) (node (node (node (lf 1543626759) (lf 4094107701) (lf 68725987057749) (lf 3244397)) (node (lf 1204243) (lf 614467) (lf 132506789404841) (lf 113260167282716)) (node (lf 85837127663781805736280084) (lf 129207314768011) (lf 2039929) (lf 119861129461846)) (node (lf 15503515783) (lf 120410953392339) (lf 3359023) (lf 15503515783))) (node (node (lf 110511187370119) (lf 101167016493206) (lf 6376054815) (lf 3375485)) (node (lf 86321931657363) (lf 56630151028807) (lf 129758144512170) (lf 15033171998)) (node (lf 10551960965571011592206) (lf 1695823) (lf 14020102025498824900668) (lf 138553095848026)) (node (lf 15637749897) (lf 14295916693) (lf 3227973) (lf 15637749897))) (node (node (lf 13624270987) (lf 4094058523) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 118207768879239) (lf 1035941177416278150) (lf 8855504637150434525356) (lf 15033720928)) (node (lf 123705863938193) (lf 53331750412305) (lf 3187075) (lf 16912449637)) (node (lf 3288702989) (lf 66526426882133) (lf 3359063) (lf 3288702989))) (node (node (lf 5301723147) (lf 8389107757) (lf 1612345848116068390) (lf 10939990040)) (node (lf 2080612379) (lf 58829174317131) (lf 203417436569650) (lf 15033172035)) (node (lf 1384611) (lf 132506252353737) (lf 3522845) (lf 1384611)) (node (lf 1450033) (lf 12765570287955625001034) (lf 3408225) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 12685058227) (lf 68725987057693) (lf 3482023)) (node (lf 5570224147) (lf 696393) (lf 136905372803241) (lf 10469810204)) (node (lf 720662262378037388) (lf 5436448843) (lf 13872528070710125199416) (lf 126458199326806)) (node (lf 7046766631) (lf 119861130461395) (lf 3391803) (lf 7046766631))) (node (node (lf 900812294652502150) (lf 3825541145) (lf 106390194929471084095537232) (lf 3539325)) (node (lf 954862087519248530) (lf 56630151012359) (lf 1941613) (lf 15704342558)) (node (lf 53328528793629) (lf 12322848423588720623630) (lf 139104597409980) (lf 128657893703776)) (node (lf 7181017131) (lf 48934106587159) (lf 3342663) (lf 7181017131))) (node (node (lf 86321394720907) (lf 172627352502298) (lf 860261) (lf 119856431841296)) (node (lf 963853893275631750) (lf 5973352521) (lf 132507057856689) (lf 15436374118)) (node (lf 123156108116112) (lf 123709085573325) (lf 3293443) (lf 136354877866086)) (node (lf 12684992683) (lf 53332287348761) (lf 3178841) (lf 12684992683))) (node (node (lf 113809185431691) (lf 103915929829532) (lf 127008828350631) (lf 119856968712216)) (node (lf 50029859659795) (lf 58829979607051) (lf 8389599349) (lf 16643981379)) (node (lf 1482921) (lf 8855446076609906966728) (lf 3473695) (lf 1482921)) (node (lf 132503030833297) (lf 120410684874907) (lf 3539297) (lf 132503030833297))))) (node (node (node (node (lf 1204359) (lf 434227) (lf 120410617757850) (lf 3539303)) (node (lf 97317584773263) (lf 3825606689) (lf 1908841) (lf 16107372568)) (node (lf 120407060603027) (lf 129206509478091) (lf 139104933028053) (lf 13825253454)) (node (lf 1026919682631073954) (lf 50033618231379) (lf 3227941) (lf 1026919682631073954))) (node (node (lf 13355835527) (lf 16443187381) (lf 6510338135) (lf 3252619)) (node (lf 10403111059) (lf 1876169) (lf 59930565173323) (lf 138548935098396)) (node (lf 18144022454295) (lf 5436448781) (lf 136905574121656) (lf 123159932829786)) (node (lf 12416524455) (lf 5973385299) (lf 3440961) (lf 12416524455))) (node (node (lf 2885902347) (lf 16711622837) (lf 15101198496) (lf 3473791)) (node (lf 47830836371475) (lf 127008023060679) (lf 139104396091627) (lf 13825064995)) (node (lf 2214830097) (lf 936862535504150670) (lf 8658067577) (lf 15436914790)) (node (lf 7181000715) (lf 12617996332616565440534) (lf 3408207) (lf 7181000715))) (node (node (lf 1171471) (lf 499757) (lf 1941733) (lf 128652524994576)) (node (lf 6789122479188201341064) (lf 13490512009) (lf 132506990543024) (lf 16643981347)) (node (lf 417827) (lf 114912858284177) (lf 3514795) (lf 16644964472)) (node (lf 15906349229) (lf 66526963769417) (lf 3490139) (lf 15906349229)))) (node (node (node (lf 1335443) (lf 3825639475) (lf 53332555816989) (lf 3457387)) (node (lf 7674566190327676371080) (lf 1441222253529661472) (lf 13282196222757233557544) (lf 10469269532)) (node (lf 119857237680266) (lf 129207314800843) (lf 1135043461982748852) (lf 16107814990)) (node (lf 10847144904496058220550) (lf 50033618214931) (lf 3162407) (lf 10847144904496058220550))) (node (node (lf 84122371432583) (lf 1515687) (lf 6376087631) (lf 3449251)) (node (lf 14161436819) (lf 125358554317000) (lf 1630362445917274154) (lf 13825064990)) (node (lf 10551960966121102983190) (lf 15906480331) (lf 2072701) (lf 128657491050586)) (node (lf 15637815465) (lf 5973385237) (lf 3547567) (lf 15637815465))) (node (node (lf 13624254603) (lf 136901614280857) (lf 15101198496) (lf 85771570872336)) (node (lf 10268893331) (lf 127007486173319) (lf 139104127639725) (lf 14630469667)) (node (lf 6509830161) (lf 1712209) (lf 1056889) (lf 1966309)) (node (lf 4094009387) (lf 14430027926) (lf 3539279) (lf 4094009387))) (node (node (lf 5301739535) (lf 8389107757) (lf 56631493189671) (lf 85772107743256)) (node (lf 828750302635278472) (lf 1044949476249747592) (lf 7852417075) (lf 13825065027)) (node (lf 1466531) (lf 132506252353741) (lf 3211543) (lf 1466531)) (node (lf 166029477363726) (lf 103972048137830297449857048) (lf 3293533) (lf 166029477363726)))) (node (node (node (lf 2617368583) (lf 3825639445) (lf 53332555767837) (lf 3309933)) (node (lf 5570207763) (lf 680003) (lf 136904835915977) (lf 117658213859356)) (node (lf 85837127663781805736280076) (lf 981897982156300426) (lf 66528305946681) (lf 123159664394326)) (node (lf 1035920284480454790) (lf 118211795902611) (lf 3457327) (lf 1035920284480454790))) (node (node (lf 92919001391241) (lf 1515577) (lf 6375989279) (lf 3391869)) (node (lf 99516339658901) (lf 56630687899719) (lf 1062978719843958954) (lf 827422)) (node (lf 1318945) (lf 44535523106831) (lf 14020102025498824769596) (lf 15033213024)) (node (lf 8560118009301034123400) (lf 16443416725) (lf 3293509) (lf 8560118009301034123400))) (node (node (lf 11476885643) (lf 4093992987) (lf 126459139874978) (lf 9664225296)) (node (lf 14429659287) (lf 1035945575462789254) (lf 9298226494919463764140) (lf 1335397)) (node (lf 123705863905425) (lf 53331750363153) (lf 3195139) (lf 16913309820)) (node (lf 7315267629) (lf 48934106603545) (lf 3424599) (lf 7315267629))) (node (node (lf 2080497671) (lf 8389107741) (lf 1612345298024710182) (lf 10201096216)) (node (lf 50029859676187) (lf 58829979639883) (lf 203417436438578) (lf 15435874371)) (node (lf 1417379) (lf 123709085524113) (lf 3359007) (lf 1417379)) (node (lf 401453) (lf 12765570287955625000986) (lf 3440993) (lf 401453)))) (node (node (node (lf 9597689991) (lf 12148170901) (lf 105180088500219139439820828) (lf 3391859)) (node (lf 3422773267) (lf 696397) (lf 8855486620552901755048) (lf 126454307012636)) (node (lf 846764701413228692) (lf 6241755211) (lf 13872528070710125068344) (lf 128657222615126)) (node (lf 3825606697) (lf 117661972979858) (lf 3522875) (lf 3825606697))) (node (node (lf 1138699) (lf 8120639529) (lf 106390194929471084095537184) (lf 3359103)) (node (lf 1237015) (lf 98531217785703672605851654) (lf 68726792478797) (lf 1966110)) (node (lf 2214846489) (lf 12322848423588720590862) (lf 16980541628) (lf 16107962464)) (node (lf 7181017131) (lf 48934106488855) (lf 3162443) (lf 7181017131))) (node (node (lf 112709673787531) (lf 172627352436762) (lf 893029) (lf 123154966773776)) (node (lf 1253401) (lf 7047094345) (lf 132507057660081) (lf 15704342563)) (node (lf 123156108083344) (lf 132505178595533) (lf 3326211) (lf 138553901154406)) (node (lf 15906218155) (lf 66526426882121) (lf 3211609) (lf 15906218155))) (node (node (lf 113809185431687) (lf 138551150149804) (lf 127558852821190) (lf 123155503644696)) (node (lf 2080595979) (lf 99739700883462732043010058) (lf 8121131093) (lf 16912449603)) (node (lf 1876137) (lf 8265082710607389065360) (lf 3490079) (lf 1876137)) (node (lf 132503030800529) (lf 14698561738) (lf 3309923) (lf 132503030800529))))) (node (node (node (node (lf 1335431) (lf 417811) (lf 53332555817045) (lf 3178857)) (node (lf 114908697043081) (lf 8657510449) (lf 66527500755017) (lf 136349643374616)) (node (lf 120407060603019) (lf 113813212455051) (lf 139104933028021) (lf 15369617486)) (node (lf 1368103) (lf 5839167571) (lf 3260709) (lf 1368103))) (node (node (lf 11208417415) (lf 16443220149) (lf 6510338127) (lf 3375481)) (node (lf 14161207443) (lf 1745101) (lf 59930564976683) (lf 286750)) (node (lf 18144022454287) (lf 7315628109) (lf 16712106168) (lf 14630559834)) (node (lf 15637749927) (lf 6241820755) (lf 3473729) (lf 15637749927))) (node (node (lf 5033385995) (lf 12416524441) (lf 1843360) (lf 3506559)) (node (lf 47830836371463) (lf 118210990497927) (lf 132507057873101) (lf 13825761358)) (node (lf 6509830173) (lf 114363102478478) (lf 8658067553) (lf 15704342629)) (node (lf 94569476931722) (lf 118211661586583) (lf 3440975) (lf 94569476931722))) (node (node (lf 43431850270727) (lf 499741) (lf 2007269) (lf 16107307024)) (node (lf 720660063086346376) (lf 15638077641) (lf 132506722107568) (lf 16644333688)) (node (lf 811043) (lf 132506252353743) (lf 3547567) (lf 16913399932)) (node (lf 3288686607) (lf 53332287234073) (lf 3178845) (lf 3288686607)))) (node (node (node (lf 89070240874630) (lf 4094074931) (lf 68725718605901) (lf 3539307)) (node (lf 7674638256168252850316) (lf 1441222253261226016) (lf 136905372803303) (lf 10940022812)) (node (lf 119857170497674) (lf 120410416439435) (lf 1117027413064843444) (lf 136353267253326)) (node (lf 11342766215) (lf 5839151123) (lf 3211559) (lf 11342766215))) (node (node (lf 92918464454791) (lf 1515671) (lf 6376087583) (lf 3187075)) (node (lf 7748434236364146507923) (lf 1630279) (lf 1630361895557480490) (lf 14362001438)) (node (lf 10551960966121102983182) (lf 15906513101) (lf 68727329235005) (lf 16107913306)) (node (lf 12416524425) (lf 7852499029) (lf 3178821) (lf 12416524425))) (node (node (lf 10403045515) (lf 136901614182553) (lf 1859683) (lf 9663922192)) (node (lf 118207768879251) (lf 127008023044231) (lf 139104396091597) (lf 14631067738)) (node (lf 88521223381137) (lf 53331750412365) (lf 1056865) (lf 16643981413)) (node (lf 7315234859) (lf 118211594469526) (lf 3178833) (lf 7315234859))) (node (node (lf 2080497675) (lf 8389107741) (lf 1612345848116297798) (lf 10200793112)) (node (lf 828750302635262088) (lf 1663051) (lf 6644457523) (lf 14362001475)) (node (lf 1859747) (lf 123709085556881) (lf 3277079) (lf 1859747)) (node (lf 166029477330958) (lf 1794139) (lf 3318163) (lf 166029477330958)))) (node (node (node (lf 4764852231) (lf 7852204085) (lf 68725987057741) (lf 3342701)) (node (lf 1812127763) (lf 811075) (lf 136904835915945) (lf 119857237147676)) (node (lf 103914654638235) (lf 1053955576194228362) (lf 66527500640313) (lf 14362124374)) (node (lf 3288670247) (lf 120410819158163) (lf 3522863) (lf 3288670247))) (node (node (lf 110511187435657) (lf 3825639449) (lf 1843297) (lf 3416479)) (node (lf 117108525703317) (lf 56630687948871) (lf 129758144315562) (lf 1875998)) (node (lf 18144022470681) (lf 43435743043599) (lf 14020102025498287898684) (lf 15369764960)) (node (lf 1400875) (lf 1761367) (lf 3342661) (lf 1400875))) (node (node (lf 13624369291) (lf 3422904347) (lf 128658163130530) (lf 113259361976336)) (node (lf 14429642899) (lf 5436416071) (lf 9298240007367613317292) (lf 1876131)) (node (lf 88521156264080) (lf 12396576851988690042896) (lf 3227907) (lf 128658296356966)) (node (lf 7315365933) (lf 53332287348809) (lf 3490135) (lf 7315365933))) (node (node (lf 43432789794823) (lf 139100905971869) (lf 128108608643271) (lf 113259898847256)) (node (lf 6107144219) (lf 50033081278475) (lf 203416228479026) (lf 15704342595)) (node (lf 1482915) (lf 132505178546321) (lf 3408159) (lf 1482915)) (node (lf 401449) (lf 12765570287955624935450) (lf 3490145) (lf 401449)))) (node (node (node (lf 11208302727) (lf 16443154611) (lf 105181121517887267174711324) (lf 3424627)) (node (lf 5570256915) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 128653330300956)) (node (lf 846764701413228684) (lf 7315497035) (lf 13872528070709319761976) (lf 16107880534)) (node (lf 7046832169) (lf 119860996235410) (lf 3350935) (lf 7046832169))) (node (node (lf 1812062219) (lf 8120639513) (lf 106390194929471084095471648) (lf 3383707)) (node (lf 17044108140563) (lf 118211393167559) (lf 68726792478765) (lf 16643981342)) (node (lf 2214846481) (lf 12322848423038629232654) (lf 16980476092) (lf 136354475212896)) (node (lf 352267) (lf 12617996333166656897094) (lf 3244363) (lf 352267))) (node (node (lf 95118293049483) (lf 172626681348122) (lf 958565) (lf 9664503824)) (node (lf 48932092846103) (lf 7047159881) (lf 132506990739664) (lf 15704809578)) (node (lf 1335331) (lf 114912858316945) (lf 3350935) (lf 16108044394)) (node (lf 12685025453) (lf 66526426882073) (lf 3359067) (lf 12685025453))) (node (node (lf 79174434898054) (lf 4094107697) (lf 127558852821158) (lf 10201374744)) (node (lf 50029859659787) (lf 99740291179273090748661770) (lf 8121131061) (lf 117661569302606)) (node (lf 1482925) (lf 8855378520966094717072) (lf 3522847) (lf 1482925)) (node (lf 97318323159184) (lf 120410617757850) (lf 3342691) (lf 97318323159184))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dae148829708dd 0x1db60b0816708e1 0x1dbe1a582e1068d 0x16843b8c63f0ae9) (w 0x1dd631f85a08ee7 0x1a123bbc7730519 0x1d9439e877987d2 0x1df6080812c8ef7)) (q (w 0x1cc435f84230282 0x1e061af83468eff 0xa3c2d5c5670b55 0xa3c2b285a88f07) (w 0x18b431547858afa 0x164a3c4c5a50f0f 0x18b42fa478b8c7e 0x10a422045f58c56))) (q (q (w 0x1dc42f8462b8282 0x15a431e85428f1b 0x1e4631f863c8f1f 0x11043c9c5430be2) (w 0x180e2b186028f2b 0x1e44313479788ea 0x164e3ba85928f23 0xd223ccc30d07f9)) (q (w 0xd94156479b8042 0x159c2bf479d86be 0x1cbc20686a08f3f 0x1e8e32385428f43) (w 0x15fc2a185670c91 0x165430d857a8aff 0x1e9e13386a08f4b 0x5043d4c101025d)))) (q (q (q (w 0x108c21486b08f57 0x1c9421786b28f5b 0x7040f647ad8f5a 0x50409f865c8f5f) (w 0x1ece1b483488f63 0xab23dac2e10799 0x1ede17082d306ba 0x137a3dcc7a5025d)) (q (w 0x18942d947bb898a 0x1ef620e829f0bd6 0x1efe14687730261 0x1f0631a86370be5) (w 0x3a3e1c3670895 0x15a431947c58d96 0x1f1e12380e48ad3 0x16a42fbc5f90bed))) (q (q (w 0x172630d85c88f93 0x19f23e5c54f0d65 0x17e42e547cd8a9e 0x15a62b485748b97) (w 0x15d631a86370b45 0x17c42d1c63f0bbd 0x166e31b859a8bbf 0x1c923e7c5490e81)) (q (w 0x1b3c00747d18a9e 0x1f4e375800e8d9f 0x161a3eac6d3001d 0x2c40b8856b0c32) (w 0xa7c2af85b68163 0xb241a1456b8b16 0x190e32185428b0f 0x7bc2b1c5630b29))))) (q (q (q (q (w 0x2408545958b4e 0xd6c156410b821a 0x1ab421986fe821b 0x10d421886ae8b4f) (w 0x1b5c00745a78b4e 0x119c29c46d7855a 0x18b42ea47d788ca 0x174a3ecc5790bab)) (q (w 0x18fe31385d38c7e 0x18d22cbc5670b2d 0x15942be47db8c6e 0x166431885828acb) (w 0x1b2c0c2459982e2 0x16bc14f46cb8e32 0x1d5437581848fbb 0x5c42af858a8dd7))) (q (q (w 0xa7c10a85b70abf 0x158430e84f48b17 0x1f8618784028fbf 0x1aca3f1c0a70801) (w 0xf2a3f2c433084a 0x165414647e78732 0x1fa631b85e08b2b 0x110a3f5c54d0d7d)) (q (w 0x141424c82ad06da 0x1d9a3f6c5270a56 0x1c823f7c75d091e 0x17242bd47f18a9a) (w 0x1c6a3fac33d0fe7 0x13923fbc71f091e 0x153439f47f9899e 0x14c03f47fb8a9e)))) (q (q (q (w 0x1ffe1a483430ffb 0xff2400c62d0b8d 0x99c3524803861e 0x1dd431e480584d2) (w 0x4c231ec543051a 0x166412047758f0a 0x3a2ccc74f0483 0x10a435746c78d8e)) (q (w 0x1aea3c2c7e50e2a 0x114439d47e588a2 0x1adc2148736900f 0x1b4c21486a89013) (w 0x1a6407a87248da7 0x20363db84e69017 0x652407c3950795 0x69c273419582d2))) (q (q (w 0xb9c24f48118346 0x822409c4e509c2 0x17e43234815843e 0x4c22bec57d0c8f) (w 0x119c292457f8afe 0x12dc22b481788c6 0x1044392481980ae 0x12da208c6990e82)) (q (w 0xe0240dc1db03ca 0x14721c0c2a3054e 0xb341a4481d89f6 0x20860e0825c903f) (w 0x189c40e482384de 0x20960fc828e903b 0x14d230fc62d0c3d 0x158431a882789f6)))))) (q (q (q (q (q (w 0x20a60d481fe8ac3 0x147a415c1b105d9 0x119426a482d8c4e 0x18a63ed862889ab) (w 0x1604417c62f0aa1 0x70c418c1710002 0x13ec35f41bb8376 0x187631b861c8387)) (q (w 0x7c2419c1f309c9 0x70c36048358382 0x7b42c9828c8387 0x154c2a880008b27) (w 0x154e17082d48aa3 0x13d241bc0290691 0x154c1a3483989f6 0x114425745538696))) (q (q (w 0x20f61b182ac9077 0x14da2b3c5670b39 0x11522cec4b10976 0x12e222ac16f08c2) (w 0xd2a41fc05500ae 0x14c25c4841861a 0x1314259484380a2 0x211e27c84f2908b)) (q (w 0x212621384290d59 0x212438184350d65 0x212e3d6830d1093 0x14f2426c4f90a71) (w 0x14e2427c4f904c2 0x1b4c0074851898a 0x13c425d884c8da7 0x183630d860c909b)))) (q (q (q (w 0x186e29f82270a71 0x182a429c21f0a1d 0xec41ce460b8c6e 0x215e1b1834890ab) (w 0x96226ec4dd09a5 0x124426f48598ace 0x16f631785bc90b7 0x110a42ec4fb0e21)) (q (w 0x141429e485f86ce 0x218e0fc866690c3 0xd2a316c62d0c01 0x13c1a348658592) (w 0x21a615f834290cf 0x127a435c0a50795 0x21b626f84e5035a 0xab2437c2cb079d))) (q (q (w 0x110c1e6832b05c2 0x14ac112851090e3 0xd041e448738a46 0x21d642684a88683) (w 0x148c29381b10939 0x4361b0810c90ef 0x3a43cc56303d9 0x20bc2d746738ce6)) (q (w 0x3a2d7c29f0002 0xdcc156417382e6 0x148c2338872905f 0x15ae2b5817090f7) (w 0xd0a43ec2610a7d 0x6c4293487f861a 0x30c09648818a46 0x18dc2bb48838866))))) (q (q (q (q (w 0x150c3c8851c910b 0x10f2443c4fb0f23 0x1fa432048898f26 0x102c2a183f31117) (w 0x16ba446c4230a8e 0x1202447c2f105ee 0x14e2448c2e705c2 0x15c18b489383ca)) (q (w 0xa2a44ac40107fa 0xdfa44bc54904ea 0xa8c221844702a6 0x95c27b4899854e) (w 0x13e428c489b895e 0x123c273489d890a 0x178644285e0913f 0xe161c683850b5d))) (q (q (w 0x7cc442c48509cd 0x8fc147851f1143 0x20be1b6882e9147 0x4b23c6c78d0881) (w 0xe4c18a48a581e6 0x7401d48a7855a 0xf3a00ec091011e 0x15c43343cf8592)) (q (w 0xfd42ef843c90cf 0x150c2be812e9153 0x167c2e1457d80f2 0xbfe00082ff0aba) (w 0x22ae18284cb0961 0x11fa3c6c78d0259 0x1102456c1910926 0x68c0ca48af86a2)))) (q (q (q (w 0x150c32385d68347 0x22c632085428c8f 0x2222459c41b1111 0x18dc32048b58816) (w 0xa7a31ac5430c6a 0x15d429b45b78b6e 0x190626c85228aeb 0x19222ebc5f90bad)) (q (w 0x150c12f88b78ace 0xf2401483ca9173 0x14a612585289177 0x22f61a380250685) (w 0x21bc16580210695 0x22ec16983c890df 0xd0c45e82d4917f 0x230e19784429183))) (q (q (w 0x125c23f81a50a55 0x16ce2d9829e834b 0x11f423f802b05a1 0x231e1668482918b) (w 0xd22464c48f0a45 0x40412f48cb8046 0x233e18483fc919b 0x14d20d3c1a70939)) (q (w 0x4041fb48d189f2 0x16d62da829e91a7 0x12322fac5f50a31 0x66e23784750336) (w 0x150a246c5f90bc9 0x16418a45e5916e 0x96a18ac4b30962 0x200430045e58bca))))))) (q (q (q (q (q (q (w 0x150c44583f48bf3 0x200616483c88c03 0x4ba445c48f09bd 0x1fd409748b780d6) (w 0x5b410447f580d6 0x143e233850e8413 0x115a288c4670a21 0x5ac0e3445782de)) (q (w 0x1436233850c838f 0x1272269c46509a5 0x118c250449d88c6 0x135e23284d68943) (w 0x205224fc463093d 0x119c429481582da 0x122e22d848a90a7 0xc02315c54f0c55))) (q (q (w 0xa4c17e43018526 0x140e22f850285fb 0x1302261c45d0985 0x5840c644c188ba) (w 0xaf614882bc831b 0x203a229c16708a5 0x119426e48d5819e 0x1df6217877c89bb)) (q (w 0x16623d5c4290f55 0xa4c17f45998dca 0x20660b7881885ff 0x223a0ddc1630375) (w 0x108c45a488f8526 0xe1614a8384916b 0x22a23c6c4290f19 0x10d43fa48a98846)))) (q (q (q (w 0x1fb640b87ec8feb 0x22adc55b0001 0x1554000455d8aba 0x155e2ab80008aab) (w 0x5c2000c5590001 0x160c0b845598b02 0x160e2c281708b03 0xa7a0b8c58902e1)) (q (w 0x19242a1429f8b62 0x150e32285428b0b 0x15ca2b8c6370ae1 0x18bc2dc45738b5a) (w 0x1636317858c8b13 0x15522d6c6310bd1 0x18c42c045558c62 0xa7e318829e8b03))) (q (q (w 0x160a2abc6250aad 0x18942d945838c4a 0x630c80008b63 0x17b22d9c5ef0b81) (w 0x17bc2ad45b98bde 0x16d62f785b48ab7 0x3a2aec59f0ab9 0x5dc007416982d2)) (q (w 0x5be0b7800e82ef 0x3a0afc15f001d 0x5b4007416b82d6 0x5d60ba800e82db) (w 0x3a2cfc6c3001d 0x1aa400745c18daa 0x17b636d800e8bd3 0x3a2f7c6e3001d))))) (q (q (q (q (w 0x1b9c00746198d1e 0x18be36f800e8c4b 0x612007c653001d 0x2c0c24007800e) (w 0x3600681848017 0x61622c829708a5 0x214a229c46108ad 0xcbc26e44578762)) (q (w 0x18c61c983fc89bb 0x22d231bc0551031 0xf4c2da46458a8e 0xabc1a1464987ba) (w 0x5e424f84e68ca7 0x21b4347c4d503c2 0x1b0e133828a8d53 0x122624384890ad5))) (q (q (w 0x230236ac78f0b41 0x133c43646db8606 0xcfc3f9812e8dbf 0xd0c02983188dc7) (w 0x78426a46e78692 0x134a40cc4df09ce 0x1572269c53d03ca 0x214e09880c7018a)) (q (w 0x16ba139c2730abd 0xa3245ac2b90562 0x54c22445758aea 0x236607a888291af) (w 0x139c25d81f30ae9 0x10022bac48f09be 0x159409648db8706 0xaec19e48dd8f46)))) (q (q (q (w 0x18d429a406780ce 0x238636a828a91bf 0xfcc27884a50a61 0xb541a444a58fb6) (w 0x230418c80530006 0x13b6276853491c7 0x13c2472c3b10a79 0x131418a48e789f2)) (q (w 0x13042da861491d3 0x122a476c1d711d7 0x100a477c5810c12 0x16ec15e48f1861a) (w 0x134c29c48f38aba 0x100247ac50509a7 0x3c420148f781e2 0x23ee282853891f3))) (q (q (w 0xf2a47ec48f1189 0x13e429348ff8706 0x240e113853e9203 0x178a113c2270a1d) (w 0x89c29f45e38c3e 0x68424542278a72 0x241622884a88917 0xa2a483c55f0c2d)) (q (w 0xe0c1e449098296 0x29c1cf490b855e 0x1302486c3cd0792 0x124423e44c18c26) (w 0x2f41e5490f858a 0x244e15182269223 0x245617182e109bd 0x245e27282e709c1)))))) (q (q (q (q (q (w 0x225248cc0d50799 0xce248dc4c5099e 0x138248ec321063a 0x122c28e491f83be) (w 0x17ac20f448b8a32 0xc2425849218b62 0x10c1804923898e 0xf32492c33d0672)) (q (w 0xc742544927855e 0x1f0421e4929864e 0x24b618984029257 0x11fa497c0350369) (w 0xf32498c48305c6 0x16841474933859e 0x100c055839c926b 0xa9c18488cf126f))) (q (q (w 0x24e64178442919f 0x13a249dc2690c79 0xadc1df493d8976 0x250628a8534927f) (w 0x250e15182e11219 0x206249ec4851279 0x13d24a2c2a10922 0x100a4a3c4010706)) (q (w 0x133c113494985de 0x253618b84029297 0x22541ce80090156 0x1e44427828a929f) (w 0x254611a828a909f 0x14d411a84f90a49 0x17cc2d587db0516 0x15d41a6843f0bf6)))) (q (q (q (w 0x1e4c21f4575891e 0x254e0d4852a8f27 0x9bc21f87c10a6d 0xbbc43a47c18836) (w 0x21d620084030706 0x255614582350a4d 0x8b4295495789f2 0x3141e2495988fe)) (q (w 0x125423e495b871e 0x257e06c893292bb 0x21ca3c6c0c30f19 0x14d2439c2a30932) (w 0xff24abc26912ae 0x206c29f4937926e 0x239c291481b899a 0x2586134828a91cf))) (q (q (w 0x258e1cc81050801 0x25624b2c2690519 0x9142924967891e 0x15742e149698a0e) (w 0xcf4492807100ee 0x13c2492c2b712b6 0x14fa4b5c6430c3e 0x14aa4b6c4cd04f2)) (q (w 0x25c624b896f8492 0x131424d895309c1 0x25ce01a80ec92a7 0x191c49fc38b127d) (w 0x15d613485748c8f 0x22a4bac24b0a4d 0x134429d497780c2 0x194e177865292f3))))) (q (q (q (q (w 0x174c2d183bf07e6 0x25f6164847c92f7 0xaf24bfc303126d 0x157417f85bb0532) (w 0xfd400d8047012e 0x26061e083bf07e6 0xf320eec1dd038d 0x21da3cdc2cb0f36)) (q (w 0xab24c1c2a30a0a 0xec43cc49858762 0x23d647a82ac930f 0xab24bfc2a712fd) (w 0x6c15e498991f6 0x89a4c5c3c1077e 0x2602265c2ad0996 0xafc48649818716))) (q (q (w 0x1441a3498d8546 0x25ea028c3110972 0xbbc1a3497b8716 0x26461888346931f) (w 0x137a3c0c3050f01 0xc141a14993865a 0x20f61ae883c860b 0x17ea434c36310d1)) (q (w 0x6a427347838f06 0x265e15f86e6932b 0x2062347c32d0d1d 0x1a3c43649939326) (w 0x174c2d189808d1f 0x25f24c0c43d0be2 0x121440c497d891e 0xd1c157830308de)))) (q (q (q (w 0x114c4b349998692 0x266e0e284ae92cf 0x1202463c193118d 0x20024cec193059a) (w 0x267e16483cd014e 0xf3a4d0c3b11001 0x11024d1c0ab014a 0xa9c4a545f58bea)) (q (w 0x2696127852a9297 0xb044ae4497892e 0x269e1a6879492bb 0xf024d4c32f0559) (w 0xe2c1df49ab8716 0x26be086844a935b 0x9724d8c10d0885 0x19044c449b38ace))) (q (q (w 0x20bc1b683730a0a 0x10f42b085f2936b 0x17ce07b83f48ac3 0x9e01380a702d1) (w 0x11024dbc2cb0799 0x2c23c1c23f0f06 0x3841d68215012a 0x44c1fa819d03a6)) (q (w 0x168c145828d022a 0x17ec2f885ab0ae6 0xeb42c5409584ce 0x44c0ce81d3064a) (w 0x3f42ae40b1822a 0x9c414540e181f2 0x85c29a41138472 0x15620e9c2710516)))))))) (q (q (q (q (q (q (q (w 0xa2a10ac1f503ee 0x1fe2192c263046e 0x7dc0b843ad86e2 0x1034454457383ea) (w 0x1fe622a84b88b17 0xbfa454c21b0a79 0x2ac1fe49b98086 0x9dc29e49bb8806)) (q (w 0x26fe1b48448937b 0x724e0c54f0f45 0x7604881b305d6 0x2460ef81e10a7d) (w 0x4ba0d9c1df09c9 0x1af24e1c0f5085e 0xe4c3da82ad06ba 0x13c369886f0042))) (q (q (w 0x268c2c382c90696 0x1eb442487851012 0xdac35e486f8852 0xb2c03e83489347) (w 0x35c06c86d2938b 0xf243c249c78f0a 0xf2c05284049393 0x272416587ad0da6)) (q (w 0x212440187851092 0x21ac20044058f5a 0x1eb4202830f0da6 0x21243c289c90596) (w 0xc1c4338402880b 0xafc36987b7055a 0xe6423488090596 0x1e143d684050726)))) (q (q (q (w 0x1e6c36943079092 0x1eb43c28343061e 0x2024183883d1092 0x10141c983991092) (w 0xc1e35e87850f5a 0x200e1e480270799 0x1ae416484530906 0xc3c4258785060e)) (q (w 0x100a425c8490f5a 0x212c3d686b310de 0x7b2183c3070d72 0x13c201484b8b2e) (w 0x84369c6d310d7 0x1cf2437c3cd0696 0xe4c156884906ba 0x20243d68785080a))) (q (q (w 0xd1a183c3070852 0x2124183879b0da6 0x1e143d684050732 0xc1c15f886e860f) (w 0x1e1420283991092 0x271c1e643078f5a 0xe4c15682bf061e 0xc1c1818809080a)) (q (w 0xafe3c287ad1092 0x14ca183c32b06f9 0x7344184405897e 0x1e1616483cc8da7) (w 0x1eb613381450519 0x1cf4404c36b0cb9 0x113c257484983f2 0x271e173852a90df))))) (q (q (q (q (w 0x12c24e4c2cf0905 0x120a0eec4b903ba 0xb9407349cb8592 0x62c0c48830939b) (w 0x27462cb81ea939f 0x20c24e9c31108a5 0xf324eac29708b2 0x276615689d785c6)) (q (w 0x1ed615087b5132d 0x14ca4cbc1f912c9 0xb0c42b46298c52 0x276e247847e90af) (w 0xb52442c34d1109 0x126426f49dd85c6 0x12cc19684b893bf 0x1b403c864e93c3))) (q (q (w 0x1ab4034865693c7 0x1e42bf49e393c6 0x1ab4079869293cb 0x1af407986a093cf) (w 0x27ae26484b293d3 0x9a442cc8590b09 0x1c00585e893db 0x27be35b800d0d6e)) (q (w 0xb42314c6290a35 0x14fc28649f19262 0x27ce1a9870c8a1b 0x27d6205840d0d49) (w 0x27de0c084c91025 0xf3416982a3073d 0x1cc41f4867a93f3 0x127e4eb849e93f7)))) (q (q (q (w 0x11fa4fec0ad0411 0x131427049ff88a6 0x280e17a83389403 0x1cca502c3950559) (w 0x27d64fa86970836 0x13fc37484890eb9 0xe12503c45b09f6 0x23121c2c2f705e2)) (q (w 0x282623082a508c6 0x2072208c9f50821 0xdd415645d38ba6 0x41c201481d86de) (w 0x14ea505c31313eb 0xa9c1be4a0d84f2 0x1ec03e85e8941f 0x7ec0fe89ee9423))) (q (q (w 0x285601b80e69427 0x2516151882f1289 0x21424d0c9a11079 0x1382481c4c51206) (w 0x134429f4a17891e 0x28640ef89169433 0x206c35d4a1b89a2 0xc1c2a785930382)) (q (w 0x1a2c0a282610d66 0x193c0fc89e304f2 0x28762688a1b0a7e 0x169c27084770791) (w 0x1aec3c789eb13ee 0x164c3d681c10b42 0x14e41d885050fd6 0x278c0fc8a1d105e)))))) (q (q (q (q (q (w 0x77c0ed826102f2 0x9e4345864f028a 0x27de35b84d10a7e 0x268435783d90be9) (w 0x14e435f881309f2 0x1adc1ae834d1312 0x12141b386b3057e 0x25444449a189c2)) (q (w 0x25620680f7087e 0xd9c359854f1341 0x5e4327814513ee 0x14fc13c868b03be) (w 0x2524d0c4d11436 0x153c0a386b50d4e 0x100402b8108812b 0x19bc46a89f787fa))) (q (q (w 0x17d41ec83e90d5e 0x13e435f84e1090a 0x1ac44c485390762 0xab40a3854f012a) (w 0xde41b882bf0d66 0x9e40ef868b1342 0x1adc1a68a1b0a7e 0x126c4ca409589a2)) (q (w 0x268624d896e932b 0x141c50dc2210a79 0x287e2838527143b 0xfda510c9a113de) (w 0xddc1564a2385ea 0x17e62fc846e944b 0xe7c486800505a5 0x28a60e084aa944f)))) (q (q (q (w 0xf32515c40b0d61 0xc341a34a2d8462 0x1f3e2a787ce945f 0x1e5e22887970a85) (w 0x19f2518c2e70941 0x1cfa519c3d907be 0x28ce519868707b6 0x28d638a83e90cf1)) (q (w 0x27f251bc3e90cdd 0xa9c1bf49fd843e 0x28d43904a398546 0xb8c45f4a359466) (w 0xf6c3414a3b8792 0xec41cf4a3d8e76 0x290606a86ae947f 0x290e1b3837913c5))) (q (q (w 0x291623384630a45 0x1ec4327814d0d65 0x16dc037855c8f63 0x292628582ac948f) (w 0x69a26ec1e109b9 0x15244b241a788c6 0x234e21788d292cb 0x209a4efc36313bd)) (q (w 0x10ac4d548278a8a 0x18de23086369357 0x1ea245bc435116d 0x10b449f47a9885e) (w 0x21ce1528872927f 0x23624adc43312b5 0x15140894137826e 0x236621489c08227))))) (q (q (q (q (w 0x24224e0c16713a9 0xaac4c149098a9e 0x191e21686469307 0x1b6a443c545110d) (w 0x15240e946db8542 0x273e0b089ce83a7 0x17d2244c45b0911 0x13f450345f58a96)) (q (w 0x214e219885289fb 0x2492451c54d1145 0x108c4c04925886a 0x26b621589ac9303) (w 0x1f024cbc549132d 0x152449d47c18a8e 0x27562a489ec9277 0x15d2215c42b12f5))) (q (q (w 0x99c31e45758a9e 0xd4c036833c92f7 0x422212c425056e 0x1562084c003000a) (w 0x174c4d649ed8476 0x281e22884708ba7 0x292e231846509c1 0x293638882b70eb9)) (q (w 0x128623f89310941 0x71a498c4eb08dd 0x12cc527c4b100b2 0x12cc4f084d694a3) (w 0x2c00686248967 0x120a26bc751000e 0xc442a9475193e2 0x26ac38a49f18006)))) (q (q (q (w 0x13ec3914a538e4a 0x295e17a84ae94ab 0x19ba52cc3b10795 0xe2c2784a419482) (w 0x1344286897894b7 0x2c006816e8a1b 0x5a24bcc461000e 0xec42884a5d801a)) (q (w 0x297e27d87668a23 0x322530c0c10ab9 0x17a2531c5550ada 0x115c29e4a65809e) (w 0x29960108a6488af 0x209a533c0d50cdd 0x1ab231ac5450c6a 0xc344604a69856e))) (q (q (w 0x914124897894d7 0x1e8c2e5833e94db 0x29c609a844a94df 0x18ba449c8930a79) (w 0x1d24006800b000e 0x34003816a94e7 0x2c00386c694eb 0x1a5a53bc707001a)) (q (w 0x4bc3d48a7981e6 0x1c0c17a872494f7 0x29e60808a7894fb 0x1f5253fc54b0f25) (w 0x2a06005800d000e 0x1ab2541c54b0f29 0x1ea2542c42d085e 0x3a543c1ed0f4a))))))) (q (q (q (q (q (q (w 0x1cdc5404a898016 0x3400385ec9503 0x2a1a545c7450016 0x27442c24a8780d2) (w 0x2a361b584e693a3 0xcfa371c4350dc5 0x1b4a547c2b700f2 0x2a460f781eb0082)) (q (w 0x1fea271c36b09c5 0x296a549c7cf0a0e 0x1e43814a95889e 0x294e2eb8a52952f) (w 0x2a660fc80690ee9 0x80254dc54d0ec9 0x2a76047808d0356 0x1e0a54fc2b70679))) (q (q (w 0x153c15f8721146a 0x4ba3c1c6790e2a 0x2592550c10100d2 0x152429b4aa3826a) (w 0x2a1e0e08a86954b 0x16d2553c0690d5d 0x8fc4844aa98826 0x9c613882729213)) (q (w 0x9ce20b84130b6d 0x2aa2457c3e5115d 0xb7428c4aa9882e 0x7b400a818c9557) (w 0x16c08c4aad83d6 0x15642c68aac8233 0x2abe0328348955b 0x263a40fc07d103d)))) (q (q (q (w 0x1834255498f80ca 0x2ace18689ba9563 0xd1a55ac30d1179 0x154255bc07b061e) (w 0x160c2604ab981fa 0x160e242847e8983 0x1392126c24d0a4d 0x26cc2c24abb86f2)) (q (w 0x10a40a088e09367 0x1fde3fb852a8853 0x1c7a55ec135088d 0x1c5255fc5a710be) (w 0x2b0609a8141088e 0x1b2a561c35b0db5 0x2802562c27704f2 0xba42734ac78926))) (q (q (w 0x100c38942eb85d6 0x17ca564c0f10202 0xea428145f3881a 0x140e0a884468753) (w 0x2142565c3790899 0x16ac4aa4acd89f2 0x125429549558b0a 0x2ae607c8ab8959f)) (q (w 0x70442c4ad18ab2 0x2b4e0a086ae90b3 0x20f256ac4cf0559 0xea427b4ad78a0a) (w 0x13fc27943a989e6 0x17f62fe8171030a 0x156a1fdc3fb0971 0x139256cc07500de))))) (q (q (q (q (w 0xde446b4adb898a 0x14ec227884695bb 0x70438e84c5108a 0x166c30e825f036e) (w 0x211e1b384e684bf 0x1abc214c54f0851 0x2b7e39182690e2a 0x2b8625c80550805)) (q (w 0x1e52571caa90ae5 0x157c13983e51556 0x189c319853303aa 0x153c31a878f1276) (w 0x1c5c377814104d2 0x1c8438a82bf0d92 0x8f411c8a550d5e 0x2956391872115be))) (q (q (w 0x2aae12282490d95 0xfae14f85dd07d5 0x177653584990a55 0x29ae0ec81e1096d) (w 0x962512c3711449 0x23444aa4adf8382 0xd4419c48d18a9e 0x170c2db83010566)) (q (w 0xafc11a88e08673 0x1c8c13487150a9e 0x17761b585dc8b87 0xbbc07082bb067d) (w 0x4bc07e8ac90672 0x1c4c2ee86ff00f2 0x196420584170826 0x1e7c0fc85cb11a2)))) (q (q (q (w 0x161449d87a30c66 0x170c3fb84690f1e 0x1b2438b86ef0e3e 0x9a438a854f057e) (w 0x128c3578a550e46 0x12bc1778ac88673 0x22c42b3860b04ba 0x170c3fb84510b0a)) (q (w 0x9a438a854f057e 0x1c740e08a550e46 0x1c5456986af0672 0x894110853a8673) (w 0x28d44d388a28b87 0x189c2d087210cf2 0xafc38a854f0f1e 0x1c4e22884f68bbb))) (q (q (w 0x1f123fbc9231311 0x77c28648d1819a 0x170c0d488e18d96 0x2b3428d4955898a) (w 0x98414585a50f0e 0x255450084850a7e 0x8d4390854f098a 0x21122d2c7150e3e)) (q (w 0x13140bf8455149e 0x61c11949558672 0x71c0ed850c934f 0x115442284b100b2) (w 0x255619c84c512aa 0xce242dc37710b5 0x2f40754a4f9206 0x98403487bf076a)))))) (q (q (q (q (q (w 0x14fc3578851044e 0x1eec32c834d0f06 0xafc24981fd0356 0x13142d287150a9e) (w 0x18f20d5c8e103e6 0x98438a854f057e 0xdac2be86fe844f 0x3cc11381f90cb2)) (q (w 0x14fc56286950d5e 0x293c0d58adb158e 0x153c15f84c512aa 0x6ae38f83390e2a) (w 0x8f4113c9070985 0x18f4147826504c6 0x16c22bec78f0b42 0x11bc37f83a30566))) (q (q (w 0xdac1b882ad0c26 0x245c32c84c3090a 0x7e40fa84e109ca 0x12ec18f857d03e6) (w 0x1bbc2288a29095e 0x14b436487190e2e 0x182c38d81c10e42 0xafc321862d1162)) (q (w 0x1c7438f87150a9e 0x12bc18f84c28567 0x1696305857d9452 0x98c147823d1559) (w 0x18f42d0859704ca 0x1b2438b878f0b0a 0x1c8438a854f057e 0x2542309c4690382)))) (q (q (q (w 0xbc30781b50b56 0x2244168844f1452 0x2a3423f84810976 0x124c0c884e109ce) (w 0x12441bb84e6805f 0x1a5407986ae836b 0x53c05a811c85a3 0x1b2c07882d1158a)) (q (w 0x183e0e0802f04ba 0xab4101850b0455 0x48c078806304be 0x1c6412180b5023a) (w 0xb4412e422b829e 0x47a12fc261158a 0x3c41688061029e 0xb460e0825d0c1e))) (q (q (w 0x283409183b50a1d 0x8ac36584d100c2 0xb441338695029e 0x17742b388ad04be) (w 0x6d422985851162 0x184c0f981f90cb2 0x70438a854f057e 0x6ac38f82b30e3a)) (q (w 0x28640e341ab8672 0x12c431e805904c2 0x13142a78455108a 0x6d61b8898880b3) (w 0x7e456d89170cb2 0x1c64262805903e6 0xc7c0c4822680b3 0x158c51484af03d6))))) (q (q (q (q (w 0x114445885430c16 0x1c5c31e826504c6 0x8ae0e0852d0d92 0x157c18f86170985) (w 0x81412fca29095e 0x114445888590c16 0x70429686c90e2e 0xace11581f503ee)) (q (w 0x185c22885a51161 0x7d415982630abe 0x1c740e0822b03ee 0x1b2438b871b00b2) (w 0x14aa02cc52d0a9e 0x280429f81df1556 0x8ae02c848f098a 0x1e2c0f5818713fd))) (q (q (w 0xace0e0828d0b42 0x1964268802f0d95 0xacc0f981f9142e 0xbe38e848f12d2) (w 0x24544628ad71419 0x11f436584d11116 0x99c34a8453034a 0x123c4b4822b005e)) (q (w 0x153c15f871900b2 0xce40d5871f0e2a 0x1661258ace805f 0x1144458860b095d) (w 0x1c54569802e8357 0x15fc00c8ab8805f 0x159403c81f1025e 0x8ae2a185630f46)))) (q (q (q (w 0x112a159c85f0b4d 0x1e43d442d182aa 0xdc61b488d68673 0x110a285c93b0e45) (w 0x7e432c85a586f2 0x142e38f802f0a16 0x177632c85a50e3d 0x142e0178abf0a15)) (q (w 0x8fc34a85030cf1 0x1534146828f04ce 0x184e56c85728c1f 0x19e6390854d0da9) (w 0x19e430781f90bb9 0x110a2eec02f0e42 0x2aac3f6460f86d2 0x141449c467989a2))) (q (q (w 0x1c7c33c86958a72 0x142c01787190bba 0xbe38f802f0566 0x1aba159c155088d) (w 0x1a92017c02f1582 0x102c398450b89f6 0x124c54645dd8ed2 0x4c43d281f08cf3)) (q (w 0x1c662ad85728d93 0x1c6e14882950789 0x14d2390c84b0b09 0x77c50b47838816) (w 0x27cc33341e583ca 0x172c1de833c8f17 0x1e963d187950afe 0x139a3dfc40b11bd))))))))) (q (q (q (q (q (q (q (q (w 0x212e1b5849b03fa 0x30c448c0790261 0x23860058a7491bf 0xfd2126c5070499) (w 0xbfa1ddc48d0776 0x1d45234907863a 0x270c1c883a50636 0xb6c3cf83f507ee)) (q (w 0x1e4c2c288890fd2 0xe9607a840d1162 0x23724a8c2af1359 0xeee44487a30776) (w 0x28605083b50175 0x2ee335840b0cb5 0x1d9a4aaca2b0d81 0x1cba13ac6a104ea))) (q (q (w 0x18424f9c6a101ea 0x10542db49ff8aa2 0x153c38a44158832 0xeee08083ba8833) (w 0x1ea238ac10111b9 0x24ec4d9856503ce 0x283608082690f46 0x1c82515c56511b1)) (q (w 0x1c86515812f04aa 0x28ae22f845b0a31 0x8e411e826502e1 0x123c2954a478b6a) (w 0x14d419188ec949f 0xc6c1fb43238a62 0x102445887930fd2 0x14c6030811e87ef)))) (q (q (q (w 0x23b6003800d1511 0x14c252ac0630235 0x2dc08d453184f2 0x2a2605a80e494eb) (w 0x472543c1f9150d 0x1b1a555c0b504ee 0x1d82556c107020a 0x153c3904abf8382)) (q (w 0x1be438c47218282 0x91c4b947198e96 0xb3e167848092e7 0x8aa2b6c56d0195) (w 0x159410a812f04aa 0x5042a788d90e42 0x1b8a115c26300f2 0x19e2390c2910526))) (q (q (w 0x16340c6467983fa 0x82c2b9458d842a 0x28362a48a0c9583 0x17a20dcc1b903d9) (w 0xadc23a4ac5819a 0x2b3e020855a9593 0x1e52572c0b701d1 0x17ba573c3d706a2)) (q (w 0x2ba60058007001a 0x25ee2a7814712f5 0x1b843a586f90ad5 0x1d8c205872c8ad7) (w 0x9f40f1811a95d7 0x2bb61c385ae83c7 0x4ac2ae83f70b6d 0x2bbe03780750252))))) (q (q (q (q (w 0xf0c1df809b14c5 0x23360e088cc94c7 0xfe2578c24b149d 0x2382579c0ff05f6) (w 0x1d5a0ecc1ad03b2 0x4ba57ac70b127e 0xf643c84af781e6 0x1afc079882295f3)) (q (w 0x1d7a411c7690d46 0x1ea43604afb8382 0x2bfe189817295fb 0x1a74580c4511451) (w 0x5040a5866e9607 0x19ec19c866e960b 0x1c3674b078cee 0x1a1a584c00d0016))) (q (q (w 0x1d345744b0b8186 0x2c3619c872e95d3 0x23b2584c7291611 0x279c44148ed8cc2) (w 0x106c3514b0f8cee 0x1a4c20d87109623 0x1d9c20d86a09627 0x1a241ed8722962b)) (q (w 0x2c465888768962f 0x237258cc30d03b9 0x294258dc9e513ce 0x210c4f84b1d898a) (w 0x2bf657e87329087 0x48258fc1010e65 0x3640b7405f80be 0x208c3b04b2181ae)))) (q (q (q (w 0x2c8e08383fe9047 0x1d8a592c8870ecd 0x282c3984b278382 0x2c463b4840b1622) (w 0x2ca64f2885d0f21 0xb2440083b11219 0x2c0038a5c9657 0x20b63c7882c94bb)) (q (w 0x1c02489c91310d9 0x4b403c8b2d8202 0x29642874b2f8262 0x296601581948a1f) (w 0x1d82598c8590ead 0x273c4e84b3390b2 0x22943be8696966b 0x2cde2288874914b))) (q (q (w 0x7b225cc16b0971 0xf6c38f47b98f72 0x28f438e4b398d0a 0x23c174803a8e3b) (w 0x8a4050403b8116 0xa9615289448143 0x280a4a2c431153d 0x108c2f94a03885a)) (q (w 0x28f62178af28be7 0x22ba547c431151d 0x292c4094427884e 0x14360bf850c9027) (w 0x1302457c45d11d5 0x53c4df44c188ba 0x2a7e0a7844691d7 0x2a62218c43111bd)))))) (q (q (q (q (q (w 0x117411348df827e 0x2036525880c844f 0x1efa314c5450c51 0x10d44f247bf8a8e) (w 0x29be2168a6e93cb 0xe924ccca2f1331 0x29453243a58846 0x109e2a5842694cb)) (q (w 0x288a3c1c5470f05 0x10bc550442d885a 0x174e2a285d29447 0x2862211c4230f7d) (w 0x4ec1d247bf84f2 0xe961518a0e8277 0x10041ce82a71299 0xa444d686ee929b))) (q (q (w 0x3de07b858a941f 0x14e22c5cb030d3d 0x12ec5804a198762 0x1fa430e84a49533) (w 0xe1c1028488894b 0x25ac27984bd097e 0x183427d84511452 0x12f6321861f0a86)) (q (w 0x192a534ca690d71 0x12ba550c66907be 0x159453d44ef89de 0x5a43a84af38f46) (w 0x2c06003800b001a 0x14dc299841b0a15 0xbae17580388a17 0x2c0e3a083d90e45)))) (q (q (q (w 0x96a235c46b13a1 0x2bdc3604b3b81e6 0xf645404af78d4a 0x1ab2365c6cb09ae) (w 0xf6439e4b0f961e 0x12ca59ec7650e3e 0x35c3f344b382d6 0x2d0611f8684967f)) (q (w 0x18f23bcc779164a 0x9cc55482710ae6 0x50435e42719112 0x146424382711687) (w 0x1be43b3875914be 0x28ac11e82390dc2 0x2c963c78627164a 0x2b8a5a2c2350465))) (q (q (w 0x5041468827040a 0x297c35e826909ea 0x1b8437c874b0ece 0xbc06a83cb0706) (w 0x187459283d907ca 0x1e3c45885a10c66 0x24ac3c147798ef2 0x1ec4f8492b8816)) (q (w 0x1a7409d872a93e3 0x1b6437a87430d72 0x234606a88d094bf 0x2c9635c87150e55) (w 0x2a724c8c07b1321 0x29d41564a9d8a62 0x1ec54e836506be 0x53c072435f80b6))))) (q (q (q (q (w 0x9dc0064a9d8166 0x2cc01a8531023a 0xf641e5802e968f 0x29446886729693) (w 0x2d361e0802e9697 0x26413287191669 0x2bec466825d041e 0x1d2c37c86e10ebe)) (q (w 0x83e08085850ace 0x1dec3d0814f06bd 0x26441a6862b14fe 0x1c3403a8667041e) (w 0x2c3438a87ab1446 0xf43a684370e5e 0x1e8c2b2878f0be2 0x7c4236833e86bf))) (q (q (w 0x2bec38684af00f2 0xbbc189830f0ebe 0x25ec0f389b288db 0x1c66350812f04ce) (w 0x1af41af846d0805 0x22c42e585970c16 0x1d643bc87a30b0a 0x1d43fc820e86bf)) (q (w 0x1cbc35e88dd025e 0x15402b80f1007a 0x11b63ac87a30aca 0x11b408387190d79) (w 0xd7c07887a30aca 0x146416b893086bf 0x2bbc5a484871506 0x234c1fc84070706)))) (q (q (q (w 0xfdc10784a305fe 0x40405e807500de 0x1af458687150f56 0x1d2c37c86e10e5e) (w 0x15943c786270126 0x190c31687a3091a 0x1d7c57d81aa841f 0x2a3c157870d10fe)) (q (w 0xe0c1cc802f077e 0xd34201840105de 0x1e8c2eb85cb1506 0x23441cc8b4885ff) (w 0xbfc1ec877b167a 0x17bc21b820f0d7a 0x13ac1df80ca841f 0x20b428c846f047e))) (q (q (w 0x15bc1ab848705ae 0x1bc2a880010b9e 0x4bc034807900ea 0x18b419086bd11ba) (w 0x222431385650bae 0x1e3c3d186431506 0x3c404986f90dc2 0x83c05280ab1692)) (q (w 0x2d0c3ac835f0bde 0x19bc3be89fa8197 0x2902107c0bd01aa 0x1a2a17fc0bd11ba) (w 0x4640a3c1470282 0x82410d821d026a 0x8760a086ac8233 0x17a21abc1410d71))))))) (q (q (q (q (q (q (w 0x994244435f8282 0x8fc4848325105a 0xa3a236c78f0b42 0x20c1aa863d148e) (w 0x2b3a041c78f0b42 0x1d921aac1710026 0x23fc1fa40cb8196 0x1ea2244c7a3091a)) (q (w 0x1b5441245cf95de 0x5940b384f68dab 0xad42db855d0e33 0x26ac4d680c7018a) (w 0xe2c38942b58716 0xa3c0e8828a8e27 0x168420486fd09fa 0x2224322882d0f22))) (q (q (w 0x121c13841d18f1e 0x221c0898519047a 0x1684321878709f6 0xad436042718f1e) (w 0x190c30f803d0eba 0x101c3d185d7141e 0xad435644fd8812 0xce435c42b5927e)) (q (w 0x1b9c15a87798e12 0x13f44a589ad055e 0x28ac2038409069a 0x19144448a83141e) (w 0x159401e802f07b2 0x187c3c387a30bae 0x26ca27ec0cb0c86 0x12bc11381d707e2)))) (q (q (q (w 0x8e411e84511452 0x74457586e90eba 0x1914458860b164e 0x19ba1f8c8890812) (w 0x35445182ff0202 0x1e3c2d086430f0e 0x1dee541834d076e 0xf2c25d8a19073d)) (q (w 0x2435d87e51452 0xbbc1a382d28f43 0xe0c1cf83f90546 0x1ea403283cb079a) (w 0x243bd87a10202 0x182c3d1848d0aca 0xfc4541834d1162 0x2f459247f98196))) (q (q (w 0x984472839e90ff 0x1ae4080825d0796 0x243ab81c110fe 0x16142b383f10ff2) (w 0x25540348afc8ff3 0xdac53f80bb0816 0x1aa635480bb869a 0x7a44e780fb025d)) (q (w 0x1dac237847308b2 0xa2c0fa82390a2e 0x159401e87a10c7a 0x1684321862d0f46) (w 0xabc458860b0f1e 0x81c2e74473879a 0x1bd43a18b250d72 0x9842398b310db2))))) (q (q (q (q (w 0xa9c16986a90a7a 0xe7c1d882a30556 0xf941078b49079a 0x13f43fc83e907c2) (w 0x32c00487a30aca 0x297c4b68b1c88e7 0x1444d682b5149a 0x10241a68a0f1456)) (q (w 0x175c3c3861f080e 0x190c32288891506 0xf6422a803d0f46 0x27e41e544fd805e) (w 0xd34028877b0a2f 0x173e22a80091506 0xec442880bb00a1 0x83c5a48517073e))) (q (q (w 0x1e8c2b285cf07d2 0x13f422a80090196 0x19ba028c0cb08e6 0x1c5435386ab08da) (w 0x101c05e80d510fe 0x20a05dc8890812 0x19ac57e84070812 0x15943a986e90dfa)) (q (w 0x1e8c32288891506 0x58c0b288b88107 0x1d8c46686c088e7 0x173e36f82ac89fb) (w 0x2bf438a809915dd 0x1ba437e84fd0d82 0x159c3d185650ea6 0x22743dd44fd8b0a)))) (q (q (q (w 0x2a0c3c3834d10a2 0x28f435646df8c86 0xe2c49f8af5056a 0x1dee4a886e6856b) (w 0x1adc33788d50b9d 0x1dec15a87788f43 0x284215ac02f141e 0x1fc45187a90f42)) (q (w 0x1de63da834700ca 0x68c1198235051d 0x173c4eb84e703e6 0x145c1e580ad072a) (w 0xc6415a80bb0ef2 0x10241a687d71296 0x10f42208a2b080e 0x17c42d080cb07e2))) (q (q (w 0x175c2b2878f0c4e 0x190c30f87a3091a 0x70c25240bb80a2 0x102c24481010d76) (w 0x14e20d1c8b109fa 0xe541d8862f1532 0x182c3eb894b055a 0x53c41442b59162)) (q (w 0x28c2c580e701d6 0x2c1c25d84d109ce 0x24544eb82e5073e 0xf341518943131a) (w 0x17b44a58a048147 0x68c05182b50e8a 0x83c5a483830be6 0xfa41f083e5005e)))))) (q (q (q (q (q (w 0x123430580bb07b2 0x32c3d188b10aca 0x1940dc40a380a2 0x16dc2da85730abe) (w 0x293411c823d0692 0x26b40e882af05ae 0xd343a986e90dfa 0x175c2cb84070812)) (q (w 0x161444487950c8a 0x143205dc3d90f46 0x68e58e884503b6 0x2cc041814f01d1) (w 0x74423682350d12 0x1d7437486fd01ae 0x101c20484110fa6 0xbc21b88890c8a))) (q (q (w 0x9a449540838176 0x40436041b989f6 0x774177888d07f2 0x12341078b490706) (w 0x2ec01787a30aca 0x20c1f484550346 0x28c02884550346 0xcb443640518196)) (q (w 0x1b9c1a182a10552 0x28e0dc87d28107 0x6e6153835d0b9d 0x11bc1a182b70e01) (w 0x1cac26f848513ba 0x6ac25582ef0976 0x182c1a681c108a2 0x22c43ca872d0c5a)))) (q (q (q (w 0x9c439986df0c86 0x1cac36687270de2 0x32c01782a987b2 0xf9457142b580a2) (w 0x9c449d81130c6a 0xe563c785a104d2 0x1ca43ca834d1225 0x182c0e084ab0976)) (q (w 0x68c39684511162 0x1c9c36683950e66 0x1cac06584550de2 0x16f419982fc8823) (w 0xf9410787dd0a2e 0xf420883e907c2 0xc7c3d185650d9e 0x22c430584af0956))) (q (q (w 0x68c39681c108a2 0x1b3439583950e66 0x32c22a86f10e4e 0x186c28785388823) (w 0x12ac25d841101ae 0x68c39681c108a2 0x22c430583950e66 0x1b3439386f10196)) (q (w 0xad4208c4550e56 0x9fc235405180a2 0x12ec57c85191452 0x98429e853f09f2) (w 0x182c3c7862707b2 0x213a15ac1c11162 0x2c72235c78f0b42 0x9c2236c84503b6))))) (q (q (q (q (w 0x17042f6815f0b3e 0xa8c155868e8913 0x12963ca834d073a 0x1e44594852f0d81) (w 0x1684444823f1212 0x19c41ca44fd8f1e 0x13f434486810cea 0x189c51580bd01aa)) (q (w 0x118c4ec44fd8f1e 0x12941c984fd1032 0x144004830b061e 0x12963ca834d0196) (w 0x13f641c816504e1 0x13f459381ab0ec5 0x25940898ae28a5f 0x14bc2c5c6d90eba))) (q (q (w 0xbc1df829105ae 0x175c2d087951112 0x28ac321861f0f46 0x1f4a297c78f0c4e) (w 0x14bc1cc84898912 0x100c1c182ef094a 0x162a252c0510802 0x293414882d709fa)) (q (w 0x100c1c1830d077e 0x175c30f8a2b0802 0x22243ca85a10c4e 0xbc3c787a30c86) (w 0xe64189848889fb 0x129427e84010806 0x9a429a44a580a2 0x11641ca44fd89f6)))) (q (q (q (w 0x20e42788165052e 0xa5c22c858a8a5f 0x13ec27e84f10a5e 0x1e3c31985a107ca) (w 0x1d8a27ec6430c3e 0x14be3ae8b271076 0xbbc29788db09f9 0x14be458860b0806)) (q (w 0x17040af859f0729 0x14bc49685ed0fa6 0x12941ec802f167e 0x2cdc341439580a2) (w 0x3545a644a58d02 0x20440ca452f817a 0x87e10f88a88b17 0x8cc05685bd8412))) (q (q (w 0x8fc252852f0b16 0x10042358383046a 0x175c0288795069a 0x182c321861f0f46) (w 0xe5422a81a31162 0x8a4287452f8196 0x98411a853d01d6 0xb940f9828d051e)) (q (w 0x3544eb83cd101a 0x252c3eb84a5055a 0xfa401784010726 0x187c305852f07b2) (w 0x1e3c32188b10b42 0xe5422a80cb0346 0xb94075422980a2 0x12960f98964872b)))))))) (q (q (q (q (q (q (q (w 0xba297c83d0685 0xf641f48b49041e 0x1cac13887328c8b 0x189c1f88a2b0de2) (w 0x1aa428b42718f1e 0x83c15182ab054e 0xbc055839f0822 0x9c41ec83e90c8a)) (q (w 0x32c23987a30aca 0x1b3a107c22901e2 0x22cc34f40a38146 0x20144d981c1164e) (w 0xfc6078810704e3 0xfc4244810504e1 0x20144d9427181e2 0x2d241c184fd164e))) (q (q (w 0xf641f480f105fe 0x8d421443f1820e 0x17a4119826909fb 0x2d2c0b681690fa6) (w 0xfa40178b3f07e2 0x8a4107827107b2 0x115441f8228841f 0x2ec1544271841e)) (q (w 0x8ca05dc0cb005e 0x744154c2350b16 0x2940548795069a 0x8a413880a30196) (w 0x43a051c0bb0822 0xfa45a58b490156 0x8a413880a307b2 0x1b0456c8af68147)))) (q (q (q (w 0x5c4260850b0dfa 0xa2c0e5820d047a 0x20144d9863d0bca 0x18cc2b283211456) (w 0x22243ca85a10c4e 0x128c239878f0f46 0x3c42448093020a 0xfea05dc455107e)) (q (w 0x2d2c59f8b4902d6 0x2ec1ec83e9005e 0x8a410780a3107e 0xad44d940a388aa) (w 0x2ee31785ed0382 0x9ec2da8ac10c79 0xa4416b84d104c2 0xe8c1df85390a7a))) (q (q (w 0xff449b838310aa 0xbc05d8057020e 0x1e8c2eb80f108e6 0x28ac44487950642) (w 0x32c114878f0c4e 0x11aa05dc0a300a2 0xd3405280a90552 0x32c11480bb0f2a)) (q (w 0x13c2a940a98146 0xe5416a40bb80ae 0x228c17f8b4482d7 0x219c0b6816908d6) (w 0x189c2d083b701e2 0x8fc235416d8f1e 0x115c11941d185fe 0x18f4107c23504c2))))) (q (q (q (q (w 0x162c27381f308d6 0xedc07881d113ae 0x5b444a8393055a 0x9ea0b6c7d71296) (w 0x2cfc0b641d18442 0x2a41148795069a 0x2a606580a300a2 0x7cc31e820f051d)) (q (w 0xab42c589d709ce 0xe4c4a587d70f6e 0x1e3c1e583cd0b42 0xf641f4802f05fe) (w 0x32c11480f10152 0x28c0d180a300a2 0xb52028c0cb08aa 0x1ec041808d05ca))) (q (q (w 0x191c35640a386d6 0x2a60a086b10d72 0x1ec40a3805b0146 0x1440658135086e) (w 0x1441af802f07b2 0x20c4e682d48147 0x2cc1ec80a906d6 0x1ec40a38ad3019a)) (q (w 0x32c21b80a3160a 0x108a041c051026a 0x1ac436081c304d2 0x20c0d180a38282) (w 0x20e02884550196 0x1ab43da836b10d9 0x70425d84af05ea 0x1adc3f286bb1452)))) (q (q (q (w 0x504458860b0d62 0x20c06a80a30346 0x10dc58287b106ae 0x20e22a80510196) (w 0xd0a051c36b1321 0xadc356836b061e 0x13ac28e40a9855e 0x62c0f78475050a)) (q (w 0xf0c1df8a630026 0x1aac01e83d90152 0x284a054c1410d4e 0x127c11984e70486) (w 0xf344b987b7032a 0x165c054802f01aa 0x161431385d50c5a 0x50435b878f0c86))) (q (q (w 0xd7c02d8a750232 0x10dc3d881350196 0xd5c58280dd028e 0x2942054c0510106) (w 0x105c25d88af0392 0x18d429986bb0826 0x14641348487097a 0x1a9c35581c30d82)) (q (w 0xf643c786330c4e 0x68c59b86ba8233 0x46459f802e82db 0x22c430f860b02da) (w 0x115405481410c86 0x14404183570196 0x41c082835e8153 0x14404181470152)))))) (q (q (q (q (q (w 0x20e0a086b680a3 0x7b43b481a3157d 0x2bb2054c1f9132e 0xbbc41d4119871e) (w 0xdac1a38761157e 0x194334870f0346 0x1eac51183390ed2 0x22c42b2860b141a)) (q (w 0x50406587310f46 0x14422a875b0d7e 0x83e1b58ab682db 0x13d2054c0690151) (w 0x16dc10b8205070e 0x2b9c42985990636 0x1b940618a8f0f4a 0x187c2e5874f0df6))) (q (q (w 0x159444880790c86 0x8144e742298f46 0x1bec55f8b3303e2 0x9c62c285970e9e) (w 0xc4c3b48b110b39 0x3e40fa82710346 0x1e4115812f0c7a 0x2a4334820f0e1e)) (q (w 0x15942d086330b2e 0x32c3d1878f0b0a 0x5043a786fb0dca 0x1d6c312803d0d7e) (w 0x9c60b6805108aa 0x27740f681f309c5 0x12ec2a9834300ca 0x11440d58a2905de)))) (q (q (q (w 0xdac3ad8761157e 0x11540048b19167e 0x22c430585850b2e 0x8a43f3802e8553) (w 0x2f407e819d03ea 0x279409784290c7a 0xaa438780790456 0x16842cb80a90cd2)) (q (w 0x1e8c3c785850aca 0x1d3c37d86e50196 0x1d6c13886bf0282 0x2a60b6805108aa) (w 0x1af2065c85f0d79 0x10d4380416d8866 0x1152114ca850d62 0xc3442081dd059a))) (q (q (w 0x3644db422b8006 0x1adc21a870684e3 0xad609e86768553 0xb5635e84350e19) (w 0x139425b8a6b038d 0xb961858402838f 0xbfe2f484350d8d 0xe3e397842f0d79)) (q (w 0x1c7a1cac443057d 0xd041fe416d82da 0x41c13c805e8683 0x25bc0ab80b90016) (w 0x43202fc00912d2 0xe4c45f40b98e9a 0xfee1d980e687e3 0x1046231846509bd))))) (q (q (q (q (w 0x272a217c2e305a5 0xb244cf880302de 0x10d61a480530867 0xb1422bca2d0901) (w 0xc4c1fe44738922 0x20542934475912a 0xb1417384568913 0x11d405282fe858b)) (q (w 0xe4c45d83cb0802 0x169c15f836d105e 0xaa61ca82d50552 0xb5615483410729) (w 0xd9c16a83930171 0x2e615482bf072a 0xe5405c836702d9 0xe3a05cc2a9057e))) (q (q (w 0x8a415f839506ce 0x5d425940b98172 0xabc486416d82de 0xaa63a682ac8453) (w 0x9601280210799 0xafe09f81390c99 0x1cea10ec21d0e05 0x53433242d58282)) (q (w 0xd060a086b085ff 0x1a5a16ac2d50d75 0x19b21c7c6b10272 0xbfc39d4395827a) (w 0x11d625284e485ff 0x2502216c5e10859 0x22c444484290fb6 0xd0439244298172)))) (q (q (q (w 0x7f40fd8b088683 0x127e24d8b088923 0xe52252ca4510ed 0x18cc3c143958272) (w 0x12f62a6870e8967 0x1aca275c54d0e61 0x51e0a386990272 0x13d605980cf01cd)) (q (w 0x1da2285c4c5122d 0x1a2a28bc5490a9a 0xe561ca866f0286 0x4ba2c5c5490e65) (w 0x1d9a216c0b9085a 0x514327459d8a92 0x50435f45a78d16 0x2e430045b58e7e))) (q (q (w 0x1916262853e8c03 0x169a347c49b09bd 0x112c1bc82bf857e 0x217438745a7826a) (w 0x4b605c812c8d2f 0xefa098c0b90261 0x2e422043bf8172 0x10f605c843c8883)) (q (w 0x4ca097c0b9025d 0x2e41fa41338172 0xfce05c83f287eb 0x10ea21fc0b9087d) (w 0x2e41e1443b8172 0xf1605c83c48787 0xfe21e0c0b90781 0x2e419d43f98172))))))) (q (q (q (q (q (q (w 0xcf605c833c8677 0x15fa19fc0b9067d 0x2e43ba457f8172 0x1b7e05c88888d53) (w 0x1e3a373c0b9110d 0x2e43c847458172 0x161605c85848eeb 0x22c2321c0b90c85)) (q (w 0x2e43d147798172 0x150e05c85428ef7 0x23723c7c0b91171 0x2e403347918172) (w 0x1e8605c891c80cf 0x1f022bac0b90ae9 0x2e44c547a38172 0x1eae05c893a8f4b))) (q (q (w 0x27523cac0b90f29 0x2e43cb47b58172 0x1ede05c896a8f2f 0x1e4a2fac0b90be9) (w 0x2e453d47938172 0x18d605c86348f83 0x2a0a2f2c0b90bc9 0x2e453f47e78172)) (q (w 0x200e05c88588ff3 0x6aa31ec0b90c79 0x2e44e841ab8172 0xeee05c83ba901b) (w 0x26ca1fbc0b907ed 0x2e438d48118172 0x205605c88de8e37 0x1ee240cc0b91419)))) (q (q (q (w 0x2e436447b98172 0x20e605c8af28d93 0x20b241dc0b91149 0x2e458d482d8172) (w 0x216605c8b2e909f 0x1422b0c0b90ac1 0x2e436a40518172 0x1c5605c87148dab)) (q (w 0x11aa42ec0b91121 0x2e4054446b8172 0x2e62eb83c28153 0x1a22391c5490e45) (w 0x15243ae48778a92 0x221e2a4875490ff 0x1524388806d0cd5 0xadc2fc833e80db))) (q (q (w 0x22262a487108bf3 0x21da446c5490d81 0x1d8a43bc0c30496 0x1f641e248918a92) (w 0x22962a4866a913b 0x4c232ccaa70cb1 0x22c63cf88a980d6 0x232452782250a21)) (q (w 0x22e602d811a9167 0xf8e1f183e70b6d 0x4ba1f3c7c90881 0x1dce07987ad0ee6) (w 0x203a3d6c07b0691 0x12644c247c981ae 0xcf2407c52b0a4e 0x27f411948bb80f2))))) (q (q (q (q (w 0x1fcc19e48dd8a4e 0x2396079812e91bf 0x36a47fc0bf0ab9 0x1102484c0030012) (w 0x16ba489c7710be2 0x7aa04fc3a7013e 0x66436941eb8332 0x7b404b80450032)) (q (w 0x165c098812f03de 0xf3a369c2130f3e 0x13440d943cf8732 0x124c123892e8367) (w 0x141446441918322 0x222c0f0889e922b 0xf9e1f3882483c3 0xa32412c4c9142d))) (q (q (w 0x1b4e2d5828f0da6 0x14ac17181a711b9 0x69e12583cd0796 0xf643bd85f70875) (w 0x1e7c2c2443b8a96 0x24763ed8778922f 0xfe2495c1c10f1d 0xfe22f1c4f70bc6)) (q (w 0xe2c300492d85de 0x6d61bb81b4925f 0xfe21bbc5d71359 0x288435f49318716) (w 0x17862f083f89277 0xbbc17a881b0ebd 0x27fc261493f87f2 0x1f3c42f859c9283)))) (q (q (q (w 0x254622187ce9287 0x25ae2e6879f025d 0x1004078812d1119 0xf141c1838b0b16) (w 0x1e7c3e78447026a 0x25ee2e385d50b9a 0x4bc2c5880f11ed 0x223403687a910ee)) (q (w 0x145c2e6879f12f6 0xde44a18723110e 0x4d42ce895106da 0x222419e87cf088e) (w 0x21de4a8834d1286 0x123c527822d0901 0x1ac43b82af0a2e 0x16744a88379114a))) (q (q (w 0x21fc4a188890f9e 0x1c8c0358877056e 0xde445289431112 0x22343e7859d12a2) (w 0xd9c1bc806c845b 0x273a036c59d0f9e 0x11740e7809d0422 0x13dc3b58471008a)) (q (w 0xfe452b84a909e2 0x1fa4305861d0c5a 0xbd422885c50b8e 0x114036833a808b) (w 0x21fc444834d05ea 0x12141c9858b0706 0x21cc45f83b10a46 0x221c2ce882f06ce)))))) (q (q (q (q (q (w 0x11628b822d0f9e 0x190402283151121 0x115445f83930762 0xdb428b822d10e6) (w 0x221c2ce882f06ce 0x237c45440458f9e 0xabc446806d80d6 0x22cc1e583c9017a)) (q (w 0x145c1168135008a 0x22241bc88a5069a 0x111c3e7859d06ce 0x92c0ab40458f9e) (w 0x1f3c0228442813b 0x8462a78a80808b 0x2a4c10880910089 0x1fb429585270936))) (q (q (w 0x217c3fd422d808a 0x148c54982108903 0x277c24c84f789a2 0x170c1084517808a) (w 0x6a428b82ad099e 0x8b4522804510be 0x6cc29d458b8902 0x133c26f85210b16)) (q (w 0x217c0d48517055a 0x8b4522883d008a 0x126456a422d8902 0x20f411684e709ca) (w 0x8b60228481148a 0x26c42c5c54f0e79 0x8b454d8a450b3b 0x1e141178526845b)))) (q (q (q (w 0x11454d89830a0a 0x171e26885388b87 0x220442f82210422 0x170c24085050a4e) (w 0x112391c045045a 0x120428287230a7a 0x8b6022822d0b86 0x60c0be81810421)) (q (w 0x12062408a9a8b87 0x1c8e15482ab11e9 0x162a3e7c54f0e71 0xd9c2e148778886) (w 0x153c39d45c38822 0xab447d804490ff 0x12042e1836306ba 0xd7415685050c82))) (q (q (w 0x11424085c306c6 0x133c24c88e286c7 0x2b6c272889f09ce 0x6cc11082108b87) (w 0x148429d4887808a 0x148a29dc5c309b6 0x13dc26f48899526 0x11411688870a76)) (q (w 0x217c2408363132a 0x136e26d852a89ef 0x14fc30d81b30421 0x126c221853b808a) (w 0x170c27b84db09be 0x1204116804506c6 0x149a26dc87706c7 0x111c2408505013a))))) (q (q (q (q (w 0xd841ad82a9008a 0x2761b1858b09b6 0x23d2266c4cd15d1 0x149c1228ae912da) (w 0x1204282809d1102 0xd6c15482ab008a 0xd8c2c584db06c2 0x14f41108ae8813b)) (q (w 0x2ba2155c0451036 0x224c110821110be 0x141429e88810a4e 0x2654295435b808a) (w 0xc0c15684990a2e 0x291442f883d126e 0x29141ad859d06b6 0x2761168481013a))) (q (q (w 0x135a116c54d0ec1 0x2654443435b8a9a 0x182c48243638ff6 0x153434344818aee) (w 0x13de3ec83c089b7 0x149a28bc54d0d45 0x844549853d06c6 0x162c425853b09a2)) (q (w 0x11404e84430ff6 0xdac1b4858a86c7 0x1c0a04ec363013a 0x178a1b1c09d0a9e) (w 0x25021c8c391040e 0xe422cec1c5037a 0x159c41041038206 0x13e422884f10c42)))) (q (q (q (w 0x21fc1c180f104c2 0xff4201853f0a72 0xdf419783071246 0xc1e022858b013a) (w 0x75e0eb81cf04b9 0x60c0be818106b5 0xd6e2a6875a865f 0x111a1bec09d0e19)) (q (w 0xe1419d415382a6 0xac42ea85c90782 0x1b42bc857b0572 0xf121c8c06b0262) (w 0x10841fa45c38716 0x223c2d880fb0bd6 0x1fa42e4833b05e2 0x125c49f8ae885e3))) (q (q (w 0xae41588759070a 0xcec486871f056e 0x15ec15787e90b92 0x1ac4e187f50aee) (w 0x199c51c86a113e6 0xacc0a8824d0d7a 0x1b8454d809d008a 0x4d4221834d0e96)) (q (w 0xe16397858b088e 0x15ec1dc83d505e1 0x44445483910aee 0x1af40ab80c300d6) (w 0x1b842a780450a5a 0x110c1a6874b0df2 0x1cbc2c58447026a 0xac415c83850d0a)))))))))) (q (q (q (w 0xaac3af42b18cce 0x1fa41fc82ef05ea 0x4dc29388810aee 0x1a844f985050716) (w 0xac40a9881d0d7a 0x110c3a68a9b008a 0xe14342872f0b16 0x30c44e81368557)) (q (w 0x54c35e86a10716 0x30c03641378b16 0xaac09b86670d7a 0x111c09a8443069a) (w 0xe14342872f0b16 0x1af408087f480db 0x1cbc2238135069a 0x4de2c584430cce))) (q (q (w 0x14e447a82210999 0x220454d80450a7a 0xdbc40e85050a4e 0x1d3454d804506ea) (w 0x4da155c58b0886 0x1c7c1558a390452 0x162c221809d00da 0x224c290805e80db)) (q (w 0x91406c8ae90bde 0x1d3440e8a9b008a 0x162c22380e30886 0x3c43fa86bc80bf) (w 0xf3443882af0806 0x4d41a68b3f00be 0x1d3440e8667088e 0x17e036858b0886)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,70427603630808318149271692),(18,14429577351),(19,116009685147786),(23,1753174),(29,435805674616520401644369838214),(34,2064513),(40,9150620962150102802529),(44,136904701452441),(47,72543482231694282693025871),(51,12322888955985366491143),(54,131956026122319),(65,15368724513),(72,16979992749),(74,1139543210903052318),(78,1695873),(79,16617236416925606785221221818539524102),(80,134700644655253),(81,1085496716705276043),(84,1117019160418713697),(88,212523165492200682788326650029407069528578917757329434),(92,1932092624492609558),(93,8486466158036507517062),(101,15101190174),(112,15089733908563597942790),(123,38689205305894383349137437),(129,53882177273875),(132,10470252679),(133,14631010459),(134,1026944424327389391),(137,1441220608355901472),(140,2028456387020017684960776139390982),(150,1288047087694594070),(151,1288047087694594062),(152,1288047087694561294),(153,1288046537603203086),(157,316942876781625930255452856349),(163,15033663521),(169,15100780689),(175,80273610948643),(180,91819019944070),(181,569517102945257196904988704902),(182,9298240006262598221958),(183,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(194,194620672491619),(198,1324114368224616454),(200,8892371071810292359313),(202,126455112851590),(205,891425031574011810672575840326),(209,1139547061341741282),(210,136904701657257),(211,9187559539076192477334),(213,576519583088328746),(217,1139543210836074669),(218,76473745654671270527770769),(220,626472622171585122908306514120),(221,264949393987766173110248816646),(225,138555109056542),(227,8892393622246639878282),(232,103916265373852),(233,14020966716625668972576),(235,172630640795674),(236,1049464069583937707),(238,129207784521866),(240,1121528813870252205),(241,76169300315717404611264660),(242,1121528813870096557),(245,1360118426768850985),(260,12081062034),(263,1085487920612253835),(264,1008905284121591937),(266,1747451634491203618),(270,123159127375905),(271,16980025523),(275,37480722140563735033741346),(277,1058466322848006279),(278,136355146375274),(288,297135834677144667480610062360),(294,139104932503705),(303,60150082093007691224387633314395389986),(312,14430101639),(313,123315045737123898500644930),(314,138554572505149),(335,14499591248083033849922),(338,9298244509318174744777),(340,131955624083656),(345,15100747921),(346,927825091356794911),(350,12027736546106405347334),(351,10470162465),(354,127008023126217),(359,1044962121572728967),(360,123709018022033),(362,128657893703713),(370,120410281820299),(373,8892123369431062618246),(382,12175256455500821782538),(383,1053965467771551777),(384,12175328519691929477130),(386,1058460275534569670),(387,559616605683505570055919247463),(394,8707921672962785788108),(401,517250467903347457704092858406200857395266),(402,1441222253059768345),(407,16644874369),(412,1288079526508888095),(413,1504246261309063182),(414,1504246261309030414),(415,1504245711217672206),(416,123159932780577),(426,16616688715104353277841031299877453839),(427,126450683093025),(429,136354877939814),(431,657601420891791393),(433,15033442382),(440,123708950945937),(443,1932094273827299398),(446,16107184206),(448,1080987070167130256),(455,119857237147681),(458,10470228001),(466,1008923428546789520),(468,112443752373287389384572978),(470,1139543210634641553),(477,38689205310399632579493919),(479,1540279456911474758),(480,1540279456911474710),(481,1540279456911376406),(482,1540278906820018198),(487,8523382168583599734931),(497,123314123386405014953541657),(499,38689205292379184675684369),(501,2434136767347830231678982132613144),(504,8486488680436583743688),(505,1558296054712647754),(506,1558296054712647706),(507,4722803382066446860314),(508,1558295504352788506),(509,7859263322892843270280),(514,114852675792886373519163437),(520,16175112400),(522,123314123386407213708361757),(524,123159664664662),(529,563013731606028348),(530,12322888965331752706065),(531,12987052816778052313120),(532,316950433453469273119013470239),(533,124829265653040831970082903),(534,264946977058585738679398121486),(535,1049465170840576134),(536,10551929466762301792281),(537,1040449725315235974),(538,69823399119559065517736070),(541,544988887400505424),(542,12987084341976316444704),(543,12987084341976316379168),(544,12987084341976047943712),(553,1917155),(554,1884387),(555,127558852731078),(565,9334629028575696060448),(566,1139543212648317117),(569,132506655056073),(570,11807001704440641069088),(576,1292592473864724554),(580,136901547155602),(581,931039717589282765552942252104),(582,3514715),(584,8892312527214696603738),(590,1080992019110232232),(591,75264524651112766155096154),(592,9150666051479267508390),(594,1121530463741853896),(601,15200680130468276559932),(604,8670987639219748421766),(606,136353267327054),(608,32947139636544433371283490),(609,1639378441399271468),(613,9335169523212539822280),(617,1139544862251368652),(618,1135037413930401964),(619,1116991675178483832),(621,136349643448344),(622,130307833077937),(625,8892393620597305114769),(629,136354072633434),(630,114852675792873177769017395),(631,13355924640160543039530),(634,7932820613957418115208),(635,1292581477406097430),(638,101711335620639),(641,15100780697),(645,1139543212648112304),(646,1139547061341356205),(647,1117027412192166038),(648,138554908500148),(651,136349911883804),(660,136905574121625),(663,8892357580805170086086),(664,9334831712004035788945),(669,8892393616199325646977),(673,3473536),(680,14351864145614343323654),(681,8486466158039661658246),(682,14499438098204019736582),(683,14647012050793696149510),(684,14315123789751604543522),(685,14942159955973048975366),(686,15089733908562725388294),(687,15089887040847405711394),(688,316950433453469273120892747808),(689,3481903),(690,3514655),(691,3547451),(692,3121439),(693,72538648572195291275821096),(694,14462634676551925514246),(696,3416349),(697,1819509228529131554),(698,75264524642054434038972448),(702,110025605586145804856688682),(703,576478346570022926),(704,14499591230488700059682),(705,127008760971369),(706,3539072),(707,1040449725382910154),(708,3187015),(709,16107962497),(710,252569993078390023849173598214),(713,4722636725238385344526),(714,4722636725238116909070),(715,3547439),(716,74957828291418468139728920),(717,3416379),(718,2515288694122941222521138632081414),(719,80273610948675),(721,3383643),(722,16175079569),(723,132506251919393),(725,3547457),(726,3219805),(727,2028448957264014187361744988487686),(729,3318091),(730,136354475212833),(731,15052993570294320398402),(732,3318109),(734,16980009106),(736,80273610948709),(737,1540281106178818070),(739,139104597450925),(740,3481935),(741,3514703),(743,626472622171585122908642083016),(745,37783396384898949862441016),(746,3449175),(747,3514711),(750,9298276025712023183453),(751,2892123),(752,1292583126337929242),(754,70372771119130),(756,80273610948638),(758,1035908187906162790),(759,131951194357894),(761,1558298803491717149),(762,36574286156395326617550880),(763,3514721),(764,31435871780660140250316814),(766,67133518578305132504567109716080394274),(768,576511335945879578),(769,3481959),(773,3416427),(774,3481963),(775,15101190289),(777,247607957051781775102520213519),(780,702641815480746012),(781,16980476085),(782,3416435),(783,3449203),(786,1116972981198831736),(788,37783396497499936803749944),(789,1585320401054597151),(790,3449191),(791,1053922586415644778),(792,120410953392330),(794,68727597662268),(795,129757607059595),(798,70372771102752),(799,3088727),(800,1121530463809020113),(801,3440768),(802,139104396075196),(803,4722830403664949731407),(804,122408203798455938494070850),(809,114363101438023),(812,117657408552975),(825,684627416971264024),(828,1085494517682217105),(839,1121528814205796521),(842,9335174030111239078113),(843,1135043459364593742),(852,38687692479194765440761870),(865,1441222253261094941),(867,927821796849270862),(868,1549697656571709014030),(869,74961665921321318558793817),(871,981864992377716826),(873,8782600301256811027694468970307598),(874,70372502536209),(875,7822338331537795268742),(877,8486488679886492393677),(879,576514084792107040),(881,23879015370781403396653070),(883,68727597629496),(885,1135006073687965820),(905,13651072556336153288754),(906,576510782230224918),(908,24830951459),(909,188022327369750),(910,8634085150470546735193),(912,2914887322415409610766),(913,9335174029561348849864),(930,3383424),(936,8523413693231168536710),(949,196819561537603),(950,196819561537571),(951,113813011112078),(952,3383583),(953,38687397259231442159935502),(954,576527280542253112),(955,1292603465826435104),(956,3408000),(957,3506304),(958,1288079523354763286),(959,10552654622724272693270),(960,1058459725644046478),(961,14020088509750865256508),(962,127008023109782),(963,3449209),(964,3088705),(965,1080977169931051089),(966,2596388616234613303334810356498457),(967,70372099964954),(968,576478346570055702),(969,576514084792041504),(970,576514084523606048),(971,576519583088295974),(972,129207314825423),(973,118211460325511),(974,1026937277300465809),(975,3547423),(976,1504253408134668358),(977,4612172460518826835997),(978,846849518089030855946956030024),(979,16107405373),(980,1288079523354763278),(981,8389001248),(982,936862535235281035),(983,166033436835854),(984,15033565217),(985,1013423728900579470),(986,8389017642),(987,70376529608786),(988,1771076599854733148174),(989,1139543212648366288),(990,2028478672963555933725056765018140),(991,139104395567261),(992,10552519480644684996622),(993,132506252337312),(994,963850593868234838),(995,6235720156976914792584),(996,14430150803),(997,15033442334),(998,123155503915032),(999,126458870636646),(1000,123159933100122),(1001,1134987379708313724),(1002,1008886590141939808),(1003,2072805),(1005,3416445),(1006,14315123807345938333762),(1007,229255959691314),(1008,120410416038027),(1009,120406859243667),(1010,128649773473822),(1011,544988887132012576),(1012,3416411),(1013,16644055070),(1014,1139547611097473208),(1015,1135044010932404326),(1016,136353804197974),(1017,2744607),(1018,24181431293125797785845777),(1019,5132066196709925290091024949665992),(1020,544988887400448032),(1021,16644833409),(1022,111610095067270),(1023,936862535235272838),(1024,127008023134415),(1025,70375925317682),(1026,16912711741),(1027,1053965465020031072),(1028,8892339564757392293904),(1029,8265123215508995563547),(1030,70371965747238),(1031,9187564041576040202424),(1032,70372771053594),(1033,9150670557827942449320),(1034,576491540709556241),(1035,16711983288),(1036,68725583904799),(1037,139103993151661),(1038,1026944424327389329),(1039,1040445877024596103),(1041,11585690321750842376312),(1042,9187564045425672847533),(1043,1711436585998450748),(1044,101716705247376),(1045,7674750867052342616200),(1046,576527279736946744),(1047,1085492869623087313),(1048,2028404384168011861222355525255174),(1049,132506990542897),(1050,166033436753934),(1051,936862532081139847),(1052,8043483048050126217230),(1053,10552519480644684996630),(1054,1085492868750647503),(1055,129207784136843),(1056,1058466322848465038),(1057,8671005666816961405067),(1058,1139543212648317098),(1059,1085495068646301872),(1060,1008921229388415025),(1061,1121528812259319953),(1062,1666470957663666258),(1063,7600761190281096978454),(1064,139104597450987),(1065,8296213655892576140887563882840074),(1066,134704537428114),(1067,1085481323139809415),(1068,10552519508132475691030),(1069,1085497268072161425),(1070,1288072926284996630),(1071,16175079631),(1072,139104932765884),(1073,16107307057),(1074,1040449725315760270),(1075,114363102093451),(1076,1085485721589465289),(1077,120410080403595),(1078,74962293209726508034818248),(1079,1630427866859126826),(1080,8412728725739442626710),(1081,138555177181385),(1082,111838994896593676959309922),(1084,233649442471950),(1085,138555177107668),(1086,16980475965),(1087,128657893892202),(1089,10551929440923711389721),(1090,132502963167313),(1092,1121523865597943937),(1093,1121528814205984976),(1095,2028466290842674116885172300431366),(1097,16980541613),(1098,1053962723422486732),(1099,1441220603993653277),(1100,1080987619922919581),(1101,111838994239001606077628443),(1103,1121528813870252208),(1104,132505110650929),(1105,931027632500442595834974175257),(1107,564565645462391544464620978314),(1109,1139539913509298381),(1110,132506655146153),(1111,32947139672586426409041964),(1112,15975236169797300568081),(1113,1135044011470151891),(1114,16617114724944771795730637837180223498),(1115,10551893412126692425745),(1116,5903665253400882323595),(1117,1504246261309030431),(1118,114363102478471),(1119,1035946125889749192),(1120,8486466158589753508040),(1121,15906644173),(1122,8560329705974331457736),(1123,127008761307271),(1124,136905574195431),(1125,936862535235461255),(1126,1414189112973738015),(1127,129207314858189),(1128,689133765377704022),(1129,1558296054712582175),(1130,118211795427475),(1131,123709018054801),(1132,28723388447),(1133,14698102867),(1134,1121512318041374870),(1136,1026919682631098536),(1138,1288047087694618638),(1139,1666468766894800978),(1140,76473450479738995181469900),(1141,1013423726149181585),(1142,810742502202146832),(1143,259998239548003133278107533346),(1144,129207314800794),(1145,2068998919981883390543564107759622),(1148,14698496027),(1150,75264524642109967228846280),(1151,1012654900665982928595003195398),(1152,16711614581),(1153,139104396075189),(1155,262471398731836522570574807046),(1156,117657945956491),(1157,14429085767),(1158,119861197570246),(1159,1085494518957662409),(1160,14430126103),(1161,10589007612393806233632),(1162,1139547611097522389),(1163,2351232),(1164,14430027929),(1165,9335137999114055860430),(1166,3121280),(1167,1085497268139172013),(1168,2515266406971510306941989988876316),(1169,1085496717980950733),(1170,3813882063805303186184610490907454391804248095),(1171,14429634631),(1172,1630361895557636173),(1173,70375925235738),(1174,1558357077607989274),(1175,576511335945920538),(1176,1558295504688332826),(1177,127008022642823),(1178,1855553418979311648),(1179,120410886275274),(1180,132506453811412),(1181,1139543208419590174),(1182,1085481871217631337),(1186,12322888959833724805134),(1187,1666452268986040370),(1188,14698102859),(1189,139104865886413),(1190,70730241085243671794827402),(1191,8634062632476437233868),(1193,1139547611097555113),(1194,1135026959375114270),(1195,114859759901063630058913824),(1196,136904768807138),(1197,1540278906014392339),(1198,1121523315976560841),(1199,15503908999),(1200,1441222257891803168),(1201,120410952933523),(1202,175930249445408),(1203,136905372811495),(1204,139104932921525),(1205,1508723469435748366),(1206,139103992914077),(1207,16712007849),(1208,16711999657),(1209,761196308224721041),(1210,16712106137),(1211,53199119357155448965939336),(1212,124806650757288),(1214,9187564043226314367183),(1215,120410886234317),(1216,1427391989379158926764499569762725529062228000),(1217,1139547611030405333),(1219,1103511116020621519),(1220,9335174027361922941128),(1222,119861197529289),(1223,114363101437967),(1225,9298244509318241714379),(1226,1121528812326559913),(1227,175930249314321),(1228,7261726632732959085979889155498082),(1229,1630361895557480459),(1230,127558852665479),(1232,16712081577),(1233,114912857825310),(1234,136904768299161),(1235,101167016362023),(1236,1067478470241165512),(1237,1540281106246066198),(1238,1540281106246066246),(1239,1026944424327372960),(1240,125359426797775),(1242,9335174030110702182609),(1243,118211392749703),(1244,262466865186225991416331493382),(1245,14698496147),(1246,139104596959389),(1247,123708950970513),(1248,29922832695026112912244742),(1249,10551947455322220896270),(1250,968388282986668167),(1251,136903225057464),(1252,1040455773166289031),(1253,1040455773166624934),(1255,255045873673483131460744527882),(1257,124808462950539),(1261,1121528813870399654),(1263,1121528814205788361),(1264,129207784546474),(1265,13825605647),(1266,576504185160458262),(1267,113260167282715),(1268,16107405339),(1269,1085496717980573866),(1270,117269494108167540872331289),(1271,98967590600734),(1272,8671005660219421368459),(1273,1080983767805583387),(1274,120410080518283),(1275,120410617381010),(1280,1139543212648366256),(1281,12322906976431257542726),(1283,1612347497450889254),(1284,127008962691278),(1285,129207314391179),(1288,932325396946477086),(1289,1085466478122246174),(1290,7416311777694326096017),(1293,139104596992181),(1294,139104932536501),(1295,16980582581),(1296,1139547611097038878),(1298,1085492868750647441),(1299,69521278376647797188968648),(1300,199018853261410),(1301,1693423836756484184),(1302,14430027943),(1303,1058466322915647630),(1304,1117024664621293736),(1305,1117015863091470423),(1306,1117015867252736089),(1307,684613670324084766),(1309,1049465171444646094),(1310,12765628834200420605963),(1311,134704805863570),(1313,132506252353551),(1314,2040037),(1316,9335156008563756302517),(1317,16175112368),(1319,136905372786872),(1320,129758144512172),(1321,129665559276916373820473366),(1322,7563885732483294199953),(1324,126457193234599),(1325,1666395640378908759),(1326,1026919682631073959),(1328,1012654900665982928595003260938),(1330,85222285762590),(1331,118207633670168),(1332,1035941169831927838),(1334,136904432885932),(1335,4722776353871411855374),(1336,15101198369),(1337,1053941280395296874),(1338,7859033637662647066764),(1339,927840490828922958),(1340,119857236664347),(1342,8265123242997524987979),(1344,1008905284121591904),(1347,481935190055444497),(1348,55617266144289887205113992),(1349,1035926881885814886),(1350,1085495067438088337),(1351,12322888959833657655327),(1352,411077715929231053555777610326019267510278),(1353,134705208270977),(1354,1666456664482209879),(1355,1008919572671356943),(1357,16644964481),(1358,55616380669045303061651592),(1359,123705595469969),(1360,9150269686874108518416),(1361,175932665995312),(1362,1711436585126035516),(1364,122408351372412926619615298),(1365,9334867740801054752921),(1366,8080601732130087682126),(1367,114363102445583),(1368,1914089222441812010),(1369,129207314800787),(1370,1058466322915647623),(1372,14351864145615215878150),(1373,1085497267669303441),(1374,1843233),(1375,136355146301483),(1377,8486515704233438339277),(1378,689133765377703966),(1379,9335137998015349260457),(1380,13208332681419566997542),(1381,132506251952273),(1382,139104396075125),(1384,2028404384168011861222356397809670),(1387,76473745672688417816322255),(1388,14942159955973921456143),(1389,1139543212648169648),(1390,132506251927697),(1391,172630506700850),(1392,1058470171944501387),(1394,7859141725703172726934),(1396,131953476337832),(1400,136905372786841),(1405,16108044331),(1407,8670956114573656211590),(1408,571997215260455925765106925736),(1409,9298167937122211668057),(1410,10201341985),(1412,981883686357368922),(1413,9150269673679834308631),(1415,86445796863649464919375904),(1417,9298086840441269624910),(1418,1135039057962475613),(1419,9298122867041077305433),(1420,1058470171944542346),(1423,1135026961186545691),(1424,124808999395466),(1425,986403780672331915),(1427,138554169589803),(1429,1103508916930273487),(1430,981897973699174427),(1436,1080981568514433113),(1437,1414163271698866205),(1438,1117024664017354841),(1439,14698602643),(1440,131951596871737),(1443,5132014178744612506526785484234889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387089,get4 s2387089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25b40ab824b1535 0x17c49b832b129e 0x2a6c04e8a1d15d2 0x2074022806d088e) (w 0x17e2c584430e9a 0x42401c80d501d5 0x24dc13c80a102ae 0x230c195853f0806)) (q (w 0x271c283837f15d2 0x2a6c04e805f0a4e 0x2074022806d088e 0x17e2c584430e9a) (w 0xdfc461827b0a7d 0x2740a8824f138e 0x5ec2c584470886 0x28654d804502f2))) (q (q (w 0x284071c157088d 0x162c221874d103a 0x2f445885cc8143 0x1ac17788710676) (w 0xabc06c83cc8213 0x3c408387f502e6 0x1af408484031376 0x111c09a834d0142)) (q (w 0x1d3440e866700da 0x28602f858b0886 0xcac15482e712dd 0x2a6c02f80a1126e) (w 0x17e036858b0886 0x14f444981d10a4d 0x11402f88990a0a 0x17e2c58a9b013a)))) (q (q (q (w 0x1b64648a3b0a45 0x1414050c6410a71 0x14fa084c9390886 0xe6a09bc045123e) (w 0x74629c8505144e 0x23a4195868f0a75 0x1fec04e80450962 0x93e01f85508453)) (q (w 0x20ba154c4651271 0xf22155c88b08ce 0xac611688510762 0xabc2e4833b05ea) (w 0x3d44e187f50af6 0x114223813509d6 0xcbc49c87eb00d6 0x1fec02f8443069a))) (q (q (w 0xcec3f988b681eb 0xff420082ef01e2 0x24e41a680f50726 0x54435181350886) (w 0x5542a6866900d6 0x1fec02f832f088e 0xabc15840f58fd6 0x172419d833d05ea)) (q (w 0x4d43f587a90af6 0xcbc223834d1272 0x11402f87fb0886 0xac62a6866882ab) (w 0x100448d81170a7d 0x1ac0aa84eb0726 0x24e41bc81570562 0x1fac04e80f50886))))) (q (q (q (q (w 0x17c3fd832f088e 0x25ac19d40f5808a 0xff420082ef01e2 0x556462835a822f) (w 0x27407887f5056e 0xde415880f50fe2 0x14e426c885108a6 0xd341b981170762)) (q (w 0x111c41787eb026a 0x17c02287fb065e 0x21d4228815482af 0xcec2e2860b0c3a) (w 0x13640ab840305de 0x214429c8453045a 0x1fac04e81170762 0xdcc1a680f5026a))) (q (q (w 0x17c4178045088e 0x145a0aac7fb065e 0x270c06184db02a2 0x55e09a87fb0262) (w 0x214447484f91529 0x172419d82f5045a 0x55c2bb857b0c3a 0xd341b6815509d6)) (q (w 0x1fec22387eb013a 0x3d43f8804500be 0xac207ac7fb0886 0x1fac07a806b0b4a) (w 0x24ea07ac05f0ff6 0x1f2a0aac513012a 0x19844da415780f2 0x110c1bc815500d6)))) (q (q (q (w 0x3d402f804502ae 0x17c24c84e082ab 0x244285415781ea 0x12644b4894f0422) (w 0x11404e82a10546 0x8b602f80f51342 0x25a410884d1026d 0x17c07a89a1008a)) (q (w 0x11540da8306826f 0x4dc24784d90f9e 0x1f5c07a805f045a 0x253a0dac3b7008a) (w 0x123c44587bb099e 0x13143fb42a1922a 0x1e7c078812e8563 0x11bc17786050806))) (q (q (w 0xac443f84510bf2 0x8b409b848508aa 0x6d415087cf056e 0x3d402f809d076e) (w 0x1f2c02287d702aa 0xeb4183853a836b 0x14fc30d821103be 0xe4c1568455099e)) (q (w 0x4dc2478a3b0f9e 0x17c4d087d7013a 0x55a09bc04501ea 0x844268853f03be) (w 0x268409b849912d2 0x106402280f500be 0x4f43e64137836a 0x126c4d241578f96)))))) (q (q (q (q (q (w 0x84454989bc836b 0x51c3df8157036a 0x11407a805f026e 0x17c02287d70212) (w 0x254c229410981ea 0x268402f4137834a 0x1efc10841b581ea 0x1efc1268210845b)) (q (w 0x11455e814702ae 0x55e0da80f500be 0xbd43d484bb0901 0x240c13b887f0a82) (w 0x1efc3e782111526 0x3d402f8045091e 0x1f2c0ab81b502aa 0x8b2126c1090fa2))) (q (q (w 0x17c022824d1112 0x1672116c1b501ea 0x12a425789290eda 0x182c31682bb0206) (w 0x1c8421686e308a2 0x1f0408085770af2 0x14b4481887f05ea 0x1f2c0ab8155008a)) (q (w 0x121411681090fa2 0x3d402f848f0f9e 0x10640e888be8207 0x21fc17a84510bf2) (w 0x84426884550452 0x126424787cf0206 0x17c04e8045090a 0x1f440da815501ea)))) (q (q (q (w 0x153c40541038212 0xe2c486841883a3 0x1f4437182af07f2 0x74409785770fd2) (w 0x55c0aa8109045a 0x206c43f41d18f96 0x14140e882ef05ea 0x1f4407a80450a46)) (q (w 0x8420e8c1030212 0x11408181d112d2 0x1a52081c1b501ea 0x1140c081d189a2) (w 0x84602f80f50206 0x131426c896914e5 0x8a43eb86948453 0x190422142298886))) (q (q (w 0x17c07a81030a0a 0x17c08182a9008a 0x171430e88e6845b 0xadc2fc833f090a) (w 0x9361c582f508a2 0xa8608085e10f51 0xaa646489150555 0xe0c1c5806d005d)) (q (w 0xaa454585070542 0x288404e822905ea 0x5540da81570422 0x17c07a8103045a) (w 0x242c371406d808a 0xbd408082a1005e 0x2884114806d049a 0x40c0da81570422))))) (q (q (q (q (w 0x11407a815500be 0x5561a6833a80db 0x8843f641578886 0x40c07a85070a7a) (w 0x2c22108c04500be 0x1b4394821103a2 0x3d408481b50206 0x1a5202fc04500be)) (q (w 0x12f41b180450e0e 0x190402f837d013a 0x12f422189390a0a 0xdf41b1809d0e0e) (w 0x14fa022c04500be 0x4dc53b84d103ca 0x1b5a02fc8c90a0e 0x2c00384cf12ba))) (q (q (w 0x7844458979001a 0x119c283805f107a 0x17e4648915026e 0x1143bc860b1451) (w 0x2763a2893480db 0x29cc545845100d9 0x12ec26889950a0e 0x1eec26f852b0a46)) (q (w 0x11bc32984a880db 0x190c3bc862d0c16 0x13145398a8b08a2 0x121402284bb09a2) (w 0x1eba07ac06d0936 0x11bc157834900ca 0x161432185970c5a 0x18bc2288485008a)))) (q (q (q (w 0x1c4708a8b108a 0x10444bc800d0016 0x13940f9806d0936 0x6cc29f406d81ea) (w 0xfd2036c0f500da 0x287c03640f58716 0x1d142f8406d80be 0x4263a285a08207)) (q (w 0x6d602281378516 0x2840e8c46715ad 0x52436a406d80da 0x12c419583148143) (w 0x287c2e38a768423 0x62440642299342 0x12bc18f822703ee 0x1de430581c11452))) (q (q (w 0x21140ed853e845b 0x81411641db89a2 0x1b14321861f09e6 0x14b40ed870b08a2) (w 0x287c53b81c90e12 0x8a422a84f91342 0x17e036804500be 0x76e46282e108f9)) (q (w 0x220a114c38b0f49 0x175c1e2422d827a 0xa8609c8692849b 0x12ba155c7df0ef1) (w 0x4ca158c16302ce 0xcdc1e242b980f2 0x139215dc3f90266 0x7e431e42e786d6))))))) (q (q (q (q (q (q (w 0xc406887c685e3 0xc1e205843c8063 0x159418ac0450ef5 0x124c273432f825a) (w 0xd6e059811a866f 0xb421b1c60d0a85 0x67c47742d186d2 0xdce4148a4e86df)) (q (w 0x123c29582251191 0xdf617a83f886eb 0x20c21bfc91d0a6d 0x9740208013037a) (w 0x1dec2b28791025e 0x16da020c7790b36 0x228a1c2c3d107ae 0x18f21c8c5a10c4e))) (q (q (w 0x514133839b808a 0x2e605c877a828b 0x9a41bf43ad856e 0x90c1238ae886ff) (w 0x35c06c85ee8773 0xf56022877881b3 0x2721b1c363095d 0x40439743f5808a)) (q (w 0x10b619384c08833 0x5e60bc84d11025 0x11f63cf81310d79 0xa4c14b84a90ded) (w 0x124e0ea842c8903 0x125e41e898710a1 0x1f8a25ec30d15c1 0x53c50a40a5814a)))) (q (q (q (w 0x2b6c0d687ba899b 0x11260a88448835b 0x2b1a26dc0d111a1 0x1e419f44eb83e6) (w 0x19f409e86b28a0f 0x201c39c450b960a 0x1acc4f287028a2f 0x175446d83c08a43)) (q (w 0xadc2e145378c86 0x15e64c1810c8a77 0xa322bdcb390e79 0x28fc293458b84ea) (w 0x16c64aa86b28b4b 0x1cf2041c0830e6d 0x274c43245c38f16 0x239436045c79396))) (q (q (w 0x245c3d445e38d4a 0x17e6125852a8bd7 0x18160b88ad90afd 0x8d40b28a4f0e96) (w 0x30c143820d033a 0x1812306c0c30e36 0x6740b2860d0e9e 0x8fc061871b041a)) (q (w 0x2ea143c1f5050e 0xcac1a440bb8006 0x296446546058696 0x2a8432c460d832a) (w 0xe0c1df464180d2 0xad615a86ac8ca7 0x100232cc3d90879 0xe4c44a467d8726))))) (q (q (q (q (w 0x1a5603e88568d1f 0x2b1236bc7ad0ffd 0x15244b046e381a2 0x6460fe81908e37) (w 0x142183c547060d 0x104443640518a96 0x151e09c87728823 0x1b5a1b7c45b06dd)) (q (w 0x15142b0445b8006 0x27e14a809e8a8b 0x162a08cc2950231 0x58c2ce4561808a) (w 0x10a62a784288b17 0xa32235c54d08d5 0x144c028454d808a 0xdfe2a4837e80a3))) (q (q (w 0x4ea0d3c0d5034d 0x1ddc097413b8a96 0xd1a2a4c06903f2 0x10122a7c76f1352) (w 0x3c408f426d84da 0x76426f440587f2 0x2784263821109ca 0x42c025812283b3)) (q (w 0x78c08e410b821e 0x84659686ac83c7 0x43a1bec10106f9 0x764474410f809e) (w 0x16762b2812e83b3 0x1b5e4f188630f71 0x1aca390c913025d 0x102c3884729952e)))) (q (q (q (w 0x1dbe03c870c8e6f 0x11408147738d7a 0x1dde06780ae8207 0x1c02085c10b0239) (w 0xadc1df47378e6e 0x1e2e0fc865a8ef3 0x9ca3d2c30f13e9 0x9ce21e844106a2)) (q (w 0x1ee6337823f0d7d 0x1ef2058c2db0161 0x11e446e47bd864e 0x35412583cd0796) (w 0x1f1e4df82be88f3 0x88e076822301cd 0xe423e5c2670d25 0x704408439187be))) (q (q (w 0x1f3e05383a08f9b 0x218c333813f0da5 0x1b843a586f9008a 0x1af409c86a08fa3) (w 0x1afc1ef866e8fb3 0x1e6c21a85868fbf 0x1e6e1128a1a886b 0xa2c21f80b10879)) (q (w 0x15c42d085f1051a 0x2c613385770ee2 0x6660d0819908e1 0x68634c85470d65) (w 0x1612145c3d90f29 0x172c19f4471808a 0x2b6c0d681fe8fc7 0xda41b388628fd7)))))) (q (q (q (q (q (w 0x199c09f86bc8fe3 0x1fee281864a8fef 0x1c523ffc13d027e 0x4041fc48078186) (w 0x1b4a409c38b1017 0x272410c1f900d2 0x296c38b482983e6 0x116622f84590e4e)) (q (w 0x1c5e33380690d79 0x20be3bd879514a5 0x1af4418c1410e79 0x1e3e593878e90db) (w 0x1222438c8210b09 0x92c0688233000a 0x149c1da82ac8913 0x181452280eb138e))) (q (q (w 0x8c12580d10c1a 0x7c015818f0326 0x9a43c7401f8912 0x2ae411640eb81e2) (w 0x1b8419282150d7a 0x63e34286f90e96 0x161404e85650b56 0x12260088045062a)) (q (w 0x1af420c822d0d09 0x1e3e55c88828c0b 0xac2dec5bd0465 0x1143ca834d0692) (w 0x1e541a68837000a 0x8c2de4875808a 0x142bd88750042 0x2b444414023803e)))) (q (q (q (w 0x63c31e45bd864a 0x27b20c7c5850b56 0x1a2437e88831572 0x8c3a986e90d82) (w 0x63c132821304d2 0xbc00884890e7a 0x11418a8565003e 0x8c11a84888047)) (q (w 0x1af2011c01f005e 0x1be43a586e10b7a 0x123c4ce44898d0a 0x1bf43c782148b7b) (w 0x1d4c37486c10d12 0x1224036871b04c6 0x4dc04e81f703ea 0x7c0178011046a))) (q (q (w 0x16142d583150aca 0x1a12244c333008a 0x1e3635e873d0f1a 0x1fdc11a80c30d51) (w 0x149c4ba86bd0d0a 0x114002802f10aa 0x1f42de886300ca 0x114c16688410f32)) (q (w 0x21040108933118e 0xb3646382cd08a6 0x231c0018b21136d 0x15ec20c878c8f1f) (w 0x984430478d8d7a 0x106440c85490fde 0x1fdc39786bd0cce 0x11a40228369021a))))) (q (q (q (q (w 0x16f4166899d08c6 0x142c3c6802e821b 0x1141a6810d003e 0x4362de82cd0f1e) (w 0x18141c580c309ed 0x15ec39786bd0d0a 0xb343c7802f003e 0x43608684430b7a)) (q (w 0x1a243608b1f1105 0x9a442f818e859b 0x11418a85650022 0x13de199806c831f) (w 0xb3427b85790885 0x43418a8565031e 0x2af400f802f148a 0x4fc147418f84e2))) (q (q (w 0x205c35b8661046a 0x16f63f88442859b 0x1b04302c0690cd5 0x9442cb87ab03da) (w 0x100414680eb0b0a 0x12941d88135130e 0xb341568579088e 0x43456185bd008a)) (q (w 0xd843078271031e 0x217c02281090886 0x2c9c0d5876281d7 0x8441b41098eba) (w 0x16ac26a8474831f 0x424104858502fe 0x7c2858005008a 0x22f418682ef0db6)))) (q (q (q (w 0x8cc27b80eb021a 0x264c24d860d031e 0x43445e830d09ee 0x3ac00f850b0912) (w 0x1b0440386888213 0x2064395417f8e66 0x142c244428d8d72 0x1792166c0eb003e)) (q (w 0x85c10185591572 0x14cc11985b108be 0x1dac3b6860d06fe 0x1394242849b0976) (w 0x7cc0fb81f509ce 0x18f409b86330c06 0x9a414687450a86 0xb340c784f702fe))) (q (q (w 0xbc00f850b0212 0x3ac08680450022 0x1b5432e410984e2 0xf6c36a864a821b) (w 0x11408681030882 0xbc084836b069a 0x3ac138801f0a16 0x192c13482f08207)) (q (w 0x43601783db162e 0x1d0442482690c79 0x114199805f021a 0x1364292410d86d6) (w 0x9843a081d10a82 0x1e54424863d0f56 0x142c0818235021a 0x4241a68271003e)))))))) (q (q (q (q (q (q (q (w 0x265a081c0eb008a 0x9c401141098b56 0x142a011c10301d6 0x7e0758023003e) (w 0x39a011c2431511 0x184046879d016e 0x3ac4b9800681d7 0xb40a380830046)) (q (w 0x34409a87b100fa 0xb0c01982ec81d7 0x3ae075850a8067 0x40e29e889304f5) (w 0xc34432804f11e1 0x4de52c83cc821b 0x51a0bfcabd028d 0xafc0a3836914e2))) (q (q (w 0x85e09c861883a3 0x276a13dc4c9096d 0xfca161ca5d12f2 0x17cc34f42cd8bbe) (w 0xbc61928ad085db 0x2721b0c4bd1631 0xf9a04ec1f70476 0x52e0a5823f07d2)) (q (w 0x3ec3c8809b07f1 0x14321bfc77b091a 0xaea0d9c7eb0366 0x139a15dc38d018a) (w 0x123c0ed438d83b6 0x23fc1f143db83c2 0x8fc1ef846a87cf 0xfa6080813287bf)))) (q (q (q (w 0x226a0f2c1e504f9 0x10041c1840305de 0x12260a9864a88eb 0x19c409a88710cdd) (w 0x1222252c67f0cea 0xb2421a44b783f2 0x1294223443586ce 0x110c1bc864b008a)) (q (w 0x10243ee44a58d0a 0x1ac3874407880e 0x1f9c359406b8cd2 0x152c22044098d7e) (w 0x13661b3834689ab 0x1dea1f4c07907d1 0x1f6431e45258b3a 0x13b22a5c0450f4e))) (q (q (w 0x1d142f286010c66 0x1e429244ed808a 0x20643804525808a 0x75426045798e22) (w 0x193c09e864a8b0b 0x52409f866e8b3b 0x13ec3db41498b3a 0xfe22cec0450716)) (q (w 0xaea17bc0ff05ee 0xc3c59142bb81f6 0x177e51b86be8b7b 0xa22147c045051d) (w 0x1142204289808a 0x10f6022843c8883 0x147a28ec0450a39 0x11428c451f808a))))) (q (q (q (q (w 0x146e022851a8a33 0x10fa299c0450a65 0x11429a443f808a 0x15fe022857e8a6b) (w 0x1b7a300c0450d51 0x1143a2460d808a 0x186602287748c1f 0x190a245c0450915)) (q (w 0x1142a1463d808a 0x190e02286468a87 0x2602192c0450649 0x1142c94647808a) (w 0x198602287948b27 0x1eda338c0450f2d 0x1143c9467f808a 0x179602285e48d53))) (q (q (w 0x200a35bc04514dd 0x1140d546db808a 0x1b7e022880c8357 0x28aa1ddc0450775) (w 0x1141914745808a 0x1dd602289e48647 0x20421fbc04507ed 0x11440a477b808a)) (q (w 0x165602285948f1b 0x3da3c7c0451071 0x11441640f7808a 0x1e4e022884e8f23) (w 0x1c5236ac0450da9 0x1140544715808a 0x1b4e02286d28153 0x2823cac045125d)))) (q (q (q (w 0x1142a340a1808a 0x10602280408a8f 0xeb2361c0450d85 0x1141b143ad808a) (w 0x1966022865886c7 0x2e229bc0450a6d 0x11429040b9808a 0xaae02282aa8a43)) (q (w 0x9b22a4c0450a91 0x114390426d808a 0x1e5e022892a8e43 0x9ca2f5c0450bd5) (w 0x1140d04273808a 0x2c602280b08343 0x2723dbc0451051 0x114438409d808a))) (q (q (w 0x1f3602287cc8fd7 0x20820a5c0450295 0x11417847ef808a 0x1fc6022882e85e3) (w 0xa2a1bfc04506fd 0x1144ab428b808a 0x200e0a7811a808b 0x92c0d384790a55)) (q (w 0x14f42678a4888f3 0x2ac2267c1830a7e 0x1cc2403c54308a2 0x28a2406c72507b2) (w 0x204635c86bb0fca 0x81456f82190555 0x4ca10cc4710ace 0x1ef4299481580ee)))))) (q (q (q (q (q (w 0x18f23dec4fb104e 0x20864d588178baa 0x3fc09780431261 0x183416b84070aa2) (w 0x208406280c70fce 0x3fe18a848d0aca 0x11120efc1df04f9 0x113213ec0b7103a)) (q (w 0x9f40734087810e 0x14ac11a83f484fb 0x99c0da444d83e6 0xe1c1d7867e9053) (w 0x20b60788720875f 0x9241228a6d1601 0xf741b742459412 0xdbe43988fc8493))) (q (q (w 0x98413485410ea9 0x23b2233c46508ce 0x7cc0fc84e906f2 0x118c0c0817d0306) (w 0x150a274c74d08ca 0x13a41cd45418b92 0x164a233cabd08ce 0x70404189ef00f2)) (q (w 0xdac3838a510e92 0x137c52581f303fe 0x119c232846308c2 0x6040be86eb04d2) (w 0x20e3a687d70306 0x193c2a181f910f1 0x1f520bec0651422 0x1ec403d818186be)))) (q (q (q (w 0x14bc23e84708307 0x53402980650726 0x16920ffc0830c9e 0x7fc32780a1046a) (w 0x17a405e83c714ce 0x8405380510d7e 0x7bc0c482408143 0xe6c0e685630426)) (q (w 0x5f406e85430daa 0x1ae402880a101b6 0x8435386b500ca 0x193c0a680a703f2) (w 0x299420183a08143 0x8405385e900a6 0x8bc5958526829b 0x299c0a586bf021a))) (q (q (w 0x14c2c3834d0c9e 0x284010814d0bd2 0x25f435e410d814e 0x5f4086845282fb) (w 0xd34533814b0d7e 0x5342f480530b0e 0x29c32780a10042 0x1b8c00f87de8143)) (q (w 0x140c484410d8bd2 0x175434583c1021a 0x2f40fc863d028a 0x193c35780a70706) (w 0x268c3d6414b85a2 0x18f42ea83c5055e 0xe020a6c6af0706 0xe7404182a7101e))))) (q (q (q (q (w 0xf141578349014e 0x534050863d0baa 0x1acc02886bf0496 0x3443578383017a) (w 0xf020a5c14b0dc6 0x52c484810d102e 0x1abc0538383017a 0xf0431f851e8297)) (q (w 0x267435f87b9090a 0x242406d810d003e 0x1abc0538383017a 0xd9c35e410d8296) (w 0x17541e282af08b6 0x1abc08686e30c7a 0x2820a5c0bd0706 0xf14157834b1422))) (q (q (w 0x1f3c187863d0baa 0xe0c05e814b0d66 0x43437186af014e 0x1034166843e821b) (w 0x15c1a6811b0d16 0xd2c1a482ef009a 0xf1c1c180a102ba 0x1acc05382710bd2)) (q (w 0xecc06a80cb0a16 0x52e08683930d62 0xf1c0a5836b0f59 0x29c08682710bd2) (w 0xc3c1cf414b8d7a 0x29c13885e90296 0x2841a5414d821a 0xf1c0a680cb0d66)))) (q (q (q (w 0x1e741a240a1821a 0x52c0a680a100f6 0x43413883c70bd2 0x15fa050c083014e) (w 0x19403d8673027a 0x9c405380bd0696 0x26bc3d8410d81aa 0x2f42bf8083026a)) (q (w 0x52e03280a1021a 0x19405080bd0afd 0x4d408d82be829b 0x4340278049029a) (w 0x1fc0a583b30142 0x126050810d04e2 0xd2a086c0690afd 0x4042f040498092))) (q (q (w 0x79c11b828e8297 0xd8c03a85a10376 0x15fc307809d06fe 0xc4432d866508a2) (w 0x192c0078663061e 0x434177865f0caa 0x10cc51685c6821b 0x3540248149021a)) (q (w 0x2f405380a104e2 0x52e0a5877c821b 0x12413887fd0219 0x171c054873c821b) (w 0xda41b582310b4a 0x8bc13880a70692 0x124187810d00f6 0x1e74557857e80f7))))))) (q (q (q (q (q (q (w 0x4f40a586cf0726 0xbbc086807b0ce6 0x2f413880d50092 0x20c05080a70706) (w 0x19041b48a348093 0x15fc31e85d50782 0x36c00f818f005e 0x2840538383017a)) (q (w 0x1274294407b8092 0xdac1b286cb0762 0xd241e083690f3a 0x1fac03285d5001e) (w 0x5cc1c1857f0c7a 0x5d42cf815f0b82 0x34426d808302ee 0x28405380bd00f6))) (q (q (w 0x2104229407b8092 0x5bc1d080210906 0x124053807b0906 0x54c0a44021804e) (w 0x3a013c50b072a 0x34410b87d511d6 0x840a0813f004e 0xd2a010c0a1014e)) (q (w 0xc18784470306 0x15c08d407b826a 0x1ec1d0404d809a 0x29c02483a080af) (w 0x2f447c832e80f7 0x1ec18780a100ae 0x8602480a70042 0x4b2024c24d0629)))) (q (q (q (w 0x15e18780bd11f2 0x1e7c02b87a503a1 0x2f401783c50bb2 0xf1c15780a10706) (w 0x53c45c40578042 0x29c02b83a080f7 0x1f1202bc021078e 0x15c15783830092)) (q (w 0x29c01083c70052 0x2c0c3b44021817a 0x4d402681468053 0x15e2cb8470809b) (w 0xa2050c49b0a55 0x36e28d851f09f6 0x229a086c0830559 0x20c006412d8106))) (q (q (w 0x2e041800a801b 0x2622003c083000d 0x20c265414b8106 0x576041881c829b) (w 0x20f20afc0831271 0x20c2e741758106 0x5f604181b882ef 0x1e720c1c0831449)) (q (w 0x20c24b41898106 0x6e60418a5c831f 0x7620ddc0830a9d 0x20c16141cd8106) (w 0x7fe04189b083b3 0x9f2109c083168d 0x7041b140838106 0x8be14b8293042f))))) (q (q (q (q (w 0x8c640080210f09 0x98432242418dde 0x9f62a08506849b 0xa3e14a82931015) (w 0x9f6149829104f9 0x180c2a142938dda 0x1bcc1598674855b 0x4fc0a0813d0caa)) (q (w 0xb3655186fc8587 0xf521a2c2671675 0xa3e355828f0fd2 0x28bc32a836b0df1) (w 0xd7e355806500d2 0x15941af88f9025d 0x1bcc355814111b2 0xa4c14786f1061a))) (q (q (w 0xa44024428f8d56 0x8bc37b4293852a 0x9f4355422f851e 0x1a440a9865484fb) (w 0xa3e11788290daa 0x37c37d89750ce9 0x13e41df828f0a2a 0xa4c18a867f0bae)) (q (w 0x90414a82970522 0x1aaa06fc27d0dda 0x112a06fc0df0586 0x12ec24087bb059a) (w 0xd9c42384df03e6 0x1dac24286f9045e 0x18f430585ab0c5a 0x37c37a83d508e2)))) (q (q (q (w 0x37c13e86ec81bf 0x8be061860081bf 0x90606f80bf14c1 0x8b633b822d0dfd) (w 0x43213ec87d0a99 0x18c4086428f8726 0xa4e0ae84428523 0xf0214ac36b1389)) (q (w 0x35c1e74297813e 0x7540fb822681af 0x50e0a186c28587 0xfc07d801711e5) (w 0x15fc197804907ae 0x3ee06f838b1042 0x121c23782d90a31 0xfc3d085ae859b))) (q (q (w 0x223c35b83f307f2 0x37c1c583dd07a6 0xfe412785da85b3 0x37c44783ed067e) (w 0x59c56486d8849f 0xf6426a416782c2 0x6b44818a7686bf 0xd961d2887a835b)) (q (w 0x22d20e6c9030399 0x150445d438181be 0x13d40d780e8873b 0x2a920d7c0b302a2) (w 0x1f6413a812f0ad2 0x13021d0c7670d7a 0xe8408a81d30652 0x1f6c2b882750dc2)))))) (q (q (q (q (q (w 0x1d9c44b819d0aee 0x1dc42d085610d42 0xe840ea86bd025e 0x4bc3b885a10ac2) (w 0x1e9c0da41158d7a 0x9d60f388e483a7 0xc542a5877b0aca 0x1f643d386a10d7a)) (q (w 0xe8608280f10653 0x72c0ce835511c9 0x74c2a58565040a 0xc5419785e50ef6) (w 0x1a8435e874b0dc2 0x72e06f87d90f4e 0x74e05c83350cc1 0x1a14061857f0af6))) (q (q (w 0xcd639e81410e3e 0x2b41aac3a10801 0x72e4f481ca874b 0x1d7c02bc0570f5d) (w 0x1c5c1d0886311e2 0x4bc0638ab88767 0x235c39e81410262 0x1b8404986bd0396)) (q (w 0xf1e06f83150aca 0x158c41a86130dbd 0x8521e7c0df0a86 0x8d41fa81e9078e) (w 0x5041e781870466 0x1af40e588d70e7a 0x29c3a586e10126 0x6241cc871f015a)))) (q (q (q (w 0x86457d83970766 0xe8447883830ebe 0x4f43ba40a786aa 0x1d7a0f4c6850186) (w 0x7a438643b388a2 0x7a635e80a70e3e 0x1f4408d80870105 0x72c23880b302a2)) (q (w 0x24c0f480cd0ee6 0x20e35e80a70742 0x21e35e83350e19 0x2a740f989770771) (w 0x1f44369814f006e 0x2400280810ee6 0x33435e874b0dc2 0x18c401408181be))) (q (q (w 0x20408687730fa2 0x72c05980af072e 0x21c066814108e2 0xe8404980830e7a) (w 0x2061d286bd014e 0x206040839906a9 0x1b84041c0df0fd5 0x54c33386bd0e96)) (q (w 0x1a1454f87f6814f 0x29e35e80a7027a 0x6bc01c82e90895 0x1e9c2a4403989ea) (w 0x20405389f30fb2 0x30c34282b30cce 0x1af44f9832f0d7a 0x54605387d90102))))) (q (q (q (q (w 0x54438f87c90525 0x6bc05380e2835f 0x1c341a687f481c7 0x235415781ff0886) (w 0x6bc33380e3079a 0x1f640a8871f01b2 0x1af405389f30012 0x50440c40098102)) (q (w 0x36606f8648814f 0x2071c0df0aad 0x37c2ad400181be 0x6be06f855c82a3) (w 0x24820f4c0df10a5 0x37c3ee41ff81be 0xba606f85b68527 0x154214fc0df053d))) (q (q (w 0x37c2aa433581be 0xe8606f892486ab 0x3821d2c0df0c8d 0x37c4e740e181be) (w 0xf1e06f88ae8773 0x2a421f6c0df1551 0x37c56c43f381be 0x116e06f8ab88867)) (q (w 0xc8a20ac0df0829 0x37c09d432381be 0xf8e06f83e28277 0x102230c0df0b15) (w 0x37c1f5404181be 0xe1606f838487d7 0x2c2139c0df04e5 0x37c3f740b181be)))) (q (q (q (w 0xbc606f82f088c7 0xf9a203c0df080d 0x37c3de43e781be 0x37e06f80fe88cb) (w 0x8ca07fc5a7028d 0x28c40bd81b10412 0x1a6c346808288cf 0x9540f6447d8c9a)) (q (w 0x165c09782558a9a 0xc5423885650b56 0x1ec408484708903 0x21ac107830f09b2) (w 0x194c2de4487861e 0x13640178029055e 0x1942e3848313b6 0x1b7c3d786a5030e))) (q (q (w 0x165c24381f9028a 0x70418a84710bae 0x2bc43b04029861e 0x17dc22083d90e3a) (w 0xd3401789970b52 0xd1c43282ff0e76 0xa43b1886b09b2 0xa61878453041e)) (q (w 0x199413488f90f99 0xc3c10780290cd6 0xedc05d84028053 0x1ffc15f4145861e) (w 0x21aa220c7b105ff 0x18c40ba4487861e 0xa40a2802f068e 0x1aca014c487061e))))))))) (q (q (q (q (q (q (q (q (w 0x1b020a2c65d0a92 0x1932243c66b0a92 0x1e8c34544978f46 0x51424384970a92) (w 0xafc26c834d0976 0x13c4338637100a 0x12f420180f1020e 0xa6187820f0052)) (q (w 0x1af407885490ccd 0x3c40148328890f 0x125e079877a8053 0xa63d280290fc1) (w 0x62429f8261090d 0x5fc43381bb02ea 0xa418783fd0726 0x6ee3f0804f020e))) (q (q (w 0x5140768a330cc1 0x136407f82eb02b6 0xd8426984dd041e 0x287c110823308f6) (w 0x40c130817b0436 0x3c400185390a7a 0xec4017897f020e 0x8405d834b126e)) (q (w 0xc3c0dd802907fa 0x219c1a687e1009e 0x2acc25c40298fc2 0x26ec014816f0052) (w 0xf5c1e881fe8177 0x1724354862b0f42 0x3fe30785f10a86 0x2ba0adc3350525)))) (q (q (q (w 0xab450340af8406 0xb5c190809e82f7 0x6ee0e9857e813f 0x266a0e9c9e90651) (w 0x8141dc420f85f2 0xee2156c0990527 0x1e5c36d809704c6 0x2a7c34242ad855a)) (q (w 0x1fdc0a0813d0e7a 0x17ba175c6bd0fb2 0x3a407680b3005a 0xcd42ac42f9829e) (w 0xca618680ba861f 0x50436043d1956a 0x18413c812288f7 0xa7c2e883588247))) (q (q (w 0xadc3f18314853f 0x121e29f85b086b3 0x10c1c483e502b5 0x17cc21e843f0636) (w 0x12342fb812f11a6 0x133a0adc40d0aca 0x126c53b438984ee 0xcec18e86a8881b)) (q (w 0x10f618a85cb069e 0x101a0fec1fd066d 0xd542b64337866a 0x12760c989c88937) (w 0x88e069802d0445 0x3225cc45f0ab1 0x1302091c0b30246 0x40427641cf839e))))) (q (q (q (q (w 0x15e02b873a897b 0x43400382c71055 0x232030c06300c2 0x9609a802d004a) (w 0x4d4012844b0f61 0x236225850a804b 0x232012c135004a 0x2dc030408d826a)) (q (w 0xb411180ed01ce 0x23406984450f62 0x51a012c135004a 0x9609a80250896) (w 0x1ec2030c3570e71 0xe52046c135088e 0x234016850b02a6 0x2dc0c182ea811b))) (q (q (w 0x142c04680d301ce 0x4d43d88025028e 0x4141ff4025957a 0x27d40c0408d8732) (w 0x2360a38025011a 0x1d02069c963028d 0x354076422388f6 0x2c01b808b0352)) (q (w 0x2d405b8531021a 0x13408380530616 0x34c111818100b6 0x51c2858025026a) (w 0x77a026c08d0f62 0x16c03d811f016a 0x29d408680370116 0x4d402d80530616)))) (q (q (q (w 0x14b43d881470a16 0x47410d81e280a7 0x60405983990eee 0x142c012813500a6) (w 0x602029c52d028e 0x1340298107020a 0x2af40128147011a 0x14e15982be809b)) (q (w 0xe7a045c7f31175 0x236153833106b6 0x1f2405b807b0301 0x9409a808d021a) (w 0x23628587b1028e 0x16d431a839d0b61 0xe7c153837b1166 0x14b4134808d0156))) (q (q (w 0xabc10e804d069a 0x2af4170802505a6 0xa9c428837a811b 0x84a069c39f147e) (w 0x2a08fc4f50156 0x1014005c27904ee 0x280c17a85c50fd2 0x60402d80d305aa)) (q (w 0x25cc0468223023e 0x51c1a681350706 0x87402683410f62 0x3541708025055e) (w 0x3541e58abd0a16 0x142c48c8abd0a16 0xdac436408d957a 0xafa069c08d0f62)))))) (q (q (q (q (q (w 0x34c1b481490a06 0x34e538808d811a 0x295208fc55f05d1 0x23541e5810d0156) (w 0x23a055c0cf0166 0x42c03d81df021e 0x1334055405b80b6 0x1ee05980cf026a)) (q (w 0x4d403d80390f61 0xe60bf80cf004a 0x42c110800b00b5 0xf2c1cf80b701d2) (w 0x13409a80d512e6 0x6043d88147011a 0x9c012803901a6 0x9c28187c68017))) (q (q (w 0x10bc1e64025826a 0x9a420584ec804f 0x97407e86ba8073 0x10dc16a404d837e) (w 0x38c2df830080b7 0x1984442879080f7 0x5400b8670811b 0x23e14c82fc802b)) (q (w 0xdda055c19d03d5 0xcd2067c8d901be 0xc8414b40d3838a 0x175c16b8017007e) (w 0x2e4197857f0c1a 0x1c9c3f88725062a 0x27a06ac8210d9a 0x183433087050d8a)))) (q (q (q (w 0x15fc01f80170376 0xc542eb83c1065e 0xeb42eb87030786 0x6ec39c4017862a) (w 0x101a00bc0170e12 0x26b416b82290b12 0xc5430686610bae 0x5c53480b8807f)) (q (w 0x27e51e8334802f 0x1c4097804706b1 0x1e841a887790232 0x31c3cf85d50b92) (w 0x18f42a1860d0cc2 0x37e15b83ad08e2 0x17ba085c1010e49 0x1d2c06f410f8102))) (q (q (w 0x18b40b38b3d0eb2 0x1ba4067417f8c7a 0x6ba0d4c3d9060e 0xfdc1c280c5018e) (w 0x37a07dc03f01f6 0x71631e862d02ce 0x101c06280c7013d 0x1d84372838b0776)) (q (w 0xf64406877f0d7e 0x1cba04fc02f07ae 0x195a067c6e1019e 0x5840f841df8106) (w 0x44c10a416182c6 0x7ae13487cc82c7 0x50a10dc7450e9d 0x13ac26b4143847e))))) (q (q (q (q (w 0x98413b82790a9a 0x186c4bc42218c8a 0xf8417442298f7e 0xa9e03c85ea852f) (w 0x167433f8acd0445 0xb540d785ff030a 0xfa41be82f7018e 0xbc2da838b0576)) (q (w 0x1fa423482a70016 0xc542eb856507aa 0x11c42cb807902c2 0xd542c7818c857f) (w 0x141a163c1f70032 0x16cc0a883010036 0x7c60f882570bfa 0x7dc0fa82c7106a))) (q (q (w 0x216412a80fd01f2 0xd04398843d0a4a 0x58415f87270e4a 0x172c2d5859700f2) (w 0xc54238861d0aca 0x95e199846907aa 0xafe09a8acb0881 0x196a169c257054e)) (q (w 0x1e4041878f15ba 0x19ea170c7270d9a 0xbd61c7813d0a06 0x95e12b82d305c2) (w 0x2142169c2f50681 0xbc34983890a1e 0x1b1438280fb0276 0x2f42f5806f0e1e)))) (q (q (q (w 0x2440d6413b865e 0x4ec3818abb1486 0x8442f589e310b6 0x241a09dc4c508d2) (w 0x1e5406289310e32 0x1d43c2802f0716 0x123430e80bd00de 0xc541ea87150bd6)) (q (w 0x95c09d84a30202 0x6b611e83f48277 0x99421981710ae6 0x23343e68207040a) (w 0x1c2c23885eb0ace 0x1c1436282110e1e 0x20241a3421184ae 0x24c438c82ef01f6))) (q (q (w 0x1e1401784590716 0x2f4032806f00d2 0x1c542f587e90c3a 0xb86080846907aa) (w 0x4ec10882f584ae 0x24c417784d885ef 0x217c17b42fd80ca 0x15e209dc13b0422)) (q (w 0x8c4017421184ae 0x4ec17a821085ef 0x40417e85ea85eb 0x10d401783d50fd2) (w 0x4ee09d821105ea 0x1884108c5ab0a99 0x98456384f103e6 0x1eca17ac22909f2))))))) (q (q (q (q (q (q (w 0x2b6c0d98477010a 0x2161b381a30f76 0xd341b586050e41 0x6cc481849085fb) (w 0x7e410841b395b6 0xd7c32d82610bf6 0x6cc1a6836b0c8a 0x111a0d9c7310e4a)) (q (w 0x20d2042c1b3010a 0x120c1a4818700ca 0x16b41a2841e8423 0x634119858f0406) (w 0x8e411e83cf030e 0x232180c1c1046a 0xefc1c383010f6e 0x3140638211055e))) (q (q (w 0xa2c06a8321017a 0xb44392809f0c1a 0x12341b583910cf6 0x1e7c2b3865b0bae) (w 0x11c404183150b2e 0x214229872d0c1e 0x1b342348231005e 0x4ec38087310e4e)) (q (w 0x1462042c52d04ae 0x7cc24289650f12 0x35627d84e509be 0x1e1c4b288a10a31) (w 0x14cc31d86390b56 0x13ec13480d50976 0x1cc4118802f101a 0x196c08485fa81ab)))) (q (q (q (w 0x3541a6836b06be 0x8c401787310e4a 0x1c04042873310be 0xa82042c13b04ae) (w 0x35615a821d0a06 0x42626282290345 0xa0c1fc898f0f5d 0x11c43e6848d0b2e)) (q (w 0x42c08482d5062a 0xdac09a84470cf2 0x110412b80d503a2 0x2c01782d30716) (w 0x3d209dc0850282 0x189c1e385a3081e 0x138c24280db0c52 0x340e484c903f6))) (q (q (w 0xf4c07482350486 0x33425184fb07ba 0x2cc06680e8801b 0xd0c2d1892c81d3) (w 0x174c28e82af0c4e 0x2cc00680e9046a 0x207c09a80a30302 0x2c017838b06d6)) (q (w 0x88c27d850b0322 0x1f3416a400d8b6a 0x1f0c1118269001a 0xb4c09a813b0202) (w 0x95c06a81d10882 0x7ac16a400d810a 0xa9c38640858446 0x3407ac72f01d3))))) (q (q (q (q (w 0x7460a989e28277 0x1bc3c280fb005d 0x11a42f58715017a 0x1d2c07dc1010666) (w 0xbda0f5c73d0dc2 0x340f541fb87b2 0x3439741eb8276 0xdc438b41eb83d6)) (q (w 0x4ec0f585eb03a6 0x4ee006872f001a 0x3609d800d05d5 0xae40f780bd134d) (w 0xa142f282030e52 0x165c0a082350502 0x7c209dc4710f3e 0x172c07e80f9058e))) (q (q (w 0x165c0b0857f062a 0x14940fa81f708e2 0x19a432f81eb887a 0x12040fc865d0cae) (w 0x11a41ea861d13c6 0x7be00684a307de 0x7c61a78417087d 0x8dc2af83e304e5)) (q (w 0x15cc2ca420383e2 0x8de11d8237031a 0x17dc0f883e704e5 0x163c11b871b0b52) (w 0x304120835502a2 0x8144a3423784d2 0x1c6c11b85990a02 0x12043b481f703ea)))) (q (q (q (w 0x1a8c110877500f2 0x3c407980fd01f2 0x1b94387873f0a4a 0x11c42d584690e9e) (w 0x1dea110c3d50c3a 0x3c4097823b83ce 0xec413084010736 0x216c08688510a7e)) (q (w 0x11c43cf894b098a 0x1c443a981ea8483 0x14cc20b84c083d7 0x9a427d81130c6a) (w 0x9540fb81f503d6 0x11c42cb85ab02c2 0x1eaa0f5c60f0c66 0x1b14388845b02c6))) (q (q (w 0x58e03c80750e0a 0x44c31a842d0a65 0x7d43a0826909f6 0x58412a81eb03ee) (w 0x11c42cb85ab02c6 0x1eaa0f5c60f0c66 0x4bc38882690476 0x88412081eb0a4a)) (q (w 0x11c41ea879f0c3a 0x341f7846903de 0x20c33441ef8946 0x8ee3a786e50443) (w 0x14941ea861d03d5 0x90603c848083d7 0x6142b984ff0cfd 0x4407081510bfe)))))) (q (q (q (q (q (w 0x100450583830bde 0x3c407e80f913d2 0x1d2c37084a308d2 0x3412085250102) (w 0x1c340f7876503de 0x7c41c2418583de 0xcbc03b85f101c2 0x6ee2bf81bb0c1e)) (q (w 0xc34262818f038d 0xdac1e8418f8052 0x152407888f0838f 0x1da413481c70cd2) (w 0x12142fa41ef831e 0xf4405d834d133a 0xbf2120c4fb061a 0xc3420183d101e2))) (q (q (w 0xbc1ec8241031e 0xdac0a242578462 0x9a420183d101e2 0x7bc0c782570e82) (w 0x5160c2800d061a 0x7be032834d1059 0x8aa12bc1450ec9 0x43c2018ab503de)) (q (w 0xbc1ec8029061a 0x6140a282570462 0x5160a2873d001a 0x1dd20c2c63102bd) (w 0x11cc363812d1222 0xc241898b3f12be 0xb14221412d830a 0x282c0e9414d829a)))) (q (q (q (w 0x5364af814d02da 0x5320b6c5250e21 0x4b44dd83fd0726 0x12820a6c00d028a) (w 0x257c57f816f02d2 0x4b40a68313167e 0x2c2a096c00d028a 0x1c3c11d87750566)) (q (w 0x9a42a4414d805e 0x149442886570e22 0x110c07883b106f2 0x5be201893707fa) (w 0x1e418a85cb02ad 0x19dc11f822e82af 0x7e42a386930a06 0x61652183790cae))) (q (q (w 0x5bc17781570886 0x34096802f029a 0x1494386414d828a 0x340a6840301e2) (w 0x53c1a6844482af 0x172c35086850676 0xc5407980c310c6 0x1e429287750902)) (q (w 0x534096802f028a 0x534386815705de 0x536159864c825b 0xf44559885f08cd) (w 0x64c4ce87990042 0x514096830d0176 0x9a4413412d801a 0xf041e98380828b))))) (q (q (q (q (w 0x3e420083830092 0x159415c80f101fa 0x9220abc3150bae 0x1b9c144851b040a) (w 0x49409d825b03ae 0x18d4299832702ae 0x424111826909f6 0x168431386330ace)) (q (w 0x11a40c8860f08e2 0x16d4285802f001a 0x1b4400587b1028e 0x4b410e81410e6a) (w 0x4ee09681410e7a 0x24dc010802d07f5 0x4ec18687990176 0x142c0058135001a))) (q (q (w 0x4b205dc12d0f62 0x1a1209dc0bb05fe 0x4b405d82bf027a 0x2ee05d813b0566) (w 0x183c21d86330645 0xa6414e841709f6 0x1c4403c85e2825b 0x15942b388230c6a)) (q (w 0x19fa09dc31508e2 0xf44e083350972 0x64c0b481f703ea 0x31c119839b0e32) (w 0x98430f80bd018a 0x1e4c105879b043e 0xbc081853d0c7a 0x341c983970762)))) (q (q (q (w 0x243c08641038706 0x252c44a8103129e 0x40e05d8453001a 0x20d40abc161058d) (w 0x149403c80fd01f2 0x165c2348b1303d6 0x3cc3e6416f88e2 0x1e4c0b7873b0d32)) (q (w 0x4ec1cd85671046 0xfbc081880508e2 0x1d4209dc0bb001a 0x4340dc80070726) (w 0x243c4a740078712 0x1efc44a80070546 0xa3a003c4531296 0x5be083840105ca))) (q (q (w 0x1c6a0dcc0190935 0x7be2d085f10406 0x1dd441a82370371 0x149407e80f900f2) (w 0x1c3c39f87610ed2 0x165c234874f0dca 0x1eba0dcc3b708e2 0x20d407e80f902ae)) (q (w 0x7ac29280790eea 0x55e238859708d2 0xf3c0f5c0190afd 0x854103816308b6) (w 0x1eac08987b50ef6 0x1c2c38881c104d2 0x16840ab87050d8a 0xfbc0dc81578c1e)))))))) (q (q (q (q (q (q (w 0x114c456813b000e 0x9ca0dcc0bb001a 0x4ac0f4821f870a 0x14940dd81f101fa) (w 0x1b94387873f0ed2 0x159430785f10e9e 0x6e40178157062a 0x114c456800707de)) (q (w 0x4ee00680bb0276 0x3e43af82c71069 0x1dd4240816101fa 0x165c23480790a4a) (w 0x4ec05d870d08e2 0x55e0ea83c68277 0x160c06d41b98826 0x15c41a8285030e))) (q (q (w 0x114c456800700f2 0x165c30786270282 0x50439e800b08e2 0x16d40a382d5043a) (w 0x4ee05d800d0276 0x109c17483e104e5 0x21f43e6422b83e2 0x100425680f10976)) (q (w 0x4344dd839705de 0x8be1b582110582 0x25fc55f84630cd2 0x165c3b086e50e9e) (w 0x231c31280d708e2 0x166211dc02908a6 0x1b6c0fa8205050e 0x9a43d5871b033a)))) (q (q (q (w 0x175c305823b0ed2 0x183c18a83d50b42 0x189404980d7005e 0x340148453118e) (w 0x15fa11dc0bb0ec2 0x16440c64249818e 0x95e03a843307e6 0xa44e580d702d1)) (q (w 0x95c1cd40d7918e 0x92419a41698902 0x15cc10a804d0866 0x18bc049816904fe) (w 0x159c2cb84690dba 0x8f422988c708e2 0xbbc158404d8472 0xe0c1c383fd0602))) (q (q (w 0x2e41df80bd018e 0x13410882af12b6 0xfbc234852d08d6 0x159c2cb802908a6) (w 0x182c18a85d708e2 0xb740ab404d87aa 0x1eac20985190a66 0x189c3b1826909f6)) (q (w 0x55e190860f0c66 0x8e40b4858d079d 0x7fa0b4c1c1047a 0x1c6c36180db05ba) (w 0x1ed437440db8642 0xe1c06d816902ca 0x256c05c83bf018e 0x55c10881c1055e))))) (q (q (q (q (w 0x86c1a68321009a 0x11a41ec828b0cb2 0x11c42cb85ab07de 0x175c30786270be2) (w 0x35c017823b062a 0x3405d84530276 0x118c117865c809b 0x35c2cb897f0382)) (q (w 0x231c3ea87350da2 0xa6c24540b98052 0x36430480f3083a 0x5c42c080410b72) (w 0x9b4299823d064e 0x13ec38d81130c6a 0x24c05c874104d2 0x1cec36887350faa))) (q (q (w 0x231c06b802f009a 0xa422983ef08d2 0x189c23885ab001a 0xf54305860f0c66) (w 0x13605d813b0476 0x3401488c7021d 0x2ec229813b009a 0x1b6c1cb80ae809b)) (q (w 0xb041308063021a 0x165c108811d0236 0x4d422980cd08e2 0x41428580b305aa) (w 0x1ec41b5881f0302 0x34031c1470052 0x1cf402680bb0276 0x1e5a026c04d0282)))) (q (q (q (w 0xff407882ef09de 0x2be1c181c10802 0x2e619780f10a6d 0x15cc0a880c10ee9) (w 0x1a1c3b483250f56 0x3e43518503000e 0x1c3c29280f301fa 0x183c2d0874f0dca)) (q (w 0x40a06bc453115a 0x114c456800d000e 0xdb434740078176 0x61206cc44302be) (w 0x290c2bf83bd067a 0xc542e58443069a 0x140c07986a481b7 0x13ec34b86890a4a))) (q (q (w 0x36c3c88519047e 0x2314242860f0c4e 0x1c15280d9005e 0x2ec026845301ae) (w 0x7443c94007801a 0x35e18a85650262 0x1c640ae870503bd 0xabc1c18393073a)) (q (w 0x110c1a683cd0796 0x35c05e863d0c3e 0xef41ce870c81b3 0x134221834d01ae) (w 0x278c159867681b7 0x852081c1310eea 0x9540b0811b88b6 0xacc116411d825e)))))) (q (q (q (q (q (w 0x4744f1812b00f2 0x11ac11c8103018e 0xbc1ef80db0436 0x183c31385a101b2) (w 0x11c42cb83150aca 0x3402680070eca 0x4c40b1832e81b3 0xc542b2860f0b42)) (q (w 0x5a400c883481b7 0x1d9c3a5875f0e36 0x1dbc097816101f2 0x1c3b280d901b6) (w 0x11c42d085650b2e 0x2ec234860f062a 0x1c55e804c800f 0x43c026885f000f))) (q (q (w 0x114c463800d0052 0x1cea003c0070176 0x1f32006c72d05da 0x3400cc5250f96) (w 0x2f453c83cb0706 0xc5424685651076 0x1b740ad869e801b 0x136396873b0ec2)) (q (w 0x2ee3928a7d1261 0x116406280190099 0x29e431e861f005e 0x15943e0883b0026) (w 0x1c2a006c00d062a 0xc542b2872d0672 0x98427e82328033 0x28fc4de853d0412)))) (q (q (q (w 0xf2c05480050056 0xdf4381402b879a 0xf2c1c1802b0e4a 0x216405e8315091a) (w 0x73418a85650032 0x1df4406402b88aa 0x5e18a8565002e 0x1bc16b8719066d)) (q (w 0x175c2f589ad0716 0x183431e861f062a 0x37c380404d8cc2 0x27c02686cd0e56) (w 0x116418a848d0aca 0x314063863d0c3e 0x5e003802f002e 0x6400b810b0175))) (q (q (w 0x7340178315091a 0x1c015800708aa 0x1c22a81cd001a 0x5e1338496801b) (w 0x6600384550345 0x1d3c3b082190429 0xc00d8051066a 0x100c17783170a0e)) (q (w 0x3c407e80f90902 0x172c3ba852500f2 0x18f430f8719062a 0x114442688068037) (w 0x6c38587090382 0x22541c1863d0c3e 0x20d40c5811c8037 0x1cd439c87290432))))) (q (q (q (w 0x22541c1801b0e76 0xc542b2860f0b42 0x252c00c84710b2e 0xa42006c007001a) (w 0xdfc230401b90d2 0x17ac00983630952 0xedc1f5402b8e2a 0x11bc04f83e705be)) (q (w 0x5d415786610746 0xbec1a3834b069a 0x18b4305802b05de 0x1940098565091a) (w 0x114431e83d507ee 0x4042f58715062a 0x1b94398875b0ec2 0xba026c0070e9e))) (q (q (w 0xd2c1a682cb0516 0x215c0be8319068e 0x1e2c240406f8006 0x1bc032807d0f52) (w 0x13402883150aca 0x64006852d000e 0x234c193802a809b 0x2a1c32e402b8952)) (q (w 0xac177834706d6 0xf5424680650c16 0x1c9439d83150bd6 0x14b4003804d0a2e) (w 0xd8a015c019001a 0x26c761157e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,16644890655),(4,16107970707),(5,1761313),(6,76473708761176524561055775),(7,657604719695413264),(10,58830784421895),(11,2818826269),(12,1139547061341741087),(13,8892317050057791209674),(14,70427603630808318149271692),(15,16711803015),(16,14161666199),(17,6678442016945168629896),(18,15101190177),(19,8597218684474271907974),(20,14698537099),(21,76473708761176525366362143),(23,1753174),(24,761196308224704647),(25,8560226112736668622983),(28,68725987041306),(29,435805674616520401644369838214),(31,252569994738786168058883457056),(32,17780452833152137192924103201905655826),(34,14020966784797604806688),(36,47834259308566),(38,1117021358502199370),(40,126452830773345),(41,123705528360993),(43,1053965464549851150),(44,136904701452441),(45,128649974784033),(47,139104932995150),(48,126458870415393),(49,72846414748462577769635873),(51,12322888955985366491143),(53,9150512881256066441231),(54,1139547611097325646),(61,262470491963684835303855570950),(64,16107921555),(65,450378656582459409),(66,1135035763990470682),(67,1080987070234214552),(69,1292577078822617119),(70,72844274430684240670031904),(71,12175256455500754657290),(72,16979992749),(74,1139543210903052318),(78,2751725593),(80,136905372401833),(81,1085496716705276043),(82,14698078355),(83,68725987041311),(85,166030081343529),(87,199026302345299),(88,710607809274381343680681451546),(92,8080070268882895757334),(101,15101190174),(103,4868318083307225156602018977284127),(105,14352048798147941646342),(106,113254932422687),(107,1013423168003760150),(109,9298086821195453554710),(111,2089335806503677274189877647507487),(112,1841990941372801030),(113,1787947744971800582),(116,1080977166373748767),(117,123159194951713),(122,1080983771161034783),(123,3579078226249758539805),(125,571990863750796457999012724767),(127,168796671310349376384616913939609449390108),(132,9335169526511544107165),(133,1008926169741123611),(134,14228750536),(135,131956093304966),(137,1441220608355901472),(138,623994321104870119437204930574),(139,66196436616743308373516302),(140,247614305056154502556540813318),(141,30225064172444470680444934),(142,6491118875394148590814662274170886),(143,247613398103517349159771635746),(145,626452067739111748440538898577),(150,37783396452459542013993037),(151,1288047087694594062),(152,1288047087694561294),(153,1288046537603203086),(155,1035946123070857366),(161,175929980854297),(162,208915598876764),(163,15033663521),(164,10201727009),(165,1139547610761756872),(166,1013395688333213712),(168,1823976541990764550),(169,15100780689),(170,1504317179809054734),(176,20267163662),(179,1612415116274950179),(181,569517102945257196904988704902),(182,9298086822844720996378),(183,986406529317183627),(184,14905419600110310195234),(185,92918531571846),(187,76473708761179823500034248),(188,9335169526511208628397),(189,58830852251686),(191,41210936217157394273736472441980715039),(192,1008886590141939745),(193,132505379938449),(196,116562259992721),(198,1324114368224616454),(199,1139543212648259791),(200,1085494515131949201),(202,126455112851590),(204,1612345298024603689),(205,891425031574011810672575840326),(208,8264843959343528419342),(210,136904701657257),(211,1121528264047386777),(212,7140032138838883649944453529206815),(213,58830784905258),(214,66523675041824),(215,1841990940500246534),(217,42041866001037801687426932711216570400),(218,4026990624),(220,309517956961076211292463235121),(221,2535548817783977093975033591881750),(225,138555109056542),(226,4665209254714701540925127302316063),(227,1085496717511090321),(229,16107405330),(230,9335137998015014060238),(231,32947139636544433304174626),(232,123708883836943),(233,1966236),(235,172630640795674),(236,9187564043223227007144),(237,8560329705974331482318),(238,129207784521866),(240,1121528813870252205),(241,9297969749054008279188),(242,9298280541963484111028),(244,1012721393541430119660534218762),(245,175657979733983239),(247,68457777331740951136334510770387943449),(248,12987070831176561827872),(253,1040445321497026649),(254,1085494517749325969),(257,479138343840596640478122039811007288967193),(260,12081062034),(263,1630361895557521419),(264,91282422794594435391340651),(265,626446022704158281875865084041),(266,1747451634491203618),(267,7181451338),(268,7181320245),(269,206724829847640),(270,123159127375905),(271,8276094665860160089352909041008672),(272,74958714018887170330460191),(273,138553498501153),(275,37480722140563735033741346),(276,9335137998564836573341),(277,1010265462141227400649450840096),(280,15503909071),(283,11419119015781869370465331851240404793577619701770),(288,4766938251352618534278550902210592),(290,9187518997882849403052),(294,139104396075069),(295,17377065107396725235215872413134773559489896203139951542550534),(298,11807276320652005695502),(303,60150082093007691224387633314395389986),(310,1711436585663029293),(312,14430101639),(314,10551758310185252413469),(317,1085496716369961130),(318,1441290984817557536),(324,175925887434800),(325,544988887064903712),(326,1035947769452085280),(329,31133529433599216028106762),(330,1085485721588998279),(331,123314898163171308555829320),(335,30226687643574785622474768),(339,50033080926239),(340,9335174030111239102689),(341,7785300018),(342,32342566154354669201317898),(344,199018785882147),(345,15100747921),(348,1288072926217846806),(349,856757880895007686586643243027),(350,12027736546106405347334),(351,132506250911775),(353,4575283464424284102690),(358,113652235457531251960594505),(359,1044962121572728967),(360,123708950913169),(362,128657893703713),(364,3858483556694606079812073033871099106724823046),(368,4888632710486092028988817982881823),(371,1085497266461343889),(373,1966113),(376,53171148181307814053027016863780118534),(378,2821377784381486950687157239937090254979874848),(380,72542338285846139801575562),(386,1058460275534569670),(391,247603725516224686323537100806),(394,428),(402,175925417476121),(404,129207314800774),(407,17594266632214),(410,1751918947952836614),(412,1288079526508888095),(415,1504245711217672206),(416,123159932780577),(418,172626681258013),(426,1769933346462318598),(428,463918595677175822),(431,12987052816778589241376),(432,129207784661199),(433,58830449360938),(434,76171514159228618242900112),(439,76171514199764864320848078),(440,123708950945937),(441,9187564043223025680528),(442,136905372786869),(450,15052993577442018517068),(452,1139543210299138205),(454,72846340961487382107504816),(456,124528251687765581783891993),(461,4026925088),(462,43985767284767),(464,465561775366858299094801085315851365924895),(466,17614339990117884059277381986131656736),(468,112443752373287389384572978),(470,463919145969901590),(471,53882311598165),(473,131957099651171),(476,31133529438102815655477258),(479,1540279456911474758),(482,1540278906820018198),(487,264949393471212300300926050322),(488,129207314809039),(490,416),(493,75264524642109967228846253),(502,14942425704640249831496),(504,8486488680436583743688),(506,3758489632),(509,7859263322892843270280),(516,9150593915260349186078),(518,75264524651106169085329486),(520,9150670557827942711496),(522,15052993577442286829597),(524,131956025319451),(529,563013731606028348),(530,12322888965331752706065),(531,12987052816778052313120),(532,37783396411922744837668895),(533,124829265653040831970082903),(536,10551929466762301792281),(537,1823976542863245327),(542,436892599731879950),(548,123709018054809),(550,136904768364576),(553,1917155),(554,1884387),(555,127558852731078),(556,203424282624101),(557,1751918948825391110),(562,63140865400595676616466453327700787228),(565,1139477232084254752),(566,1139543212648317117),(568,432),(570,111838994743435552346619931),(572,136905305546905),(574,702640708854734876),(576,26390426804238),(579,8707872128966824009758),(580,1013396238021885968),(582,3514715),(585,32947139713105627372126242),(589,25993159608410576154345478),(590,127008761372807),(591,75264524651112766155096154),(594,15100739608),(601,15200680130468276559932),(603,1013396238022090776),(606,563000537063587871),(608,32947139636544433371283490),(609,1639378441399271468),(635,139104932995279),(641,15100780697),(643,1504245711217672223),(645,15033630753),(646,1139547061341356205),(648,138554908500148),(651,1053968771675086944),(656,1008919572671365142),(658,43432857034778),(664,9334831712004035788945),(665,1711436585663037500),(666,1711436585662906428),(669,12618036867212570648598),(673,424),(674,37783396411922746716946464),(678,175925887369248),(681,8486466158039661658246),(684,14315123789751604543522),(687,15089887040847405711394),(690,3514655),(691,3547451),(693,72538648572195291275821096),(697,1819509228529131554),(698,75264524642054434038972448),(702,110025605586145804856688682),(703,17594266599438),(706,32947139636544433706827810),(707,1040449725382910154),(713,270242368740130830),(715,3547439),(716,74957828291418468139728920),(717,3416379),(718,563016480452206679),(725,3547457),(728,1135030266030170142),(730,136354475212833),(737,1080987069696835665),(740,3481935),(741,3514703),(747,3514711),(750,9298276025712023183453),(751,1116976276981882910),(753,10552672603038189617166),(754,4026941466),(756,80273610948638),(757,50029926801422),(758,1035908187906162790),(759,131951194357894),(763,3514721),(764,16712007833),(769,3481959),(773,3416427),(774,53332488683552),(775,413),(780,66528238829624),(782,3416435),(783,3449203),(790,3449191),(791,1053922586415644778),(794,68727597662268),(798,420),(801,463920795304517711),(802,139104396075196),(812,12987052816778924843040),(824,58830784872486),(830,120410953392282),(831,7785431122),(842,1085481323139833991),(843,1135043459364593742),(868,1549697656571709014030),(874,3758358545),(875,72543149883977557050908698),(877,7181140018),(879,3221569574),(881,84122774093854),(883,68727597629496),(905,13651072556336153288754),(906,50029926801430),(909,175930249510944),(913,9335174029561348849864),(916,123159127523343),(923,9298140911124588765262),(936,8523413693231168536710),(950,196819561537571),(952,3383583),(953,16107814927),(954,43432857034774),(956,12618036865563303231567),(957,4026875930),(960,1058459725644046478),(961,14020088509750865256508),(966,30788406132753),(968,66527433523256),(970,50583642497050),(972,129207314825423),(975,3547423),(979,16107405373),(981,8389001248),(983,166033436835854),(984,15033565217),(986,8389017642),(988,136349642858526),(989,1139543212648366288),(991,139104395567261),(993,132506252337312),(996,14430150803),(998,7181139994),(1000,1950190589710688270),(1001,1134987379708313724),(1002,1008886590141939808),(1005,3416445),(1010,128649773473822),(1011,544988887132012576),(1012,3416411),(1014,1139547611097473208),(1020,544988887400448032),(1021,1013396237485015056),(1026,16912711741),(1027,59380809392170),(1032,1630431723404492830),(1033,1558295504688332831),(1034,10551893411576601034759),(1036,68725583904799),(1037,139103993151661),(1042,9187564045425672847533),(1043,1711436585998450748),(1048,131956427989023),(1049,132506990542897),(1050,166033436753934),(1053,10552519480644684996630),(1055,129207784136843),(1057,8671005666816961405067),(1058,1139543212648317098),(1061,1121528812259319953),(1064,139104597450987),(1070,1288072926284996630),(1071,16175079631),(1073,16107307057),(1079,1630427866859126826),(1081,138555177181385),(1103,1121528813870252208),(1109,1139539913509298381),(1113,1135044011470151891),(1117,1504246261309030431),(1118,114363102478471),(1120,8486466158589753508040),(1124,136905574195431),(1127,129207314858189),(1133,14698102867),(1134,1121512318041374870),(1138,1288047087694618638),(1148,14698496027),(1152,16711614581),(1162,1139547611097522389),(1169,1085496717980950733),(1171,14429634631),(1172,1630361895557636173),(1176,1558295504688332826),(1179,120410886275274),(1182,1085481871217631337),(1186,12322888959833724805134),(1188,14698102859),(1189,139104865886413),(1190,70730241085243671794827402),(1194,1135026959375114270),(1196,136904768807138),(1197,1540278906014392339),(1199,15503908999),(1203,136905372811495),(1204,139104932921525),(1208,16711999657),(1209,761196308224721041),(1215,120410886234317),(1217,1139547611030405333),(1222,119861197529289),(1227,175930249314321),(1228,7261726632732959085979889155498082),(1232,16712081577),(1238,1540281106246066246),(1244,262466865186225991416331493382),(1245,14698496147),(1261,1121528813870399654),(1263,1121528814205788361),(1265,13825605647),(1267,113260167282715),(1268,16107405339),(1269,1085496717980573866),(1271,98967590600734),(1272,8671005660219421368459),(1274,120410080518283),(1275,120410617381010),(1280,1139543212648366256),(1285,129207314391179),(1289,1085466478122246174),(1295,16980582581),(1296,1139547611097038878),(1300,199018853261410),(1310,12765628834200420605963),(1313,132506252353551),(1319,136905372786872),(1320,129758144512172),(1331,118207633670168),(1332,1035941169831927838),(1334,136904432885932),(1337,1053941280395296874),(1344,1008905284121591904),(1347,481935190055444497),(1350,1085495067438088337),(1351,12322888959833657655327),(1358,55616380669045303061651592),(1365,9334867740801054752921),(1366,8080601732130087682126),(1369,129207314800787),(1374,1843233),(1375,136355146301483),(1381,132506251952273),(1382,139104396075125),(1390,132506251927697),(1391,172630506700850),(1394,7859141725703172726934),(1396,131953476337832),(1400,136905372786841),(1405,16108044331),(1415,86445796863649464919375904),(1417,9298086840441269624910),(1418,1135039057962475613),(1423,1135026961186545691),(1427,138554169589803),(1439,14698602643),(1440,131951596871737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387089 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x16fc157808f0335 0xcd4071834b0c0e 0x31c06280650086 0xbc47c832f025e) (w 0xfbc19982ef0036 0xc542b286e50e9e 0x1144026863d0c5a 0x252c003875b0ec2)) (q (w 0x2dc0188a72809b 0xe0c4fb8389029e 0xe4426883bf0d06 0xbc20882af07b2) (w 0x1f434a834902ee 0x20c332836b052a 0x1d1c36e8051000a 0xc618a85d70c1e))) (q (q (w 0xaf2037c27100a1 0x6f41df829b0356 0x15642dd8383083e 0x116c07084010bce) (w 0x23e1f780f101e6 0x89c2ac80d30959 0x314047804104ca 0x2e411c823d018e)) (q (w 0x1964190821b08d6 0x1bc017828b07b2 0x17c4199852d0562 0xc542eb860f0c4e) (w 0x22f402840318062 0x6c017828b069a 0x182c4a5803105de 0xac026800707aa)))) (q (q (q (w 0x85a018c00d0032 0x11d200dc01b05de 0x1854261404d81e2 0x10cc1b18265063e) (w 0x3140e087cd1452 0x1cec296801b005e 0xcbc1ea860b0da2 0x13418a8565025e)) (q (w 0x18f41ea861f0c16 0x252c01885170e76 0x1c00680190056 0x33a00dc0f5001b) (w 0x9c4017845907b2 0x1d9431e861f00a2 0xc744dc402b800e 0x4c3ca8813018a))) (q (q (w 0x6c015873c8063 0x5fc017401b801a 0x23e192849a8057 0x149408e80fd01f2) (w 0x14400887750ee6 0xc542b2860f0b42 0x1b8438684710b2e 0x1c3401583b70e96)) (q (w 0xd840068765000e 0xae003801b08aa 0xbbc024812b06b1 0x3c420084030706) (w 0xac39e4049856e 0x81c1dc402b801a 0xb0c0d68226813f 0xe0c078821903ae))))) (q (q (q (q (w 0xbbc18f83fd0806 0x2bec22883630956 0x14b437087590ebe 0xf5430584710ace) (w 0x3401580070eca 0x29c3b4400d8036 0x8f40e7401b8e62 0x44c29980e10ef6)) (q (w 0x7c411582690e36 0x1b34393873309f6 0x18cc2f885a1054e 0x514388402b8c1e) (w 0x144008802b0e6e 0x6e30786330036 0x159439283390e05 0x1c00d802b862a))) (q (q (w 0x1614299401b801a 0x81446d82aa8153 0x3c410185990a02 0x1eac0ce852503ea) (w 0x1b943b4870f0e36 0x183c2f885a10e9e 0x8f40eb855e816f 0x1c6c089853301c2)) (q (w 0x1d7427d822b04d2 0x23a05cc7430db2 0x3f407c811d06b2 0x36c292807905de) (w 0x11543a986e903ba 0xc2cb83150aca 0x159c02880110172 0x16842f8863308e2)))) (q (q (q (w 0x6e429940038c1e 0x7c413487ab0a6a 0x128c213800309f6 0xe30786330be2) (w 0x14cc11e84170b09 0x1c6c3d581130a6a 0x1b14388869704d2 0x168425180b70006)) (q (w 0x6c006860f0c66 0x124a001c0070946 0x44c29a8533047a 0x13ec134871b0f56) (w 0x6e368873f0e82 0x183c2d086330006 0x12f2001c4a3001a 0xd843b487310bba))) (q (q (w 0xba047c76904d2 0x1ccc3a981a900de 0x130205bc60f0be2 0x8f420b81d50d9a) (w 0x44c21485330846 0x13ec13487ab0e36 0x183c31985a1016e 0x128c22a808f06c2)) (q (w 0x1684319801b000e 0xc251800d0c1e 0x18440fa84c28007 0x149403c845b0902) (w 0x1c441b588bc8037 0x19ac18f82ef0036 0x2c9c0418a2906c6 0x1ba43a980510022)))))) (q (q (q (q (q (w 0x182c3ae876308a2 0x34001876907aa 0x12fc255401b800e 0xee41e7408f837a) (w 0x1b6c07e80f9040a 0x1b943a78abf0f9a 0x182c04780b78ec2 0x1d6c3b0845107aa)) (q (w 0x1c001801b04d2 0x8e411e80a88173 0x10a40da8633082e 0x1b74134860f0f56) (w 0x3e40b2830e8153 0x2a43e686db01fa 0x8f4299845d03aa 0x1eac0da86330472))) (q (q (w 0x9a402880110c1e 0xc00d80b909f6 0x1144166401b800e 0x7543af87590ad6) (w 0x10a429984170826 0x6743b284fb0226 0x1d9c13487ab0e36 0x168431386330c5a)) (q (w 0x1c00d860f0c7a 0x47a00dc003001a 0x9b40ce8929074e 0x6d431a8113059a) (w 0x189c319862d0c16 0x9a43d5867f0b42 0x13ec307863d07aa 0x1cd439f87390e82)))) (q (q (q (w 0x6c28b873b0da2 0xe003800d0006 0x110c03581550e1d 0x172c351815310be) (w 0x6dc1778315002e 0x115426288450962 0xea4128857c801b 0x9942af86170c46)) (q (w 0x6e31e861f04c6 0x1ae0de81d50955 0x6c1cd80a9816e 0x1144372874f0332) (w 0x18f4316875b0ec2 0x5ea05bc769001a 0xfd400d819f032e 0x2dc05cc451036a))) (q (q (w 0x343b083d50c16 0x1d6c372874f0006 0x542006c769000e 0x4bc1b180130086) (w 0x81c1298251065e 0x157c0b886230752 0xc542b2826304ca 0x1d92009c63d0c3e)) (q (w 0x140c340400d801a 0x2b7433540438d3a 0x1ba43a988050106 0x178c0f38016816f) (w 0x8fc34485030d4a 0x159405b81b50736 0xc0068019062a 0x2de244866c8033))))) (q (q (q (q (w 0x1a405b84490299 0x8fc13f84811486 0x97a034c2670006 0x1a6c05bc4510382) (w 0x2ee34f869d0d1a 0x198c328865f016d 0x7dc05d8add0cca 0x99403483f503f2)) (q (w 0x34001826704c6 0x1c1ea860b0032 0x5e13a801680d3 0xc542b281f50176) (w 0x6d411e82390736 0x2b740fc87fa816f 0x6d41cd823f016e 0x1c1ea860b00d2))) (q (q (w 0x6600c800d0006 0x1a65a085030f4d 0x5e18a8565002d 0xfd43d3815310c5) (w 0x81c0e5406980d2 0x11c42b386a1068a 0x6d411f86850a06 0x64006800300d2)) (q (w 0x1a8c56e8220801b 0x1d3c37287ab002e 0x1304242876c8033 0x754193804309c2) (w 0x67400b823f0976 0x1c6c31a853303e6 0x13ec08982690f56 0x1684319862d0032)))) (q (q (q (w 0x34003860f0c7a 0x2a200cc4a30006 0x1eac22883d50c16 0x1c3ad876104d2) (w 0x126a00cc019001a 0x193407e894500ce 0x25c021868d0d26 0x290c2bf88e5025e)) (q (w 0xc542e58565000e 0x140c1bc8367069a 0x6d411f84a50886 0x34001801904d2) (w 0x67437084c08007 0x18d419381b50472 0x183c319853303aa 0x1eac3b284fb04d2))) (q (q (w 0xb341d3856a8033 0x643ac84510cfe 0x8e4299832703aa 0x189c319862d033a) (w 0x18f43d581b50c6a 0x1d9413484fb0c1e 0xe00680070006 0x179404c82050081)) (q (w 0x236c33f400d865e 0x119200cc0f109f6 0x3cc1298635074e 0xb8c20840418202) (w 0xf42021c4c50f76 0x1ea033c35f069a 0x251419f831b008e 0x117c22e853280d3))))))) (q (q (q (q (q (q (w 0x25e058812e80f7 0xaec29d80c705b1 0x172c2b28643056e 0x26618a848d0bae) (w 0x1ec400589f103b9 0x5406381328153 0x81c21085e7066a 0x1c4c51e859d075e)) (q (w 0x874054873b0a2e 0x24c4177831d0132 0x1e542b2848d0c3e 0x115409c83150c7a) (w 0x1b442da800700c2 0xbc1c581410e6a 0xd0408580030016 0xc55e80030282))) (q (q (w 0x4340198180802b 0xfec05981b10312 0xa401080e701da 0x2a0410e8303006a) (w 0x2aac29880490806 0x2c01781350802 0x3c43d881470a16 0xf4c18d829e8043)) (q (w 0xeb44a2835907ba 0xc542e5800b005e 0x13cc16680408067 0x13ec1e885170cfe) (w 0x18b430786330c4e 0x1ec41b5863d0c3e 0x841118033043a 0x18439a8125024e)))) (q (q (q (w 0x1cf42da813f0282 0x159415c40218282 0x41c01681808067 0x100c4dd83fd07f6) (w 0x4a41ac82ef126e 0xc5409a8033017a 0x843d881470a16 0x1840a08703002a)) (q (w 0xc005802f000e 0x39412381228067 0x2cc10980cd1556 0x4d40758181020a) (w 0xa43d881470a16 0xc00a82230066 0x1c41ee81188067 0x4cc1d68815078a))) (q (q (w 0x12d416a4035856e 0x4a41ac82ef094e 0x14cc19384bb006a 0xbc22a84fb0c6a) (w 0x159430786330016 0x6dc03083150bae 0x1dec0a087350da2 0x2acc042403584d2)) (q (w 0xa429680eb0302 0x840198035043a 0x5400180070b6a 0x1c15f82ea800f) (w 0xdcc44f40038006 0xe6a00ac1e1000f 0x8650081f3049a 0x227a019c48f06c9))))) (q (q (q (q (w 0x840198035889a 0x60a019c003091e 0x1063dd85230a0a 0x7840fe837503b1) (w 0xd624780348093 0x3c40f180890241 0xed4197883b03ca 0x293c46480bd044a)) (q (w 0xc542b288b30796 0x1cca042c0030306 0x6d4278838b04d2 0x293c464823509f2) (w 0x76c227863d0c3e 0x10401a8085005e 0xce001848f0066 0x123c0ed83db000d))) (q (q (w 0x7f44b481d8800f 0x60a01ac48f03c2 0x259a01ac035122a 0xce07a80030066) (w 0x2e40cc801b0019 0xf54228862d0c16 0x1c14362870b0c7a 0x149400185130e12)) (q (w 0x115429681cd0202 0xe4080816c810b 0xe601980850202 0x28a4102843d044d) (w 0x11c42b3807915be 0x66400d839b00d6 0x73439684510172 0x1c9c36685130e66)))) (q (q (q (w 0x18f431684550e02 0x44013406b8e56 0x80c33d849b0bf2 0x7d407e80f9017a) (w 0x1b341db85250eea 0x6742f887010e4e 0x183c2d0871b0f56 0xe8421c8044804f)) (q (w 0x128c013802f038a 0x18cc2d087270d9a 0x7c418a85d70b96 0x1c04395860f0be2) (w 0x2b7c1498834804f 0x3410780f900f2 0x9c3968451011e 0x9a43d5871b033a))) (q (q (w 0x165c2b3860b00d6 0x183c23883d50b42 0x1b34019872b0006 0x9e01c87010e4e) (w 0xce07e80f90771 0x9c397802701d1 0x22cc20040278056 0xe60c982ce8057)) (q (w 0x1ae46485110795 0x115a003c035000d 0xd62e688bb055e 0xd3401a85ab04f9) (w 0x131450087bb03e6 0x52042c48f12ce 0x1e7c01a834d0092 0xac0788079025e)))))) (q (q (q (q (q (w 0x1a00ac085091e 0x1e247802108a6 0x7cc52788250489 0xdbc22980790902) (w 0xc0138015000e 0xac01c8aac802b 0x1c442ba8b13091e 0x8d4527402180be)) (q (w 0x168438880358e36 0x54010860f000e 0x80200ac003004e 0xc4c40d40218122) (w 0x257c50f85ef15d2 0xc01389710102 0x1740ac801c8093 0x127401085ef02de))) (q (q (w 0x11e41a685c30102 0x12543918453034a 0xec36b401d8006 0x27a40ac804f0096) (w 0x17bc185816f0806 0x69424e802115f6 0x9c1cc80030e46 0x11e424a801d022e)) (q (w 0x124229802700f2 0x1a8200ec003002a 0x744ac4021812e 0x54001804908a6) (w 0x27a458a8114803b 0x5bc4af810e8077 0x1e424a84a30076 0x282c01d40498006)))) (q (q (q (w 0x128c04085ef00f2 0x7400a80490072 0x2c54010403b804e 0x863a586e113d2) (w 0x8da024c49d021d 0x5bc024404b817e 0xc24a84530042 0x5400e803b00f2)) (q (w 0x1dc40f74021804e 0x12c0fb81f510ba 0x1a14134803d0b26 0x1d2c57d87670092) (w 0x1e422984690dc2 0x7401d80210bf2 0x7600a80270006 0x74c1258a0b05f1))) (q (q (w 0x10c405e88630d0a 0x168403c877504aa 0x165c18a85650c1e 0x9c001802f08e2) (w 0x8600e8525002a 0x253402c830b0e45 0x3c404080870806 0x38410f403b8a4a)) (q (w 0x1d9c0dd81f1018e 0x17c401d86e10e96 0x8401785250c1e 0x540138003003a) (w 0x86536852a803b 0x5600a801d0e19 0x248c33e88730219 0x11b4322401d88aa))))) (q (q (q (q (w 0xbbc49385068077 0x172c07880bd0806 0xf618a85250eea 0xd643ab818d1069) (w 0xd542c7840305de 0x3e406381f702ce 0x18b42cb80f101fa 0x11c429287750902)) (q (w 0xec01e802f0c7a 0x139201ec45500f2 0x7cc201832d0656 0x1e4292848101e2) (w 0xc43983f1021a 0x1260138015007a 0x12e3a1821f0eb9 0xd62027c38501bd))) (q (q (w 0x3f40f4804b1292 0x1e4292843d01e2 0x17c42b2862d02ce 0xbc30783150c7a) (w 0x54013803d0092 0x1a1406082f0807b 0x12040fb81f50e96 0x1e4292877502c2)) (q (w 0x11c42d08597034e 0x5401e80030c1e 0x3843a5804e8093 0x10f42bf812f018e) (w 0x3fa025c3150aca 0x72c0278111069e 0x175c15b895b0e96 0x1ec0274059862a)))) (q (q (q (w 0x6bc02c826903e2 0x256c025807700e2 0x183c31985f1056e 0x59c3ac83150bae) (w 0x124017863d0c5a 0x5401383ef007a 0x1c2c1568834807b 0x11c42cb87050076)) (q (w 0x20d410280328093 0x9a438586db0067 0x3f40248711003a 0x120409781f501e2) (w 0xc542b284550afe 0x1c1438484710b2e 0x81408d401d8006 0x1eac0f387b50ef6))) (q (q (w 0x17c024c71104d2 0x1b14382801d00ea 0x1034273401d8006 0x1c2c0db818313d6) (w 0x53c56f825915ca 0x82c10282630496 0x7cc4f3811d0cee 0x4bc05e80c70186)) (q (w 0xc542b2857f0902 0x195c23885670b2e 0x1b1400187050106 0x12402f80028097) (w 0x74017804b00ea 0x1b143828455004e 0xf4386860f0b42 0x282c0b94015802a)))))))) (q (q (q (q (q (q (q (w 0x19740d08229167e 0x104262803903e6 0x259c247803b1402 0x8201ec0030e52) (w 0x154189883f04f6 0xac01c8b3f0faa 0x2f40354021891e 0x276c0c386c906ea)) (q (w 0x8439d84530382 0xc013803d0e52 0x8600a873d002a 0x168400380350e81) (w 0xc010873d0c1e 0x145c0264007802a 0x115401d85250e76 0x2b7a010c63d0c3e))) (q (q (w 0x3404787290066 0x434491873b0a2e 0x1eac38d83f1033a 0x843a0887304d2) (w 0x115438187350da2 0x159c2cb860f0b42 0x9c39e873908e2 0x5400383d50c16)) (q (w 0x81456f400d8006 0x1494063811d00d2 0x1d0413487290a42 0x1cd436883ef0042) (w 0x172c2b2860f0b42 0x256c23885670b2e 0xbc15b83150bae 0x3439e87390e06)))) (q (q (q (w 0x9c00383d50c16 0x22cc3cc4007802a 0x1ebc02d8056801b 0x8617781aa802b) (w 0x9e102826b0db5 0x106c13789010a69 0xba015c60f0c66 0xc35e40338016)) (q (w 0xf6456686188073 0x1060218348807b 0x432021c4550075 0x1cba024c98d1306) (w 0x102c022404d9032 0x11630786330b42 0x149c2958509093d 0x1560a9864e809f))) (q (q (w 0x27ba02bc0450d61 0x1b9c360405984ee 0x52201ec3d9007a 0x14a02dc1351596) (w 0x17602d80538a06 0xd630785a10069 0x70a034c3b30eb1 0x114396406b8006)) (q (w 0x1f2408640718e76 0x2394336407590e6 0x3ac02886b280ef 0x1ee436a805480f7) (w 0x193a02ac0030a06 0x153433781f905a2 0x15434582670286 0xc30785a10d7e))))) (q (q (q (q (w 0xd34020895480ab 0xbc145865900ce 0xc542fb86bf00de 0xc01c80550d66) (w 0x265c02186c08083 0x1684020807d0c9e 0x15435980510c1e 0x10600186bf0072)) (q (w 0xa2c1a680211179 0x1acc028806f005e 0x70435f86b900aa 0x8600180410d76) (w 0xc35f87c300f5 0x8601081350072 0x121c34582f510a1 0x6cc1c583a501ee))) (q (q (w 0xec262818f089e 0x7ec118802f0666 0x1a9c25186bd0d66 0xc01086bf08d2) (w 0x10e00180ca8083 0x9a42a2824112a9 0x1acc02081fb0d82 0xc35f80210086)) (q (w 0x844177886e8083 0x10e0e082c90b0e 0x1ac415780af077d 0xccc229803f0422) (w 0xc542eb86b508d2 0xf5430584710b2e 0xbc3f3834d0d76 0x165c305834d0086)))) (q (q (q (w 0x1aec23883d50fce 0x1afc01081fb0082 0x154359403f8006 0x51a01fc003007e) (w 0x10ac25940418212 0x1b044aa806b04d2 0x71c0fd86b10082 0x1ec4359836b0322)) (q (w 0xfc01986bf0a16 0x1f0c00186bd0042 0xfc09a80030d7a 0x26b415782108087) (w 0xcc03186b108a6 0x11c42cb83150bae 0x1ec41b580430d76 0x1acc0fd8039007e))) (q (q (w 0x1f0c00186bf0042 0x8601f81350072 0xbbc35e88130e5d 0x210c1ea81dd0fd2) (w 0x844558049005e 0x1d9a01cc45506c2 0x11541b0803f809a 0x1cba01cc0390d7a)) (q (w 0x1af439e804381f6 0x7c19486e10e96 0xca2024c0390042 0x2ba202ac021003e) (w 0x17bc188881b12e2 0xe400f8a1f0012 0x1af201cc0490042 0xe602a8039007e)))))) (q (q (q (q (q (w 0x5ac0c483050219 0x2a740598ae5006e 0x7c4f88181019a 0x1ec40a3800b026a) (w 0xe201fc50b0496 0xe401286bd1062 0x8400f810e8073 0x4c12e40498052)) (q (w 0x1a420c80b90156 0x1d2c3ac8afb0ebe 0x166c30585970dc2 0x8428983d508e2) (w 0x1af402680490072 0x1d2c021404d8092 0x134370873d0092 0x2ac00940438d7a))) (q (q (w 0x11c42cb81c108a2 0x199c1b881d28027 0x17bc014872f150e 0x8400f80090ebe) (w 0xbac35e80430072 0xbc03a87d28013 0x19401880a30f02 0x20c2f587e90cd6)) (q (w 0x2c7c399871507aa 0x7c19986e90ea6 0x2427b83610946 0x432018c02108aa) (w 0x126426384c9009e 0x8d432d8a8d05ce 0x20640da81f303f2 0x9a401080090f56)))) (q (q (q (w 0x11541b080310073 0x8403680088063 0x4c3e640438666 0x2b420040138172) (w 0x65408280a50466 0x5c11a884b0d3e 0x20c3d5871b0cca 0x1d1c36e87630c5e)) (q (w 0x16840148009003e 0x154a00bc0210c1e 0xdac1ae807f00ea 0x265c0074049803e) (w 0x265c331400f8fa6 0x12417781ab0eba 0x70400f836b001e 0x13625d82e68093))) (q (q (w 0x3c3d5880703e6 0x183c2d087d30bda 0x7cc240400f8382 0x266425d806509ca) (w 0x18f43168451100e 0x7ac22d404f8382 0xf3c10a87cd0866 0x9c3d582690ae6)) (q (w 0x13c3ae86d90e86 0x704024800f0126 0x7c30785a1002e 0x10c01880210012) (w 0x1c43b1400f8052 0x2c7c009875c802f 0x8428986e90ea6 0x7cc026865a8027))))) (q (q (q (q (w 0x1eac40c8997100e 0x5c0e08013051a 0xf54307860b0b42 0x10c018800f0012) (w 0x7cc546400f8042 0x2c9c04186df0cd6 0x61c01a86e90ea6 0x84247845313b6)) (q (w 0x3c27b800d0027 0x1cca006c0210012 0x3419982e10072 0x84004800f09ee) (w 0x8400784f70026 0x23741e5400d8012 0xd8402b86c0801f 0x8400484550076))) (q (q (w 0x25fa009c00d0d66 0x5e1fe814b0732 0x1b0402488330f55 0x7c01485e9002e) (w 0x5e4ef860f0b42 0x1ac402180450d81 0xd8c25d82ef002e 0x8400487e5100e)) (q (w 0x1aec0e086b90d66 0x1b02009c00d0026 0x4c27b8017806a 0x217c0048021001a) (w 0x277c460400d8012 0x201c0d584bb05de 0x18401f82d50382 0x293c3d8836b0016)))) (q (q (q (w 0x84004850b0496 0x260068025001a 0x1af2006c1870dbd 0x1f42009c009000e) (w 0x1af43b981d302a6 0x4e009800908e2 0x7e218807900ed 0xb411980230411)) (q (w 0x4d4002819301a2 0x4e1758012800b 0x9a441383ed0ae5 0x27ba010c7ab0226) (w 0x84360817912e6 0x8c50986b50d4e 0x1f6c028802d01a2 0x109c30785a107aa))) (q (q (w 0x140c35983150bee 0xc35686bf0026 0xdc07740238012 0x27bc1c48243016a) (w 0xc00981910a1a 0x9413c8058804b 0x18cc21380210d82 0xc5430785f70b42)) (q (w 0x1ab435a86a70d7e 0x64428186b30012 0x8600980030046 0x2b7435985df0119) (w 0x1ee435f83f503e6 0x8400180238026 0x840a780228043 0xf8408f40218006))))))) (q (q (q (q (q (q (w 0x8e411e826507ca 0x10241fa843d0736 0x1acc35a86a70d7e 0x1ab428186b306a6) (w 0x193c0fc800913c6 0x1b52011c0030042 0x8432780230f72 0xd3c14b40218006)) (q (w 0x109c20a87f90c1a 0x193c2af82b30d66 0x8e411e81f903ea 0xc540da839b0bee) (w 0x99c35a86a70d7e 0x1a2c00480030d5a 0x1ee40da40238006 0x8434582670046))) (q (q (w 0x11c3bd40218006 0x1cc0f683590506 0x3242b78001037e 0x175c2cb87790136) (w 0xcc18a8471075a 0x1acc02883d90022 0x2435686a70d7e 0xc35c80210066)) (q (w 0x6010805301ba 0x4008c05b0a15 0xe32000c0210026 0xa24242845303e6) (w 0x4c0048791007a 0x1afc1ec860f0b42 0x343a840238006 0x2416a84530382)))) (q (q (q (w 0x113c00c400d8016 0x12ec0e481d714a2 0x4b429985b10982 0x104111806b0c6a) (w 0x8f4002800d0946 0x8c11a82850472 0xcc35a86a70d7e 0x11c42b3860f0c66)) (q (w 0x64435981470016 0x1600980030f62 0x114c006819308fd 0xa043c8803d090a) (w 0xf6400980050506 0xc35f80330d66 0x44000802100a6 0x1a000c0130042))) (q (q (w 0x4dc00740038012 0x195a002c24b0142 0x11f2003c0090566 0x1c03c88e50566) (w 0x11c41cd879f03f2 0x140c12587ed100a 0x1e00980010006 0x1c4440c801d0e01)) (q (w 0x36009800900be 0x341ce834d0885 0x35c05e83cd055e 0x3600080030012) (w 0x2458781d10095 0x159430785a10026 0x12dc240400f862a 0x159403c801f0862))))) (q (q (q (q (w 0x11540078011862a 0x340178003000e 0x20c0a98656800f 0x443628705161e) (w 0x3600483150aca 0xbcc36d820d044d 0x2e40cc84af0036 0x1aec3f288110382)) (q (w 0x14b4510803b0392 0x1ad435385130026 0xf5430586b90d5a 0x115400485430c06) (w 0x19bc5338004801f 0x1c6c0fa8202800b 0x3c36040118f56 0x2742fb85a10022))) (q (q (w 0x1ad435383150c1e 0x1c00280090d5a 0x1c35980130002 0x110c1bc864e800b) (w 0x3c2d086c1132e 0x14008c0130c1e 0x2b92002c001000e 0x21cc0868a0b0dc6)) (q (w 0x6638d8235119e 0x19c400dc20f013d 0x1aec3f280270db6 0x19bc345814f0032) (w 0x7dc11a82030056 0x1eac38d86b103ea 0x3c360804504d2 0x168435a86a70026)))) (q (q (q (w 0xf54305860f0be2 0x172453484250c9e 0x2435680010a86 0x1c002802f0d72) (w 0x1acc0088000800b 0x762002c007000a 0x25a44d082a909a2 0x340174007891e)) (q (w 0x4c40458656801b 0xf2405e82af0f1a 0xde452182350796 0x110c52788b3069a) (w 0x1400180070012 0x17e400680130002 0x4c0028001091e 0x2540f040038006))) (q (q (w 0x4c00b80131442 0xe0018001000a 0x28a40f9893d08dd 0x4c16a801508a2) (w 0x1e4fa81dc800b 0x31c1d582db049d 0xe2c29d86430f2a 0xd0422c80a70202)) (q (w 0x1401d8223000e 0x2514177895b069a 0x4f40308a8f056e 0x11540058513028e) (w 0xc5424685d70b96 0x180c1ea861d0c16 0x11c42cb81610a86 0x35403c80010066)))))) (q (q (q (w 0x111c00480130006 0x2882002c003026a 0x2b94086400b8f7e 0x1c18988730dc6) (w 0x92c22a81351246 0xc0a3800b0a16 0x1e0098001000a 0x18cc1a089010f05)) (q (w 0x142c12586b30c1e 0x6c36d400d84d2 0x1f943388027011e 0x9a4006800705aa) (w 0x4c0a3800b0d82 0x29a435c86ad0d6a 0x2400283d50c16 0x17400080030066))) (q (w 0x142a002c0030026 0x4c002800315e2 0xc09a84470002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h29 h32 h55 h56 h57 h59 h61 h79 h95 h96 h97 h108 h110
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u91 := (R (R u95 (R (R (R Z1600 u79 79) u87 87) u93 93) 95) u96 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u27 := (R u91 Z1341 91)
  have good : Claims4 f s2387089 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1230 u87 87) u96 96),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3787⟩,⟨(R (R Z352 u79 79) u87 87),(R u32 Z1618 32),(R (R Z2645 u119 119) u123 123),Z3934⟩,⟨(R u29 Z634 29),Z1877,(R u57 Z2972 57),Z4104⟩,⟨(R u82 Z912 82),Z2063,Z3488,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1325 82),Z2355,Z3841⟩,⟨(R u65 Z437 65),(R u98 Z1735 98),Z2699,(R Z3957 u56 56)⟩,⟨(R Z722 u110 110),(R u34 Z1916 34),Z3112,Z4122⟩,⟨(R u18 Z985 18),(R (R Z2116 u97 97) u121 121),Z3614,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1418 u27 27),Z2460,Z3882⟩,⟨Z517,Z1778,(R Z2776 u56 56),(R Z3980 u79 79)⟩,⟨(R u32 Z787 32),Z1985,(R (R Z3229 u110 110) u128 128),Z4140⟩,⟨(R u29 (R u23 Z1038 23) 29),(R Z2193 u59 59),Z3668,(R u29 (R u23 Z1038 23) 29)⟩⟩,⟨⟨Z287,Z1500,(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨Z581,(R u98 Z1826 98),(R (R Z2907 u119 119) u128 128),(R Z4009 u56 56)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2042,Z3331,Z4160⟩,⟨(R u82 Z1115 82),Z2235,Z3735,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1286 u93 93) u121 121),Z2331,Z3794⟩,⟨Z394,(R u32 (R Z1628 u31 31) 32),Z2656,Z3939⟩,⟨(R (R Z665 u79 79) u93 93),Z1886,Z3007,Z4108⟩,⟨(R u23 Z924 23),(R u57 Z2070 57),Z3495,(R u23 Z924 23)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1334 82),(R u63 Z2392 63),Z3859⟩,⟨(R u65 Z449 65),(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),(R Z3962 u79 79)⟩,⟨Z729,(R u34 Z1924 34),(R (R Z3121 u108 108) u123 123),Z4126⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),Z3618,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u91 Z1429 91),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3886⟩,⟨(R Z533 u27 27),Z1789,Z2783,Z3995⟩,⟨(R u32 Z794 32),(R (R Z2009 u111 111) u119 119),(R u63 (R u32 Z3268 32) 63),Z4144⟩,⟨Z1076,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3684,Z1076⟩⟩,⟨⟨(R u23 Z308 23),(R u32 (R u29 Z1504 29) 32),Z2594,Z3916⟩,⟨(R Z614 u108 108),(R u98 Z1838 98),(R Z2911 u128 128),Z4015⟩,⟨(R u82 (R u65 Z859 65) 82),Z2046,Z3341,Z4167⟩,⟨(R u23 Z1135 23),Z2242,Z3743,(R u23 Z1135 23)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1297 18),Z2339,Z3810⟩,⟨Z405,(R u34 (R u1 Z1663 1) 34),Z2679,Z3947⟩,⟨Z671,Z1894,(R Z3016 u121 121),Z4113⟩,⟨(R u91 Z952 91),(R u57 Z2083 57),Z3505,(R u91 Z952 91)⟩⟩,⟨⟨Z175,(R u95 (R u91 Z1384 91) 95),(R u63 Z2399 63),Z3868⟩,⟨(R Z483 u2 2),Z1751,(R (R Z2747 u119 119) u125 125),(R Z3971 u79 79)⟩,⟨(R Z749 u31 31),(R u98 Z1944 98),(R Z3198 u61 61),Z4131⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3633,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u29 Z1452 29),(R u57 Z2499 57),Z3898⟩,⟨(R u91 Z546 91),(R Z1794 u97 97),Z2794,Z3999⟩,⟨Z816,Z2016,Z3317,Z4150⟩,⟨(R u18 Z1087 18),Z2224,Z3690,(R u18 Z1087 18)⟩⟩,⟨⟨Z315,(R u32 Z1513 32),(R (R Z2616 u55 55) u59 59),Z3920⟩,⟨Z618,Z1854,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4083⟩,⟨(R u18 (R Z900 u2 2) 18),Z2053,Z3452,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2285,Z3758,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1306 18),Z2344,Z3823⟩,⟨(R u1 Z420 1),(R u34 Z1719 34),Z2690,Z3952⟩,⟨Z718,(R Z1903 u97 97),(R Z3092 u59 59),Z4117⟩,⟨(R u18 Z972 18),Z2103,Z3582,(R u18 Z972 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1407 32),Z2446,Z3876⟩,⟨(R Z509 u66 66),Z1764,(R (R Z2752 u119 119) u125 125),(R Z3975 u79 79)⟩,⟨(R u32 Z780 32),(R Z1979 u55 55),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4135⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2172,Z3642,(R u29 (R u23 Z1025 23) 29)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨(R u91 Z558 91),(R u34 Z1801 34),Z2897,Z4005⟩,⟨(R (R Z826 u79 79) u96 96),(R Z2037 u56 56),Z3323,(R Z4154 u56 56)⟩,⟨(R u82 Z1103 82),Z2229,Z3724,(R u82 Z1103 82)⟩⟩,⟨⟨(R u23 Z320 23),Z1546,Z2630,Z3929⟩,⟨(R u29 Z630 29),Z1868,Z2965,(R Z4095 u56 56)⟩,⟨(R u82 Z906 82),Z2057,Z3463,(R u82 Z906 82)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z2302 u61 61),Z3763,(R u32 (R u23 Z1190 23) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3789⟩,⟨Z363,(R u32 Z1620 32),(R (R Z2646 u119 119) u123 123),Z3935⟩,⟨(R u29 Z637 29),Z1880,Z2991,Z4105⟩,⟨(R u82 Z914 82),Z2064,Z3489,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1328 82),(R u63 Z2385 63),Z3849⟩,⟨(R u65 Z441 65),(R u98 Z1736 98),Z2700,Z3959⟩,⟨(R Z723 u110 110),(R u34 Z1917 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4123⟩,⟨(R u82 Z997 82),Z2117,Z3615,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u91 Z1423 91),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3883⟩,⟨Z519,Z1779,(R Z2779 u56 56),Z3991⟩,⟨(R u32 Z789 32),(R (R Z2005 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4141⟩,⟨(R u23 Z1039 23),(R Z2195 u59 59),Z3670,(R u23 Z1039 23)⟩⟩,⟨⟨Z288,(R u32 (R u29 Z1501 29) 32),(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨Z597,(R u98 Z1828 98),(R Z2908 u119 119),(R Z4010 u56 56)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2043,Z3335,Z4161⟩,⟨(R u82 Z1119 82),Z2236,Z3737,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1288,Z2332,Z3803⟩,⟨Z400,(R u32 (R Z1629 u31 31) 32),(R Z2670 u56 56),(R Z3940 u79 79)⟩,⟨(R (R Z667 u79 79) u93 93),Z1887,Z3010,Z4109⟩,⟨(R u23 Z936 23),(R u57 Z2076 57),Z3496,(R u23 Z936 23)⟩⟩,⟨⟨(R u65 Z130 65),Z1337,(R u63 Z2394 63),Z3860⟩,⟨(R u65 Z450 65),(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),(R Z3967 u79 79)⟩,⟨Z735,(R u98 Z1932 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4127⟩,⟨(R u82 Z1008 82),(R u34 Z2128 34),Z3619,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u91 Z1430 91),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3895⟩,⟨(R Z536 u27 27),Z1790,Z2787,Z3996⟩,⟨(R u32 Z796 32),(R (R Z2010 u111 111) u119 119),(R u63 Z3270 63),(R Z4145 u56 56)⟩,⟨(R u18 Z1077 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3686,(R u18 Z1077 18)⟩⟩,⟨⟨Z309,(R u29 Z1507 29),Z2598,Z3917⟩,⟨(R Z615 u108 108),(R u98 Z1841 98),(R u57 Z2920 57),Z4016⟩,⟨(R u82 (R u65 Z862 65) 82),Z2047,Z3417,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2247,Z3745,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1299 18),Z2341,Z3813⟩,⟨Z406,(R u34 (R u1 Z1666 1) 34),Z2680,Z3949⟩,⟨Z694,Z1898,Z3071,Z4114⟩,⟨(R u91 Z963 91),Z2091,Z3536,(R u91 Z963 91)⟩⟩,⟨⟨Z176,(R (R u91 Z1391 91) u123 123),(R u63 Z2401 63),Z3873⟩,⟨Z486,Z1752,(R (R Z2748 u119 119) u125 125),(R Z3972 u79 79)⟩,⟨(R Z750 u31 31),Z1958,(R Z3199 u61 61),Z4132⟩,⟨(R u82 Z1012 82),(R u98 Z2152 98),Z3635,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u29 Z1453 29),Z2511,Z3899⟩,⟨Z547,(R Z1795 u97 97),Z2802,Z4000⟩,⟨Z818,Z2020,Z3318,Z4151⟩,⟨(R u18 Z1088 18),Z2226,Z3716,(R u18 Z1088 18)⟩⟩,⟨⟨(R u23 Z316 23),(R u32 Z1515 32),(R (R Z2619 u55 55) u59 59),Z3921⟩,⟨(R u29 Z621 29),Z1855,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4085⟩,⟨(R u82 Z901 82),Z2054,Z3458,(R u82 Z901 82)⟩,⟨Z1182,(R Z2297 u61 61),Z3759,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1319 82),Z2345,Z3830⟩,⟨(R u1 Z421 1),(R u34 Z1720 34),Z2691,Z3953⟩,⟨(R Z719 u110 110),(R u34 Z1906 34),(R Z3093 u59 59),Z4118⟩,⟨(R u18 Z974 18),(R (R Z2111 u97 97) u121 121),Z3591,(R u18 Z974 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1411 32),Z2456,Z3879⟩,⟨(R Z510 u66 66),Z1765,Z2753,(R Z3976 u79 79)⟩,⟨Z781,(R Z1982 u55 55),(R (R Z3225 u125 125) u128 128),Z4136⟩,⟨(R u23 Z1027 23),Z2174,Z3651,(R u23 Z1027 23)⟩⟩,⟨⟨Z275,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨(R Z560 u79 79),(R u34 Z1810 34),Z2898,Z4006⟩,⟨(R (R Z827 u79 79) u96 96),Z2039,Z3325,Z4156⟩,⟨(R u82 Z1107 82),Z2230,Z3725,(R u82 Z1107 82)⟩⟩,⟨⟨Z330,(R (R Z1547 u93 93) u96 96),Z2636,Z3930⟩,⟨Z631,Z1872,(R u57 Z2966 57),Z4099⟩,⟨(R u82 Z907 82),Z2058,Z3464,(R u82 Z907 82)⟩,⟨Z1224,Z2320,Z3764,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 (R u29 Z1242 29) 57),(R (R Z2328 u111 111) u125 125),Z3792⟩,⟨Z387,(R u32 Z1623 32),Z2647,(R Z3936 u56 56)⟩,⟨Z651,Z1881,Z3003,Z4106⟩,⟨(R u82 (R Z916 u66 66) 82),Z2065,Z3491,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1329 82),(R u63 Z2388 63),Z3854⟩,⟨(R u65 Z443 65),(R u98 Z1737 98),Z2706,Z3960⟩,⟨Z725,(R u34 Z1918 34),(R (R Z3119 u123 123) u128 128),Z4124⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3616,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u91 Z1424 91),(R (R (R Z2483 u108 108) u110 110) u111 111),Z3884⟩,⟨Z525,Z1780,Z2781,Z3993⟩,⟨(R u32 Z791 32),(R Z2006 u111 111),(R u63 Z3265 63),Z4142⟩,⟨(R u29 Z1043 29),(R Z2196 u59 59),Z3682,(R u29 Z1043 29)⟩⟩,⟨⟨Z300,(R u32 (R u29 Z1502 29) 32),(R u98 (R u82 Z2586 82) 98),Z3913⟩,⟨Z612,(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128),Z4013⟩,⟨(R u18 (R u1 Z838 1) 18),Z2044,Z3337,(R Z4163 u56 56)⟩,⟨(R u82 Z1120 82),Z2240,Z3739,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1290 18),Z2333,Z3806⟩,⟨Z401,(R u32 (R Z1630 u31 31) 32),(R Z2673 u56 56),Z3941⟩,⟨(R (R Z668 u79 79) u93 93),Z1892,(R Z3013 u121 121),(R Z4110 u56 56)⟩,⟨(R Z941 u27 27),Z2077,Z3498,(R Z941 u27 27)⟩⟩,⟨⟨Z172,(R u95 (R u91 Z1372 91) 95),(R u63 Z2396 63),Z3861⟩,⟨(R u65 Z452 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),(R Z3969 u79 79)⟩,⟨(R Z747 u31 31),(R u98 Z1937 98),Z3177,Z4128⟩,⟨(R u82 Z1009 82),(R u34 Z2132 34),Z3620,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1436,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3896⟩,⟨(R u91 Z541 91),Z1791,Z2788,Z3997⟩,⟨(R u32 Z797 32),Z2011,(R u63 (R u32 Z3271 32) 63),(R Z4146 u56 56)⟩,⟨(R u18 Z1081 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3688,(R u18 Z1081 18)⟩⟩,⟨⟨(R u23 Z310 23),(R u29 Z1509 29),Z2610,Z3918⟩,⟨(R Z616 u108 108),(R Z1850 u108 108),(R u57 Z2922 57),Z4079⟩,⟨(R u82 (R u65 Z864 65) 82),Z2051,Z3424,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2249,Z3747,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1302 18),Z2342,Z3816⟩,⟨(R u1 Z415 1),(R u34 (R u1 Z1668 1) 34),Z2681,Z3950⟩,⟨Z695,(R Z1900 u97 97),Z3087,Z4115⟩,⟨(R Z966 u87 87),Z2094,Z3540,(R Z966 u87 87)⟩⟩,⟨⟨Z184,Z1394,(R u63 Z2402 63),Z3874⟩,⟨Z497,Z1754,(R Z2749 u119 119),(R Z3973 u79 79)⟩,⟨Z777,Z1965,(R Z3200 u61 61),Z4133⟩,⟨Z1021,(R u98 Z2163 98),Z3639,Z1021⟩⟩,⟨⟨(R u65 Z237 65),(R u29 Z1455 29),(R (R Z2538 u97 97) u121 121),Z3904⟩,⟨(R u91 Z548 91),(R Z1796 u97 97),Z2804,Z4003⟩,⟨Z821,Z2029,Z3319,Z4152⟩,⟨(R u18 Z1089 18),Z2227,Z3719,(R u18 Z1089 18)⟩⟩,⟨⟨(R u23 Z317 23),(R u32 Z1516 32),(R (R Z2620 u55 55) u59 59),Z3926⟩,⟨Z622,Z1866,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4091⟩,⟨(R u82 Z902 82),Z2055,Z3460,(R u82 Z902 82)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z2299 u61 61),Z3760,(R u32 (R u23 Z1184 23) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1322 82),Z2351,Z3835⟩,⟨(R u1 Z423 1),(R u34 Z1723 34),Z2696,Z3955⟩,⟨(R Z720 u110 110),(R u34 Z1910 34),(R Z3094 u59 59),Z4119⟩,⟨(R u18 Z981 18),(R (R Z2114 u97 97) u121 121),Z3596,(R u18 Z981 18)⟩⟩,⟨⟨Z194,(R u32 Z1412 32),Z2458,Z3880⟩,⟨Z512,Z1769,Z2761,(R (R Z3977 u56 56) u79 79)⟩,⟨(R u32 Z783 32),(R Z1983 u55 55),(R (R (R Z3226 u110 110) u125 125) u128 128),(R Z4137 u56 56)⟩,⟨(R u29 Z1032 29),Z2179,Z3661,(R u29 Z1032 29)⟩⟩,⟨⟨Z277,(R (R (R u29 Z1471 29) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3909⟩,⟨Z565,(R u34 Z1811 34),Z2901,Z4007⟩,⟨(R (R Z828 u79 79) u96 96),Z2040,Z3327,Z4157⟩,⟨(R u82 Z1109 82),Z2231,Z3726,(R u82 Z1109 82)⟩⟩,⟨⟨Z333,(R (R Z1548 u93 93) u96 96),(R (R Z2641 u119 119) u123 123),Z3931⟩,⟨(R u29 Z632 29),Z1874,(R u57 Z2968 57),Z4101⟩,⟨(R u82 Z909 82),Z2059,Z3465,(R u82 Z909 82)⟩,⟨Z1227,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3773,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 (R u29 Z1254 29) 57),Z2330,Z3793⟩,⟨Z392,(R u32 Z1624 32),Z2655,Z3938⟩,⟨Z653,Z1882,Z3004,Z4107⟩,⟨Z917,(R u57 Z2067 57),Z3493,Z917⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1332 82),(R u63 Z2390 63),Z3858⟩,⟨(R u65 Z447 65),(R u98 Z1739 98),Z2710,(R Z3961 u79 79)⟩,⟨Z726,(R u34 Z1922 34),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4125⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3617,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u91 Z1428 91),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3885⟩,⟨Z530,Z1781,Z2782,Z3994⟩,⟨(R u32 Z793 32),(R (R Z2008 u111 111) u119 119),(R u63 Z3267 63),Z4143⟩,⟨(R (R Z1070 u87 87) u93 93),Z2211,Z3683,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨Z307,(R u32 (R u29 Z1503 29) 32),(R u98 (R u82 Z2587 82) 98),(R Z3914 u56 56)⟩,⟨(R Z613 u108 108),(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z4014⟩,⟨(R u18 (R u1 Z840 1) 18),Z2045,Z3339,(R Z4164 u56 56)⟩,⟨(R u23 Z1132 23),Z2241,Z3742,(R u23 Z1132 23)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1293 18),Z2337,Z3809⟩,⟨Z403,(R u32 (R Z1631 u31 31) 32),Z2678,Z3942⟩,⟨(R (R Z670 u79 79) u93 93),Z1893,(R Z3015 u121 121),Z4112⟩,⟨(R u91 Z951 91),(R u57 Z2080 57),Z3500,(R u91 Z951 91)⟩⟩,⟨⟨Z173,(R u95 (R u91 Z1373 91) 95),(R u63 Z2398 63),Z3866⟩,⟨Z455,Z1746,(R (R Z2726 u55 55) u61 61),(R Z3970 u79 79)⟩,⟨(R Z748 u31 31),(R u98 Z1943 98),Z3196,(R Z4129 u56 56)⟩,⟨(R u82 Z1010 82),(R u34 Z2134 34),Z3632,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1440,Z2488,(R Z3897 u79 79)⟩,⟨Z542,Z1792,Z2793,Z3998⟩,⟨Z814,Z2013,(R u63 (R u32 Z3274 32) 63),Z4149⟩,⟨(R u18 Z1083 18),(R (R Z2222 u111 111) u123 123),Z3689,(R u18 Z1083 18)⟩⟩,⟨⟨(R u23 Z314 23),(R u29 Z1510 29),(R (R Z2615 u55 55) u59 59),(R Z3919 u79 79)⟩,⟨(R Z617 u108 108),Z1852,(R u57 Z2932 57),Z4081⟩,⟨(R u82 (R u65 Z866 65) 82),Z2052,Z3427,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2276,Z3756,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1303 18),Z2343,Z3817⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1669 1) 34),Z2682,Z3951⟩,⟨Z700,(R Z1901 u97 97),Z3091,Z4116⟩,⟨(R u18 Z971 18),Z2097,Z3543,(R u18 Z971 18)⟩⟩,⟨⟨Z185,(R u32 Z1406 32),Z2435,Z3875⟩,⟨Z498,Z1763,(R (R Z2750 u119 119) u125 125),(R Z3974 u79 79)⟩,⟨Z778,Z1971,(R Z3201 u61 61),Z4134⟩,⟨Z1023,Z2170,Z3641,Z1023⟩⟩,⟨⟨(R u65 Z238 65),(R u29 Z1464 29),(R (R Z2539 u97 97) u121 121),Z3906⟩,⟨(R u91 Z554 91),(R u34 Z1800 34),Z2805,Z4004⟩,⟨(R (R Z824 u79 79) u96 96),(R Z2034 u56 56),Z3321,Z4153⟩,⟨(R u18 Z1094 18),Z2228,Z3722,(R u18 Z1094 18)⟩⟩,⟨⟨Z318,Z1545,Z2623,Z3928⟩,⟨(R u29 Z628 29),Z1867,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4093⟩,⟨(R u82 Z903 82),Z2056,Z3462,(R u82 Z903 82)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z2300 u61 61),Z3762,(R u32 (R u23 Z1187 23) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1323 82),Z2354,Z3837⟩,⟨(R u1 Z424 1),(R u34 (R Z1729 u2 2) 34),Z2697,Z3956⟩,⟨(R Z721 u110 110),(R u34 Z1911 34),(R Z3096 u59 59),(R Z4120 u56 56)⟩,⟨(R u18 Z983 18),(R (R Z2115 u97 97) u121 121),Z3613,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1413 32),Z2459,Z3881⟩,⟨Z513,Z1777,Z2762,(R Z3979 u79 79)⟩,⟨(R u32 Z785 32),(R Z1984 u55 55),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4139⟩,⟨(R u29 (R u23 Z1037 23) 29),(R Z2191 u59 59),Z3665,(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨Z281,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3910⟩,⟨Z575,(R u34 Z1813 34),(R (R Z2906 u119 119) u128 128),Z4008⟩,⟨Z830,Z2041,Z3328,(R Z4158 u56 56)⟩,⟨(R u82 Z1113 82),Z2233,Z3733,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R u32 Z1617 32),(R (R Z2642 u119 119) u123 123),Z3932⟩,⟨Z633,Z1875,(R u57 Z2969 57),Z4103⟩,⟨(R u82 Z910 82),Z2060,Z3467,(R u82 Z910 82)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z2324 u110 110) u111 111),Z3774,(R (R Z1229 u87 87) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
