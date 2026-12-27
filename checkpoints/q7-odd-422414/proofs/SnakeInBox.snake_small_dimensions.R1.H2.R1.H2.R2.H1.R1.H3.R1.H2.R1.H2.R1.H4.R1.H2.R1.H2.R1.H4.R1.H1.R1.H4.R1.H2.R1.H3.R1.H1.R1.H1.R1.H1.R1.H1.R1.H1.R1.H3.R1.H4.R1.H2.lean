import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2452349 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14027399313) (lf 119859250413626) (lf 141838208024582)) (node (lf 118207768879251) (lf 68725718605853) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499303) (lf 15906513073) (lf 1499303) (lf 1499303)) (node (lf 103366643761306) (lf 3522871) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 7305658333200028598407) (lf 16443416787) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1269787) (lf 139103053652125) (lf 1269787) (lf 1269787)) (node (lf 1450033) (lf 16712114419) (lf 1450033) (lf 1450033)) (node (lf 1441187618913386528) (lf 3440987) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 7453250302387237781643) (lf 1777753) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 981886983751221386) (lf 1013431976714764448) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 2007219) (lf 1693419988130136120) (lf 2007219) (lf 2007219)) (node (lf 13490512007) (lf 3424633) (lf 13490512007) (lf 13490512007))) (node (node (lf 12013723795) (lf 136904298930329) (lf 12013723795) (lf 12013723795)) (node (lf 53328528744465) (lf 2040041) (lf 53328528744465) (lf 53328528744465)) (node (lf 66524816023607) (lf 139104060407996) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315628109) (lf 117657945423896) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 9799024774) (lf 63228026216531) (lf 123159932829786) (lf 9799024774)) (node (lf 118209782145171) (lf 123709890977997) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400875) (lf 15839396016) (lf 1400875) (lf 1400875)) (node (lf 68723839311931) (lf 3375425) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 109960827576454) (lf 9003002018649834406036) (lf 109960827576454) (lf 109960827576454)) (node (lf 50031738707987) (lf 15101321431) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953460881) (lf 16712114389) (lf 12953460881) (lf 12953460881)) (node (lf 106115490054304) (lf 3490145) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 9731956875) (lf 66526963769369) (lf 9731956875) (lf 9731956875)) (node (lf 8117288054694580748428) (lf 1859683) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2007229) (lf 1121531563521933496) (lf 2007229) (lf 2007229)) (node (lf 14564270279) (lf 3187075) (lf 14564270279) (lf 14564270279))) (node (node (lf 14161436819) (lf 9150562459341049888920) (lf 14161436819) (lf 14161436819)) (node (lf 106113677893785) (lf 15906463915) (lf 106113677893785) (lf 106113677893785)) (node (lf 12416639129) (lf 3293443) (lf 12416639129) (lf 12416639129)) (node (lf 14832771277) (lf 123155772080156) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 10134560903) (lf 120410819158163) (lf 10134560903) (lf 10134560903)) (node (lf 84628054252200188107210772) (lf 121510733389981) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1400971) (lf 1666395641519816754) (lf 1400971) (lf 1400971)) (node (lf 12685107357) (lf 3522881) (lf 12685107357) (lf 12685107357))) (node (node (lf 11476770955) (lf 122610110882003) (lf 11476770955) (lf 11476770955)) (node (lf 102814874558603) (lf 1585320401323098144) (lf 102814874558603) (lf 102814874558603)) (node (lf 12550856883) (lf 16712130775) (lf 12550856883) (lf 12550856883)) (node (lf 1679561) (lf 3309933) (lf 1679561) (lf 1679561))) (node (node (lf 6493974569610265067656) (lf 136903762043081) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8117414157133615890572) (lf 15638225063) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1396146674501828630) (lf 1711436585663037532) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 15638077641) (lf 3441021) (lf 15638077641) (lf 15638077641))) (node (node (lf 14295408787) (lf 1558295504352788506) (lf 14295408787) (lf 14295408787)) (node (lf 106113677861009) (lf 15839346858) (lf 106113677861009) (lf 106113677861009)) (node (lf 16711622809) (lf 3260681) (lf 16711622809) (lf 16711622809)) (node (lf 663623) (lf 1753174) (lf 663623) (lf 663623)))) (node (node (node (lf 13355835527) (lf 1089990970819895442) (lf 13355835527) (lf 13355835527)) (node (lf 7969822190145161576596) (lf 139103322218701) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11812552870) (lf 1108019665061036210) (lf 11812552870) (lf 11812552870)) (node (lf 139101174472861) (lf 3359063) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 13624270987) (lf 8191327264458147414166) (lf 13624270987) (lf 13624270987)) (node (lf 120409073868939) (lf 123710025179345) (lf 120409073868939) (lf 120409073868939)) (node (lf 16308920467) (lf 2023607) (lf 16308920467) (lf 16308920467)) (node (lf 1630279) (lf 3506547) (lf 1630279) (lf 1630279))) (node (node (lf 3422773267) (lf 123709622493337) (lf 3422773267) (lf 3422773267)) (node (lf 35736342732817) (lf 135255501324486) (lf 35736342732817) (lf 35736342732817)) (node (lf 1107986675685179542) (lf 139104664527069) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1663051) (lf 1179664) (lf 1663051) (lf 1663051))) (node (node (lf 14295474325) (lf 68725987057755) (lf 14295474325) (lf 14295474325)) (node (lf 368681) (lf 2072813) (lf 368681) (lf 368681)) (node (lf 1414163272302936090) (lf 3309867) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 123709085556881) (lf 2031736) (lf 123709085556881) (lf 123709085556881))))) (node (node (node (node (lf 1138823) (lf 15101206673) (lf 136352327729216) (lf 1138823)) (node (lf 100615582834823) (lf 68725987057749) (lf 100615582834823) (lf 100615582834823)) (node (lf 1368199) (lf 15638077617) (lf 1368199) (lf 1368199)) (node (lf 102816283967642) (lf 3359035) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 9740205152083120300038) (lf 14832836821) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 32437539397651) (lf 9298167940976811344076) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953460881) (lf 16980549875) (lf 12953460881) (lf 12953460881)) (node (lf 1441187618644951072) (lf 3318163) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 86321394720907) (lf 66526963769431) (lf 86321394720907) (lf 86321394720907)) (node (lf 33537319477275) (lf 1013431976714698912) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548473) (lf 1693419987324829752) (lf 1548473) (lf 1548473)) (node (lf 14430036103) (lf 3449251) (lf 14430036103) (lf 14430036103))) (node (node (lf 14161207443) (lf 136903761928345) (lf 14161207443) (lf 14161207443)) (node (lf 53330676293657) (lf 1908937) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524279136281) (lf 2023647) (lf 66524279136281) (lf 66524279136281)) (node (lf 14027432139) (lf 123155503644696) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 4764803079) (lf 133605092925651) (lf 138553095848026) (lf 4764803079)) (node (lf 118209782145159) (lf 139103053766869) (lf 118209782145159) (lf 118209782145159)) (node (lf 163830185680906) (lf 15570960560) (lf 163830185680906) (lf 163830185680906)) (node (lf 68723570860061) (lf 3408193) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 2885902347) (lf 1540279456911474758) (lf 2885902347) (lf 2885902347)) (node (lf 50031738707979) (lf 14967070935) (lf 50031738707979) (lf 50031738707979)) (node (lf 1466419) (lf 16712130803) (lf 1466419) (lf 1466419)) (node (lf 106115489988768) (lf 3514795) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 9731956871) (lf 66526426767385) (lf 9731956871) (lf 9731956871)) (node (lf 8117414157133615939732) (lf 2900067) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2007189) (lf 1121531563521802424) (lf 2007189) (lf 2007189)) (node (lf 15638012103) (lf 3375485) (lf 15638012103) (lf 15638012103))) (node (node (lf 7748434236364146507923) (lf 1558296054712647754) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 123705863938201) (lf 15235375275) (lf 123705863938201) (lf 123705863938201)) (node (lf 16711622839) (lf 3514795) (lf 16711622839) (lf 16711622839)) (node (lf 15906513101) (lf 1490998) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 11208302727) (lf 133605092909203) (lf 11208302727) (lf 11208302727)) (node (lf 84628054252200188107210760) (lf 139103053766813) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7315234859) (lf 1666395641519685682) (lf 7315234859) (lf 7315234859)) (node (lf 16980091067) (lf 3547567) (lf 16980091067) (lf 16980091067))) (node (node (lf 13624254603) (lf 119311441748167) (lf 13624254603) (lf 13624254603)) (node (lf 120407060603019) (lf 1585320401323032608) (lf 120407060603019) (lf 120407060603019)) (node (lf 12282388627) (lf 2023667) (lf 12282388627) (lf 12282388627)) (node (lf 1745097) (lf 3285391) (lf 1745097) (lf 1745097))) (node (node (lf 7674638256168252850316) (lf 119311441666201) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1318945) (lf 15637995687) (lf 1318945) (lf 1318945)) (node (lf 1396146674501730326) (lf 1711436585663037500) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 14027399305) (lf 3506557) (lf 14027399305) (lf 14027399305))) (node (node (lf 10537345173) (lf 122610379350171) (lf 10537345173) (lf 10537345173)) (node (lf 123705863905425) (lf 15168258218) (lf 123705863905425) (lf 123705863905425)) (node (lf 1531963) (lf 3277077) (lf 1531963) (lf 1531963)) (node (lf 1712209) (lf 1785946) (lf 1712209) (lf 1712209)))) (node (node (node (lf 11208417415) (lf 6241853525) (lf 11208417415) (lf 11208417415)) (node (lf 7969822186296669536392) (lf 123709890863261) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11812552846) (lf 1108019114164240562) (lf 11812552846) (lf 11812552846)) (node (lf 16980091037) (lf 3490135) (lf 16980091037) (lf 16980091037))) (node (node (lf 11476885643) (lf 9076770979996205891734) (lf 11476885643) (lf 11476885643)) (node (lf 981870491076804746) (lf 123710025113761) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1515699) (lf 16577650871) (lf 1515699) (lf 1515699)) (node (lf 5839069255) (lf 3539315) (lf 5839069255) (lf 5839069255))) (node (node (lf 10403094675) (lf 136903762026649) (lf 10403094675) (lf 10403094675)) (node (lf 53328528777233) (lf 135255501324454) (lf 53328528777233) (lf 53328528777233)) (node (lf 1107986125593821334) (lf 139104597410012) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14698520779) (lf 1245208) (lf 14698520779) (lf 14698520779))) (node (node (lf 1237015) (lf 53332555816989) (lf 1237015) (lf 1237015)) (node (lf 1368103) (lf 1941709) (lf 1368103) (lf 1368103)) (node (lf 103916399583387) (lf 3277107) (lf 103916399583387) (lf 103916399583387)) (node (lf 14027432081) (lf 2064508) (lf 14027432081) (lf 14027432081))))) (node (node (node (node (lf 1204359) (lf 1008921229187940496) (lf 123159664394326) (lf 1204359)) (node (lf 118207768879239) (lf 68725987057693) (lf 118207768879239) (lf 118207768879239)) (node (lf 12282290311) (lf 15839592656) (lf 12282290311) (lf 12282290311)) (node (lf 1548349) (lf 3440955) (lf 1548349) (lf 1548349))) (node (node (lf 84122371432583) (lf 16443449557) (lf 84122371432583) (lf 84122371432583)) (node (lf 32437539397643) (lf 8265136760400524181660) (lf 32437539397643) (lf 32437539397643)) (node (lf 1581233) (lf 16443662549) (lf 1581233) (lf 1581233)) (node (lf 869298094524989600) (lf 3408225) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 112710479126669) (lf 53332287348761) (lf 112710479126669) (lf 112710479126669)) (node (lf 51129505521691) (lf 1013431976446263456) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515669) (lf 136905641238745) (lf 1515669) (lf 1515669)) (node (lf 117661167575174) (lf 3506553) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 12013756563) (lf 9150593986187843240136) (lf 12013756563) (lf 12013756563)) (node (lf 53330676293649) (lf 15906660555) (lf 53330676293649) (lf 53330676293649)) (node (lf 66524816023577) (lf 2015454) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832738507) (lf 136349643374616) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 2617434119) (lf 118211795902611) (lf 136354475212896) (lf 2617434119)) (node (lf 1253401) (lf 121510733455517) (lf 1253401) (lf 1253401)) (node (lf 12550758539) (lf 1990771) (lf 12550758539) (lf 12550758539)) (node (lf 68723839311901) (lf 3440961) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 9597722763) (lf 1540279456911474710) (lf 9597722763) (lf 9597722763)) (node (lf 102814874558611) (lf 123160269373654) (lf 102814874558611) (lf 102814874558611)) (node (lf 63225878470707) (lf 2040055) (lf 63225878470707) (lf 63225878470707)) (node (lf 106115221553312) (lf 3539297) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 79174434898054) (lf 136903762043093) (lf 79174434898054) (lf 79174434898054)) (node (lf 8117414157133615939724) (lf 1990883) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1499191) (lf 1121531562716496056) (lf 1499191) (lf 1499191)) (node (lf 13490512009) (lf 3391869) (lf 13490512009) (lf 13490512009))) (node (node (lf 1243039678521843730) (lf 1558296054712647706) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 106113677893777) (lf 15839543498) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953526425) (lf 3547567) (lf 12953526425) (lf 12953526425)) (node (lf 14027432077) (lf 1523770) (lf 14027432077) (lf 14027432077)))) (node (node (node (lf 10134610055) (lf 133605361344659) (lf 10134610055) (lf 10134610055)) (node (lf 6789122479188201341064) (lf 139103322218709) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11879669927) (lf 1666395090623021106) (lf 11879669927) (lf 11879669927)) (node (lf 12953559197) (lf 3178821) (lf 12953559197) (lf 12953559197))) (node (node (lf 10403045515) (lf 122610110881991) (lf 10403045515) (lf 10403045515)) (node (lf 120409073885339) (lf 1585320401054597152) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824083) (lf 16577880279) (lf 12550824083) (lf 12550824083)) (node (lf 1745101) (lf 3359091) (lf 1745101) (lf 1745101))) (node (node (lf 7674638256168252850312) (lf 136903762043033) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 35736342732825) (lf 16577749159) (lf 35736342732825) (lf 35736342732825)) (node (lf 1107986675685277862) (lf 1711436585662906428) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15638143177) (lf 3539325) (lf 15638143177) (lf 15638143177))) (node (node (lf 117108525703317) (lf 990912328639266970) (lf 117108525703317) (lf 117108525703317)) (node (lf 123708011454617) (lf 1941613) (lf 123708011454617) (lf 123708011454617)) (node (lf 1414163272303001642) (lf 3522841) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6510223377) (lf 1835104) (lf 6510223377) (lf 6510223377)))) (node (node (node (lf 13355901063) (lf 14564368595) (lf 13355901063) (lf 13355901063)) (node (lf 7969822190145161576584) (lf 139103322218653) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11812520078) (lf 2007157) (lf 11812520078) (lf 11812520078)) (node (lf 1441187618913452080) (lf 3539287) (lf 1441187618913452080) (lf 1441187618913452080))) (node (node (lf 13624369291) (lf 9076798002144061472918) (lf 13624369291) (lf 13624369291)) (node (lf 981886983818403986) (lf 123709890896033) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548467) (lf 1693419988130267224) (lf 1548467) (lf 1548467)) (node (lf 5839052807) (lf 3375481) (lf 5839052807) (lf 5839052807))) (node (node (lf 14161191059) (lf 136904298930377) (lf 14161191059) (lf 14161191059)) (node (lf 53330676293661) (lf 135255098441894) (lf 53330676293661) (lf 53330676293661)) (node (lf 1515577) (lf 139104597409980) (lf 1515577) (lf 1515577)) (node (lf 14698504331) (lf 100065759117336) (lf 14698504331) (lf 14698504331))) (node (node (lf 47832447000599) (lf 68725718605909) (lf 47832447000599) (lf 47832447000599)) (node (lf 161630893957126) (lf 16980484301) (lf 161630893957126) (lf 161630893957126)) (node (lf 103366643826858) (lf 3359031) (lf 103366643826858) (lf 103366643826858)) (node (lf 15101206729) (lf 105565330604086) (lf 15101206729) (lf 15101206729))))) (node (node (node (node (lf 1204363) (lf 1728595) (lf 136353804124246) (lf 1204363)) (node (lf 118209782161559) (lf 123709890978005) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288670217) (lf 15839592624) (lf 3288670217) (lf 3288670217)) (node (lf 35738222026781) (lf 3522875) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 110511187435657) (lf 16443482325) (lf 110511187435657) (lf 110511187435657)) (node (lf 50031738724379) (lf 15101321435) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450129) (lf 16980582645) (lf 1450129) (lf 1450129)) (node (lf 106115490054320) (lf 3440993) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 112159850864778) (lf 66526426882073) (lf 112159850864778) (lf 112159850864778)) (node (lf 6936696433977169445004) (lf 1013430876934635680) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 2007225) (lf 1121531563521933528) (lf 2007225) (lf 2007225)) (node (lf 5436416009) (lf 3539321) (lf 5436416009) (lf 5436416009))) (node (node (lf 14161240211) (lf 8265118743802991411352) (lf 14161240211) (lf 14161240211)) (node (lf 88521223381137) (lf 15906660523) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953526455) (lf 3162371) (lf 12953526455) (lf 12953526455)) (node (lf 15906480331) (lf 1277980) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 9597689991) (lf 133605361361107) (lf 9597689991) (lf 9597689991)) (node (lf 31338296188951) (lf 139103053766861) (lf 31338296188951) (lf 31338296188951)) (node (lf 1532075) (lf 1666395641519816786) (lf 1532075) (lf 1532075)) (node (lf 12953559227) (lf 3506497) (lf 12953559227) (lf 12953559227))) (node (node (lf 10403029131) (lf 1540279456911376406) (lf 10403029131) (lf 10403029131)) (node (lf 120407060603027) (lf 1843297) (lf 120407060603027) (lf 120407060603027)) (node (lf 1378133375436873746) (lf 16712130743) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 178126521466952) (lf 3260771) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 44533509398537) (lf 119311441764505) (lf 44533509398537) (lf 44533509398537)) (node (lf 8117414155484147122316) (lf 15638225095) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1396146674501828646) (lf 2072701) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 14564335817) (lf 3416479) (lf 14564335817) (lf 14564335817))) (node (node (lf 86321931657363) (lf 1558296054712582170) (lf 86321931657363) (lf 86321931657363)) (node (lf 123708011454621) (lf 15839543466) (lf 123708011454621) (lf 123708011454621)) (node (lf 16711688377) (lf 3383707) (lf 16711688377) (lf 16711688377)) (node (lf 15906611405) (lf 1572928) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 11208351879) (lf 981902380739747986) (lf 11208351879) (lf 11208351879)) (node (lf 7969714099905612644488) (lf 123709890928797) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11879637135) (lf 1108019665061036242) (lf 11879637135) (lf 11879637135)) (node (lf 16980123837) (lf 3293509) (lf 16980123837) (lf 16980123837))) (node (node (lf 11476787339) (lf 122609976631495) (lf 11476787339) (lf 11476787339)) (node (lf 120409073868947) (lf 123710025212113) (lf 120409073868947) (lf 120409073868947)) (node (lf 16308986035) (lf 2023639) (lf 16308986035) (lf 16308986035)) (node (lf 14228750536) (lf 3424627) (lf 14228750536) (lf 14228750536))) (node (node (lf 5570207763) (lf 136904298930389) (lf 5570207763) (lf 5570207763)) (node (lf 53328528777241) (lf 15235342503) (lf 53328528777241) (lf 53328528777241)) (node (lf 1107986675685277846) (lf 1711436585126035516) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14564270217) (lf 3383707) (lf 14564270217) (lf 14564270217))) (node (node (lf 14295441557) (lf 1810525) (lf 14295441557) (lf 14295441557)) (node (lf 1008894837687255184) (lf 200118431744044) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1414163272303001626) (lf 3309863) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15101206733) (lf 1982578) (lf 15101206733) (lf 15101206733)))) (node (node (node (lf 13356032135) (lf 14832804051) (lf 13356032135) (lf 13356032135)) (node (lf 7969822190145161560200) (lf 139103053717661) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11409866894) (lf 68727597867123) (lf 11409866894) (lf 11409866894)) (node (lf 1441187618913452064) (lf 3359067) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 13624500363) (lf 9076798001593970114710) (lf 13624500363) (lf 13624500363)) (node (lf 981886983818403978) (lf 1013431976714764496) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1466517) (lf 1693419988130267192) (lf 1466517) (lf 1466517)) (node (lf 14430052551) (lf 3408249) (lf 14430052551) (lf 14430052551))) (node (node (lf 10403111059) (lf 123709622395033) (lf 10403111059) (lf 10403111059)) (node (lf 35736342700049) (lf 1908841) (lf 35736342700049) (lf 35736342700049)) (node (lf 35737953558553) (lf 139104597278908) (lf 35737953558553) (lf 35737953558553)) (node (lf 119860459298954) (lf 105563317338136) (lf 119860459298954) (lf 119860459298954))) (node (node (lf 100615582834835) (lf 68725718605901) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282290311) (lf 15906709681) (lf 12282290311) (lf 12282290311)) (node (lf 103366643826842) (lf 3506487) (lf 103366643826842) (lf 103366643826842)) (node (lf 123709085524113) (lf 136351656640566) (lf 123709085524113) (lf 123709085524113))))))
set_option maxRecDepth 65536 in
private def p2452349 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe42207c1cf036d 0x10460d1839186da 0xe34209c3c30781 0x105e0d1833f082b) (w 0x6da20cc2cd05b1 0xf0c1d3425384a6 0xd0415a83a78782 0x106e1eb83bc8783)) (q (w 0xdf21c1c3d70705 0xdac1e2441b8836 0x1076087811e878b 0x107e04180ff02b1) (w 0x53a210c10f07d9 0xe0c1c4442382c2 0x109e17c8304884b 0xd32214c2e1060d))) (q (q (w 0xcc6170833104aa 0xe92215c2f905d9 0xd921d2c3cd079e 0x3ac1fa442d866e) (w 0xdbe1b783ca885f 0xb12218c3ab0751 0xf3c1c5443383fa 0xf5c1cf4435879a)) (q (w 0x2b40588008873f 0x10e61cf83ca886f 0xa5614c8295036d 0x462129c24f04a5) (w 0x1c05e443b8202 0xf5c1be40bd817e 0xdf61e28340817f 0x55a1e2c4150681)))) (q (q (q (w 0xdac1bf443d8676 0xe661eb839886d7 0xdf41cd443f877a 0x1106080815a86fb) (w 0xf32221c28f036d 0x9541a543cd879e 0xf3e01a811e84ab 0xbc2222c10f0231)) (q (w 0x4940d34447821e 0x112e16682ee8893 0x11361fd81fd0529 0xf3e08683cf0301) (w 0xc2a227c10d0235 0xeda228c1cf03aa 0x1421c2c3850786 0xed21dbc031006e))) (q (q (w 0x10d40cf43c387ae 0xdbc1da43d786aa 0x4ec0a1817e86df 0xd441e683be876b) (w 0xf241b34351867e 0xefe124834086cf 0xf261fd831f07f1 0xd0a21ac31f0625)) (q (w 0xf92229c1530836 0xe1a22ac15f02c2 0xc7c1aa436d86da 0xefe0b183be870f) (w 0xbca22bc3830795 0x81222cc03b007a 0x116e183830903a2 0xe601b803905e5))))) (q (q (q (q (w 0x46a22ec2f905dd 0xbe41ad445f821e 0x118e0b083ee88c3 0xd6a221c28b0885) (w 0x5da232c3610292 0xb8c1824467825a 0x100e0b1840288d3 0x6da144c289036d)) (q (w 0x9740db446b8446 0xd1c0a3834c84bb 0xa1e143828888db 0x6aa144c2470681) (w 0xe52237c1ad0286 0xd9e0d7800106ce 0xd6a1cac1fd036d 0xcd41b24471844a))) (q (q (w 0x11ce1138316866b 0x67a099c13302ad 0xf140cf4475831a 0x11de170830a878b) (w 0x6da23cc32d0691 0x97212fc25f04b2 0x7dc1ca425d84ae 0x5040a4817c83ef)) (q (w 0xc5c0a0831a872b 0x11f6192831688f7 0x26a1b5c36b0735 0xeac1cd407780ee) (w 0xeb41c884748737 0xe061c9838088ff 0xd5a240c18b02ed 0xea61d483ab07a6)))) (q (q (q (w 0x11ea1d5c2fb036d 0x712241c2cd0666 0x712242c1df0006 0xb64243c2db003e) (w 0x122e17083468913 0xcf20d7c397035d 0x7ec1844397874e 0x123e03a8228891b)) (q (w 0x77a23fc47f0561 0x124617782ed007e 0xb12249c415033d 0xd9224ac2c30446) (w 0x115c1aa44978666 0x55c00d81548933 0x122e196848a8937 0xdd2000c3690001))) (q (q (w 0xecc1d743698726 0xdc61d9837086eb 0x6ba000c3a30001 0x70c10b41af8746) (w 0x12021c9c0690012 0x61c0cf43a3814e 0xece0f78308875f 0x120610b80690631)) (q (w 0x12761a0843f0459 0xc6a10fc21f08e5 0x9ba110c3190442 0xa0405383570872) (w 0x6ec1b3426f8316 0x10541a141bb837a 0xc1409082df0346 0x5b40d441bd8612)))))) (q (q (q (q (q (w 0xd5e21c826c8687 0xd921b3c07d0939 0xd5c1aa4415865a 0x221abc18b014e) (w 0x58c1b34439802e 0x11ce19c836486cf 0x6be17b81af0761 0x119217bc28106ad)) (q (w 0x6411f435785fa 0xec617c8464847f 0xa7e14f82a1036d 0x88c23842a186c2) (w 0x11c6071819e88cb 0xc1a24ec1290355 0xbb20e8c30903a2 0x76c176449f859a))) (q (q (w 0x4a40d642ed85f6 0x128e1d282b08943 0xb6e16e81cb05b5 0x12960c1813d0301) (w 0x73e0e781d5084d 0xb0a253c0b10301 0x1c10b44a983ee 0xccc20c44ab83be)) (q (w 0x109e17184268833 0xa46148828d036d 0xa140c583a90565 0x56c09d81588753) (w 0x94412681b6895b 0xcb4170846c849b 0x98c12d81b684a3 0x88c0f4840e895f)))) (q (q (q (w 0x12c617d8304881f 0x682259c189033d 0x4c40bf44b58312 0x12e6193848a896f) (w 0xc5a258c1f70961 0xe9c15844818902 0x73c23281b6874f 0x10441d641cf85f2)) (q (w 0x86610e82188823 0xee21cbc3970569 0x82411644658736 0x8ae104822a8977) (w 0xc1225ec31f0789 0xd6a25fc1b703de 0xd1617e8305068a 0x221adc1470351))) (q (q (w 0x11fa031c01b00c6 0x5941ff447f850a 0x60e087818287ff 0x6da260c2cd05e5) (w 0x46214bc29b052e 0xb84258429b824a 0xc5a261c25704ba 0x47210ec225043a)) (q (w 0x44402044c58096 0x131e093811a8083 0x95e12b84b104b9 0x77a258c1270239) (w 0x132617982ef03ce 0x3420cac1950685 0x6da02dc0cd00b6 0x1940be41d583aa))))) (q (q (q (q (w 0x36c1f340658302 0xb7c07d845281b7 0x8f216cc2d905ba 0x18400442198432) (w 0x8f6080815880c3 0x6860c380d90341 0x53a229c12d0625 0x6416e44cb825a)) (q (w 0xc7c20544cd802e 0xeae22883aa899f 0x75609d81d50691 0xbca268c13b0695) (w 0x7520f3c2ef03ce 0xd94118848105da 0xcac18c8317043a 0x756195831909a2))) (q (q (w 0x46c08c80350871 0x1960c080650463 0xd020c0c31f05ed 0xce416e42ed874e) (w 0xcae16d81c485ef 0x5f21d3c2cd05b9 0xc2a21cc13b0286 0x4ec0ad44d183ee)) (q (w 0xcec07f815a89a7 0x6a60c781a889ab 0xf9a26bc10f0991 0x10840be44d9850a) (w 0x12c024800889b7 0x7e40ff81b689bb 0x5400d811c83f3 0xa92030c06103ff)))) (q (q (q (w 0xa7c0f482950886 0x6d41024227844e 0xa960138096840b 0x89e1ae822706c1) (w 0xac226fc2d10231 0xf6c1f780e30822 0x904257815d02de 0xc9c19683470692)) (q (w 0x7dc15f434784ee 0x138617c835c8823 0xfd41858121068d 0xc1420782fd04ba) (w 0x97617084b9081e 0xc9c1af814308f1 0x6da12ec2e104ba 0x9e41f942fd8402))) (q (q (w 0x12e608882f2868f 0x77c0da839308f5 0xe4e1668333007e 0x138e0db820f08f9) (w 0x240e0839303b6 0xfc16683330272 0x71400282168727 0x70c109800889cb)) (q (w 0x6dc0ed84e489cf 0x124410a800889d3 0x139c27481b10382 0xfc1c9831b0442) (w 0xba6166833305d2 0xe4e10a81dd0011 0x6fc0e0847b0956 0xba40f383330366))))))) (q (q (q (q (q (q (w 0x79c27184ab859a 0x138e19982cd05d2 0xc0e2820b08f9 0x12ac0db84e303be) (w 0xb3419982e903ce 0x11f616684b905d3 0xb3419984e708f5 0x12e617f811c8957)) (q (w 0xccc16684cd093e 0x12ac24481c505a6 0xba4166833308fa 0x85610a847a85a7) (w 0xfaa174c24706cd 0xf6c123836702ae 0x1a4031805d0136 0xc7423d8147040e))) (q (q (w 0x11f400482150902 0x7040e682db07e2 0xb4c0d981c9037e 0x176166833307f2) (w 0xb340ea409b8642 0x6da02ec05d0136 0x2204dc2fb05c6 0xc5c18c80690206)) (q (w 0x706199832100d3 0x26a034c33300d1 0xccc16e8069064a 0x44402e8419059a) (w 0xf9c21780ca8393 0x9ac053827704f2 0x3d41f741cd84e2 0x90c0b0809907ea)))) (q (q (q (w 0x104c19e833f0482 0xba41ed81cd0742 0x84c03383f307e2 0x40c21080090726) (w 0x81c031815707d6 0x52c191847b07f6 0xc740a08149028e 0xb740e0806907f2)) (q (w 0x106416f82cd0666 0x127c0ec811100ba 0xb3422e80638392 0xcc01e80ce80d3) (w 0x9bc1f381030012 0xc5c1f6820f07e6 0xc9409b813d027e 0xfec04d821f0442))) (q (q (w 0x106419982dd00d2 0xbd417981d900ba 0xce166806305de 0xccc04d81390441) (w 0x18c177805d0832 0xf8a019c033059a 0x103202ec243048e 0x17602e83e5048a)) (q (w 0x18e202824907c1 0x101a034c24907b5 0x55202ec05d00c6 0xdbc1a940638282) (w 0x47401b8118819f 0x6c412f8432806f 0x4de01983f6823b 0xd341a482250755))))) (q (q (q (q (w 0x12ec23283148297 0x3941fa41578412 0x4401440e587b2 0xa6039809e8023) (w 0x65204fc0e507dd 0x22c26a40e581d2 0x65600a823e8117 0xdf207fc0ff0959)) (q (w 0x121a0e0c22b063e 0x72620c8333059a 0x8c20e6c1e303bd 0xce411e41d58076) (w 0x78e0c5838683b3 0x192103c32b05b9 0xd4026420f821e 0x856043843c809b))) (q (q (w 0x2211ec2e7060d 0xd600a805f006a 0x12ea02fc1ff0011 0x540ac41ff848e) (w 0x4040aa4159802e 0xe1a124c339047f 0xe941c3425f86de 0x2dc118426b8562)) (q (w 0x9c6096815084df 0x6da067c0cf0621 0x42408c42d383f6 0xbc02342e781f6) (w 0x42a023c0d10196 0xae0ba81770056 0x42e04080850011 0x114a11fc363047d)))) (q (q (q (w 0x59423843198412 0x3f600680fc8643 0x46a191c0ad0011 0x10c020432b8222) (w 0x10605981dd0092 0x11e219ec049089d 0x26c184436785c2 0xdf6101830a86df)) (q (w 0x76e17d81db05e1 0x85a1a6c2e10699 0xc2a18dc31b0442 0x49423742d185a2) (w 0x5d21d0c0f50727 0xc7423042e785ce 0xb0c12c81f8874b 0x52c21441f98582))) (q (q (w 0x7bc0db414b85c2 0xc221d5c30908a2 0x88c1d543e185f2 0x7ee0fd82fc8757) (w 0x7640aa803700c1 0x1fc00440618202 0xf8e13b846085fb 0xc2a1f2c20108d1)) (q (w 0xa82100c2e30402 0x50c0aa42a187ca 0x3cc0fc4155827a 0x7e60b0819e81e7) (w 0x129a171c2090625 0xd8c20f410d821a 0xf9608082068627 0x11da1aac27906a9)))))) (q (q (q (q (q (w 0x90c1584405824e 0x11541ff83dc8563 0x115420183de87bb 0xffe03e83da87bf) (w 0xd2a201c3630935 0x5c61b1832702e2 0xfea0eec1dd05e1 0x1405d42f1868e)) (q (w 0x1d406440bb8006 0xbec24640c9851a 0x9561b18254851b 0x128217dc18f0685) (w 0x36c1ec40f181e2 0x38e07183da81b7 0x35e1ed80d707cd 0x3861ec80e107b5))) (q (q (w 0xc5a03fc07f0265 0x182099c2cd0666 0x37423f40618672 0x8160d98204864f) (w 0x660ca80190431 0x9a2089c11302e9 0x12a20bac2c5092a 0xfd20cac2c104b2)) (q (w 0xa040f1421981b6 0x966024832a83c7 0xd52071c0e307dd 0x31a134c2790946) (w 0x3741f3428181ce 0xc8e19180dd87de 0xf5a195c049098d 0x62c13543438312)))) (q (q (q (w 0x374058832284d7 0x14c01382d28163 0x10c02483b70192 0x62064c1270656) (w 0xe142334019800a 0xc8e1ff83f085a7 0xf5a1a3c41b04e1 0x2721c2c18d063e)) (q (w 0xff204ec097028a 0x3841fa43b787be 0xf7e1c884b481c3 0x11ba1d9c1e90765) (w 0x3741fa43fd8252 0x806093820087ff 0x89a203c2f903a1 0x1274070440d832e))) (q (q (w 0x3541f3441b81a6 0x131206ac3ef07b6 0x40c16e441f8206 0x61403242dd8386) (w 0xf62217c19f0242 0x68a06cc3e701b2 0x5b4224442f885e 0x78c22b83a28867)) (q (w 0x5dc22b838683c7 0x22c044800882ef 0xfaa044c33b02b6 0x5400c408b8646) (w 0x5ac031834a8033 0xb161d582c48647 0xd9a19dc4310569 0x7521a5c16b00c6))))) (q (q (q (q (w 0x10fc14441d5800e 0xbda0ffc1ff063e 0xc7c14443a38202 0xb4e16983188757) (w 0x77a12ec25d07f1 0xf741db41e583ca 0xa6614c8356876f 0xafc1ac84690529)) (q (w 0xf7617c822686b3 0x192217c10f085d 0x1960878125031e 0x152181c30309bd) (w 0x1272025c04b004a 0xa5c0ca4055831e 0xe541ae4195823a 0x3ac0ca435d8326))) (q (q (w 0x48416f841681d7 0xdea0cac309060a 0xce4220430586ea 0x8ae11583f286eb) (w 0x8a1a6c32d0699 0xdac1384023820e 0xa92083c07d045e 0x20c17e42a581ce)) (q (w 0x2640eb846a85fb 0x38c1fa41d7812a 0xdee17883f486d7 0x1460698051013d) (w 0xc22171c31f05c5 0x494030441783e6 0xff4070416782ce 0x7dc13343fd81a6)))) (q (q (q (w 0xd3423b822508a2 0x5ec137422586ce 0x99e06c83ee82f7 0x1fa16ec33705b9) (w 0xa3c1ab407f82d2 0xc8e1978322851f 0x322197c32f0695 0xfaa059c0b301ce)) (q (w 0xa9c20840c988c6 0x29e05383e881cf 0xb8e1f982e307f1 0x24088809b0895) (w 0x82c16e809b8832 0x4cc1668213046e 0x84c11b809a8267 0xb3416e83250906))) (q (q (w 0xbc068409b8266 0xffa017c0c1017a 0xfe205ec0d3019a 0x58425941338192) (w 0xc96040806a846f 0x862017c02f0195 0xb421a5c0e101ca 0x4ac1ba4117822e)) (q (w 0x22168c2c9062a 0xd8c0b4807f0626 0x88c20784be80ff 0xf6c0b283f88447) (w 0x63c0c880d48627 0x4fe09f80c686af 0xd5e1ab8127041d 0x46408b817b09ad)))))))) (q (q (q (q (q (q (q (w 0x108422f81830406 0xffc09e833d02e6 0x49c10780d300aa 0x49c20f843680ab) (w 0x4d402f81d6822f 0x5fc1da80cb008a 0x1cc0938117018e 0x644086835701a6)) (q (w 0x35423a405580aa 0x94202fc3ef07ce 0x17a06ac2e10446 0x17e1f783db02ca) (w 0x4ba08bc08703b1 0xc3c02c82cb060a 0x824171818104da 0xfc202cc3f907e6))) (q (q (w 0x5340ae8059022e 0xe1c1e583c3073e 0x59c1f7818d07f2 0x4841be80d880b3) (w 0xcfc0ce819f05be 0x104c02f8059022f 0xe1c1ea83d10722 0x59c1f7818d0792)) (q (w 0x4dc1fc83fb07ce 0xa1c14a829701aa 0x4b40f1405984ee 0x4be0c284da80bf) (w 0x45c032c06507dd 0xfac02f83ed0792 0xfcc14b83e700b2 0x104c1ea8391050e)))) (q (q (q (w 0x9dc1fb838707a2 0xfec01980d507f2 0x3d40d44117852a 0x574099816307b6) (w 0x6aa0b9c3f907d6 0xbd41a8417b824a 0x60e185830905be 0x60a0cec20905d1)) (q (w 0xfbc0bd82bd024a 0x5cc08b8185031a 0xfe41e4805f07da 0xfac01983f701aa) (w 0xa1c1f9827700b2 0xa5c1f3829507f6 0x3560c483ec80b3 0x65c24e411787de))) (q (q (w 0xadc213829482e7 0x60e130834c82f7 0xf6a0bdc17b0761 0xbba0d4c3f9048e) (w 0x75e18383090606 0x78e21481eb08ed 0xe9a0bcc49902f1 0x26c19a42478666)) (q (w 0x9b618f831884c3 0xc541888209099d 0x56e098815a850f 0x10ca041c08301fd) (w 0xb14161418f831e 0x6c00a841c852b 0x54e0b18152852f 0x43c21c83950691))))) (q (q (q (q (w 0x101c20642bd86c6 0xf72161c2f907c2 0x614162c3e1080e 0x74411383088597) (w 0x89e0b383ee83a3 0x30e06280c3070d 0xe041b682e70995 0x91c1fb40c5825a)) (q (w 0xb8e24b83f6848f 0x8e611d83630471 0x8a2110c22107ed 0x1c4252839500ce) (w 0x47402c80f280e3 0x124417f811a81e7 0x240da81110072 0xb340a081390902))) (q (q (w 0x73201cc09b06c6 0xd8c236403d807a 0xae40a3848a823b 0x73415c834c839b) (w 0x3440f68046839b 0x262068c1450286 0xa403981d30022 0xf6406f83da8023)) (q (w 0x67412483ea8053 0x4402383db027a 0x6041f3807901a2 0xcc1fb83c90412) (w 0xfe41fd83f307da 0xae415b817b054e 0xaa41f881cd0576 0x111a008c1f7036a)))) (q (q (q (w 0x12941188301007a 0xae415b82a700e2 0x80c00881f7021e 0xce03483f88023) (w 0xfda01ec13907ed 0xb341fb4047862e 0x1c610583f680d3 0xfda03cc21307ed)) (q (w 0x11ec1fb40d18666 0x4e624183f681bf 0xfda0a2c41907ed 0x127c1fb4181843e) (w 0x73610e83f6833b 0xfda0e4c1c907ed 0x13041fb41d38636 0x66186801883db))) (q (q (w 0xfda04dc09b07ed 0xe41fb41f784c2 0xd8c0a380628073 0x82e092814a80c7) (w 0x9c2109c1610709 0xeaa10ec389017e 0x304066421f8826 0x5b4078405b80b6)) (q (w 0xe2c1e683528183 0xacc0538408819b 0xe3c1c1843108ce 0x124c19f40a78712) (w 0x494162423b82c2 0x54407e814e84c3 0x53e1a5809e81fb 0x27c0cd82f90541)))))) (q (q (q (q (q (w 0x5b40cb81a482a3 0x86409483f501ae 0x106a06bc3ff01a6 0x35a094c0d70332) (w 0x394094415182a2 0x9b206bc0d702a2 0x78c0db412984be 0x11dc102815184ca)) (q (w 0x1f40a9416d88a2 0x15602a80d882a7 0x32a06cc191041d 0xb2a0ccc291015e) (w 0x5840d181f90242 0xa7c1d2823a834b 0xb1420382df030a 0xd92102c2f9060e))) (q (q (w 0x40c123423b8022 0x1a401c81d284bf 0x8841b7403981a2 0x1c2648115007a) (w 0x7dc17180110072 0x91c0a2806901a2 0x85c06f403984be 0x6dc0df81df000e)) (q (w 0x1a40f381ed01a2 0x1c4242403d8072 0x6cc01c81e703da 0x882038c069007a) (w 0x344023803d0282 0x139201ec07100d2 0x11e01c81390466 0x13940e180790011)))) (q (q (q (w 0x1a424881b10272 0xf40ce803f0072 0xfc0da8490807f 0x7c25c403f80d2) (w 0x26c0e281c9099a 0xfc0d98039057e 0x34403481cd0302 0xafa00fc0d10476)) (q (w 0x11c09c84e50136 0xe40db81ef03d6 0x134201fc01f007e 0x34416d81cb022a) (w 0x7c01e803900d2 0xc4140401f807e 0x26c15640318076 0xee0c982c48073))) (q (q (w 0x4e201ec02907dd 0xa9c1fa403f80f2 0x4940d083ee808f 0xf241cb40698242) (w 0xc1c22d82df051e 0xea41fd4071854e 0x1a403882f505f2 0xfb41f383d9026e)) (q (w 0x86415a83ad0722 0xaac1f88243054e 0xf6203cc3f9008e 0x11c03c809b83ea) (w 0xacc26c83fa80f3 0x11c15382190136 0xad412081708137 0x1e402382a70432))))) (q (q (q (q (w 0x110c1a240478136 0x7cc0b88263095e 0x11e03c809b008e 0xb84034816d08d9) (w 0xfb415382ab06c6 0x11c1d683d90722 0x892023c3e700f2 0x6841d7812102ba)) (q (w 0x1e41c983ee80f3 0x91415a83ad0722 0xfd41f683db03ea 0x86415583f107ce) (w 0x1e6153804701ee 0x7d404dc2450569 0x8641f883f507b6 0x34615582a7008e))) (q (q (w 0x4dc17c806900e1 0xa9c1fa81f507f2 0x1c6142826a80d3 0x4dc038806907f5) (w 0xfb41fc82a707ea 0x8641d6839107ce 0xa9c023807900ba 0x1761ec80d10556)) (q (w 0x82a034c21d075d 0x5ec1ac4079865a 0x37e19c80fe81a3 0x3de1ba813b03b1) (w 0x56209cc101065d 0xd8c00b801509a6 0x5e0bd83fa802b 0x6a4189803d0789)))) (q (q (q (w 0xc7c06f82fd0962 0xfbc1fc81370312 0xfc40018167002e 0xfb408280150552) (w 0x561b180fe8007 0x904095815707e5 0x7c0b583230806 0xfc415382f70592)) (q (w 0x7403d80030552 0x56a001c0150036 0x4140018363052e 0x71c02780228007) (w 0x5e069846e802b 0xabc00dc3fd06d5 0x394070401d811a 0xabc04f80db055e))) (q (q (w 0x13e12c80088047 0x23617982d70231 0xb141fd818907dd 0xfb4157809f024e) (w 0xca424540df830a 0x3fe0da84af01c3 0x14c02580430011 0x137406e80e301a6)) (q (w 0x5e2025c2af013e 0xc9413b80a101be 0xc7c0a3813b0452 0x2401f8099041a) (w 0xfec08481110216 0x34c21582f305ba 0x93c07083f900ea 0x49c06c83ed01c6))))))) (q (q (q (q (q (q (w 0xfe06e82af013e 0x8e4167823d0119 0x14e1278081041a 0x50c00480310235) (w 0x1d404b8099004a 0x2140274031849e 0xfc02984dd0062 0x38c06e812701a6)) (q (w 0x772018c2af013e 0xd841bd403f8222 0x21c189404f84ee 0x57408081d9065e) (w 0x4840b383ef0346 0x4cc19883da80a7 0xfbc0d1815d02be 0xe4402983eb024a))) (q (q (w 0xf62029c121075a 0xacc0fa8087824e 0x14e15483f500a6 0x14c1bd82f9009d) (w 0xf9c0cd82a90556 0xfcc029837b04f6 0x13e15483f50556 0x29a029c2c307dd)) (q (w 0x105c0c283ed04ee 0x694102803b0762 0xe412e82f9058a 0x74201dc05307d6) (w 0xbe41b1810102aa 0x13c15482ab0076 0x44409d80888077 0x14e21d810100c2)))) (q (q (q (w 0x1860f1824d0915 0xcc072834307dd 0xf2402f82ed07ce 0x83c1f6806107f2) (w 0xfcc0ae8143028e 0xfec1fa82f1009e 0xaac01c83eb0076 0x3c41ec405f8552)) (q (w 0x7e415983ef03ea 0xf4c01983910862 0xfe41aa826907aa 0x69c107811680c3) (w 0xf240304089830a 0xfac044814b07f6 0xbc41fd805300be 0xfcc1fa804f0076))) (q (q (w 0xaa4155803906c6 0x119c21281f88077 0x14e15483f4809f 0xbec09a80b102fd) (w 0x14c01d800501a6 0x11408a8050800b 0x10e411a82530042 0x2140128095013a)) (q (w 0x13741ff800900e6 0xec069814f05f6 0xffa002c0050552 0x34c002810d05f6) (w 0x36a002c2a90076 0x6ac010c12301ca 0x49c04f402581a6 0x14c154802500bf))))) (q (q (q (q (w 0x123c0db40618076 0x94c04c82a5028e 0xc4151406780ce 0x9403080d70766) (w 0x794154803b00a6 0x20403340318556 0x16c01780cb008a 0x34c15580730062)) (q (w 0x9404f83ff000a 0x1601d82a900a6 0x7a40138075036d 0x12c02880c7017a) (w 0x1c021804903aa 0xffc04f8061000a 0x14c01d80d3004a 0x8400b40058552))) (q (q (w 0xaa4029805f000f 0x4cc06240178076 0xfe413c838707aa 0x9541fd83ed07d6) (w 0x5240cd8191042a 0xffc1f98185027a 0xe40298005000e 0x5c154803b0556)) (q (w 0xec00d80050286 0x640fb40058552 0xd92003c005066e 0xd0200bc337000a) (w 0x10c404d40198482 0xab2012c1f30043 0x6a41f84027800a 0xb8408e402f800a)))) (q (q (q (w 0xbe01782410063 0x12f201cc00507e1 0xbe40de403b8312 0x7ec02e404382ca) (w 0x6141af828b0526 0xeb418e83910642 0x10c0f9809b0782 0x35425e404582ca)) (q (w 0x1160b2804507f6 0x6141af8273096d 0xeb418e83910642 0x10c0f9809b0782) (w 0x10e1fc804502ca 0x2c00a837106e5 0x8b4117805700da 0xa0c0d180910126))) (q (q (w 0xf041c883690732 0xc9c1e383bd05da 0x10c1fd83ab063e 0x3da005c3f902ca) (w 0xe4013800b00f6 0x2e11383f5005e 0x2c1fc816307d5 0x6f4012838e802b)) (q (w 0xdfa012c2f9034a 0x41c13881f10042 0xfec10f838c8043 0xfb40328025085e) (w 0xfe400a83eb0042 0x1404583f1005e 0x4dc00d83f50016 0x59411383b68017)))))) (q (q (q (q (q (w 0x12ec1d5840a802b 0x100200dc39d078e 0xfec0c4802583fe 0xfb2021c3ef033e) (w 0x6241c88045885e 0xc4c1d584bd078e 0xfac0b383fb07de 0x2c01c817b07f2)) (q (w 0x2c153801f005e 0x10c21783ee8093 0xfea021c16300fa 0x4942224025804a) (w 0x54c07d8043004a 0x6c1c8838104e2 0x5ec15383f902c6 0x2c01c804900fa))) (q (q (w 0x2c153801f005e 0x5600a81fe8037 0x6e41e182d10745 0x23c1d581c1077a) (w 0x8241fd801500f6 0x5ec017816707e6 0x2c153800507e2 0x541fd402587f2)) (q (w 0xfc40bd82a707e6 0x14012808b07f2 0x7c06983930016 0xf6c00582a70036) (w 0xe3c0f9833a8017 0x98200ac1a5037a 0xb8415e401b832e 0x22c0af8020803f)))) (q (q (q (w 0x4e41fa83ed07d6 0xb8408e8257003e 0x141f8800b005e 0xdac00fc13707de) (w 0x9626180308043 0x8400884050079 0x1e200fc01f0016 0x7c005802182de)) (q (w 0x21c23b400b87b6 0x1fa00fc1f303ea 0x8fa017c00b0082 0xc6005813102d2) (w 0xf22020c4b507f5 0xd04158831d07c6 0xe341c784130862 0xfbc0188133085e))) (q (q (w 0x141f883f90486 0xfec0c480ce8063 0x138417a812b0792 0x18c0aa803f0492) (w 0x81c164807f02d2 0x2c1b181010106 0x5201fc3ed000a 0xfc400ac24305f2)) (q (w 0x6241e24043800a 0xfac02183c907f6 0xc41f6803f0266 0xfc41f783f90486) (w 0xec40204031800a 0xeb409084210722 0xad4111815103b6 0x904131825b095e))))) (q (q (q (q (w 0xc400f82e104a2 0x1415683ef07ea 0xbac0eb401f8016 0x90c16c403185ca) (w 0x1ac1fc813300f6 0x9d409e803101fe 0x1bc05782110332 0x7141488009036e)) (q (w 0x2cc1f5841f051a 0xab401781270402 0x141f880d306c6 0x7c1fa809f07fe) (w 0x60c099401f8016 0xc1f2402f82ba 0xfb2001c00506c6 0xc3c1e783bb07be))) (q (q (w 0xdc16481550242 0xd8c03f80030202 0x8241fd83ef0016 0x941e4803907e6) (w 0xe00f82a702f6 0xfb2002c2370089 0x9b41a9812b025e 0xe2c1e183cd086a)) (q (w 0x65417a80050712 0x2c00183eb005e 0x8241fd83ef0022 0xf241fc803907e6) (w 0x7c0bd82a7004a 0xd4016813e8007 0x55408f824904ce 0x5a407b81110656)))) (q (q (q (w 0x2c1b1807f0202 0x904115400581a6 0x2ac16381bb0736 0x9fc13e83b90152) (w 0x4a413682d304ee 0x3c04a402d8312 0x10dc0818297023e 0x15421c84a500e6)) (q (w 0xfac01683ed0842 0xf2400180d3000a 0xfcc1fd802507f2 0x440bd803907de) (w 0xe005801f054e 0x2a002c0e50015 0x30402340118742 0x63c00180050016))) (q (q (w 0x4401380030016 0x11cc001c1370006 0x2e0018364800b 0x3aa008c0cd033d) (w 0xc20a401f8006 0x9e00b83f0804b 0xc7c0b18347077d 0x6b4091814e805b)) (q (w 0xd6c270402f81a6 0x22c0164031832e 0x1c41f380e507b6 0xfb41fc824307f6) (w 0x10b420a83f102ce 0x4dc1fa80030062 0xf02016c16707d6 0xf24019816303ea))))))))) (q (q (q (q (q (w 0x841ed813707f2 0xb407480ed07b2 0x90c013402d8036 0xf9c09b83f900e2) (w 0x6c1fd83ed005a 0xc160401b8042 0xb600181748043 0xa52018c00301e5)) (q (w 0x6c1fa40038006 0x30c14281768037 0x3141f383fb07aa 0xf6c0c280e502e6) (w 0x8c00e8123093a 0xfe200ec12d01a6 0xbc0ae801d02de 0x4dc00d83ed07ea))) (q (q (w 0x3141e383408037 0x59c00d83ea803b 0x113406884e08037 0xa641d88197039e) (w 0x82011c01b069e 0x31402c83c70032 0xc0ae818503fa 0x6c09281ad0356)) (q (w 0xa241f8401987da 0x4940628017078e 0xf9c1ed818b02c6 0xf2400c80ef01ea) (w 0xfb400d802307f6 0xfac012813707f2 0xe0c089401982ce 0x541fd401b835e)))) (q (q (q (w 0x32401382430076 0xfd41f7814d07f2 0xf240c4801c802b 0x90c09380d707f6) (w 0xfd400a8027013e 0xfbc0a683f90192 0x7614e83b0802b 0x86c12581e10035)) (q (w 0xec00883d70712 0xfec1e482370312 0xfe400f83db003a 0x3e40154011825a) (w 0x41bb837901fa 0x2fc1c18423001a 0x13c1c480a50146 0xf9c0c383af00d2))) (q (q (w 0x609683f90022 0xa410182010059 0x99a006c01701a6 0x34c006801f0062) (w 0xfb41f780150002 0x640a683f90192 0xa000c025026e 0x99a001c203024e)) (q (w 0x141f5400d803e 0x4625280018002 0x200ac1910001 0x2e40004019821e) (w 0x7605b80008037 0x200fc0b50001 0x5f40004021815a 0x9e26b80008047))))) (q (q (q (q (w 0x2014c41d0001 0x9bc000402b8872 0xbe1ae8000805b 0x2018c42f0001) (w 0x11640134001852e 0xc60b08030804f 0x3e00780130051 0x34c001800d0079)) (q (w 0x2e16a800a8007 0x64008400d8232 0x2e00580288023 0x39a009c2f9005d) (w 0x9040d483f500ee 0x6341e28277050a 0xf9c1f781330426 0xfc41f583fb0792))) (q (q (w 0x3c01583f9002e 0x49400980090002 0x7c00e801b005a 0x9a000c0190022) (w 0x4400c8001001a 0x49c026800a8013 0x4400080270012 0xfac01883ee8013)) (q (w 0x4ac14383bb0722 0x1c1f880150046 0x2ec14d811f07f2 0xb2400980090206) (w 0x640088001004e 0x1e001809e8003 0xffc09380210461 0x34c1c98003000e)))) (w 0x4dc00c80110002 0x25000a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2452349 : (runProg 5 (evenMask 217) (s2452349,get4 s2452349 0) p2452349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  intro h15 h23 h55 h59 h61 h79 h90 h95 h97 h103 h115 h119 h120 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u117 := (R (R (R Z3976 u15 15) u53 53) u79 79)
  have good : Claims4 f s2452349 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u120 Z2056 120),Z4055,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z542,Z2339,Z542,Z542⟩,⟨(R u115 (R u87 Z961 87) 115),(R u120 Z2901 120),(R u115 (R u87 Z961 87) 115),(R u115 (R u87 Z961 87) 115)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3579,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z139,(R u98 Z2151 98),Z139,Z139⟩,⟨Z618,Z2375,Z618,Z618⟩,⟨Z1182,(R u90 Z2995 90),Z1182,Z1182⟩,⟨(R (R Z1630 u31 31) u64 64),Z3737,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩,⟨⟨Z244,Z2223,Z244,Z244⟩,⟨(R Z670 u79 79),(R Z2484 u128 128),(R Z670 u79 79),(R Z670 u79 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z3094 u59 59) u64 64),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u115 Z1782 115),Z3860,(R u115 Z1782 115),(R u115 Z1782 115)⟩⟩,⟨⟨(R u65 Z446 65),Z2268,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z795,(R u120 (R u115 Z2678 115) 120),Z795,Z795⟩,⟨Z1401,(R (R Z3227 u125 125) u128 128),Z1401,Z1401⟩,⟨(R u34 Z1922 34),Z3929,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2076,Z4124,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z554,Z2357,Z554,Z554⟩,⟨Z1023,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z1023,Z1023⟩,⟨Z1504,Z3614,Z1504,Z1504⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z2166,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z637,(R u127 Z2414 127),Z637,Z637⟩,⟨(R u120 Z1228 120),(R u90 Z3007 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3762,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u87 Z329 87),Z2242,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z719,Z2488,Z719,Z719⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z3119 u128 128),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u98 Z1827 98),Z3866,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2273,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z815,(R u117 Z2736 117),Z815,Z815⟩,⟨(R u90 Z1423 90),Z3325,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u98 Z1942 98),Z3952,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2097,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z588,Z2364,Z588,Z588⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z2934 u59 59) u61 61),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u90 Z1532 90),Z3619,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R u65 Z226 65),Z2197,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z652,(R (R Z2458 u47 47) u64 64),Z652,Z652⟩,⟨(R u90 Z1262 90),(R u115 Z3052 115),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u98 Z1735 98),Z3816,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z400,Z2257,Z400,Z400⟩,⟨Z723,(R u115 Z2624 115),Z723,Z723⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3198 u61 61) u64 64),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1837 98),Z3876,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z2302 u47 47) u61 61),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z820,(R (R (R u117 Z2750 117) u119 119) u125 125),Z820,Z820⟩,⟨(R u90 Z1436 90),Z3355,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u55 (R u39 Z1964 39) 55),(R (R Z3970 u15 15) u79 79),(R u55 (R u39 Z1964 39) 55),(R u55 (R u39 Z1964 39) 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2115 u97 97),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z614,Z2369,Z614,Z614⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R Z2960 u125 125),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1542,Z3716,Z1542,Z1542⟩⟩,⟨⟨(R u65 Z233 65),Z2218,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z664,Z2466,Z664,Z664⟩,⟨(R u90 Z1271 90),(R u127 (R u115 Z3062 115) 127),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z1746,Z3840,Z1746,Z1746⟩⟩,⟨⟨(R u1 Z423 1),Z2262,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z791,(R (R u115 Z2641 115) u119 119),Z791,Z791⟩,⟨(R Z1392 u95 95),Z3220,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z1852,(R (R Z3897 u15 15) u79 79),Z1852,Z1852⟩⟩,⟨⟨(R u90 Z504 90),Z2332,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u18 Z890 18),(R u120 (R u117 Z2781 117) 120),(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3524,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2052,(R (R Z3979 u15 15) u79 79),Z2052,Z2052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z2057 120),Z4077,(R u65 Z24 65)⟩,⟨Z546,Z2341,Z546,Z546⟩,⟨(R u115 (R u87 Z962 87) 115),(R u120 Z2904 120),(R u115 (R u87 Z962 87) 115),(R u115 (R u87 Z962 87) 115)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3589,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z164 u2 2),(R u98 Z2154 98),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z624,Z2376,Z624,Z624⟩,⟨(R u87 Z1216 87),(R u90 Z2998 90),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨(R (R Z1631 u31 31) u64 64),Z3756,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨Z275,Z2229,Z275,Z275⟩,⟨Z674,(R Z2485 u128 128),Z674,Z674⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z3096 u59 59) u64 64),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u115 Z1792 115),Z3861,(R u115 Z1792 115),(R u115 Z1792 115)⟩⟩,⟨⟨(R u65 Z447 65),Z2269,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z796,(R u120 (R u115 Z2679 115) 120),Z796,Z796⟩,⟨Z1404,(R u127 Z3258 127),Z1404,Z1404⟩,⟨(R u98 Z1932 98),Z3931,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2093,Z4132,(R u1 Z92 1)⟩,⟨Z558,Z2361,Z558,Z558⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R (R Z1046 u17 17) u23 23) u53 53),(R (R (R Z1046 u17 17) u23 23) u53 53)⟩,⟨Z1510,Z3615,Z1510,Z1510⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z2191 u47 47) u59 59),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z638,(R u127 Z2420 127),Z638,Z638⟩,⟨Z1235,(R u127 Z3045 127),Z1235,Z1235⟩,⟨(R (R Z1656 u95 95) u128 128),Z3763,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u87 Z332 87),Z2243,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z720,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z720,Z720⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z3120 u128 128),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u98 Z1828 98),Z3873,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z455,(R (R Z2297 u47 47) u61 61),Z455,Z455⟩,⟨Z816,(R u117 Z2745 117),Z816,Z816⟩,⟨(R u90 Z1424 90),Z3337,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u98 Z1943 98),(R (R Z3964 u15 15) u79 79),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2106,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z590,Z2365,Z590,Z590⟩,⟨(R u18 Z1083 18),(R (R Z2935 u59 59) u61 61),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u90 Z1533 90),Z3620,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨(R u65 Z227 65),Z2198,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z653,(R (R Z2459 u47 47) u64 64),Z653,Z653⟩,⟨(R u90 Z1264 90),(R u127 (R u115 Z3055 115) 127),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u98 Z1736 98),Z3823,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z403,Z2258,Z403,Z403⟩,⟨Z777,(R u115 Z2630 115),Z777,Z777⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3199 u61 61) u64 64),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1838 98),Z3878,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R u90 Z497 90),Z2306,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z821,(R (R (R u117 Z2752 117) u119 119) u125 125),Z821,Z821⟩,⟨Z1447,Z3417,Z1447,Z1447⟩,⟨Z2011,(R (R Z3971 u15 15) u79 79),Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z2128 34),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z615,Z2370,Z615,Z615⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R Z2964 u125 125),(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨(R u90 Z1545 90),Z3722,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨(R u65 Z237 65),Z2220,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z666 u79 79),Z2470,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u127 Z3063 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u39 Z1751 39),Z3841,(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩,⟨⟨(R u65 Z437 65),Z2265,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z792,(R (R u115 Z2642 115) u119 119),Z792,Z792⟩,⟨(R Z1393 u95 95),(R (R Z3224 u125 125) u128 128),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u117 Z1886 117),(R (R Z3919 u15 15) u79 79),(R u117 Z1886 117),(R u117 Z1886 117)⟩⟩,⟨⟨Z512,Z2333,Z512,Z512⟩,⟨Z917,(R u120 (R u117 Z2782 117) 120),Z917,Z917⟩,⟨Z1481,Z3559,Z1481,Z1481⟩,⟨(R u120 Z2053 120),(R (R Z3980 u15 15) u79 79),(R u120 Z2053 120),(R u120 Z2053 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2059 u103 103),Z4115,(R u65 Z25 65)⟩,⟨Z547,Z2345,Z547,Z547⟩,⟨(R u115 Z963 115),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R u115 Z963 115),(R u115 Z963 115)⟩,⟨Z1500,Z3593,Z1500,Z1500⟩⟩,⟨⟨Z172,(R u98 Z2157 98),Z172,Z172⟩,⟨Z626,Z2377,Z626,Z626⟩,⟨(R u120 (R u87 Z1217 87) 120),(R u90 Z3001 90),(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,⟨(R Z1653 u95 95),Z3759,(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩,⟨⟨Z288,Z2230,Z288,Z288⟩,⟨Z675,(R Z2486 u128 128),Z675,Z675⟩,⟨(R u90 (R u82 Z1328 82) 90),Z3111,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R (R Z1794 u97 97) u103 103),Z3863,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨(R u65 Z449 65),Z2270,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z797,(R u117 Z2732 117),Z797,Z797⟩,⟨Z1413,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z1413,Z1413⟩,⟨(R u98 Z1936 98),Z3938,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2094,Z4139,(R u1 Z102 1)⟩,⟨Z565,Z2362,Z565,Z565⟩,⟨(R u87 Z1063 87),Z2912,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1516,Z3616,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z2193 u47 47) u59 59),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z650,(R (R Z2430 u79 79) u103 103),Z650,Z650⟩,⟨Z1248,(R u127 (R u115 Z3049 115) 127),Z1248,Z1248⟩,⟨(R (R Z1657 u95 95) u128 128),Z3764,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z2252,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z721,(R u117 (R u115 Z2525 115) 117),Z721,Z721⟩,⟨Z1341,(R Z3122 u128 128),Z1341,Z1341⟩,⟨(R u98 Z1829 98),Z3874,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),(R (R Z2299 u47 47) u61 61),(R (R Z484 u2 2) u26 26),(R (R Z484 u2 2) u26 26)⟩,⟨Z817,(R (R (R u117 Z2747 117) u119 119) u125 125),Z817,Z817⟩,⟨(R u90 Z1432 90),Z3339,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u98 Z1944 98),(R (R Z3965 u15 15) u79 79),(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2109,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z612,Z2367,Z612,Z612⟩,⟨(R u87 Z1156 87),(R (R Z2938 u59 59) u61 61),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u90 Z1538 90),Z3632,(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨(R u65 Z231 65),Z2201,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z654,(R (R Z2460 u47 47) u64 64),Z654,Z654⟩,⟨(R u90 Z1267 90),(R u127 Z3056 127),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u98 Z1739 98),Z3833,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z404,Z2259,Z404,Z404⟩,⟨Z789,(R u115 Z2635 115),Z789,Z789⟩,⟨(R Z1389 u95 95),(R (R Z3200 u61 61) u64 64),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u98 Z1839 98),Z3879,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z498,(R Z2327 u125 125),Z498,Z498⟩,⟨Z822,Z2753,Z822,Z822⟩,⟨(R (R Z1469 u31 31) u61 61),Z3439,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u39 Z2020 39),(R (R Z3972 u15 15) u79 79),(R u39 Z2020 39),(R u39 Z2020 39)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z2145 98),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z616,Z2371,Z616,Z616⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2965,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R (R Z1628 u31 31) u64 64),Z3724,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z238 65),Z2221,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z667 u79 79),Z2476,(R Z667 u79 79),(R Z667 u79 79)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z3092 u59 59) u64 64),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u39 Z1764 39),Z3858,(R u39 Z1764 39),(R u39 Z1764 39)⟩⟩,⟨⟨(R u65 Z441 65),Z2266,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z793,(R (R u115 Z2646 115) u119 119),Z793,Z793⟩,⟨Z1394,(R (R Z3225 u125 125) u128 128),Z1394,Z1394⟩,⟨(R u117 Z1898 117),Z3923,(R u117 Z1898 117),(R u117 Z1898 117)⟩⟩,⟨⟨Z522,Z2335,Z522,Z522⟩,⟨(R (R (R Z940 u17 17) u23 23) u51 51),(R u120 Z2793 120),(R (R (R Z940 u17 17) u23 23) u51 51),(R (R (R Z940 u17 17) u23 23) u51 51)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3572,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u120 Z2054 120),Z4035,(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2064,Z4122,(R u65 Z28 65)⟩,⟨Z548,Z2356,Z548,Z548⟩,⟨(R u18 Z982 18),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1503,Z3596,Z1503,Z1503⟩⟩,⟨⟨Z185,(R u98 Z2160 98),Z185,Z185⟩,⟨Z628,(R u127 Z2411 127),Z628,Z628⟩,⟨(R u120 (R u87 Z1218 87) 120),(R u90 Z3004 90),(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3760,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2233,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z718,(R Z2487 u128 128),Z718,Z718⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z3118 u128 128),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u34 Z1812 34),Z3864,(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩,⟨⟨(R u65 Z450 65),Z2271,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z814,(R u117 Z2733 117),Z814,Z814⟩,⟨(R u90 Z1421 90),Z3317,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u98 Z1937 98),(R (R Z3940 u15 15) u79 79),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2096,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z571,Z2363,Z571,Z571⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z2933 u59 59) u61 61),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u90 Z1527 90),Z3618,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z2195 u47 47) u59 59),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z651,Z2435,Z651,Z651⟩,⟨(R (R Z1256 u17 17) u26 26),(R u127 Z3051 127),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3771,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z372,Z2253,Z372,Z372⟩,⟨Z722,(R u115 Z2623 115),Z722,Z722⟩,⟨(R (R Z1363 u31 31) u59 59),Z3177,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1836 98),Z3875,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z486,(R (R Z2300 u47 47) u61 61),Z486,Z486⟩,⟨Z819,(R (R (R u117 Z2748 117) u119 119) u125 125),Z819,Z819⟩,⟨(R u90 Z1433 90),Z3341,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u98 Z1948 98),(R (R Z3966 u15 15) u79 79),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2112 u97 97),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z613,Z2368,Z613,Z613⟩,⟨(R u87 Z1161 87),(R Z2959 u125 125),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u90 Z1539 90),Z3639,(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨(R u65 Z232 65),Z2207,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z663,Z2463,Z663,Z663⟩,⟨(R u90 Z1268 90),(R u127 (R u115 Z3061 115) 127),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3837,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u1 Z415 1),Z2261,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z790,(R u115 Z2636 115),Z790,Z790⟩,⟨(R Z1390 u95 95),(R (R Z3201 u61 61) u64 64),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u98 Z1840 98),Z3881,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R u90 Z501 90),Z2329,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z825 u79 79),(R (R (R Z2776 u50 50) u53 53) u56 56),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3505,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u120 Z2051 120),(R (R Z3978 u15 15) u79 79),(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z2148 98),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z617,Z2374,Z617,Z617⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2966,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R (R Z1629 u31 31) u64 64),Z3733,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z2222,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z668 u79 79),(R Z2482 u128 128),(R Z668 u79 79),(R Z668 u79 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z3093 u59 59) u64 64),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u115 Z1780 115),Z3859,(R u115 Z1780 115),(R u115 Z1780 115)⟩⟩,⟨⟨(R u65 Z443 65),Z2267,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z794,Z2647,Z794,Z794⟩,⟨Z1400,(R (R Z3226 u125 125) u128 128),Z1400,Z1400⟩,⟨(R (R Z1900 u97 97) u103 103),Z3925,(R (R Z1900 u97 97) u103 103),(R (R Z1900 u97 97) u103 103)⟩⟩,⟨⟨Z541,Z2337,Z541,Z541⟩,⟨(R u87 Z960 87),(R u120 Z2898 120),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3578,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2055,Z4048,Z2055,Z2055⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2452349 ok2452349)
