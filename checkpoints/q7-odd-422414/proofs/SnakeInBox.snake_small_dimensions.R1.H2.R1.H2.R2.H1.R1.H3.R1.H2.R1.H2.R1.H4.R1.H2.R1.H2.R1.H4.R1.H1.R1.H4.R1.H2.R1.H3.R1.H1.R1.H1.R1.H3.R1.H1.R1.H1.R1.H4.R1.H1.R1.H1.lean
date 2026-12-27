import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2456432 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 101167352135830) (lf 139103322218715) (lf 3252619)) (node (lf 47832446984199) (lf 125358554317000) (lf 127558852821190) (lf 15033172003)) (node (lf 6509830169) (lf 1695823) (lf 136905641074869) (lf 16107044965)) (node (lf 15906218155) (lf 14832803989) (lf 3522871) (lf 15906218155))) (node (node (lf 95118293082253) (lf 1531963) (lf 9298154428528259072156) (lf 102264245534736)) (node (lf 7969822190145161560200) (lf 1646665) (lf 1630362445917470762) (lf 12214640694)) (node (lf 125356406571176) (lf 53331750412365) (lf 139104664395965) (lf 16913416306)) (node (lf 7583703081) (lf 118211594469526) (lf 3342661) (lf 7583703081))) (node (node (lf 88520417992841) (lf 102816283967642) (lf 12986944728738600517664) (lf 131951596797976)) (node (lf 85837127663781805736280084) (lf 50033081294923) (lf 132507057873101) (lf 16912957498)) (node (lf 7046897705) (lf 132505178579089) (lf 3326211) (lf 7046897705)) (node (lf 12550840499) (lf 136903762043033) (lf 3539287) (lf 12550840499))) (node (node (lf 1466523) (lf 1135011022429847708) (lf 893029) (lf 12482723870)) (node (lf 10551960966121102950414) (lf 5436448843) (lf 63228563054643) (lf 16644751446)) (node (lf 10994736873683535806474) (lf 133605361377491) (lf 3490079) (lf 10994736873683535806474)) (node (lf 16443154611) (lf 121510733439179) (lf 3457383) (lf 16443154611)))) (node (node (node (lf 4764852231) (lf 3825655861) (lf 139103053766861) (lf 3416479)) (node (lf 14429905047) (lf 56630687948871) (lf 1908841) (lf 2031651)) (node (lf 123705863938193) (lf 12322848423588720623630) (lf 16712114393) (lf 2031845)) (node (lf 15906349229) (lf 48934106488855) (lf 3522875) (lf 15906349229))) (node (node (lf 1171471) (lf 11584825526706189451290) (lf 6510338135) (lf 15369109520)) (node (lf 50029859676187) (lf 5973352521) (lf 129207851638955) (lf 131953610063926)) (node (lf 100617059377319) (lf 62128917192781) (lf 2072825) (lf 100617059377319)) (node (lf 97318524493969) (lf 53332287348761) (lf 3162443) (lf 97318524493969))) (node (node (lf 7674566190327676371080) (lf 4094124061) (lf 15101305041) (lf 100066027552796)) (node (lf 121508719763613) (lf 58829174300683) (lf 130307900154029) (lf 119860592590926)) (node (lf 15637749927) (lf 8855378520966094717072) (lf 3514795) (lf 15637749927)) (node (lf 133603213631667) (lf 136904298930329) (lf 3490139) (lf 133603213631667))) (node (node (lf 10537345173) (lf 175925887434784) (lf 1941733) (lf 15033171998)) (node (lf 53328528793629) (lf 5436448781) (lf 1666395090623021106) (lf 131956025983066)) (node (lf 129205167055019) (lf 5973385299) (lf 3227941) (lf 129205167055019)) (node (lf 16443220149) (lf 120960977617050) (lf 3441003) (lf 16443220149)))) (node (node (node (lf 110511187435657) (lf 101717107974297) (lf 123709890863261) (lf 3441023)) (node (lf 101715094462601) (lf 98531217785703672605851654) (lf 132506789404873) (lf 2031790)) (node (lf 319523) (lf 114912858300559) (lf 16711884985) (lf 16644882534)) (node (lf 792729753094504590) (lf 12617996332616565440534) (lf 3473729) (lf 792729753094504590))) (node (node (lf 43432789794827) (lf 1414162721943142426) (lf 6376087631) (lf 85772107743256)) (node (lf 50031738740763) (lf 15638012103) (lf 129758144315562) (lf 117660227125306)) (node (lf 100067236446375) (lf 132505178595533) (lf 2040033) (lf 100067236446375)) (node (lf 1080961228892078224) (lf 123709622509781) (lf 3490127) (lf 1080961228892078224))) (node (node (lf 7674638256168252833928) (lf 139100906021045) (lf 106993846205060452603936802) (lf 123155772080156)) (node (lf 8117288054694580748428) (lf 129206509478091) (lf 9298240007367613317292) (lf 126457662455886)) (node (lf 12416524425) (lf 12470512451469814947906) (lf 3244303) (lf 12416524425)) (node (lf 3825639475) (lf 51133398278219) (lf 3318163) (lf 3825639475))) (node (node (lf 117108525703317) (lf 614467) (lf 1612345848116297798) (lf 16107044894)) (node (lf 2214846481) (lf 15906480331) (lf 134156727763122) (lf 15369764960)) (node (lf 3288703019) (lf 5973385237) (lf 3162407) (lf 3288703019)) (node (lf 31339772698647) (lf 53332555817045) (lf 3285391) (lf 31339772698647)))) (node (node (node (lf 2885804043) (lf 136901614297241) (lf 9298167940976811344076) (lf 83572547584016)) (node (lf 6789122479188201341064) (lf 127008023109831) (lf 132506789159081) (lf 113261912113206)) (node (lf 10773348927599370633250) (lf 114363102478478) (lf 16980549821) (lf 16913350762)) (node (lf 96218677297294) (lf 972895731106496662) (lf 3178821) (lf 96218677297294))) (node (node (lf 11678122127) (lf 102816351084699) (lf 6375989279) (lf 113259898847256)) (node (lf 120409073885339) (lf 14027399305) (lf 62129722712109) (lf 126456320278586)) (node (lf 3825541159) (lf 114912858284177) (lf 3187075) (lf 3825541159)) (node (lf 63225878470707) (lf 136904298930391) (lf 3342675) (lf 63225878470707))) (node (node (lf 1728661) (lf 139100905971869) (lf 133056343867619) (lf 16644276252)) (node (lf 8117414157133615890572) (lf 128656686547147) (lf 1657386792259289136) (lf 119861129461846)) (node (lf 1400875) (lf 14430150867) (lf 3359007) (lf 1400875)) (node (lf 4094074901) (lf 12765570287955625001034) (lf 3539297) (lf 4094074901))) (node (node (lf 47832447000599) (lf 1679561) (lf 128108608643271) (lf 12214255651)) (node (lf 53328528777241) (lf 14027432077) (lf 136905641320661) (lf 133055940280416)) (node (lf 3288702989) (lf 16443416787) (lf 3309867) (lf 3288702989)) (node (lf 1396146124410372118) (lf 53332555702301) (lf 3391859) (lf 1396146124410372118))))) (node (node (node (node (lf 1006706695) (lf 101167352037526) (lf 123709890977949) (lf 3449251)) (node (lf 12282175639) (lf 1630279) (lf 127558852821158) (lf 15435874339)) (node (lf 6509830161) (lf 44535523139599) (lf 9150688575524852891828) (lf 16108003440)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 3211577) (lf 12685025453))) (node (node (lf 112710479126669) (lf 33539064487979) (lf 9298167940976408625308) (lf 119856431841296)) (node (lf 1269787) (lf 5436416071) (lf 1630362445917274154) (lf 15369420854)) (node (lf 1368103) (lf 53331750412361) (lf 139104127525053) (lf 2064632)) (node (lf 7583703057) (lf 1777753) (lf 3162439) (lf 7583703057))) (node (node (lf 114908697059465) (lf 1548349) (lf 12986944728738600452128) (lf 16644243480)) (node (lf 85837127663781805736280076) (lf 58829174317131) (lf 132507057873069) (lf 13825065027)) (node (lf 11879653543) (lf 123709085524113) (lf 3350935) (lf 11879653543)) (node (lf 133603213615283) (lf 123709622493337) (lf 3211609) (lf 133603213615283))) (node (node (lf 1728667) (lf 1135011022027194524) (lf 958565) (lf 13825064990)) (node (lf 1318945) (lf 6241755211) (lf 1666395641519816786) (lf 16913186902)) (node (lf 102816082665643) (lf 14698602707) (lf 3522847) (lf 102816082665643)) (node (lf 12685090997) (lf 121510733373595) (lf 3309929) (lf 12685090997)))) (node (node (node (lf 2617434119) (lf 3825655849) (lf 121510733389981) (lf 3359103)) (node (lf 1253401) (lf 47834057990151) (lf 62129454243913) (lf 2064419)) (node (lf 123705863905425) (lf 12322848423588720590862) (lf 16712114361) (lf 2064485)) (node (lf 97318524510375) (lf 12617996333166656897094) (lf 3277117) (lf 97318524510375))) (node (node (lf 17043571204107) (lf 1414163272303001642) (lf 6510338127) (lf 131951059927056)) (node (lf 50031738724379) (lf 7047159881) (lf 129758144512202) (lf 16644489270)) (node (lf 127005338443943) (lf 62128917192777) (lf 2072817) (lf 127005338443943)) (node (lf 132503030849705) (lf 53332287332377) (lf 3342667) (lf 132503030849705))) (node (node (lf 7674638247921714299016) (lf 4094009373) (lf 1013430876934635680) (lf 102265050841116)) (node (lf 121508719730837) (lf 99740291179273090748661770) (lf 9298240007368016167116) (lf 123159127523406)) (node (lf 12416589993) (lf 1728595) (lf 3547567) (lf 12416589993)) (node (lf 16308953267) (lf 136903761928345) (lf 3539291) (lf 16308953267))) (node (node (lf 12147957909) (lf 175925887369248) (lf 2007269) (lf 1875998)) (node (lf 18144022437905) (lf 7315628109) (lf 134706483716307) (lf 16644784218)) (node (lf 102266259734699) (lf 6241820755) (lf 3260709) (lf 102266259734699)) (node (lf 9002857885867424759956) (lf 120960977551514) (lf 3457387) (lf 9002857885867424759956)))) (node (node (node (lf 109962438246537) (lf 136901614297269) (lf 139103322218653) (lf 3473791)) (node (lf 119307280507017) (lf 118211393167559) (lf 132506789404841) (lf 2064558)) (node (lf 352291) (lf 114912858267791) (lf 136904835801273) (lf 16913317990)) (node (lf 96768768688294) (lf 119311441748167) (lf 3506497) (lf 96768768688294))) (node (node (lf 43432789794823) (lf 103916399648939) (lf 6376087583) (lf 10200793112)) (node (lf 10404369013426366930954) (lf 13490512009) (lf 129207784521898) (lf 119859250413626)) (node (lf 126455515512999) (lf 114912858316945) (lf 1974497) (lf 126455515512999)) (node (lf 1466419) (lf 136903762043093) (lf 3539279) (lf 1466419))) (node (node (lf 1237141) (lf 103916399599773) (lf 106994141352965631956762658) (lf 15369207836)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 62129722695729) (lf 131955220676686)) (node (lf 15637881001) (lf 12470512453668838203458) (lf 3522841) (lf 15637881001)) (node (lf 7852171315) (lf 51133398278171) (lf 3375457) (lf 7852171315))) (node (node (lf 1237015) (lf 680003) (lf 1612345848116297766) (lf 16241279006)) (node (lf 53328528793617) (lf 13758980237) (lf 133605831098546) (lf 126458870415456)) (node (lf 4094009387) (lf 7852499029) (lf 3211559) (lf 4094009387)) (node (lf 30239992635415) (lf 53332555817037) (lf 3375473) (lf 30239992635415)))) (node (node (node (lf 5033287691) (lf 136901614280857) (lf 8265136760400524181660) (lf 85771570872336)) (node (lf 7969714099905612644488) (lf 117661570236615) (lf 9150666052578913616040) (lf 117659958689846)) (node (lf 1417385) (lf 114363102445710) (lf 16980484317) (lf 16644964464)) (node (lf 1450033) (lf 118761685926038) (lf 3195205) (lf 1450033))) (node (node (lf 13825605775) (lf 103366643826858) (lf 1843297) (lf 117657945423896)) (node (lf 14698373275) (lf 15638143177) (lf 62129722466349) (lf 128655343566906)) (node (lf 3825606697) (lf 123709085573265) (lf 3195139) (lf 3825606697)) (node (lf 11289920813158069854242) (lf 123709622509721) (lf 3408215) (lf 11289920813158069854242))) (node (node (lf 1269911) (lf 139100905906333) (lf 133056612303075) (lf 16912711708)) (node (lf 17044242358287) (lf 128657491853515) (lf 16175145137) (lf 123159664394326)) (node (lf 58827831877675) (lf 133605361361107) (lf 3408159) (lf 58827831877675)) (node (lf 7852236853) (lf 12765570287955625000986) (lf 3162467) (lf 7852236853))) (node (node (lf 30238650327047) (lf 1745097) (lf 128108608643239) (lf 12482723875)) (node (lf 2214830097) (lf 15906611405) (lf 136905641320629) (lf 16644833376)) (node (lf 7315365933) (lf 14832836821) (lf 3309875) (lf 7315365933)) (node (lf 101717107859607) (lf 12839352759550854397980) (lf 3424627) (lf 101717107859607))))) (node (node (node (node (lf 1543626759) (lf 100617260679318) (lf 139103053766869) (lf 3187075)) (node (lf 14429659287) (lf 47834058006599) (lf 127558852591782) (lf 15704342563)) (node (lf 88521223381137) (lf 44535523106831) (lf 9298262528114529304756) (lf 16241279077)) (node (lf 15906250925) (lf 1761367) (lf 3359035) (lf 15906250925))) (node (node (lf 112161729937549) (lf 33539064487963) (lf 53332690034767) (lf 123154966773776)) (node (lf 17044376608779) (lf 5973286983) (lf 1630361895557480490) (lf 126456051843126)) (node (lf 56628540137479) (lf 62128917192783) (lf 1139544861982818492) (lf 56628540137479)) (node (lf 97318524526737) (lf 53332287348821) (lf 3211591) (lf 97318524526737))) (node (node (lf 114908697043081) (lf 4094124085) (lf 12986944728738332016672) (lf 16912678936)) (node (lf 121506572230797) (lf 58829979639883) (lf 139104127639757) (lf 2031683)) (node (lf 12416524455) (lf 132505178546321) (lf 3449251) (lf 12416524455)) (node (lf 16308936883) (lf 136903762026649) (lf 3359067) (lf 16308936883))) (node (node (lf 1728691) (lf 4094107697) (lf 1876195) (lf 14362001438)) (node (lf 18144022470681) (lf 7315497035) (lf 1666395641519816754) (lf 123159932829786)) (node (lf 129204361732267) (lf 16309215443) (lf 3178789) (lf 129204361732267)) (node (lf 16443187381) (lf 120960977617098) (lf 3342697) (lf 16443187381)))) (node (node (node (lf 4764917767) (lf 3825655833) (lf 139103053766813) (lf 3383707)) (node (lf 84628054252200188107210772) (lf 56630151012359) (lf 62129454243881) (lf 12215238710)) (node (lf 123156108116120) (lf 12322848423038629232654) (lf 16712016089) (lf 2064613)) (node (lf 97318524510351) (lf 12617996333166656897046) (lf 3350935) (lf 97318524510351))) (node (node (lf 17043571204103) (lf 1414163272303001626) (lf 6510338079) (lf 16644177936)) (node (lf 32437673615371) (lf 14027399367) (lf 129758144512170) (lf 16912924726)) (node (lf 127005875314855) (lf 62128917192721) (lf 2072801) (lf 127005875314855)) (node (lf 132503030849681) (lf 53332287234073) (lf 3359055) (lf 132503030849681))) (node (node (lf 7674638256168252850316) (lf 11658617006051033448476) (lf 1859683) (lf 113260167282716)) (node (lf 121508719730829) (lf 99740291233316286277107722) (lf 8855504637150434525356) (lf 13825253454)) (node (lf 11879653513) (lf 63227757764691) (lf 3383707) (lf 11879653513)) (node (lf 16308986035) (lf 9150593986187708924056) (lf 3244381) (lf 16308986035))) (node (node (lf 14295441557) (lf 175925618933792) (lf 1892455) (lf 15435874334)) (node (lf 2214846489) (lf 14027432139) (lf 134156727894226) (lf 16913219674)) (node (lf 128654538801323) (lf 7852433491) (lf 3309861) (lf 128654538801323)) (node (lf 1499191) (lf 120410617757850) (lf 3539307) (lf 1499191)))) (node (node (node (lf 109962438312073) (lf 101717107875993) (lf 139103053717661) (lf 3506559)) (node (lf 119307280490633) (lf 127007486189767) (lf 136904835915977) (lf 102266795671606)) (node (lf 417827) (lf 113813078204559) (lf 1121530463204868280) (lf 131957099724906)) (node (lf 96768768688270) (lf 118211661586583) (lf 3522881) (lf 96768768688270))) (node (node (lf 9961593089371192508422) (lf 103916399648923) (lf 6376054863) (lf 100065759117336)) (node (lf 12550643867) (lf 14564335817) (lf 1941613) (lf 123157785346106)) (node (lf 126456052383911) (lf 123709085573321) (lf 138555110064352) (lf 126456052383911)) (node (lf 32439284441139) (lf 119311441764505) (lf 3162451) (lf 32439284441139))) (node (node (lf 1269909) (lf 139100906021037) (lf 133606435250403) (lf 128653330300956)) (node (lf 8117414157133615939724) (lf 129207314800843) (lf 1657386792527921232) (lf 16644685902)) (node (lf 15637749897) (lf 120410953392339) (lf 3244315) (lf 15637749897)) (node (lf 4094107701) (lf 51133398212635) (lf 3490145) (lf 4094107701))) (node (node (lf 30238650343447) (lf 811075) (lf 1612345848116068390) (lf 2031646)) (node (lf 6509830175) (lf 14832771277) (lf 2007157) (lf 128657893703776)) (node (lf 7315234859) (lf 14564368595) (lf 3309863) (lf 7315234859)) (node (lf 1396146674501828646) (lf 53332555816989) (lf 3457393) (lf 1396146674501828646)))) (node (node (node (lf 2885902347) (lf 136901614182553) (lf 9298167940976811344028) (lf 9663922192)) (node (lf 7969822190145161576596) (lf 126457663258823) (lf 1925227) (lf 119858981978166)) (node (lf 1482921) (lf 113813011087502) (lf 16980484285) (lf 16913399920)) (node (lf 7583703085) (lf 972895731106496662) (lf 3227973) (lf 7583703085))) (node (node (lf 79724190736521) (lf 103366643826842) (lf 53332555800657) (lf 119856968712216)) (node (lf 119859250954395) (lf 14564270217) (lf 13429720636300764741676) (lf 131953878499386)) (node (lf 3288670217) (lf 132505178595473) (lf 3227907) (lf 3288670217)) (node (lf 102816619602099) (lf 136903762043081) (lf 3424599) (lf 102816619602099))) (node (node (lf 1466519) (lf 1135011022429913260) (lf 827491) (lf 1425438)) (node (lf 10551960966121102983190) (lf 128657491869899) (lf 1085497268139327664) (lf 14362124374)) (node (lf 58827831861259) (lf 14698586323) (lf 3440927) (lf 58827831861259)) (node (lf 12416622771) (lf 12765570287955624935450) (lf 3309923) (lf 12416622771))) (node (node (lf 47830836371463) (lf 1745101) (lf 128108608413863) (lf 13825064995)) (node (lf 6509830173) (lf 15906480269) (lf 139104664576213) (lf 16913268832)) (node (lf 11879686315) (lf 16443449557) (lf 3424567) (lf 11879686315)) (node (lf 828762948696850582) (lf 123709890978005) (lf 3178869) (lf 828762948696850582))))) (node (node (node (node (lf 2617368583) (lf 1515577) (lf 121510733455517) (lf 3219847)) (node (lf 118209782161559) (lf 56630687899719) (lf 127008761233574) (lf 16107044899)) (node (lf 123705863938201) (lf 12322848423588720623686) (lf 9298276040562678857908) (lf 2031717)) (node (lf 12684992653) (lf 48934106587159) (lf 3391803) (lf 12684992653))) (node (node (lf 112161730035853) (lf 33539064422427) (lf 6510338139) (lf 9664503824)) (node (lf 32437673631771) (lf 7047028807) (lf 130307900137643) (lf 128655075131446)) (node (lf 10847144904496058220550) (lf 53331750412305) (lf 3129438) (lf 10847144904496058220550)) (node (lf 132503030849709) (lf 53332287348809) (lf 3342663) (lf 132503030849709))) (node (node (lf 6493974569610265067656) (lf 4094124077) (lf 15101305049) (lf 10469228572)) (node (lf 121508719730843) (lf 50033081278475) (lf 139104127639725) (lf 2064451)) (node (lf 11342766217) (lf 8855446076609906966728) (lf 3482023) (lf 11342766217)) (node (lf 12550856883) (lf 123709622395033) (lf 3391835) (lf 12550856883))) (node (node (lf 945853788618670228) (lf 4094107681) (lf 1908965) (lf 14630469662)) (node (lf 2214846493) (lf 6241787981) (lf 1666395641519685682) (lf 14630559834)) (node (lf 129205167038635) (lf 16309248211) (lf 3195173) (lf 129205167038635)) (node (lf 12685058197) (lf 990912328639266970) (lf 3391851) (lf 12685058197)))) (node (node (node (lf 92919001391241) (lf 11511025036863824265240) (lf 123709890928797) (lf 3408255)) (node (lf 84628054252200188107210760) (lf 98530627489893313900199942) (lf 13282128667113555558440) (lf 15033811040)) (node (lf 123156108116112) (lf 114912858300615) (lf 16712016057) (lf 131956831289446)) (node (lf 96218744414351) (lf 12617996333166656798742) (lf 3375425) (lf 96218744414351))) (node (node (lf 43432789811215) (lf 1414163272302936090) (lf 6376087639) (lf 16912613392)) (node (lf 50029859659787) (lf 14564270279) (lf 1062978719843958954) (lf 113262180548666)) (node (lf 127005875364007) (lf 123709085573325) (lf 2040049) (lf 127005875364007)) (node (lf 1080961229026328744) (lf 12691760790363645214744) (lf 3457359) (lf 1080961229026328744))) (node (node (lf 7674638256168252850312) (lf 103916399665309) (lf 63229100089443) (lf 119857237147676)) (node (lf 6936696433977169445004) (lf 120410416455883) (lf 9298226494919463764140) (lf 15369617486)) (node (lf 15637815465) (lf 63228026216531) (lf 3162383) (lf 15637815465)) (node (lf 1482805) (lf 1794139) (lf 3342685) (lf 1482805))) (node (node (lf 99516339658901) (lf 581699) (lf 57731273482311) (lf 15704342558)) (node (lf 53328528793625) (lf 14832738507) (lf 134156727894194) (lf 15033213024)) (node (lf 128655344107691) (lf 6241853525) (lf 3326245) (lf 128655344107691)) (node (lf 31339772796951) (lf 1810525) (lf 3244397) (lf 31339772796951)))) (node (node (node (lf 1812062219) (lf 136901614297257) (lf 139103053652125) (lf 3539327)) (node (lf 119309428007049) (lf 127008023060679) (lf 136904835915945) (lf 12214362166)) (node (lf 811043) (lf 114363102478534) (lf 16980549869) (lf 16644915306)) (node (lf 96768768655502) (lf 118761685926086) (lf 3547567) (lf 96768768655502))) (node (node (lf 113811198713999) (lf 103916399583387) (lf 6376054815) (lf 102264782405656)) (node (lf 14698127515) (lf 15638077641) (lf 62129722712141) (lf 12483076154)) (node (lf 3288670247) (lf 132505178595529) (lf 3162371) (lf 3288670247)) (node (lf 63225878454323) (lf 123709622509769) (lf 3293523) (lf 63225878454323))) (node (node (lf 1466517) (lf 139100906021021) (lf 128658297356515) (lf 131951865233436)) (node (lf 8117414155484147122316) (lf 119860593524939) (lf 1657386792527724592) (lf 16913121358)) (node (lf 8560118009301034123400) (lf 133605092925651) (lf 3490077) (lf 8560118009301034123400)) (node (lf 3825639445) (lf 50033349713947) (lf 3514795) (lf 3825639445))) (node (node (lf 47830836387863) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 2064414)) (node (lf 2214830105) (lf 15906513101) (lf 1675403389523623988) (lf 131956428636256)) (node (lf 4094042157) (lf 14832804051) (lf 3244331) (lf 4094042157)) (node (lf 1396146674501828630) (lf 53332555767837) (lf 3482023) (lf 1396146674501828630)))) (node (node (node (lf 5033385995) (lf 1116994424494424216) (lf 9298167940976811278492) (lf 100065222246416)) (node (lf 7969822186296669536392) (lf 126458200129735) (lf 1630362445917470794) (lf 123157516910646)) (node (lf 1482925) (lf 1712209) (lf 16980353213) (lf 16644980850)) (node (lf 3288670225) (lf 118761685827734) (lf 3293509) (lf 3288670225))) (node (node (lf 114908697059469) (lf 103366643761306) (lf 12986944728738600517712) (lf 123155503644696)) (node (lf 1286173) (lf 1663051) (lf 139104396091627) (lf 16644522042)) (node (lf 7046832169) (lf 123709085556881) (lf 3293443) (lf 7046832169)) (node (lf 12282405043) (lf 119311441666201) (lf 3490135) (lf 12282405043))) (node (node (lf 1728663) (lf 1135011022429913244) (lf 860261) (lf 12214255646)) (node (lf 10551960966121102983182) (lf 1679437) (lf 1990771) (lf 131955757547606)) (node (lf 10994520700901422022666) (lf 16309199059) (lf 3473695) (lf 10994520700901422022666)) (node (lf 12685058227) (lf 12765570287405265141786) (lf 3424615) (lf 12685058227))) (node (node (lf 47832447049751) (lf 1876173) (lf 127008828350631) (lf 14630469667)) (node (lf 2214797329) (lf 8707854109071898132620) (lf 139104664576181) (lf 15436914790)) (node (lf 12684992683) (lf 16443482325) (lf 3506487) (lf 12684992683)) (node (lf 101167352135846) (lf 123709890977997) (lf 3342709) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc1a392c361072d 0x1bac36a8425064a 0xc1a212c71b0df6 0xa02393c3250856) (w 0xab418c4729856a 0x68c316472b863a 0x156630685588e5b 0x1cc606e872f8b1e)) (q (w 0x163a399c0850735 0x2c406e47358c1a 0x1afc21380f50e6f 0x1a4239cc6eb0cea) (w 0xccc18c473b8a52 0x165239fc0370e7b 0x15242c945958a96 0x8f23a0c56104da))) (q (q (w 0x2c435a47438146 0x1d1e22a84808e8b 0xe823a4c5290df5 0x14b437d474b86ca) (w 0x1d3e1df82808e9b 0x1d4607a842d0889 0x149a3a9c5590ba5 0x1d5e2a487558c2a)) (q (w 0x1d6e07087598ac2 0x15362a6860b0a4d 0x149c2e9860d0c15 0x16123afc4450ebb) (w 0x17442b645858c1a 0x9dc3b0c1190b3e 0x17862a385e08ec7 0x514100476588ee)))) (q (q (q (w 0x1da616a83e48ecf 0x126a3b5c2070401 0xd94279476d8292 0x1dc61b083e48edf) (w 0xc6c3b9c2ed0e51 0xccc19c82808eeb 0x20c0e582008673 0xc74395829e8eef)) (q (w 0x158e2a585628ef3 0x12f42ce86010bdd 0x5a40cc44bd84ee 0x1dee12486568bdf) (w 0x6540cc81430269 0x1dfe03982008efb 0x1e0623b81230409 0xc723c1c0b101bd))) (q (q (w 0x54c0ff47758eea 0x199a3c2c12d090a 0x19a23c3c427085a 0x1e1e3c386e50866) (w 0x1e2607a80f10c49 0x141a3c5c33b0635 0xad41cf478d83ca 0x90c3a1478f855a)) (q (w 0x3bc03a80e08e87 0x1dce1ba87728f23 0x3823c9c12f0905 0x8f23cac26b0e5e) (w 0x175c2ea479784ae 0x16be2fb85ae8bab 0x15f22d8c5d70b61 0x18342e245458a8a))))) (q (q (q (q (w 0x161a2e2c5d30afb 0xc5a3ccc55b0c12 0x1844293479b8532 0x1d3e1da874e8c23) (w 0x15fa3cec32f0501 0x180c2de479f8a92 0xe3c2aec55d0b7b 0x15843cf81f88f43)) (q (w 0x1e8e09782048f3f 0x15823d2c4090501 0x181c2b345498a92 0x1ab22b0c1190b06) (w 0x166413b45678a5a 0x1e9e38681208b07 0x150e08c85430add 0x75e13b81d70ec1))) (q (q (w 0x15be11f80610475 0x10a4334476182c6 0x11ac27747a9886e 0x1eb61b1839a8f57) (w 0x12b23d7c1690961 0x10041f447b188aa 0x16b630685ac8803 0x18242e3460d8ba6)) (q (w 0x13ca2ddc5bb0f67 0xa4c18d47b588aa 0x1ee62d7855e8f6f 0x6623ddc12f0909) (w 0x1cd430547bd825e 0x1baa305c52704d6 0x1b5239ac6750866 0x1b823dfc6750872)))) (q (q (q (w 0x3823e0c675086e 0x158410747c38e82 0x10b4332420f8e0e 0x19b22b0c7a90db6) (w 0x19ba3d4c6f3085a 0x1bd23e2c673089e 0x1f1421686f9089e 0x19ac21686f08f8b)) (q (w 0x194405486e48f8f 0x119423584ec8f93 0x59426484ae8f97 0xd641cd44af85a2) (w 0x18523e7c3b50f9b 0x71c10046158bae 0x17d23e9c0830fa3 0xd2c1f647d58a8e))) (q (q (w 0x17ee30185fa8faf 0xb623ecc2ed05b5 0x1f6e1f483ed05de 0xc6a3eec1c70479) (w 0x11a426747df863e 0x7740f1823c899f 0x1f8e30285368fc3 0x1f9608c80010aca)) (q (w 0x4a2fcc6090bf1 0x14dc00042bd857a 0x5f40b745378a72 0x1f9e10686428a73) (w 0x8c23f4c3370501 0x152c2c447eb8372 0x116623284588a97 0x16422c4c4bf0959)))))) (q (q (q (q (q (w 0x10b433145478a8e 0x10e433447ed8856 0xb543f6c7ed0d96 0x5a40ca47ef8f0e) (w 0x151e2a385f48fe3 0x17d6319842d0c7d 0x1fce34f842d0cbd 0xf94202c4050f49)) (q (w 0x2ec1b183ec8f4b 0x1fde1be85028feb 0x1976347842d0cb9 0xe663a780850731) (w 0x19ba347c0bb07d1 0x17aa3fcc6f5085a 0x60c0ca45eb8bee 0x50c0ca45f782fe))) (q (q (w 0x179e30485e68287 0x16d23fdc44f0949 0x1ff62cc85b58c0a 0x55a2d4c6050b51) (w 0xfaa3ffc2b30562 0x200e1f2880180c6 0xe841cd82af0539 0x201e149839e900b)) (q (w 0x18c1d04809876e 0x20360f2821e9017 0x177a407c36107d9 0x1d9c09945df8c06) (w 0x180e14c831c8267 0xf923b3c3ff0501 0xdec140481187fe 0xbd43c7839b1027)))) (q (q (q (w 0x205602d839a8f1f 0xabc1cd481787d2 0x206e17783e89033 0xe7a0d8c11f0361) (w 0xedc14047738ee6 0x6cc102481d8762 0x20861bb8280903f 0xe5a411c3fd0ecd)) (q (w 0x4c42414825861e 0xcd619a879c904f 0x9dc00087e30b31 0x6d60da87e48b33) (w 0x1e7629081e90a0d 0x9023f1c1c90409 0x119422b48298392 0x107413e841e88af))) (q (q (w 0x107e1968444883b 0x13b2415c3610735 0xd6c1f4882d86fe 0x20c616a8316905f) (w 0xfb240cc8190741 0x1dc06e481b9036 0x7242794833886e 0x20de23f8458906b)) (q (w 0x156a41cc1bf0401 0x1d74220483b8c12 0x20fe3d9860e907b 0x1662420c52707b2) (w 0xf92160c2c1058e 0xacc00a484385b2 0x171e41d85c6908b 0xf0e1e383c30501))))) (q (q (q (q (w 0xf1e16280a907b9 0x20ee0f081e90475 0x1bf2423c0a701b9 0x5402847498e92) (w 0x212e14c83a09093 0x98a0a1c1430331 0x1d5c2e4484d8a5a 0x15042c685aa8eaf)) (q (w 0x12aa165c0010596 0xb3c39e484f898a 0x214e0e484ee90a3 0x37242ac32509a9) (w 0x120a3d0c07f0f42 0x16fa096c12d0926 0x18561c785270c2a 0x149a3acc7590e6d))) (q (q (w 0x168413b460f8c1e 0x215e044839a8b43 0x149a42cc05d0735 0x175c2df46138c26) (w 0x185603f86148b7f 0x149c118854b0c2d 0x16062cb85808463 0x216e29381f70c2e)) (q (w 0x216242ec1011079 0x217e27684f306fa 0xc5a430c29d072d 0x2241004863853e) (w 0x1826304860e90cb 0x110a433c5310d21 0x3d41ed85c58b8a 0x17c10048698162)))) (q (q (q (w 0x21b603f80dc90d7 0x9da437c06509dd 0xa6c240459d8b3a 0x12043b6848690e3) (w 0x161e30485868edb 0x1d7421f4609845e 0x20461698810887f 0x9da439c0b107b9)) (q (w 0x784283459f8b3e 0x110a43ac4ed09e6 0x21de01783090c1a 0x17223fec7fd04ed) (w 0x1fc0fb45c98bae 0x21ee038838290f3 0x12aa43ec3b110c1 0x161c116487f85ae))) (q (q (w 0x149c41f83da8b0f 0x22061448306907f 0xe5a441c2890e4d 0x11ac28148858532) (w 0x141623585048a07 0x141a3c6c46b0f19 0x11a4266450788d6 0x126e233849a899b)) (q (w 0x132a268c46909a1 0x11ac3fb44cb88d2 0x1e761bf879c8fef 0xb320b0c11302c1) (w 0x117c24742cd84e2 0x13de23184f6891f 0xd4a0ddc1150375 0x9cc1a8435384e6))))))) (q (q (q (q (q (q (w 0x57e089815e86a3 0xa42093c111024d 0x9bc147429184de 0x114e08b8452851f) (w 0x1e42228c11708a1 0x2143e74791885a 0x1cde21987368f9f 0xb2a107c689041d)) (q (w 0x9c416042cb84e2 0x14fe29f80008583 0x22a0c5410001 0x14f4000453b8a76) (w 0x14f62b281188003 0x4622b2c5690231 0x15b408c45698ad6 0x9de2cd82768233))) (q (q (w 0x155a293c6170a4d 0x165c2a945578bae 0x15ae30285da8aa7 0x153a2b6c6050b45) (w 0x18142b8454f8c0a 0x14ee303853a8ae3 0x213bc60704ed 0x18042b240018c02)) (q (w 0x165e300859c8acb 0x16da2b4c5f10ad1 0x174429f459b8ba2 0x16762e8859e8a7f) (w 0x114a2a0c58d0a81 0x9d4228445384ea 0x114622e845284eb 0x116a13ac45d04e9)))) (q (q (q (w 0x11ac3ce445388ca 0x163621b886c88b7 0xc322cfc4370c29 0x16bc1ef839101b6) (w 0x184430987b30b7a 0xb1444045a38c1e 0x174612482688b6f 0x135a2ebc54d0b1d)) (q (w 0xddc41645478a8e 0x13bc1bc84f28bb7 0xc343dc80de8be3 0x38403e85408c03) (w 0xa2c14285988c0b 0x151e2a3826a8517 0x16e2303c1cd09e1 0x6cc3b546158a82))) (q (q (w 0x1dae1a583e88c2f 0x3723cec38d0146 0x9a23dcc7550a92 0x175c134482d8b2a) (w 0x21b60c084d08baf 0x6cc3bf48818966 0x178e2ce85e28eff 0xa42443c35d07d1)) (q (w 0xe6a444c5410b4e 0xa0c1d0488b8696 0x1ff63fe8350911b 0x10fa420c2c51081) (w 0x105c140443f864a 0xd2c1ec488f882a 0x13f41ab887a9123 0xa0c1a583969127))))) (q (q (q (q (w 0xe5a44ac72707b2 0x22661cf889780be 0x177244dc2970901 0x114622883510b36) (w 0x12aa2cdc45510e9 0xa5c1cf45dd88aa 0x13f41ab84ec913b 0xb9c171830689fb)) (q (w 0x6c0028540913f 0xfa2450c30b060e 0x22961a588a3816e 0x165e2cb85cd07f5) (w 0x173626082d30955 0xc2c183801b0599 0x229e1798048859b 0x22a617582e3093d))) (q (q (w 0x1792455c361102d 0xa5c1cb45e58a86 0x121c1588482915b 0x147e28f823c8563) (w 0x21fa457c1e90a0d 0x22c622a85dd05de 0x13ba459c1cd0481 0x9b227fc4ff0386)) (q (w 0x200440848b58b1e 0x2242408c3ff05a6 0xa5c44c4891857e 0x22e6039888a916f) (w 0xa0245dc1c903fd 0x21b2205c40b080e 0x21b625584b305f6 0x15962b2857702c1)))) (q (q (q (w 0xc942bbc75d0885 0xb342d485828ebb 0x178e2f1848e8b53 0xa0245ec4c10955) (w 0x12021dec3bd0766 0x125444d48bf892a 0x120415788709137 0xf2c1e2828090e3)) (q (w 0xdec17a87289183 0x1a4e39d86928e53 0x16aa39dc2d3109d 0xb3401880330a82) (w 0x138a166c2890616 0x8122d5c6110bf6 0x230e044884f838e 0x80a282c1e90a09))) (q (q (w 0x8ea289c51308f6 0x13ca462c1c902ce 0x15f444a48c786ce 0x1d406e45ad8b5a) (w 0x232617a8280912b 0x13c2465c1c90479 0x13b2466c4fb0386 0x21b4401486f90de)) (q (w 0x233e14c848090db 0xa02468c3750ed1 0x74c27b48d38f9e 0x22620e9c4e309d2) (w 0x17411e48d58532 0x37c052860491af 0x236e16a886c91b3 0xe341c5800d0521)))))) (q (q (q (q (q (w 0x23461bd88d091bb 0x1da245ec2d11179 0x19a400c2d51002 0x9dc2d248df80da) (w 0x238613d841a8b4b 0x238e0ce81a10a85 0x204a472c07f01c1 0xd9442b48e785de)) (q (w 0x23a627c84ec90af 0x23ae1b380bb07d9 0xc5a39ec2d10e79 0xcc43f448ed8726) (w 0x23be03f87368fd3 0x1292410c2ef1041 0xf9a478c44d02b2 0x228a479c3a1062a))) (q (q (w 0x16c42548f586ce 0xaec3b648f780c6 0xa5445f48f98902 0x23ee17b8280917f) (w 0xe2a47ec34f0719 0x15c06948ff869e 0x73411e4901847a 0xe42482c0b51207)) (q (w 0xf6a483c3d90b76 0x47c26849098156 0x75a28bc5170a0e 0x4ec0bc82e906e2) (w 0xe7a060c0c30182 0x159c34f40c38776 0x75e29486aa82f3 0xd8c1d0831507d9)))) (q (q (q (w 0xdc60b4824085d3 0x1aaa485c4550965 0x1502486c6a90a5e 0x103c140490f815a) (w 0xb4439f49118822 0x8fc0ef82409227 0x245e05c823e922b 0x24661be837509d9)) (q (w 0x246248dc169047d 0x6c165491988aa 0x247626f88368597 0x6623b3c37b0ecd) (w 0x65a29cc1970a72 0x4ac241491f835a 0xf7c2dd838a9243 0x12b417882d68b77))) (q (q (w 0x2d406949238966 0x534422492584ae 0x3620a6c049009a 0x4d2422c0d500aa) (w 0x115444049278292 0x73446348818bba 0x70c27d84ee9253 0x24b609581929257)) (q (w 0x34406981870049 0x2a421980de804b 0x24be14a8280830f 0x83437d83c10c7d) (w 0x24ce121826a9263 0xf9a49ac05b07d9 0x10141f443e780b6 0x24e60448560926f))))) (q (q (q (q (w 0xf9e39483e70f0d 0x24d41cd493b862e 0x24f627a8514926b 0x1da44188729072d) (w 0x19dc2948674927f 0x22141d986fa9283 0x1fb42b08941085a 0x25161de86fa9287)) (q (w 0x23dc4078947859e 0x1e1c4a0842d110a 0x25263f685610f8e 0xa0416783e70f35) (w 0x252422984810576 0x212c442893f1286 0x1fb42b087c70532 0x24ec1d043e78f0e))) (q (q (w 0x1f1c3f68561072e 0x24fe29586fc9277 0x1e1c3f689471275 0x10b43e38561072e) (w 0x1e9437e493b9282 0x10b43e387a5859e 0x1fb449d82931282 0x203a4a1c7870ac2)) (q (w 0x1e1c3f788d1102a 0x24ec14989430502 0x20563e385610fda 0xa0440a845710bd) (w 0xa4c1f387c71286 0x20562b087ed1276 0xe6c4a1c37b07d1 0x19724a3c05d00c2)))) (q (q (q (w 0x66c49949498efa 0x1faa499c197047a 0x197449986b5014e 0x152c2ef84770246) (w 0x12942f685e90b2a 0xafc18a894902b2 0x24e407283ed0fe6 0x101c1cd865100b6)) (q (w 0x10b437c828306f6 0x20543e287f91282 0x1f3c2fa83e70f52 0x1e1c3f6893b128e) (w 0x25141cd43e78ac2 0x1f1c1f383e900b6 0x9f44a0842d0f0e 0x234449a43e78ac2))) (q (q (w 0x15843c383e70fde 0x1e9414043e78fda 0x158449d829307ce 0x1e1c4a0842d0f8e) (w 0x15843c383630fda 0x206c4a1828087cf 0xe841cd82af0ac3 0x17b60ef82628bd3)) (q (w 0xddc46445f58306 0x197615683ed07d6 0xc6a3c3c2190401 0x1dcc18d47a58fb2) (w 0x1ea61b188048ee7 0x80a3e2c36109e5 0x14a437047c7825e 0x52409847d98dc6)))))))) (q (q (q (q (q (q (q (w 0x1a7a098c481090e 0xa6424347eb9262 0xc7432e83188fdb 0x9bc2d2828e8cbb) (w 0x139e2fc84e6851f 0x1bfa2d2c1b903e9 0x1bfe2328467119e 0xa6430187731095)) (q (w 0xdd41c987748c07 0x1dd614c84848ee7 0x1582290c5210a09 0x15861d0839b052e) (w 0x80c3f7c05d03fd 0x1fe602f84f08fe7 0x12ca40ac123103d 0xc2a40fc4ad05e2))) (q (q (w 0x29c32b48c98512 0x12b2467c6bd0ce2 0xc9418444c38986 0x57c29f85789263) (w 0x24ce0bf816e82bf 0x24d633587610241 0x48249cc66b0241 0x17c43c6493b82c6)) (q (w 0x4d40c9494389de 0x251e158829a928b 0x120a4a4c455090d 0x78c11d494b88aa) (w 0x253e03184f0929b 0x25460a581450325 0x12b24a9c2550add 0x17dc11f44c7898e)))) (q (q (q (w 0x7744a6495582c6 0x255e1fa865a929b 0x20124acc2c5060d 0x255c376495b86ca) (w 0x248e0b4892292af 0x10824aec1690965 0x1bf24afc27904f6 0x19411e495792ae)) (q (w 0x240a4b0c0bb07da 0xd0c140494f929e 0x5942614963867e 0x259619284428987) (w 0x5be08d816f12a1 0x245a4b3c0110135 0x16c4184491784ae 0x25a621882c50eaa))) (q (q (w 0xf724b5c2c50ccd 0xd14140496d858a 0x25be14e8898868b 0xaee15d82af0e8d) (w 0x209a4b8c4970905 0x46c0b288278936 0x1304248828092e7 0x25d616a83188983)) (q (w 0x25de19d80370631 0x97e12f811f04c1 0x98622787650c25 0x126a3b2c34f120d) (w 0xea437d4907856e 0x1c624bcc6e10c86 0x115c279497b858a 0x25fe15c801292fb))))) (q (q (q (q (w 0x26060a78149032d 0x260e13c82db0e55 0x255a44ac0e51129 0x178a4c2c3ef07d2) (w 0x9be22f826f050a 0x1e2430e81030cd1 0xa1603780a08207 0x14821dbc3b70ecd)) (q (w 0x10cc439452186fe 0x1d9e21788fc8bc7 0x224a1e3c431078d 0x10c42db4789876a) (w 0x10ce21987828b6f 0x1d523c1c43711c9 0x11a42604873885a 0x13063e5887488d3))) (q (q (w 0x57a3fec2730ff9 0xa24137415f8226 0x16ee21785ba84df 0x168a302c4370c09) (w 0x10e416645a38872 0x1e2620a8788859b 0x24c243ac42f11fd 0x10ac4b248938856)) (q (w 0x23f60e6894e91cb 0x2102215c42b087d 0x10bc3b2443f8862 0x1d96124860a885f) (w 0xd2420c1810999 0xb6a2a8c0010aa2 0x141c27748ff87c6 0xfbc1f449318be2)))) (q (q (q (w 0x25962278472929f 0x1d8a4c3c2d50cb9 0x11f44934763896e 0x1b5c193862e9313) (w 0xa409181969317 0x263e4c1829e931b 0xc6414182bf0b75 0x120c158849a9323)) (q (w 0x264e0b584ac8563 0x7fa247c5e5091d 0x207c26845e5837e 0x1c240904995895a) (w 0x251e4a38486932f 0x1b6a4ccc12f0fe5 0x1b6e37c86e50ece 0x27a4cdc2c50949))) (q (q (w 0x1b6036806706ea 0xe6a1bac1690add 0xbc4267437986f2 0x267e0438200933b) (w 0x138a4a1c1c91285 0x119409044e3869e 0x268e0de81209343 0x15022b4c5690b15)) (q (w 0x94c4d140a5814a 0x16822c5c241047e 0xabc40949a591c6 0x812409c39b0742) (w 0x9024d3c12f00b6 0x61425649a980b6 0xafc1f64185932a 0x26b609781fe9357)))))) (q (q (q (q (q (w 0x198a4a7c34b129d 0x6e40fb49af8512 0x25344a889a09363 0x26d6128823c9367) (w 0xf861cb83e1062d 0x26de05880a70c9d 0x18ee03f80750c75 0x26e605580b10c8d)) (q (w 0x18dc33080770d61 0x18d403b869a9377 0x1ecc1e3463b8c76 0x1bc637881208d37) (w 0x18022f4c3610bd1 0x1fc3cf44398872 0x131e0b384c68c03 0x1e7e4a1850b10a5))) (q (q (w 0x9a2429c50b09e1 0x8024dec20d01da 0x1fe24dfc1cb0ff2 0x16fc36d47f980ba) (w 0xae402180128db7 0x27060e484f08087 0x245a42cc06510b1 0x6242b749c382d2)) (q (w 0x27160b484ad132a 0x1f1a4e3c05f1069 0x70411e47ef8fde 0x54c3f749c9816a) (w 0x1e4e3c9812f0562 0xac2005c00b024d 0x1fca3f7c4831302 0x1a3a287c12f0a1e)))) (q (q (q (w 0xdc29c49cb86ce 0xb9c26a49cd825e 0x12f617584bc939f 0x9024e8c3f50aed) (w 0x2b429b49d3838e 0x25c6095897093ab 0x3d42eb49d788aa 0xb4425845d7885a)) (q (w 0x276e014819693b3 0x14da0c8c1230321 0xfd448449dd80f6 0x13de1b684f693bf) (w 0x14f22b8c5710a79 0x13dc27449e193aa 0x17fc13a84f789ca 0x9d629e85430ad6))) (q (q (w 0xeba2b5c63b0cc9 0xd1213bc2770b86 0x1cc39b43458682 0x170e22784e8875f) (w 0x12924f1c011013d 0x2796227860f0bce 0x7fe0ef81e303fd 0x1fca463c1cb118d)) (q (w 0x5fc13149e78252 0x2ca4f4c23d0482 0x1a4a000c0010aaa 0xa409180b3832e) (w 0x67c13645558336 0x15a4126419f8416 0x132626484b0849b 0x1c6a2b4c2090a79))))) (q (q (q (q (w 0x12124f5c443065a 0x6940ca4485892e 0x1aaa4f7c16313db 0x1e431947e78fce) (w 0x65a03cc3850c76 0x27624f8c1a90252 0xe1c1ed49d9898a 0x20f43aa87b90b92)) (q (w 0x16fc1e9838c870f 0xf4e3aa883d0f72 0x27ce1fc83f70b41 0x15da4fac0b1070d) (w 0x1fc34e498b9316 0x15240c346d98db2 0x1ecc17083dc830f 0xb861f9860f0aee))) (q (q (w 0x48206ac02101a9 0x2c434a41e183c2 0x27e601180d093ef 0x34206ac25b01a9) (w 0x161a12dc40700e2 0xa2423b49fb8372 0x27fe00c853e93fb 0x2806129824f1271)) (q (w 0x1c61e280710139 0x280e1d383230ebd 0x1d92502c0fd0c99 0xd342cc476581fa) (w 0x28261fa83c6940f 0x19da0bec17d0241 0x211a505c6c10866 0x4043204a0d81d2)))) (q (q (q (w 0x3d40808632941f 0xea403b83d28203 0x3bc074863087a7 0x18cc07c864681d3) (w 0x2c435f40e981d2 0x1b8a508c6eb01f3 0x1e72509c6450752 0x1dc30887b90b7a)) (q (w 0xea4077883d07de 0x1e76192875e81df 0xe82505ca0b0dd9 0x2c43764a1588fe) (w 0x9f41e64a178d82 0x23e445b876c9433 0x1db623682990dfe 0xe7a50dc4670901))) (q (q (w 0xde42814a1d8532 0x20c41c43798fee 0x267c02b809c8a07 0x1cdc32747f7810e) (w 0xea436f4737908e 0xea435846df8c82 0xae400a46b18c6e 0x23fa00ac047009a)) (q (w 0x93c4e442b985de 0x1e60f680789073 0x256221ac4351191 0x109c4ef48c98862) (w 0x10b62168a0c884f 0x12f2247c45f091d 0x10dc3d044bd88c2 0x6d608a81b48f43))))))) (q (q (q (q (q (q (w 0x2362214c42913d5 0x11542764437886e 0x10c6218896c89db 0x236631183f50c35) (w 0x196a47fc9af0cd9 0x39432849598156 0x25b6196862e81cb 0xa024cfc0a70459)) (q (w 0xe8c44548ad915a 0x13a440a84769117 0xe6c1cf834b0506 0x26be0918538902b) (w 0x107a4efc1c710c9 0x16c46b49eb81e6 0x287e04487ac941b 0x4ce0e481330fc5))) (q (q (w 0x262510c0650409 0x482511c069020a 0x223c06a80d304b2 0x356034800f0022) (w 0xcac01a854f0b05 0x153e0b489d2806b 0x191a4e9c1290241 0x198a512c0fd01ea)) (q (w 0x10341f44a2781ea 0x28ae07a866c9453 0x262516c2570fb9 0x289215ec09d057a) (w 0x440244a2f816a 0x46400289fe9463 0x265c4da872293ff 0x18b401b89ef13e2)))) (q (q (q (w 0x15dc472832d0daa 0x28ce2a685d307ea 0x28cc32c8a2d0a69 0x28b60e3871b0876) (w 0x20c0e789d303f9 0x1b840778643041e 0x68410389df0cea 0x58c3058269033a)) (q (w 0x1bac3ee82410486 0x7b42a6858f145a 0x1a440e3871b0e12 0xda40e889a481df) (w 0x20f417085870656 0x2ac4e8842704d2 0x163c12483f50eca 0x2ae3aa85c90a9a))) (q (q (w 0x280c144889f0b2d 0x23941b787550b62 0x83e3ce854d0ba6 0x1364175848b0b2d) (w 0xcb401a442789ae 0x26962068658806b 0xd3c03381cb0e3d 0x1de415f83df0696)) (q (w 0x1cc321802900d2 0x1ce41e980b10866 0x17242a486e10cea 0x1bac05586590eaa) (w 0x1c1c38d80ef0d7e 0xe421e9c6890d8a 0xe941e882c1000a 0xa2421a888311ca))))) (q (q (q (q (w 0x1b54192879d1406 0x1c1c34486eb07a6 0x16c42a685d30dc2 0x1c6c38887550b7e) (w 0x984463871e87a3 0x1c5c29c82830246 0xdc4ba831b08ae 0x15dc214831f0c5a)) (q (w 0xf4e388854d0ba6 0xc6c141876b0715 0xcb421e862d006e 0x238a214c3ef063e) (w 0x27cc2eb858703a2 0x7461248765014e 0x65406982d51265 0x18b401b81050ef2))) (q (q (w 0x109c034819b0346 0xe941d381d10cb2 0xfbc214875f12f2 0x1a2421d867507a6) (w 0x1b8434887070d8a 0x1d542df854d0be6 0x1c6c38880ef0d7e 0x19d21e9c3d1079e)) (q (w 0x280c10788e503a2 0xf441e783d30daa 0x1a24370854d0ba6 0x1c6c38887070d8a) (w 0xf6a0e8c0ef0d7e 0x1d542e4883d1116 0x150c2468470841f 0xd44123824509c2)))) (q (q (q (w 0x16d41ef86090462 0x160c147801b0032 0x172419580350b42 0xd630885df0eaa) (w 0x20541ef844f0595 0x215c1cd871f0696 0xfc401a875f0746 0x177c2198005041e)) (q (w 0xb842a485c90bf2 0x1d5430786110eb2 0xe1438386c50d12 0x1c8a01ac0b10112) (w 0xd8c1d08293126e 0xc0433a80350dd6 0xa3e38d80890e12 0x109415080330581))) (q (q (w 0xa0c14e86750616 0xe8c1b786eb1132 0xc943ce88e506c6 0x16c414786d5100a) (w 0x2242a687550ba6 0x10ec07786bf03a2 0x1c6c38887070d12 0x74616a877881df)) (q (w 0x83e3dc8073041d 0xa3e19583a70ebd 0x185a160c20f0ce9 0x1ee42eb858700e6) (w 0x1afc32c82490cea 0xe1e1c386e08657 0x196437583f50582 0x28c05a80bb0cea)))))) (q (q (q (q (q (w 0x9140dd42c181de 0xf7c3048231069e 0x15ec2a0801b0032 0x1f41f8859d0b42) (w 0x19d439c83870866 0xb8414785490b92 0x1b1434486e10eaa 0x1bac35f80a30e0e)) (q (w 0xc0401a86748377 0x7b437581bb100a 0x18c02d87110e36 0xd616086bf01de) (w 0xb0401a80b70655 0x19d201ac0ef0146 0xd601a80ef81ea 0x45608a811709d1))) (q (q (w 0x64a0ddc34f0b85 0x21aa147c1ab0252 0x1fa418b42c180ca 0x18403184f28657) (w 0xf46227899a870f 0x19aa1e9c5db0831 0x14ac391442581ea 0x1e12214c035084f)) (q (w 0x52c49d44e18392 0x1f022bdc1970332 0x72c3b7459d8a62 0x170e41283e48b6b) (w 0x1ea230bc2f11005 0x286c47c46918112 0x1d2e044874a8ecb 0x1efa3b5c3630d1d)))) (q (q (q (w 0x20723b7c3e70a62 0x1e161f38709059e 0x14c43c288ed07c9 0x205a3c2c76f07ce) (w 0xf9c2ce878506c6 0xee4384881c8b3b 0xcd23c2c3e70773 0x14c42e183550e12)) (q (w 0x1dbc2ce832f0f0a 0xf9c29887c107ce 0xcbe1f385310e6a 0x130203cc0790ad5) (w 0x2164279433586ca 0xa4c38482808983 0xffc298844707c2 0xcbc3b783e707fa))) (q (q (w 0xf9c224832e87c3 0xf9c29887c107c2 0x176c19a432f8e6a 0x14c4197433588ae) (w 0xb6c18e432f87ce 0xf9e0ca869287c3 0x10c437643ff8336 0x1bb2224c7190dae)) (q (w 0x39c30d456b92b2 0x10fc337459d81e2 0xf6a2e1c6670cc6 0x83a30dc32f0162) (w 0x289c365420f8162 0x1dbe07a86f48e6b 0x19ba3c2c0f50ccd 0x39c327476f8ede))))) (q (q (q (q (w 0x3b431847a98cce 0xbec2ed84208c63 0x1cc23dfc8b108aa 0x1cc619789bd00ea) (w 0x1f0613c827b0831 0x1b5c430834b087d 0x20563c286e48fd3 0x22c422a82fb07a5)) (q (w 0xc0e18185e287a7 0x282a40bc7570891 0x15dc2b187b30606 0x1bb411085270c1e) (w 0xfbc07a832f0cee 0x19dc36b85330dfa 0x1f2e3e588ac8607 0x220230dc61b0b85))) (q (q (w 0x2076197859b1122 0xda419083230ff9 0x209619785768ffb 0xfbc3df856b102d) (w 0x207438c456b865e 0x1c34307843f0f66 0x1f2c1a58531065e 0xfbc2b5840f0822)) (q (w 0x103e18186ed0dae 0xcbc07a85c50bc5 0x16b619785ac8ad7 0x1c64162856b0ced) (w 0x103c37e83d3064a 0x1c7437686d707de 0x1d5c484440f8606 0x171629887228ad7)))) (q (q (q (w 0xc941a588690ced 0x17143e086fd10c2 0x1c7436b86ed07de 0xc0e197840f0606) (w 0xc0a207c0e70c61 0xc9437445e3888e 0x19da3abc6c90c63 0xfbc41e881781ea)) (q (w 0x178c18186fd0746 0x242432a4303865e 0x183c3d9832f087e 0x1cc39b45e3865e) (w 0x10c41a5866f0736 0x183c3d989b90bc6 0x178e19787550a92 0x18e232ac52d0605))) (q (q (w 0x14ac181473790ba 0x1b943ae86e8903b 0x23942d685d290bb 0x19441e386688b5b) (w 0x183c51287b30dea 0x1b4a1e3c32f0bc6 0x19f432687350156 0xcbc36586cd0d86)) (q (w 0x194407386688157 0xf1c05545e3944a 0x2ac42e86c88157 0x19541f7881d0bc6) (w 0x115c26040ab865e 0x1ecc30d834b0f96 0x105c1f7832f0c1e 0x2ae0558303082a))))))))) (q (q (q (q (q (q (q (q (w 0x1b9437487850eb9 0x195440e80ab0d92 0x26a055c32f07de 0x22c21e3c069010a) (w 0x195437d44158a36 0xbec27e841a8983 0x238228dc8b108aa 0xcbc107461b84f2)) (q (w 0x198c1928670841f 0xcbc2bb852b041e 0x15dc2958630841f 0x83c364832f07de) (w 0x83e260830307de 0x14b4197856b0ca1 0x15ae1f788610696 0x10542b5852d0c35))) (q (q (w 0x1bea2b5c0ab0606 0x104e181856b0826 0xc0c209852d0dc9 0x172448486588827) (w 0x193a2b5c32f0eaa 0x21841a5856b01fa 0x83c1f784150c36 0x104c21d83030156)) (q (w 0x1056212888e8157 0x40c0808011078d 0x2ac20a843b01c6 0x14a4181820f0826) (w 0x3f432b40ab8606 0xcbc41e8a050856 0x20741d183ef0df6 0x1cda107c0ab088e)))) (q (q (q (w 0xe8c41e8a0f0856 0x10ac3814413865e 0xe8c209874f0d9e 0x207405583ef0982) (w 0x2ae181820f082e 0x2ae05585290605 0x191a107c69b0c1d 0x3de207863301ee)) (q (w 0xcbc38c820f0ced 0xc0e1f786d70cb6 0x1afa207c37710f9 0x1ebc43344138156) (w 0x108417d82ef0826 0x107418187bf081e 0x39c32d430392be 0xc0e18186ec881f))) (q (q (w 0x19d435580a91129 0x105619786430cb2 0xc0a21dc7e90e31 0x24ea181c41d0a62) (w 0xc9c43b41c38386 0x14bc35f4327865e 0x70c11e441d8156 0x22410241c3847e)) (q (w 0xfbc4c586fc8983 0x13c22b5c32f0a66 0x15de496823306ca 0x94c127845b132e) (w 0x6b429780b51206 0x15ae181841d0ad6 0x15dc09084250de1 0x93c129852f08b6))))) (q (q (q (q (w 0x40c0d680b51206 0xc0c299841d0ad6 0x1ff4220441d8d26 0x16bc2e983d90612) (w 0x156c2af85590f66 0x2d44654425865e 0x1ad407a86608ab7 0x14bc20e83348ad7)) (q (w 0x111c45b8910883b 0xc0c20e85350e12 0x18c619287148aef 0x65c014842501c1) (w 0x19c4193862b0352 0xe142d6832f0e02 0x282193c97b09be 0x40c080821d001e))) (q (q (w 0x3244d086fd064e 0x241423f80cb04a6 0x23341cd839700e6 0xd9436b853107de) (w 0x142430340cb8d82 0x32e36083650196 0x482193c12b0909 0x9fc482825312e2)) (q (w 0x32c2ed892b0832 0x14c420e80ab0d82 0x18c2065c3030aee 0xcbc186830b058a) (w 0x1bb4065869284ff 0xcd629883350197 0xe8c38e842b0df9 0xcd436b87c10876)))) (q (q (q (w 0x1bb41f7841d0196 0x9a4121856e8197 0x241406388b2866b 0x31e06581690606) (w 0xc0e17d82ef0f5d 0xdde1bb837b10c1 0x31e34980c70825 0x239435e441d8a62)) (q (w 0x15342e9852f0ad6 0x2ac1f786af0d6a 0x2ae197841d018e 0x2ac063c3030d25) (w 0x32c1e983770832 0x26fa055c41d0f82 0x32e42b85110a12 0x104a181c52d0155))) (q (q (w 0x19d21e9c0ab0a52 0xcbc32c8717041e 0x83e1f786d50dd6 0x104e055852d0a35) (w 0x3ee32380fb0c39 0xf4c1bb80c70835 0xc0c30d820f0826 0x3be07786fa818f)) (q (w 0x83e34f80f50cbd 0x2ac181c2571209 0x20fa063c0c707a6 0x14a40634377865e) (w 0x167407d40ab8156 0x37619780dc818f 0xe2a070c32f01c1 0xcbc22240fb865e)))))) (q (q (q (q (q (w 0xf4e19784408717 0xf7206fc32f01bd 0xcbc1ed43dd865e 0xf6619783d887b7) (w 0xe3a209c32f0885 0xcbc1c8438f865e 0xe36197838c8723 0xc221efc32f07bd)) (q (w 0xcbc1854309865e 0xc1e19783068617 0x1e52186c32f0619 0xcbc3ad4419865e) (w 0x107619787c28837 0x107a212c32f1079 0xcbc423441f865e 0x10ee197885a8857))) (q (q (w 0x149a220c32f0a99 0xcbc3084443865e 0x1216197860e888b 0x184a288c32f0ea9) (w 0xcbc450451b865e 0x8c619782308a4f 0x227a2a6c32f0f71 0xcbc2d44577865e)) (q (w 0x16a619788dc8b3b 0x9822d6c32f0ebd 0xcbc2d54261865e 0x161e19785868b57) (w 0x27922edc32f0c15 0xcbc4fa4607865e 0xb8619782e08c17 0x27ea304c32f0c11)))) (q (q (q (w 0xcbc01a460f865e 0x1846197879c806b 0x27aa309c32f0eb1 0xcbc214461b865e) (w 0x61e0c38510865f 0x197a214c5bf071d 0x48203cc63b00f2 0xe42315c86f09f6)) (q (w 0xa241c8455d8aba 0x18ee49381928c63 0x123a326c02f01c1 0x193e26c84d702f6) (w 0x104a32ac3bd11a9 0x68c20c469b8ea6 0xeb42d0402f805e 0xa0c18543ab8756))) (q (q (w 0x10664cc8692875b 0x114a361c269040e 0x6940c9894702ca 0x6fe0df88648da7) (w 0x135a378c0890f99 0x174c2f9841305d6 0xfcc20943298652 0x29c06f47038642)) (q (w 0x16661b585988e2b 0x123a39bc60d0825 0x3d4339448f8282 0x1d5639480a08ea7) (w 0x1423acc5490a21 0x26a3adc09b0e52 0xbdc25840438086 0x1be4298871e8ebb))))) (q (q (q (q (w 0x5a40a146f98ea6 0x1d7e0cd85da8ea7 0xc6a306c60d0615 0xdc0cc84ad106e) (w 0xabc418478582d2 0x71c4d442b5856a 0x1e763d2831c8f2b 0x1e9605d805f0fb5)) (q (w 0xdda3dcc1690ef9 0xd3c1ef47bf869e 0x1f0e0b486928f83 0x16ce2d9856301bd) (w 0x1f2e10e821b0241 0x8ba3e6c1ad0d25 0xc220bdc17b02ea 0x110445a422f8b66))) (q (q (w 0x1fa61a783da8b67 0x19423fec77d0d25 0x1cc2328c6b50ba2 0x1cc634f863f0f92) (w 0x12ae25582ed10fd 0xcd23e4c3ef0825 0x68c135481d82d2 0x20f63ea851a906f)) (q (w 0x27b241fc1a309ad 0x1fc2a6484782ca 0x139e273848490af 0x1a4a416c82d0885) (w 0xb541f6481d903a 0x217620889f890b7 0x37a397c72f01b9 0xd0402847418e82)))) (q (q (q (w 0x1a406843418046 0x21962f5851a90c3 0xc6418d82cf125d 0xcb420948678672) (w 0x21ae192838a90d3 0x14422c4c1690b11 0x1ec05248778b62 0x482052c0df01c2)) (q (w 0xf7a43ec253049e 0x22461a7888b858a 0x1a9e34e86990d4e 0x199c33788910ce5) (w 0xe9c2d048918cc6 0x21dc2db4895874a 0x10a621485108b6f 0x7643f2489f8512))) (q (q (w 0x23409e800302ee 0xe070808f04da 0xc6418d82af11cd 0x23e07385d0811b) (w 0x4f632b80e70ce1 0x9a2001c00304d1 0x115c41a41d98e5e 0x5a445d812f00be)) (q (w 0x1cbe294871c8ba3 0x10bc37547e58e36 0x1cc0f287f90df2 0xa4c04d82850fb2) (w 0xfbc48884030022 0x1bc42e83c30896 0x25dc15f85310242 0xcec01b831b0506))))))) (q (q (q (q (q (q (w 0x440138048885f 0x77403348a185de 0x1740f548ad813a 0x1e1412f88ad0122) (w 0xb6c3e7829f09da 0x24602480370636 0xdfc1c08121004e 0x134441188210502)) (q (w 0x14b4177808d1142 0x10bc19d803712ee 0x1e162df851085b7 0x71437c48ad81f6) (w 0x22b41a5834f00ce 0x1ea402480950126 0x1f6442882f30242 0x112c1d183bb0786))) (q (q (w 0xa0c4bb842f05b6 0x24e19d80370636 0x27204ac8650949 0x244c0b483c3129a) (w 0x13cc478883a85b7 0xd3c37c871909e2 0x1f6428d85bb0bd6 0xae422583a30776)) (q (w 0x18402a806305b6 0x1ea405e805b0242 0xa0c4bb82bf0a5a 0xcec05180370636) (w 0x12961e1844a885f 0x199a2ddc3e3059e 0x214643a838f0db2 0x18c27886f90f0a)))) (q (q (q (w 0x25c0ef81e90a06 0x1f64011804901b2 0xe8c22383bb0786 0x16ec01b831b0506) (w 0x77e037833b12ee 0x3160628a311221 0x10bc09081df0896 0x25dc19d80930b76)) (q (w 0x15416d4093806e 0x48406280bd00b6 0xdc4bb844b0572 0x1e8433a40bd8676) (w 0x25c09085030ace 0xf0c17980490fb2 0x2f41d183bb0792 0xc6c14189770146))) (q (q (w 0x2f6049833b006e 0x140c2b3859f0ce9 0x1243ec80970242 0xeec1e483c305e6) (w 0xc6c14189770746 0x24204bc33b006e 0x9c410837f0702 0xbbc01b88a10842)) (q (w 0xa1410385b28123 0x134404889110022 0x25c22582ef0242 0xcec4bb852d017a) (w 0x6a40d281ad0126 0x228441140918336 0xb3c1e1844b0806 0xdc0d280910676))))) (q (q (q (q (w 0x1962048c69312ee 0x2c435e409381ce 0xdc434940978dd2 0x3160dc8230817b) (w 0xf7a0efc1ab1259 0xda41a942858696 0x37a15cc38f0722 0x824105824713c2)) (q (w 0x16cc2ed856300f6 0x14f216dc4430836 0x36c4ee822d048a 0x10ec4ea856881b7) (w 0x152c0da80db0a9a 0xc401980db8886 0x9b416d82470416 0x6d6220858f04d6))) (q (q (w 0x229a0b0c57902c1 0xeb41cf42db85da 0xe0603a861286ff 0x1caa1c7c10512cd) (w 0x116449143ad85aa 0x5a40d48037125a 0x2d406743c98ea6 0x10be0cd80b28843)) (q (w 0x111e03f855d0f05 0x157637e88930dad 0x482017c0f1005d 0xa3c0c98569834e) (w 0x3b433441bd837a 0x1862147c1010c7e 0x253c1c643a98752 0x15e622285bd084a)))) (q (q (q (w 0x1d72013c2f3004d 0x1b7c37b45bb85da 0x1be61fa88248dbf 0x10ca3aec1690959) (w 0x1f8409044338eb2 0x174434947a1828a 0x21963d186929043 0xc6a450c41b0ced)) (q (w 0x161a176c31d05da 0x1d2a18ec54d0efe 0x14bc213474b8532 0x26fc3d082048eff) (w 0x20a40bf81c90ff2 0x229e4e080631196 0x1b3e36786d50a16 0x22b63ca817f1419))) (q (q (w 0x804410c8210f29 0x1eaa367c1c90d9e 0x20a40bf87a11342 0x1eae0f181450392) (w 0x72427785190f3d 0x1ed423f83e08f3f 0x268427585f70266 0x1eac05d814503ca)) (q (w 0x14643c6827d040a 0x80423288a70a16 0x37c33b41338392 0xf86134858f0ab2) (w 0xf8407180430895 0x1e341be81330052 0x116c05180550a6a 0x81c12187ab0a32)))))) (q (q (q (q (q (w 0x229c0f2850b043e 0x814100814508ca 0x1d8434940438392 0x7944d080430267) (w 0x8040a28465114e 0x232a021c1c9040a 0x804021879f070e 0x79641080438392)) (q (w 0x1de4431833b0071 0xe60b684550952 0xa401280e31141 0x9f401c857b006e) (w 0x116c283853504f6 0x27a40f281fb0a16 0x14c45681e90a32 0x224453879500b6))) (q (q (w 0x1cc50689c708ca 0x1dfc0e486cf0086 0x8143d588ca804b 0x133201cc1c90402) (w 0x115a021c84112a6 0x5b63e28361142a 0x140a0f2ca290bc5 0x42442e41fb8422)) (q (w 0x87e17d86168213 0x1592048c10b0121 0x10c265410b8226 0x116e13985988087) (w 0x281a232c38510a1 0x9444d0427384e6 0x1fc31844cb84aa 0x13ae0cd89da899b)))) (q (q (q (w 0x140e39588fb0631 0x16b22b2c0770c79 0x284c1c545999426 0x39431f4617870a) (w 0x171c06f40e581d2 0x1d434e40e987b6 0x53c49643db8c7a 0x2c4357414f9242)) (q (w 0x222a2e3c6630d92 0x73427946318162 0x25ec376463f86ca 0x1b5c38e855d0d9f) (w 0x1cae308871a8abb 0x18723b0c37d0a0d 0x288a3bfc6710346 0x1d3c1e3479f810a))) (q (q (w 0x38c080800f0f57 0x1ed60d185da8203 0x3ea2b4c1ab0ad1 0x20c3e340fb8512) (w 0x13a40d987a29043 0x210626f844d08b2 0x1672428c3250d79 0x9c618382e304e2)) (q (w 0x8ac00e81710215 0xaa4060410b845a 0x6940d489388183 0x2176296828e8553) (w 0x15c11989510131 0x251c47f486380ba 0x2542d8844d061a 0x198c014818f0a22))))) (q (q (q (q (w 0x170a445c1590cca 0x13c332834f006e 0x105c394874f0cce 0x26c33983ef081a) (w 0x1a45068303124a 0x178c12b83750cd6 0x2174296800f0552 0x230433a441781c6)) (q (w 0x19ac027804705f2 0x222a023c2a9001e 0xdc33187a512d6 0x288c3cf80a1008e) (w 0x19bc1208069001e 0x199a023c0b506e2 0xb1401f834504b6 0x404267888b09ba))) (q (q (w 0x14d401b83410cc6 0x8740a281530af6 0xdc4120866f008e 0x46c33580b510c6) (w 0x178c334800f082e 0x170a01fc0e30552 0x19944b08667069e 0xfbc011810105b2)) (q (w 0x19cc03480d3019e 0x19ac01b8a2f120a 0xdd407185e30cd2 0x5143aa80d2808f) (w 0x19ac0cb80b500d2 0x11c154800f009e 0xfe07185e3007e 0xfc023c5310ce9)))) (q (q (q (w 0x34e023828e807f 0xfa080c0470bc5 0x272201fc0d3023a 0x24d4080803f1402) (w 0xfe080803f1402 0x25f2069c0690841 0x5160e583650e96 0xdc210ec77f0bb5)) (q (w 0x1d8c38b425b839a 0x123424586890d8a 0xaa626c84d708be 0xb6605489b90c95) (w 0x1aca1a0c91b0d25 0x188a16cc9b705b2 0x15c068441781e2 0x27dc34e442180c2))) (q (q (w 0x170e03f86aa8af7 0x188e36a872b0df5 0x104c3a883a713e5 0x2ae40780aa8827) (w 0x5060a0813908e5 0x40c07683c30c31 0x269a239c61d0c52 0x11541c346298396)) (q (w 0xd5c1da839a8c97 0xd5e1ab885e8cc7 0x199635d844f0d71 0xad646882b50501) (w 0xe42337c5b10619 0xdc34946738f0a 0x120428687648d67 0x246415d82808e57)))))))) (q (q (q (q (q (q (q (w 0xd7420588a28577 0xd3c05883de8e97 0x1c1427186dc8eab 0x138e231845d0dce) (w 0x1b6a20bc4170ccd 0x268a36dc5110b5a 0x119c101820502a6 0x190c07686748407)) (q (w 0x19dc50b883288cf 0x17c01c46dd8c8a 0x216a01cc83500c6 0x194a382c05f00b6) (w 0x234a329c66b01ce 0x178c0638343067e 0xdda19fc65301ee 0x18c03289e905b2))) (q (q (w 0x1fdc108834b07de 0x21c41187a90736 0xcfc29686530896 0x178c07180f70776) (w 0x257c14b869085b3 0x112c29682d90526 0xcfc04380c30776 0xb6607b85e301c6)) (q (w 0xcfe2f185310125 0x14a432d46478c8e 0xdc42f6891a8ca7 0x19ae29885e28bdb) (w 0x6c23b1c2071059 0xa422341b1823a 0x136c24147658506 0x194e329865889b7)))) (q (q (q (w 0x1644f487e10139 0x1ac4f4477f80c6 0x13b2035c77f00ce 0x14cc077477f8a12) (w 0x1bfc17682808fef 0xa43f846ff8532 0x45c4cd86849047 0x102c06846858226)) (q (w 0x1a404d838f007a 0x1cdc184403d820a 0xfb41f482bf07de 0x174c3e483e48e6f) (w 0x37c1178559057e 0x1c7a117c7370146 0x8940fb471f8a52 0x110c2c080750a9a))) (q (q (w 0x1f261fa84248e6f 0x37a10dc21b03d5 0x176c2b1819b1046 0x1bc10d48238886) (w 0x1c7e38f87208437 0x184419283890615 0x7760ee87a28617 0xeaa07ec0fd0df1)) (q (w 0x4bc42743ab8a82 0x65c4c4831a8df3 0x20ce12185da8e43 0x10ea41ac1831365) (w 0x213e2a6882d044a 0x64c4d688350475 0x142c4064835825e 0x21dc464450b89e2))))) (q (q (q (q (w 0x21762988642901b 0x160a42fc9490e3d 0x532445c3f107e6 0x53619982ed0046) (w 0x1bea199c7c50e3d 0x3ce33a862d01e6 0x1f1620f88d907a5 0x21720f0c46b03c1)) (q (w 0x13cc38f446b80ea 0x984031888c89e7 0x16ca446c1690e2e 0x277c05a820705b2) (w 0x22340ca819b0cea 0x9438f88c30246 0xb6647b87110602 0x1cfc37d80f30f91))) (q (q (w 0xe6c1d1874f0776 0x25420a82bf0e12 0x1c7c288844f0a92 0x5a438b84570c7e) (w 0x16c031871102b2 0x2ec37580b50cb2 0x90c41140f391ee 0xa7a20ac6750ade)) (q (w 0x1df43ce898305b2 0x14442a480df0052 0x2ec02d80a3082a 0x19d4049846d0cea) (w 0x215c355429f816a 0x23dc3d182d98dc2 0x19d4049829f0e22 0x28c02d8061016a)))) (q (q (q (w 0xa40708674853f 0xa420d8674882b 0x1df43af81948efb 0x1d7e14f823f0486) (w 0x3c40cd88330add 0xdc31686750326 0x95c32c477d8286 0x206c37581870e46)) (q (w 0x218c04f80e30e9e 0x1fc03a86e10c86 0x27e02b80650e12 0x38c07580990c85) (w 0x7e42bf8549082a 0x6cc02e8057013e 0xa44a8856f0482 0x48c01b862d0cea))) (q (q (w 0x1aac0a1829f028e 0x1b8204fc77d0252 0x24c425875f00fe 0x60c1298675128a) (w 0x17403289970d56 0x15bc1208915038e 0x22ba04fc09f053e 0x1baa075c51906fa)) (q (w 0x2012094c71712d2 0x1740dd86e1013e 0x22cc38f871100ca 0x6ee0d984450bf6) (w 0x1c5c0dd87db0dd5 0x1c8a0ddc09f00ca 0xa24370876b0a46 0x265c3a98029061a)))))) (q (q (q (q (q (w 0x248c3ae82bf0312 0x14442d881bb12ba 0x116404f87110daa 0x9042b781c11166) (w 0x8fc12a89968313 0x25544cb41bb922a 0xa7e0b489150ea6 0x6ee0b481bb0e45)) (q (w 0x24b40d4803b053d 0x5a404f81bb0312 0x152404980de8377 0x28c01480b50a22) (w 0x1aaa0ddc1bb0cea 0x9a43c1820703fa 0x4241e1803c853f 0xa7c049846701de))) (q (q (w 0x90c0c7858f0a92 0x8f412084410a22 0xd8c03280590dc2 0x2ec01d87db0f4a) (w 0x6ec33a87090052 0x18b40788674807b 0xa7e459871e8213 0x1bec20ac52d0e45)) (q (w 0x1fdc38d83250a47 0xf436a80290252 0xda4212457f8376 0x14dc4458583087e) (w 0xc3406f800d015e 0xc8c19085af0a92 0x4a428d85110836 0x1a2438386c50052)))) (q (q (q (w 0xf437582c50cea 0x15fc36a81bb0e2e 0xf64ad871e801b 0x2832006c00d0a45) (w 0xe5c1d084f101d6 0x1c8a075c1cd06ca 0x146445741298a32 0x13bc2f889030a47)) (q (w 0x111a2bfc1cd070e 0x4a4278834b01e2 0xc0401286ab0506 0x24c2a641298dc2) (w 0x4a448189050146 0x18b433a86e100fe 0xc0401286ab039a 0xa6422b863e8253))) (q (q (w 0xdc0dd80290252 0x3c420d4129801a 0x19d401286ab00fe 0x4a407586e10602) (w 0x3401b862d0052 0x854108812081d7 0x1aac32181c703fa 0x1cc384807f00ee)) (q (w 0x196404980a48253 0x19c24580690b42 0x13741a5836d0e36 0x7cc24484e909ca) (w 0xa0c189847708e2 0x1a2438386c50052 0x19e03a864300e6 0x8f412180f1106d))))) (q (q (q (q (w 0xcc41ac83988127 0xc5c049871b0656 0x18b40c6870900ce 0x1d432180f3006e) (w 0x17ec2ef88c30d56 0x1524220858f088a 0xb9425a82bf0a22 0x25428d85eb0942)) (q (w 0x1fb4388871f089e 0x19d40b181290dc2 0x1c5c0758453031e 0x3404f81590376) (w 0xf5c07880de80cf 0x19427483ed0dd6 0x152415f80670366 0x111428880950bf6))) (q (q (w 0x3cc3f68711089e 0xa409486e11186 0x58c0ac86750e2e 0xdc316809f031e) (w 0x3ac229871f001a 0x42420d40678376 0x3401b80670cea 0x4f42ed400d8052)) (q (w 0x1cca033c6bd0ef6 0xcfc08040938776 0x3ae41e84d8814b 0x3ce30e80ed0c31) (w 0x3cc07f80f10c65 0x2bc16383de81e7 0x40612789a081ff 0x4ec0dc82090215)))) (q (q (q (w 0x4a63d8871e8217 0x1c7a0ddc3610e3d 0x13ec38f41c5838a 0x7f6277871e83e7) (w 0x1c7a163c4f10e3d 0x73438f42e588aa 0xc4e26f8452839b 0x1c7a18bc35b0e3d)) (q (w 0xd9c38f432b86be 0xd6e1b2871e8663 0x1c7a0e4c1c90e3d 0x72c38f435f89f2) (w 0xd86407871e8397 0x1c7a1b2c4df08b1 0x1f8c38f4367905e 0xe662cd871e86db))) (q (q (w 0x1c7a1ebc4fd0e3d 0x1e2438f44478e8e 0x11562f8871e88a7 0x1c7a22cc5dd0e3d) (w 0x21bc38f448b8e4a 0x13be475871e8943 0x1c7a278c8f50e3d 0x24ac38f44f99102)) (q (w 0x13f626f850489f7 0x1482282c9290e3d 0x240c38f452189be 0x177647e871e8b37) (w 0x1c7a2f8c9430e3d 0x22ec38f461d9262 0x1c96462871e8c67 0x1c7a399c82b0e3d))))))) (q (q (q (q (q (q (w 0x13fc38f45e98bd2 0x1d1e3fc871e89ff 0x1c7a3afc90b0e3d 0x1ddc38f477d9396) (w 0x1e264eb871e8eef 0x1c7a1bcc4df06f1 0x16d438f44ed89da 0x1e96463871e8b6b)) (q (w 0x1c7a1c3c3870e3d 0x1dc438f47b1920a 0x156e2ad871e8ee3 0x1c7a0e1c1c30e3d) (w 0x214c38f47c99052 0x18ae315871e8fc7 0xf22369c4df0da5 0x174438f43c989be))) (q (q (w 0x1fde4a5871e8ba3 0x22423fcc8cb0e3d 0x9438f480f89be 0x5b60b6871e804b) (w 0x1c7a411c8e90e3d 0xc0c38f44e189c2 0x20a6455871e8607 0x1c7a055c0ab0e3d)) (q (w 0x18fc38f4145828a 0x192e325871e8c7f 0x138a15dc2bb0e3d 0x96c38f44e389be) (w 0xd5e1ab871e84b7 0x1c7a331c6630e3d 0x32c38f46298c52 0xe601c871e8197)))) (q (q (q (w 0x1c7a26fc4df0db5 0x142c38f46db8efe 0x15fe2bf871e8a17 0x91c114817104d5) (w 0x82c10481ef0a7a 0x1af2114c54b0b2a 0xf2c4f1471f8ef6 0x1dee1b187da8797)) (q (w 0x10ea3bfc7e70b65 0x1e8c36c443b8372 0x98435c482b80e6 0xa43ef482f8d76) (w 0x20de1f784248fbf 0x1aa2429c2791431 0x75c35648578c22 0x1d9e3c2876690c7))) (q (q (w 0x83a437c01b0f81 0x18c163420f8ace 0x8c02284a49103 0xa022c0111222) (w 0x287403c40038fce 0xb4c3b844a580e6 0x224620184f0911b 0x1372450c2e51389)) (q (w 0xcf418c8721133a 0x58c4a2433d806e 0x2c0fa47218236 0x10040f2400b83ee) (w 0xe1c02e85e883cb 0x7de35181f58666 0x10e401485390d19 0xb3c169869902da))))) (q (q (q (q (w 0xa0c157837d0502 0x197c1d08733058e 0x28c3be805b00c2 0x83c3b883e9057e) (w 0x1ab2157c1bb0d46 0x37403988130812 0x158c0dd80a30cbe 0xedc34f83d30bb2)) (q (w 0xfbc1d1820f0d46 0x10343564401855e 0x83c204c42b0c92 0x10042f480730cbe) (w 0xf4c2ec85630d2a 0x83c35183b70d3e 0x100615783ef0746 0x37407080170005))) (q (q (w 0xef43a780730c6a 0x1a841f182ef0bd2 0x158c2ca86970cf2 0x1a7c1e985d90aa6) (w 0xe8c10786a3076e 0x13bc32f82af07de 0x1c1422b40038802 0x1ccc0fb81bb110a)) (q (w 0x16c39943b78006 0xc41d543e38006 0xc341e983210066 0x15642d785d3060e) (w 0x102434a43d38abe 0x1a841e9868d04b6 0xfbc10786970cf2 0x1a640398283055e)))) (q (q (q (w 0x18d415f83b70916 0xf8c1b0865f010a 0x96e0bc80030e66 0x115c14b84050d59) (w 0x1a8c001848b03ee 0x1672001c25b055e 0x144441285b10aee 0x1a842d683a5074e)) (q (w 0x1f641e7820f0d2e 0x243424e83250006 0x18440bc41f782f2 0x1f641c486a9041e) (w 0x4c20bcc1f70006 0x115427681e10986 0x17342488281062e 0x217c223814902f2))) (q (q (w 0xa0c14486a505ca 0xc3ec86a303ee 0xd341b985aa8007 0x7861a785a882f3) (w 0x1a7a0fbc9810241 0x96e107869910ae 0x1c22157c3a90c49 0xcb441f434d8a52)) (q (w 0xd361a6870c86c3 0xb1a1b9c5290d81 0xd3414043a9915e 0xede1a6874e8503) (w 0xf0a1e9c34d0f1d 0xd341cc43c3869a 0x4861a681208733 0x1ca21dec34d0779)))))) (q (q (q (q (q (w 0xd3420543e3869a 0x10161a6888e8803 0x1972204c34d0c05 0xd342b0440b869a) (w 0x10e61a687728857 0x162a245c34d12c5 0xd342f44491869a 0x70e1a681c28987)) (q (w 0x1f2a276c34d1221 0xd341a24553869a 0x157e1a6875a868b 0x21f22b0c34d0c55) (w 0xd34046458b869a 0x2461a68090811b 0xce20bec34d02f9 0xd340de4339869a))) (q (q (w 0x16761a687a0837b 0x15a2281c34d0a05 0xd344334569869a 0x16ae1a689868b53) (w 0x1d2a15dc34d0575 0xd3415a45d9869a 0x17a61a68654856b 0x11206ac34d01a9)) (q (w 0xd343d54045869a 0x7d61a681f48c07 0x1f6a0fbc34d03ed 0x18541a9434d8662) (w 0xa2444f867306d2 0x106c2a680170066 0xda601f810286a7 0x1b1a30ac1f10b65)))) (q (q (q (w 0x2712312c6c50a52 0x53c090462b8a52 0x22840b484ff098e 0xcc442d44c785ca) (w 0xb940fa44ff8c96 0x19560e587868c6b 0x17c232ec2e50f49 0xb943c9468d9366)) (q (w 0x1a8e124899e8d2f 0xf8e46a83e30f35 0x382289c0890a25 0x16542b1826d09d6) (w 0x153e05d854e89d7 0x145c256818f0635 0x9ec27c84a105ae 0x14b424d890704f2))) (q (q (w 0x111c0a485330a62 0x4c6172813110be 0x72c08f852d0c39 0x4bc172803902d6) (w 0xe6298885f0262 0x12820a4c1cb08a9 0x4a440f84690a2e 0x4c40a485310072)) (q (w 0xb5a01cc2e5088e 0x207c3af8281052a 0x209a098c03905ca 0x13440c281950236) (w 0x72c16b83150a66 0xe440f875f0252 0xb94098845504f6 0xa02094c52d0a62))))) (q (q (q (q (w 0xa6a098c29505a2 0x526298839906b6 0xb94098887f04f2 0x4c622c852d0072) (w 0x5ac09081f71241 0x14c40e581c512e6 0x21fc2998315039a 0x4c413d827d08aa)) (q (w 0x4a401c82e508b2 0x5ae29984f88263 0x4c4253852d04fa 0x52401c41958252) (w 0x5aa01cc1950a5a 0x4c4253852d04f2 0x63c34941498252 0x52401c850302d7))) (q (q (w 0x6540948131094e 0x47424b8506831f 0x7dc2b082b083ef 0x22f40c784a10906) (w 0x6540a482810072 0x4a429681310302 0x2bc06f403985ca 0x4040e141298062)) (q (w 0x21240c181ae8203 0x68c07885b28263 0xa0c1a5839c8293 0x112a0c0c47109d2) (w 0x2454090418f8916 0x6560b4875312aa 0xe320d7c35911bd 0x25b438e41f788b6)))) (q (q (q (w 0xac622085d30716 0x185c36f832d055d 0xac622085d30562 0xa0c14c859f0fb1) (w 0xd6640f828085af 0xaea1c5c0ed0ced 0xe7617287330e76 0xaee14082bb1139)) (q (w 0x482223c35b0735 0x14ac4b989930256 0x16b41fa875688ab 0x14ac4b9445b884a) (w 0x38c311446984f2 0x124c0aa81530132 0x11543fb84690242 0x16d427981c500ae))) (q (q (w 0x214c1d1835b0c7e 0x11641688529088e 0xe413c881f098a 0xb941eb839d0576) (w 0xd6c1ab83988133 0xd6c36d415385ca 0x26604c8153088e 0x22220a9c0730811)) (q (w 0x19cc1d380170012 0xd3c3b3841b0a9a 0x85c4f341558c4a 0x45c4fe86828577) (w 0x277444541178222 0x10942a483230252 0xb4631285110b5a 0x10f444582a51019)))))))))) (q (q (q (q (q (q (w 0x189414543578c4a 0x137429584ce8517 0x6520d5c11b0356 0x1e0c2c680290146) (w 0x23541e0876c8733 0xf1c0a8809c873b 0x41e03483bb020e 0x54612981670add)) (q (w 0xf263a983c90075 0x1c521ebc71f1059 0x6dc0b8813b13fe 0x18241eb80670a92) (w 0x1a1c288854d0b0e 0x195c35e86710e02 0x19e312813d0e3e 0xad43b482f512e9))) (q (q (w 0xccc399803d08ae 0x4f6031806100b6 0x16b20dbc1cd0179 0x19a15ac429060a) (w 0x1d944184067919e 0x15dc41243338b56 0x225409383210512 0xad429f85410aea)) (q (w 0x153420d80ad0066 0xad631285110b62 0xf5e21687990d45 0x24402780450099) (w 0xacc06140458676 0x13e1e381070026 0x20c32a4091810a 0x10b6312853e8187)))) (q (q (q (w 0x181221ec6250a81 0x18942cb44478c4a 0x1166312858288ab 0x14da234c6250b41) (w 0x189429d44938c4a 0x128631285268937 0x243a166c6250599 0x18940af44a78c4a)) (q (w 0x12b631289dc82bf 0x12f2262c62513a9 0x18944f944bd8c4a 0x63128000899f) (w 0x36a21bc625086d 0x18940da40db8c4a 0x9de3128276836b 0x154226ec6251129))) (q (q (w 0x189406044f98c4a 0x104e31284128183 0xeaa281c6251115 0x18941a943ab8c4a) (w 0x141e05a87c886a7 0x20b228bc5ef0d25 0x39439845278e86 0x14de3de869281cb)) (q (w 0x176a29dc34b0ce5 0xc7c34d453f8e5a 0x1152199c3330f06 0x1d442bb83a7074a) (w 0x174c28d85af104a 0x1cfc34945418882 0x15722bac2ef0aa3 0x63c317455d90ee))))) (q (q (q (q (w 0xeec20780f109da 0x19dc071838b0c8a 0x1bf20c7c27d04f2 0x63e33b818f01ea) (w 0x1641c787cf0501 0xedc33b840f0736 0x63e0c7838b0c8a 0x19dc0c780f10c5d)) (q (w 0xe2e2fb8692831f 0x266c24f817502bd 0x14e43494175858a 0x1e9c0bf855a881f) (w 0x141c3e98211042a 0x85607680a50c8a 0x37c01487f10d25 0x1cc27584428a0f))) (q (q (w 0x115c0e4812f0f46 0x17c410386770d26 0xa41f0455b8d82 0x1a3412180a30bee) (w 0x1a4c0b4823b06e2 0x156c10386c10392 0x1564283867682d3 0x60c05182690b1e)) (q (w 0x59c39287c90486 0x8042e8879482cf 0xa121b8c6930392 0x5b440286ed0d9e) (w 0x15f41b687a30dc6 0x7642c7807300ee 0x1f2412180a304d2 0x19140b181670476)))) (q (q (q (w 0x84c10c82170f4e 0xc041b8820702d2 0x9434981c90442 0x85433b40778cee) (w 0x15dc26e407780ee 0x66434941678942 0x72c226878082d3 0x126c2b9416d8f4a)) (q (w 0x766249853c8393 0x8562c381ef0a99 0x8ba10bc4090fb1 0x19bc2884285864a) (w 0xaac247436d8512 0x9ac136886b03aa 0x1f1a1b8c58f0ba6 0x155c06041dd83ba))) (q (q (w 0x109441285d70bb6 0x149c06f40c190e6 0x152430a855503e2 0xb8c41243e18a22) (w 0x14442d883210612 0x123e3dd86928813 0xc36019828d0619 0x2415284930a05)) (q (w 0x4a41ea83070612 0xc260d28102860f 0x126e1b180b710b5 0x141e0e281f3058d) (w 0xfbc4ab83550705 0x149e18486928707 0x22322aac2970501 0x64c34945578802)))))) (q (q (q (q (w 0x15ce51586f28ab7 0x65c0cc814b02f9 0x1a4a0ccc693032f 0x7940c741a98352) (w 0xa3c0428363016e 0x205c37e418f8bc6 0xd8c04980f683cb 0x24c20188a28127)) (q (w 0xc62049c18f06c6 0x2064140418f8672 0x160e29685c48afb 0x2141e3810712fd) (w 0x10ea083c3bb01c6 0x31a133c60f04ce 0x2182083c0f3020e 0xa0217ac2f505f2))) (q (q (w 0x178c07182f50de2 0x160c1568063051e 0xc7c40643938726 0xa0c39a8093102a) (w 0x108410245978b06 0x165c3b784ab08fe 0xf4c1db82f905ee 0x38c04383930736)) (q (w 0x160c04985e3051e 0x14d2043c2ad053a 0xa3c1da83c1068a 0x21414742f98206) (w 0x18c17a43938b06 0xe6c297834707a7 0xa3c07180ef0726 0x160c17c82ad0bc6)))) (w 0x5f3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27202970916779489044283398),(1,71032472395981558443851799),(5,93702598165047054264844328),(6,136351992635535),(10,53198934889711963091353740),(18,102816619053134),(19,111611974221965),(23,4169319978016350322705),(26,1117024664419754081),(28,1058472921126355058),(30,1035946125620854898),(31,842269347316768798),(33,1080994218401956027),(34,68009715026031669142495374),(35,1843230),(39,557138307605500927637458174096),(51,1080966175620227184),(53,5111702066741042059649330885894294),(54,64382089098023535004270728),(56,75263491412736369298186390),(59,138551015956594),(60,117659959230487),(67,7933041317280281452577),(70,995414828620832910),(71,1441184320109928477),(72,68010047315124624955744400),(73,14698602529),(74,58830449360938),(75,8855419042361449373723),(76,1058472920454709362),(79,1117006519592149162),(82,1277985),(85,8154429267762761384050),(89,11812520078),(94,129205167079578),(96,2028481148540296019733353320390682),(97,136901479833714),(98,517946396431958042),(99,10470162465),(101,136903627563122),(105,6936818032816577257612),(106,76470461755878696518033545),(109,136122750940485778154724214206602305159174),(110,1288047087694594070),(111,1288047087694594062),(112,1288047087694561294),(114,554663030772336848386302378015),(116,27808651527870649867649038),(117,62129386946608),(119,16644833313),(121,10201727009),(123,10470228001),(124,1116994968276426779),(125,12618036865563303231567),(126,53332421509149),(127,12765556771658379026443),(128,562081301574764766021884788850),(129,15033565217),(131,1013428127685279777),(132,16644177953),(133,6368961373795883989433495803322417),(138,203417369329699),(139,1612415116274950179),(140,14905419600110310195234),(144,12081004712),(147,1324114368224616454),(148,10551947481160811274251),(150,1085494518957400233),(152,39881059109978179613914924384286548108),(153,12617998509),(158,8486488680432690905202),(160,1612345298024603689),(161,96218677321870),(162,1053960524197716082),(164,62126165319697),(166,62569475050789542951002254),(167,1040455770481967273),(168,129205167038621),(169,1040449725315268631),(170,19109721485375612037220243545558081558),(175,261232970529062918),(176,1819512526527094794),(179,454633859523945113938808465196840642691095),(180,11409866894),(181,11476983951),(182,108206941353654798751948870),(183,1053944579802652841),(186,896300930824261719805153853446),(188,517967839459205205),(189,1414190210337841178),(190,98967926169768),(192,61484056442545548688442607980019204146),(194,9298240006267967250602),(195,409845160357371918),(196,9150620991290315456666),(199,954876934013198478),(200,792729753094307879),(202,1058448728514576526),(203,833264898855452814),(204,101716906524814),(207,1441182120080048145),(212,11879653521),(213,72846414752957380297089193),(215,7933059316282608001174),(216,131953543487632),(218,247611886318976968973818789919),(219,129205166882930),(221,120410953375858),(222,72844680538322124993282214),(223,118209849516213),(225,6936818041063652671602),(226,12148170866),(228,162180246880262),(229,12282388594),(230,12550824050),(232,8671005662968670707854),(233,13726043985930529439826),(235,16980033590),(236,30225064149929771279663110),(238,1040432131384664214),(239,1085494515534741673),(240,6937391256114866212516770131591240),(242,16913268769),(249,136905640812658),(250,124259512541298),(251,465522895184273126349768142905643779571718),(253,12282405017),(254,134155586650226),(255,103916131229862),(257,8597025012095827361942),(263,12214255649),(266,18136064266755552825303066),(267,1040445323443552342),(269,75264635128894884081279129),(270,1080943079432912926),(271,15906595021),(276,71952335094390630085134960507564015639),(279,542281209391555010140188172302),(280,32438948806682),(294,247606446115881701997610811420),(301,8855446074959027961910),(303,138551150198940),(304,517972787932479526),(307,4243016879569996300310),(311,31737512876698645807292456),(312,55497419007054343473973257905663180870),(313,2332724718724998253256490438705158),(314,61479127544630898690383651207710572578),(315,30226429398166602210934808),(319,827016490425324027076103684110),(320,14228750536),(322,542281209981927381692559122446),(325,247614305093061503704348508170),(327,15033630753),(328,12027736546106405347334),(335,102815746965618),(340,61149518423077930108209971155012288556),(343,8264825971336050040848),(344,5111761499046819718875755083128864),(346,136129065422589525367342973100914511175702),(348,103375628089504463476801558),(349,136901480013993),(350,55616786528941771532173456),(352,14161477815),(355,134154512908402),(357,32039412254177977467789318),(358,55497419014481076904622349192452653087),(360,16617317566374689056132723329823137815),(363,8523328116583991533599),(364,9150548930937900752922),(365,7564079388915934544008),(368,436899196801646618),(370,129208120270962),(372,8080642292014457733263),(374,113813212414094),(378,7711662348705671102617),(380,9298127401982289829921),(385,139100771557490),(387,30512035821975053840924863109280808301809214152731),(388,1008903635055517729),(389,826978101976098343806891646990),(390,12322888955435275247623),(393,15705333875),(395,120410819158130),(398,55617339480852335115362330),(403,1121523314097250473),(404,15200626076826045120544),(405,14295916658),(407,136354878382177),(408,14698569842),(409,2620635682577669083426277507141292302430101518),(410,1441254696504721440),(412,116562259992721),(414,5111763977948954719381432126767249),(415,10469253151),(416,129205234262170),(418,132505379938449),(422,1053962723153625202),(424,1522279351986061395),(425,2312449737668424247267662166745110),(427,960673812940915499691307376719),(428,1058470171474722986),(429,14430134386),(431,136905641074802),(432,1657386792527863825),(434,15436898419),(435,1017933926604423282),(436,1008909132612509726),(438,463918595677175822),(440,68457533955206619530658161478051577888),(441,16711630906),(442,129205234262191),(443,50583642456090),(444,9150688560678224183411),(447,100953275899617767240359950),(448,3357573164031870754841),(449,5111771402567208072658962749751389),(451,15167873138),(453,12684992654),(454,1540279456911474710),(455,65289410557456870878118033),(456,1540278906820018198),(460,708172733763010338040922243103),(462,8855477611153751400601),(468,76171477175660780352585842),(469,247617327592064447122667290630),(470,1058466322848489614),(471,10552217703737335218207),(475,119311441690777),(476,123709622509772),(478,136903762043084),(481,123709622419609),(483,7969961801733878521992),(484,71032435610619940699447411),(485,75263048690874751508447377),(488,109412029908202684592807978),(489,7785467364138231767193),(491,3578934090167539179542),(492,1558296054712647754),(493,8043600154838469697559),(494,1558296054712582170),(495,1558295504352788506),(496,56523849355593576647745559),(497,1040453024387555530),(499,11812552846),(511,11409670193),(512,121510733349021),(514,139103053611165),(516,436892599731879950),(517,986402131404865678),(519,128655344058510),(521,8276094658304262991257186722897949),(522,2031841),(523,119856431841313),(524,15503655095),(525,17594266599438),(526,2066251526631850164238),(527,12987016787981636993041),(530,53332488683552),(531,2031857),(532,48384350666774),(533,8523382168583801094294),(534,222653386407942),(535,11141234737),(536,12765628834750780792858),(537,409860003831472142),(538,12322888959833724805134),(539,1012721393541430119660534341646),(540,977399330801049742),(541,517946396499173398),(542,224852409663494),(543,481935743771099215),(544,413),(545,432),(546,420),(547,1012721393541430119660534218762),(548,104581381609640746623402010),(552,4206317070399367184467),(553,9335020892325443477618),(554,30226576990133590396829724),(555,15705358563),(556,1747451636638908488),(557,72543592885088743304986653),(562,103371201177185291808202822),(563,16644243489),(564,1837523629186318408),(565,1013393482733314071),(569,977393278989377552),(578,416),(581,123709286916241),(583,127558852591799),(584,6899906535768945041562),(585,213857293385734),(589,1058466323385409693),(592,123624987840968476691021847),(594,8523368653384993406999),(595,15089702383366206349318),(597,8707921672962785812686),(598,14351814606019314769930),(599,8670987641972487217325),(606,4021867640762111950892),(608,118209782366374),(609,986406526230118514),(610,14351832620417824284678),(611,8855495628299160641650),(612,1058458625931321514),(613,1139535512979595432),(614,103366957998188231465033759),(615,15052993577442286829597),(616,1135039063399170220),(621,1085494518957351078),(622,15052993577442018517068),(623,554663031952743786333545431062),(624,8523287577596651708530),(625,1666451723256750181),(627,63779392602162),(629,130872677081337733121826838),(630,123709890822301),(631,120410080764018),(632,120960977182834),(633,124258908258418),(635,13726043985930529177650),(636,2877845206683120386054),(637,1121520564580032626),(638,1135041810500395123),(639,1058472920723611762),(641,14315123814493904920648),(642,124259512311922),(643,136903292002418),(645,7748465774756885626994),(647,1121524415823536303),(648,428),(649,75264229494205337833234615),(651,129205166981262),(653,424),(655,1139532214310420634),(656,134705007009907),(657,136355885252797),(659,123157181997089),(667,127005875323022),(668,1053944579131490446),(669,116004315774998),(670,14315123789751604543522),(671,1116971880008876064),(672,16617317563898506783108653452416507932),(673,15089887040847405711394),(674,3449143),(675,4169450593402606714912),(676,3514655),(677,3547451),(678,17594266632214),(679,1058466321506164911),(680,113813212446865),(681,136901614207129),(682,1040449725651321031),(683,71032472544650382047158386),(684,3383583),(685,11812552870),(686,76171182126842491329691662),(687,4482848325663525781442146834940040),(688,1121520563573293170),(689,3547423),(690,8043465012764586795031),(691,15100985398),(692,132503232192687),(693,123157785034785),(694,3187015),(695,12617998506),(696,10884029392041627942946),(697,126458870415393),(698,121509928083601),(699,1504253408134668358),(700,66194370657973198062354454),(701,8043618185727237677083),(702,968390482211733654),(703,136354609979506),(704,3547447),(705,225),(706,3383611),(707,32989308665882),(708,9335137998015013806255),(709,103916399558813),(710,10551929453568162258970),(714,3547457),(716,9298122867039265226784),(717,103366643630194),(718,842274846687944858),(721,27506272499040244306853919),(722,11437499272096421175334),(724,8523382166934332252302),(725,1058466322848104590),(726,53332220182560),(727,3481935),(728,3514703),(729,3758489632),(731,3948067152569081397327),(733,129206643695786),(734,3449175),(735,3514711),(737,1116992768984735767),(738,2064609),(739,981897980947316763),(740,3514715),(742,1085496717980950733),(746,3514721),(747,53330340937759),(748,120410819068061),(749,4026925088),(750,134153036587122),(751,3449191),(752,3481959),(753,15033663521),(754,101167352160422),(755,3416427),(756,1121523315238363340),(757,3481963),(758,76170997447705630625464474),(760,76171477238698530483658866),(762,1135011021960126620),(764,3416435),(765,3449203),(768,10588822941716789379103),(769,7933018773990558343304),(771,517972787932512298),(773,29319845736439718850330655),(774,1589814654229069838),(775,517946946456313882),(776,508960090113040416),(777,409860003831472150),(781,12987016787981636984849),(785,9150666047629633978400),(788,1040432130981847154),(789,9187559541825710022831),(792,104576031409769848825667615),(793,842274297670320242),(794,1058472920723677298),(797,8597218666330316988586),(799,124259243876466),(803,10469253148),(805,129208119681138),(806,10551893412126692392977),(807,61146779970955291979548794257175543842),(808,96722330548270654896406560),(809,1277980),(814,1058472920723415154),(817,968391028141899890),(818,8634112156672665083962),(821,16711385121),(825,47834259308566),(834,1630431714076123171),(839,120960977617083),(840,1035948325248549047),(841,174),(843,74962256311735307723989106),(849,1414162721943052317),(851,7018293144695921571928420030791706),(856,7896044216647773003834),(857,13892722831),(865,1441278886632980512),(873,571992983282041853086264336499),(876,8043744286519219970071),(878,86447494243346119154917408),(892,1040434330542137494),(895,69823399137573463825432678),(897,12986944727088460570656),(898,129207314800791),(912,8486344547104082747565),(915,12322934001327489499206),(917,1080990919330308294),(919,16712073328),(921,986407080079573106),(922,123159127375905),(923,18438295717155610491609113),(924,10552654622728701878294),(926,1058459725644046478),(928,2066251526631850197006),(930,8264979067335235330075),(931,16375799922),(932,1835104),(934,16980574304),(937,1058448728514699406),(938,104576326557677776622018591),(939,8855419053355559501905),(940,287),(942,1062978719843836079),(944,1135043461982658740),(945,12415631392),(947,517963990832963606),(949,120960977658043),(950,9150666051479267893455),(951,128657893703713),(952,990912328974811250),(954,1044962121573064870),(955,101167351930994),(956,1035945575932575886),(957,1053962723758031002),(959,1116992773346951200),(961,10551929453568162258958),(962,343),(964,9187537021625127215218),(965,1013423728900579470),(966,1135043461982617785),(968,10551974489564368805902),(969,9150666051479267631279),(971,1139513522008596634),(974,1053962173465280654),(975,7932928700348474990728),(977,1040432131183337622),(978,124259512279154),(980,119857237147681),(982,120411020517526),(983,1062978718233223343),(984,103366643654770),(985,3416411),(986,62126433763345),(987,968388282987126926),(988,8671005645374336917646),(989,1044962120432017583),(991,517964540790104090),(992,12765664862997775466522),(993,15772115115),(994,871575679870109442291643645984),(995,1040432681274695830),(996,842273747041992818),(998,16174686353),(999,14430150809),(1000,102816686727318),(1001,102816686727321),(1002,3481969),(1003,120410080493651),(1004,1753174),(1005,1053962723422486682),(1006,103366643867802),(1007,113812741693455),(1008,102816753819802),(1009,1121511768352768114),(1010,1966192),(1011,136351656902713),(1012,12765664863547799822362),(1013,8265118744350733107257),(1014,1040455773166624934),(1015,74962256293718159898493070),(1017,12349530278),(1018,120410953302203),(1020,846779546565034098),(1021,13355960682153647882282),(1022,126456052400270),(1023,7416487435123968778406),(1024,129207382008015),(1025,14765744330),(1026,1035946125889749142),(1027,972895730905194646),(1028,1013428127551529110),(1029,118210788810902),(1030,481935193277063238),(1031,856725237389638826925274415130),(1032,129207717552333),(1034,123159932780577),(1036,118211594494102),(1037,120410617782426),(1038,1441281085924638752),(1040,1040432681274695833),(1041,1121520566325100658),(1042,53332488618016),(1044,990912329042026610),(1045,571994192503022884788084400151),(1046,4026990624),(1047,70730646787462470421659686),(1049,12683968544),(1050,69823841746828046554751146),(1051,121502545149984),(1052,12550840477),(1053,134702725243050),(1054,369),(1056,111834013960417611940257874),(1057,8634067138824709456076),(1058,990895282853224588),(1059,1058442131310518414),(1061,1040449725517127830),(1062,1013413832088191132),(1063,2176968032515577339926),(1064,8855274878243026100282),(1066,13577312604388730871887),(1068,14497276083),(1069,1058466323049865370),(1070,15100739608),(1073,1490998),(1074,127005875388566),(1076,12987016787981905428497),(1077,12987016787981637378080),(1078,9298240006267967594698),(1079,104576326557677773400432651),(1080,8560329705974532849870),(1082,12618090910408166268998),(1084,11437373169657520209951),(1085,73752592536779443454320793),(1088,134152365236338),(1089,100949475365906288218857546),(1091,120960977641626),(1096,123709756252274),(1097,12322934001327489499150),(1099,118761685827735),(1100,14497276102),(1101,1121523315976626377),(1103,463919145969901590),(1106,120960977182803),(1108,1630361895557636173),(1116,118761684885527),(1119,1121523315976560841),(1121,118210050842790),(1130,127008090284239),(1131,103366643630231),(1133,9298240006267967594703),(1138,12987016787981905813536),(1143,86441553801713007995387935),(1145,544759813907237043329574289551),(1147,127008023109787),(1152,8117414171977224265882),(1162,102816485294234),(1163,1139531114798727325),(1166,124807925784691),(1167,1085463728604979342),(1169,8670987648019868377263),(1174,1040428282691272873),(1182,1121523865061097589),(1183,16175071328),(1184,30),(1193,139100771688618),(1194,842269349196808334),(1195,1135030266030686301),(1198,1058470170803527855),(1199,1135028616763613340),(1200,120410080772283),(1202,13208386729564038815782),(1207,1035946675981107400),(1208,1121523315976298665),(1212,1117015867252736089),(1217,1053962173465305230),(1218,9298167934925336166493),(1222,96768767614991),(1223,70730646931632093518160014),(1224,4219253764885110406635521900691482),(1226,9298240006267967209642),(1228,127005942538415),(1234,1139547059999432732),(1237,120410617364555),(1238,1040432681274720431),(1239,1053944579131293735),(1240,11437499272096421175318),(1241,8375664084311025746090),(1242,1139513522210095258),(1245,963872585039691799),(1246,1441184869798633497),(1249,9335110967618539217053),(1250,9298240006267967332527),(1254,70730683775565250262589585),(1255,13577312604388730839117),(1260,1139539912234213546),(1263,118210050850999),(1268,9298001285247925452954),(1271,842269349196734606),(1272,824254950418817166),(1276,66498483964537087903039633),(1284,104576031436796394391986205),(1285,10552672637127210827790),(1286,12617998487),(1288,1117012566837813275),(1291,1135026965347295259),(1295,120411020517559),(1296,116010759012502),(1300,1139531116342124698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456432,get4 s2456432 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456432 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56406280a305e9 0xb9429583470b76 0x1dbc2b580e30956 0xc7c141820f101a) (w 0xab414e88150e6a 0x24c2c1828f0bc6 0xbdc25f834685eb 0x21c406876f05ea)) (q (w 0x205439a831f0506 0x160c15682f90126 0x38c1e983a0810f 0x21414783b70bc6) (w 0xbd62c1828f010e 0x21c17a8085073d 0xce2043c583051e 0x21c081828f0f9e))) (q (q (w 0xbd419d810685eb 0xa4c44b4087810e 0x112c27681079012 0x40c06383bb05eb) (w 0xcfa079c0e301e6 0x112c083804709da 0x11e077808701c6 0x211409082590a69)) (q (w 0x23400781ad0612 0x1a4c01b8049009a 0xed4140802301c6 0x178c04380f3077e) (w 0x972023c0470776 0xdc098811d0236 0x1044011814d108a 0xee417a404984f2)))) (q (q (q (w 0x3dc29685330092 0x38c0798047051e 0xacc3014047810e 0x25bc13c895f1132) (w 0x38c1dd844b0a5a 0x119c02380870126 0x18c4fc404781de 0x1a43e7839b0502)) (q (w 0xa742ba8049810a 0x1f3c1cf838f0502 0x40c1e0808500d2 0x11c298828f0bc6) (w 0x12c43b7404781c6 0x78c090817f087e 0x3c1a58063019e 0x38c1e3839b013a))) (q (q (w 0x24c40a8069010a 0xf04077404d8e6a 0xbec17783e3009a 0x1f3c27682810046) (w 0xe3a026c3ef008e 0xdac22840f3877e 0x179c1ee83df093e 0x12d428884850b92)) (q (w 0x1dbc16e82c505fe 0x2054051846d0c96 0x183c10740f78e6a 0x15ac07b86930f46) (w 0x28c03088f70486 0x12406880d90776 0x3cc140804d0046 0x21c04980e3070a))))) (q (q (q (q (w 0x1a402387cf010a 0x40c1dd804e808f 0x29404280e3008e 0x1362988466808f) (w 0x1a4a023c047051e 0x93c067404f8ea6 0xa4c140406f80de 0x8412980d2810f)) (q (w 0x178c147804701c6 0x52c2af40218206 0x344090800f0f3e 0x2d4042806900de) (w 0x178c147804701c6 0x6ba037c0210206 0x3c14081210382 0x2d40428069071e))) (q (q (w 0x1bc01183b70c06 0xa3c2f181030042 0x13b2010c04701c6 0x112c04d806b0022) (w 0x122c031806500b2 0x38c04287cf0736 0x841dd852d008e 0x4404880c68023)) (q (w 0x4601080e30776 0x46008804d0041 0xe82010c03f0d25 0xdda01fc39f0872) (w 0x582023c54d1172 0x28c2bc404d885a 0x1ae01984a680b3 0x160401489af03f1)))) (q (q (q (w 0x982037c4430836 0x252048c0070012 0x7e200ec01d003e 0xe2425040938372) (w 0x31e4aa86928137 0x1a4a067c1a70d25 0x70c34940d382c6 0x3ce193869281b3)) (q (w 0x9aa07bc5890d25 0x4bc3494107848e 0x52e1cc86928263 0x70a0a6c1950d25) (w 0x1a4a080c10104a6 0x26b43494161898e 0x5c17381f682c7 0x10942df82a30012))) (q (q (w 0x1444214854d0836 0x19fc37384df0dca 0x4ac349417f8ece 0x7842b685028257) (w 0x16b42df88750546 0xdb20cac511084a 0x9cc01880df003e 0x16bc2bb832301f6)) (q (w 0x16b403e85630b7a 0x110c222851b084a 0x1a4a07dc289113e 0x72409341ad92ba) (w 0x6be3a286e4824f 0x24a085c2650215 0x15dc166409380fe 0x70e47283250512)))))) (q (q (q (q (q (w 0xb8426e807d0879 0x1c820cac19502aa 0x184438741a7834e 0x117c22c41c98da2) (w 0x113c01984710926 0x70c2bb82c9086a 0x23941448883064a 0x23bc36041c3822e)) (q (w 0x112a0f0c6ed0d5a 0x21bc21941e389da 0x1a7c34a857b032a 0x17e408a85110b92) (w 0x6ba0cac34f090a 0x65403f858d02aa 0x15242fc84e3022a 0x1f641a78511090a))) (q (q (w 0x6562c686a682ab 0x1f1a0fbc19b04d5 0xc942db4197832e 0x1bac38d87110e2e) (w 0x43c15e42598daa 0x99610c899884bb 0xe03f80030d31 0x1372005c5710015)) (q (w 0x65a04dc5b10136 0xa40cbc12f03ba 0x15242a680df00e6 0x3e607c81dd8a22) (w 0xb44139c4ad06ad 0x4a438386ab0e2e 0x1f62151c5110a92 0x266039807f0132)))) (q (q (q (w 0x1a4a0a9c02902a5 0xb362e382c983ba 0x10ca07cc0f90d25 0x54e35f861302a6) (w 0x772168c9910635 0x15242d88693060e 0xc943088511104a 0x1a4c05881dc85cf)) (q (w 0xbd6044819685df 0x640d084ad0a79 0x10cc3098247048a 0x6e42c38231036a) (w 0x1c1c34486ab0e36 0x3e435f82f78162 0x1bb217cc6d5084e 0xbe437542fb8a5a))) (q (q (w 0x15641d7819685f3 0x9b43a0858f0052 0x3e437541978162 0xc26213871a85ff) (w 0xc04236815302a9 0x105437582ff05f2 0x1cc145867282a7 0x1e4c226884102f2)) (q (w 0x3fc34980110fb2 0x45428885c90daa 0x1f641a784850bf2 0xf7c27182e30022) (w 0x12143df85c90bf2 0x2c41a784270a22 0x54c00887d90d7e 0x2c413340ff8dd6))))) (q (q (q (q (w 0x443ec807f0d7e 0x54c07f820f0dd6 0x556077815281ff 0x18dc022c6b30089) (w 0xa540f141798c42 0xdc168831b0746 0x2c4349862d0676 0x38c1a7864702f2)) (q (w 0x3b407380f10fb2 0x55407f81530022 0x105c022863c82f3 0x3fc0aa81790f52) (w 0x1160a980e301da 0x3b6192837109b1 0x1ad207fc6970d25 0xbbc35b867b05ce))) (q (q (w 0xa8a0a9c6eb059a 0x239434486ab0132 0x1bec22085d30c26 0x11418481530d7e) (w 0x10ba0a9c6eb0daa 0x3e417d41558052 0x1fc2b340f982a6 0x10f42dc835102f3)) (q (w 0x1c5c318843106d6 0x2c421986130066 0x158c09486850d7e 0x179c28885c90886) (w 0x3e437586d5090a 0xe602281530072 0xa4039807f042d 0xe435584330c26)))) (q (q (q (w 0xe637586bf05fe 0x14e2022c7930d25 0x20c3d140f98052 0x78e097853882a7) (w 0x3ba102c1cb0409 0x1a4a01cc039082a 0x1e7210bc103139a 0x17cc07642678052)) (q (w 0x11b4123844101db 0x5ea14ac71b0d12 0xbac25e8455014e 0x239443582ab06de) (w 0x16143ea85d509b2 0x151c2c785910b26 0x12741e782950d86 0x5ee38d83250e0e))) (q (q (w 0x196414ac40d1005 0x7740c980a70952 0x66c3498793025e 0x1afc213803902f6) (w 0x9d4122882c82f7 0x6842a585f90216 0x6d42218485033a 0x1a24355871b0372)) (q (w 0x1274236817b0e0e 0x13a20bdc6bf084e 0x5ec36a4193914a 0x5ec213853482f7) (w 0x109c07f817b8df6 0xc401980da81ff 0x6d420d819d0342 0x163c08380ec83bb))))))) (q (q (q (q (q (q (w 0x1aac0ee871a820f 0x1f6400187070d12 0xe421380ff03ea 0x1b5435f817b05ca) (w 0x2884030885a8007 0x1a4c382812f0f46 0x3fe001803900c3 0xfb4014834b0665)) (q (w 0x196420080b7075a 0xf8c3ec807f07ae 0x1bec0dc880307de 0x3fc16a86bf0d56) (w 0xc27f80390006 0x2143d640038072 0xe20a800281ff 0xab4247417b81de))) (q (q (w 0x11cc2258349056e 0x100c29980f101c6 0xc40880e70ca6 0x122a078c17b0072) (w 0xf0c22583430bb2 0xab623380028547 0xab4151c4030545 0x39c32980e301e2)) (q (w 0x5ec01c80031022 0xa8c3f3843a81e3 0x83c03f81090d7e 0x194c3ec80e301e2) (w 0xc008881101ce 0x100c400817b0072 0xc0bd80e70ca6 0x224432940f18072)))) (q (q (q (w 0xe400180e702f6 0xe54510400381e2 0x19640dc86a281cf 0x112078c6bf0d56) (w 0x5ee21380030626 0x1cc03f87ad0fb1 0x1c6c31181dd0746 0x1a2436a86bf0d56)) (q (w 0x118442a42a38e0e 0x5ec15142ad88be 0xa8e0778039084e 0xd2c1d382910721) (w 0x129c51485790b4e 0x16343c180070146 0x3c4391807f0126 0x152434486fb0d56))) (q (q (w 0x11142a285110b7e 0x5ec35f84430a96 0x11b4213876d0fb2 0xc0400183130072) (w 0x142a0bdc0ef0546 0x5bc19881cb02a6 0xc01c86931332 0x854047415382f6)) (q (w 0x11042c780a70492 0x13c20b7c6ab011f 0x85632c8723081a 0x3bc35f815302de) (w 0x1a4a01cc03902f6 0x3820a9c02903c6 0x1642a6416f80f6 0x106c035854c80b3))))) (q (q (q (q (w 0x1c8c296803880d7 0xde01b85a88073 0x28c05389a507d5 0x6460c8869282f7) (w 0x1b520f1c0350d55 0x132124c6eb05ee 0x3143078019048e 0x10cc00280350d56)) (q (w 0x1a2437587390162 0x14f2148c5110a92 0xa8e05884c50dce 0xb2a148c0390521) (w 0x143df875505c6 0x14ac14886fa856f 0x37a148c6bf093a 0x14f425684c50062))) (q (q (w 0x68403d882d048a 0x6d40ee810b033a 0x1c1c36a80350d56 0x152438d86bf0d12) (w 0xb2e221854b0a22 0x5ec0ac80c503c5 0x1bec16582d50966 0xa4424e83650d7e)) (q (w 0xd20bdc0390a56 0xa4629581e38072 0x14ac14882490d7d 0x13e40cf80da8493) (w 0x1ec062815b02ba 0x1ce435580b10866 0x1c1c34486eb0e2e 0x14442a484410b1e)))) (q (q (q (w 0x92418082910d7e 0x64a0cfc6fb02f6 0x3c422781b9081a 0x17ec38887170d56) (w 0x1afc221854b088a 0xe4295817b03c6 0x3c639186fb033e 0x254002801b0859)) (q (w 0x894111854d01be 0x150c08c85ff09ee 0x14442a48245048e 0x3c208cc4450bf6) (w 0xc1c47240f1882a 0x29c10a417b864a 0x67e03f884e8327 0x3c450881930d7d))) (q (q (w 0xce43db82808327 0x14ac01a874c83c7 0x6840ce80da842b 0x5220dac1b50062) (w 0x564316823103de 0xa4c14089d90e7a 0x8a20f7c073007e 0x110c0a4802b095a)) (q (w 0xe1c06a402b8a9a 0xa40f1818f05b6 0x18b408286d508a6 0x1b540f784570056) (w 0x114c213871b036a 0xa432c86430fb2 0x23c1c0807f00f6 0x854355854d0866)))))) (q (q (q (q (q (w 0x1c1c34487230dd6 0x1afc0c980f10072 0x7be103831c81ab 0x1a4c42389f10241) (w 0xa44c78266842b 0x1cc09e84c28447 0x152406f80290a9a 0xa240b6413d8a22)) (q (w 0x11142ef87110daa 0x4f43ec854d00e6 0x74601481d082db 0x744114c4570f49) (w 0x152406f813d02da 0x64c07880390a22 0xb4c22b413d81aa 0x6ec0fa87710afa))) (q (q (w 0x1f64321840d08a6 0x23c03f80750cb2 0x35435f80730d56 0xe409e854d01e2) (w 0x155c1db416d8326 0x7d4399881908ae 0x196c3ec86450376 0x1ab4047807f00ea)) (q (w 0x1534039816d0d82 0x64c0788039027a 0xfbc41440d581aa 0x3c643588e50746) (w 0x21a09ec1ef1059 0xa4039803f0cc6 0xfe50b8a0b01ba 0x21e1db88070501)))) (q (q (q (w 0x1e0c05180290b55 0x3bc06a416d8b1a 0x64e25b89ce81ab 0x14bc06ac41501a9) (w 0x7be29480d483a3 0x8c621980050369 0x6d2124c69f03ba 0x92437b42918066)) (q (w 0x1a0437786cb0dca 0x10241fd42498d6a 0x20f415642cb8b9e 0x9b60d0826c859b) (w 0x1532168ca170591 0x1a2c3568a170462 0x1b5c36082cd0dda 0x7bc16882490e3a))) (q (q (w 0x2144357423183a2 0x9b6105826c8493 0x6fa0b7c03302dd 0x22401e41bf8426) (w 0x9dc150829c807b 0x1cc00283ab073e 0xb8409483a307e2 0x16b441286130866)) (q (w 0x1a2c28883250a92 0xe14294871d0e16 0x1b5a044c3730162 0x226044829d8a52) (w 0xd5c14681290925 0x16b440688250a92 0x1abc12486bb0a22 0xa8635b867b0d72))))) (q (q (q (q (w 0x74406a82310111 0x10f426e88748113 0x6c00282b70516 0x184c21982e107e2) (w 0xdcc058860b0eaa 0x14442e485bf093a 0xd3c22285fb022a 0x72414388748517)) (q (w 0x1421e846909ba 0x10cc17083f10036 0x2c430587550c26 0x138c08a828b0542) (w 0x11142df85c90bf6 0x2243ec834f0a22 0x2260e8823101aa 0x72606a85290dd9))) (q (q (w 0x70e3ec83a70385 0x352044c0890391 0x26c308428786e6 0x1a2c19285110c26) (w 0x182c1f9871d0e16 0xf43ec829d0a52 0x74411880d5050e 0x1bf201ec1c90112)) (q (w 0xf406a80898a52 0x1c2c34581b4807b 0x10cc00286ad0e3a 0xdcc29486d70c26) (w 0x1b640da837e8137 0x1ec1d185b100e6 0x1ba42d6851103ba 0x1b9c3ab86c90d3a)))) (q (q (q (w 0x7441b9809b0cfe 0x1bda04dc03d01aa 0x10cc03d81b5127e 0x1b2c372869f0c26) (w 0x26c35a86810dde 0xd8c142403d807a 0xbd4349409b8d7a 0x744357809b0052)) (q (w 0x994349409b807a 0x26c2d686b10393 0x26e0e8824901aa 0x3540eec50f0d25) (w 0x99619287e48463 0xbd40738029045d 0x994349812f0f76 0x39e01e81d10462))) (q (q (w 0x1a2c07681a104e9 0xab41228247044a 0x12740f7871d0d86 0x163c0e8809b08da) (w 0x11142fd84410be6 0xbac25140ed8592 0x89c22a87190586 0x239415683a5074e)) (q (w 0x14a438e86110d86 0x17cc2e9858f079e 0x1f6416480a70882 0x39c24285e701da) (w 0x74404d803d01aa 0xa1204dc0d5053a 0x6ec29787e502a6 0x1eea073c0d50c6a)))))))) (q (q (q (q (q (q (q (w 0x354349850f0536 0x39e01e809b01ce 0x1f94192860d11c9 0x3b609783ef01f2) (w 0xa0c07683311085 0x1a4c24a82790f76 0x35432e852f01ce 0x35414e803d0136)) (q (w 0x39e26e80fa8137 0x16c42ef86910385 0x1444222836f0ba6 0x92441285ad0882) (w 0x3b61e786b90d7a 0x3e601e809b0d21 0x14442d8830b0835 0x4be294871281f7))) (q (q (w 0x1f4253870101cd 0x102420d80df01f6 0x150207dc5110a92 0x19c07380bf0642) (w 0x1502033c2890e02 0x19c19282ad0826 0xa2422085f30ba6 0x3ec0198031087a)) (q (w 0x11142ef8117025e 0x74407680f90fb2 0x26c01e83cf01aa 0x19e0f786d68067) (w 0x1cbc06a40338066 0xa240b38352817f 0x239415685290e26 0x45c05f83250c22)))) (q (q (q (w 0x16c42ef80f90fb2 0x144422285d30be6 0x14bc04d83cf0882 0x19c06a803d0066) (w 0x123408c40338e92 0x117427b406788e2 0x4e410485ff056a 0x1fc049887900d6)) (q (w 0x11142fd85450372 0x6d425380de80d7 0x26e288854902de 0x6d404d836f0595) (w 0x174c166861111ca 0x15240b7808f0882 0x26e38e868b0a22 0x1b04049811100d5))) (q (q (w 0x1b02035c4450a8a 0x1b5c35683cf0136 0x2fe3da84f88137 0xf40e881ef0135) (w 0x44409340e78066 0xf0432240ed8272 0xe7c1aa855481f3 0x3b40fc40fb8736)) (q (w 0x1c076c1b91362 0xc7c2d64127802e 0x106c3ef85ac825f 0xca426e413985ae) (w 0x23541d986fe82a7 0x174279416788da 0xeec23541a180be 0x76c24681d8836b))))) (q (q (q (q (w 0x177c11684e50302 0x110c2a584450bf6 0x3e4391418180e6 0x57427284630302) (w 0x6e4062844f02e6 0x1ec22285fb0c1e 0x64a07cc54d00ea 0xae41fd88a908de)) (q (w 0x13e42dc85cf10d2 0x11042f985d3094e 0x12142f385110b7e 0x2c41a980ad014e) (w 0x2c615f8606814f 0x44c00c81730099 0x136002860f018a 0x151420d898d03f1))) (q (q (w 0xfbc1994113888a 0xa9c267415d8696 0x4417896510d2 0x14e409184f9087a) (w 0x174c33d86b7079e 0x7422285df0882 0x106c04880290cca 0x618086b90d76)) (q (w 0xc406f801f1125 0xedc44b8086803b 0x20da00fc2810526 0xab413840318746) (w 0xe9419288e50512 0x3c43ec8087874e 0xd2c4d580948303 0x64e22285fb09d2)))) (q (q (q (w 0x1a4a0b2c1650d25 0x694349418d831a 0x62e0c58692834b 0x1a4a0ddc4af0d25) (w 0x1ebc34941438286 0x74649686928387 0x1a4a0edc9230d25 0x26cc34941ef9386)) (q (w 0x89e3c48692844b 0x1a4a116c9f10d25 0x25c4349422f93de 0x92631d86928463) (w 0x1a4a132c3750d25 0x1d7434942718da6 0x77e0ef8692850b 0x1a4a0dec1bd0d25))) (q (q (w 0x15a434942879042 0x53e0a786928517 0x1a4a149c91f0d25 0x2714349429d8c52) (w 0xad62f686928543 0x1a4a15bc6f90d25 0x62434942b9906a 0x3600686928313)) (q (w 0x1a4a04fc09f0d25 0x1fbc34942c39056 0x69e0d386928593 0x1a4a165c33d0d25) (w 0x18ac34942cd86d2 0xb5e275869285a3 0x1a4a16dc54f0d25 0x1ee434941018202)))))) (q (q (q (q (q (w 0x6ae0d5869285c7 0x1a4a173c3c90d25 0x4349406f80de 0x44e08986928003) (w 0x1a4a15dc2bb0d25 0x65c3494037806e 0xbae00887d8832f 0x19d2177c7e90fb1)) (q (w 0x198c00f40d581aa 0xbd602680de803f 0x25c26e84bb06c1 0x6bc271817f0546) (w 0x1c2d584a709f2 0x28c00b80290222 0x16343c1807f0126 0x139204bc7d90602))) (q (q (w 0x3520bfc46308ba 0x122449e41af8a52 0xa0c1a5847509ce 0x7e4039839f0736) (w 0x11142ef84430b02 0xbde0d786c08547 0x1ec29e84c505e9 0x16cc4278177048a)) (q (w 0x5fc22185630bae 0x1ee0dc84450bf6 0x7c409284c50a99 0xf0412382a30a7a) (w 0x42c32280970bb6 0x1ec103820d0412 0x1c4c38e80e704da 0x5fc33b868b0dfa)))) (q (q (q (w 0x158c2c0854b0bf6 0x110c222858f0be6 0x6bc06a849d0882 0x79203dc2f70372) (w 0x14c403d8097835e 0x1342a6407b81aa 0x158c33b8a0b142e 0x14c406a404d8886)) (q (w 0x126c0b687d882ef 0x158c33b808f0cb6 0x1cf400f416d8886 0x1f64039862f0c8a) (w 0xa42a6802b0702 0x282c50b86ed03c2 0x19dc345870b0e3a 0x158c03d81ed035e))) (q (q (w 0xbdc0d7816d0886 0x1b5c0c08610803f 0x127437e87130e3a 0x16c422085f30ba6) (w 0x19da0b6c3cf0a22 0x7c0b68181807a 0x57200fc07b035e 0x16ac42d83eb0052)) (q (w 0x5dc00f407b85aa 0x7e06a8531012e 0x25e2c680a300f5 0x576106807505ad) (w 0x7e06a852f003d 0x19dc389807f06a5 0x45e22285df022e 0x191410687371379))))) (q (q (q (q (w 0x5b6220858f0cee 0xe00f80030ce9 0x91409b81110015 0x20b42d985a5048e) (w 0x17ec0bf84430b02 0xa005c1b9088a 0x239432841118a52 0x1104103858f0ba6)) (q (w 0x1b5c1c1825f03d6 0x17402987e50bb2 0xef414080fb0a02 0x4de46d80111136) (w 0x198435a806b0d5d 0x82c13a41eb8222 0x8ac123800b0d16 0x12740f581b902fe))) (q (q (w 0x152c088801f08da 0x236c22285fb0886 0x8c409081cf02b2 0x44400f852f132a) (w 0x4dc0f280030fb2 0x44429782310242 0x21b209bc01f0006 0x44409b85cd05a6)) (q (w 0x13a405187d6826f 0x11142fd81b9018a 0x1ad40738660818b 0x145423c8396839f) (w 0x13a410384f50696 0x11340dc89b109ca 0x11142fd84430b02 0x17a40088137039e)))) (q (q (q (w 0xc1de80fb00e6 0x15ac04b40fb803e 0x31404bc6b50cc2 0x158c16a84b102b2) (w 0x1ac37e41eb8886 0x1ae08886d70cee 0x11340ac84a90189 0x4440f2806a818b)) (q (w 0x1f6409b844d03d6 0x44426880fb00d7 0x1aa07dc0030a5e 0x3ec169880307c6) (w 0x3140e741eb803e 0x12c40f5806b0022 0x87c07d82d3026e 0x1274026406b81f6))) (q (q (w 0x4440f2804d8222 0x1ae088806b0d82 0x1c72062c11103c9 0x42c34586fd020e) (w 0x2c2a585fb02fe 0x110422184450dae 0x11b424e86c10372 0x25e3ac809681f7)) (q (w 0x1fc05b83d70cb5 0x6e437e867700f6 0x13242f487d9012e 0x444001801f05aa) (w 0x1b02035c06b02ca 0x1ac026407b8222 0x7c08880fb00f6 0x14c406280030a5e))))))) (q (q (q (q (q (q (w 0xcac411404d8006 0x15840dd828080d7 0xb9445f822700d6 0x1ae00f804d0006) (w 0x1b2a03dc0e70d69 0x1a0437786f70522 0x1ec04c80e70836 0x7c026894100d6)) (q (w 0x13619884f2803f 0x3140018531003d 0xc29780030a62 0x1fc000858c8007) (w 0x158c35e86b50cc2 0x63ec80030886 0x14a40b683c101fd 0x400fc0d506e6))) (q (q (w 0xafc0ad87fa8003 0x1c3bc80db01da 0x16340498029015a 0x16042b1807f0f06) (w 0x1f6424285e70886 0x11142fd81b902fe 0x17f422784f6800f 0x131405680ed0412)) (q (w 0x158c03f858d10f2 0x17ec0dc84430b02 0x1c643458677088a 0x494037866c80d7) (w 0x6bc035808103f2 0x7c3ec80010372 0x600184430b02 0x19dc0f6809b0df9)))) (q (q (q (w 0x3e2000c001035e 0x1c389868b142e 0x1c6438e868b04da 0x400184410b1e) (w 0x6bc33b81af05ee 0x1c0d78180800f 0x14a407740018002 0x14b4000c00103ca)) (q (w 0x1c2e28000800f 0x1e0c093858c8003 0x19d2003c09300fe 0x107c30c401f8072) (w 0xe8c3f586410d66 0x226c46a839d02ce 0x4294801e8073 0x1bf2037c6c100d7))) (q (q (w 0x19da03dc67701ce 0x1ec01c87d9000e 0x11042e9831303da 0xc22185810ac6) (w 0x11b4005820d00d6 0x14c4000806f003e 0x792003c001003e 0x2003c00700d6)) (q (w 0x60038531003e 0x2352003c3a30c35 0xc5c43d400b8782 0xdc1af8407078a) (w 0xfbc0828048803f 0xac02382790c5e 0x285c3768a0b007e 0x406a81f50782))))) (q (q (q (q (w 0x1a2c221856308ae 0x23c32d871d0e16 0xc0d782f702da 0x18bc03483ca8057) (w 0x29c140802d0342 0xd9c20583a5059e 0xa410380a300b2 0x1fc0cf858d03c2)) (q (w 0x7b401587d90f06 0x158c22b800101aa 0x1a2c38987190886 0x5b4047865b0e3a) (w 0xae00181af05ee 0xf3c0fa81170fb1 0x4015803d0dae 0xe0018457035e))) (q (q (w 0xe00181af0ced 0x68c196864f0bb5 0x82400f83a70c5e 0x1fc0cf81e10272) (w 0x5b4005865b0fb2 0x40f680e7011e 0xc23680d505ee 0x110c2b185f30d16)) (q (w 0x1c74220858f04da 0x1bf40d78677035e 0x60d781e5035e 0x429887230a5a) (w 0xe29780d48003 0x14a435680018002 0x6141f3400b81aa 0x14a40df812102ca)))) (q (q (q (w 0xa421986ec803f 0x7e1b2801e8057 0x1de415f87550dd9 0xdcc015801f0fb2) (w 0xaec24286770f66 0x354294836511b6 0x4642ed401f8016 0xb624f848d09a6)) (q (w 0xb3c18c812f0df9 0x35450f83a3077a 0x1c6201bc1af0016 0xa0c0334039889e) (w 0x282c50b8267027a 0x177c22185630e16 0x1c6401c868b088a 0x1b0401b871d0e26))) (q (q (w 0xde00f800b035e 0xd8c50f803111e5 0x1bf403980a30056 0xdc014841b01be) (w 0x6bc36084430ac6 0x113c01640318016 0x1c64385871312ca 0x1f94207868b0246)) (q (w 0x12142f384450bbe 0x6bc3608779057e 0x186a00fc031003e 0x1c2c31781a302a6) (w 0x110434584470ba6 0x110c2b180df015a 0xa435986fd0fca 0x1b0401887d9003e)))))) (q (q (q (q (q (w 0x7e0d78677035e 0x30c22185630db9 0x32c3ec877905aa 0x2c06a801f0a52) (w 0x2c00f8145005b 0x158c1118a0a8063 0x115c3d280310886 0x7c0058529005a)) (q (w 0x1f8c100402d81aa 0x8a40e587050662 0x19dc01582f68063 0x7c00585290062) (w 0x106200fc02d01aa 0x14dc059817d0426 0x212a015c1310576 0x107403989bb1442))) (q (q (w 0x1af433086210346 0x1fb42898774805b 0x1592018c13111aa 0x156c0cd841d032e) (w 0xa4098812102ca 0xc43ec80610cee 0x81c10c8213005a 0xac01486b30832)) (q (w 0x7c00581310576 0x120a015c1af01aa 0xac016c31303ba 0x35400f800b0262) (w 0x1cc16b84428057 0x72c0b18865040e 0x4c401585290cee 0x2e00f800b01aa)))) (q (q (q (w 0xa3c35981fb0429 0x4005820f0206 0x7ec2938120803f 0xafc303815907ce) (w 0xa3c2b986b30ef2 0x1e72015c0110206 0xac3d28031931e 0x115c08186b3045a)) (q (w 0x83c008801f0ede 0xa1a00fc0010016 0xa3c35982150422 0x410782170206) (w 0x354298800b003e 0xd6c28340038006 0x197c073869e8017 0x19da00fc0030002))) (q (q (w 0x7c0d780030066 0xd437d401f82ee 0xf2c0b283588057 0x1a40fd812100e2) (w 0x8642f180e30106 0x83c06a82bb06ca 0xce00f828f0002 0x1dbc13081230fe5)) (q (w 0xa2414782190066 0xc17585730e6a 0x400f820f01aa 0x83c14782190eee) (w 0x14c406a8001003e 0x14c4081400381aa 0xa019c01f01aa 0x83c14780330392))))) (q (q (q (q (w 0x14c406a8001003e 0xe110800181aa 0xa9c09f826f04ed 0xab41fc83f709ae) (w 0x1c9c30888e50116 0x1bec32c832510aa 0x207438d86d50fce 0x163c2e985f30b5e)) (q (w 0x178c00084410a36 0x12d448b82bf05aa 0xd9414282a10966 0x27a00fc0010f86) (w 0x1b82019c0010f86 0x1b5430880f1010e 0x178c38d86fb0066 0x1f0c24e83cf122e))) (q (q (w 0x16bc22085f30ba6 0x7c38880010a36 0xb54277401f8a6a 0xb6c00f40338002) (w 0xd94019401f8002 0xce00082d5035a 0x400f836505a1 0x2ec0db8000803f)) (q (w 0x1c5a00fc001003e 0x44b082bf0c0e 0x147c1f540358e22 0x2540c982bf0366) (w 0x113c38840378002 0x40ac80bb006e 0x201bc01f0e2e 0xaa43884039813e)))) (q (q (q (w 0xffc10485db0496 0xc941b7800d0d56 0x1bec36a861111ca 0xe432983350e36) (w 0x163c01b89170bc6 0x7c22085f30ba6 0x102a01bc5350002 0x16343c180a30052)) (q (w 0x1f6430382bf0d5a 0x74c25685fc807b 0xf94051834b0a9a 0xdbc04a82bf07d6) (w 0x239400e844f07de 0x1a2c36b87130c22 0x158c22085d30d5a 0x17ec28d85af0886))) (q (q (w 0x1943ed403f888a 0xda024c0010482 0xf438940598a52 0x1c4a01ec4430ac6) (w 0x1fd415f8095089e 0x56401e800102b2 0x16400f87190cee 0x201ec05903ca)) (q (w 0x94400040618382 0x1a6127800080cf 0x2035c7c30001 0x2ec000406f839a) (w 0x1ee05c800080e3 0x2040c2390001 0x2d40004083846a 0x23e11d8000810f))))))))) (q (q (q (q (q (q (q (q (w 0x2049c23f0001 0x95c0004097847a 0x26e12080008133 0x204fc0d30001) (w 0x8cc00040a7838e 0x2d612a8000815b 0x205bc2530001 0x1f4c00040b9846e)) (q (w 0x30e41d80008177 0x2062c1c30001 0xa7c00040cb8d1e 0x3562b7800081a7) (w 0x57a06dc4fb0001 0x76c00040e78006 0x3c62ee800081db 0x207cc5170001))) (q (q (w 0x1f8400040c7818e 0x3fe2f8800081f7 0x2082c8d70001 0x18cc00041078922) (w 0x4460f780008217 0x208bc9b50001 0x89400041198266 0x49e41c8000824b)) (q (w 0x932097c5050001 0x8bc00041338006 0x4e64ef8000826f 0x209ec7dd0001) (w 0x364000413f8f62 0x5164f4800081b3 0x20a9c8c30001 0x1f44000415b8f92)))) (q (q (q (w 0x596132800082bf 0x20b3c3410001 0x162c00040bd817a 0x5de142800082db) (w 0x207bc0f70001 0x13c00041818ff2 0x6165068000809f 0x20c9c81d0001)) (q (w 0x1dac00040438086 0x960128000832f 0x20cfc4cb0001 0x167400041a1837a) (w 0x6be4a98000835b 0x2010c0210001 0x18fc00041b789c2 0x6ee10180008373))) (q (q (w 0x20dec2a10001 0xadc00041c1856a 0x71e2bf80008387 0x20e4c2b90001) (w 0x245400041898312 0x360068000839b 0x20e7c3030001 0x69c00041d39202)) (q (w 0x76e2cd8000834f 0x20eec2cd0001 0x58400041e185a2 0x7ae16d800082c3) (w 0x2080c1010001 0x53400041ed85c6 0x52e0a58000829b 0x20a8c1510001))))) (q (q (q (q (w 0x1dc00041ef85ce 0xe001817480ef 0x20bac7970001 0x14a438c400187c2) (w 0x80601b801f03eb 0x1bf433b803f0e39 0xf40ac820100b2 0xafc14a81e4807b)) (q (w 0x1dbc2f185730c0e 0xf600f8159007a 0x187a02cc1430241 0x2fa0a1c6a90f6a) (w 0x5cc2ed40bf8cfa 0x6600c80e702e2 0xba2073c0790835 0x37c20d80a300e6))) (q (q (w 0x110c2b187fd0052 0x734063805882e3 0x1e0c0518029018f 0x5c43ec86ad0b1a) (w 0xf429484430ac6 0xdc2948677006e 0x1c6400c803e82e3 0x37c00285290dfa)) (q (w 0x28c2a684430ac6 0x5c438e86770092 0x7c01b803d0a52 0x1601b852903ca) (w 0x1400f8457025d 0x7e40148190800b 0x16042b1807f0f06 0x7e01580048033)))) (q (q (q (w 0x29c015c0710135 0xcb400a82ae806f 0x16643ec8027084a 0x62c0b583ed130a) (w 0x179416086fd021a 0x45c09381fb037e 0x29c03881210426 0x7c15d87e5013e)) (q (w 0x560028037000a 0xa3c00f82190175 0x6aa002c005002a 0x206c20083370932) (w 0x1de200ac363032e 0x3438887170162 0x69c0348121002a 0x2ca00ac06b02b2))) (q (q (w 0x176c0cd801f801a 0x540a2811d026a 0x1404b852b0486 0x1c4426686d4802b) (w 0xd8c3ec86ab0cea 0x1f6c1a585110b7e 0x19da00ac06b002a 0x1c400a40278b1a)) (q (w 0x560358457009a 0xd201ec07f0225 0x1ac00a80ad02b2 0x14200ac01500de) (w 0xd613180cd0192 0xd41a284070381 0x484065855b028e 0x73401d80650516)))))) (q (q (q (q (q (w 0x1c401ac14d02ce 0x69c1b280f70056 0xfe0198015000a 0xaa026c59504d5) (w 0xae00a803f00de 0x206c12483110355 0xa2c090805907da 0x1240e6809b00ca)) (q (w 0x540028071034e 0xd405e40158056 0xcc2f1807b0222 0xae00281a700d6) (w 0xce3e6852b0595 0x1cd43ed82890a75 0x1ec010807f0066 0xac2f181030ae6))) (q (q (w 0x69c00a82eb041e 0x14bc0024015800a 0x9c3564015802a 0x4e2010c4430ac6) (w 0x7a013c153035a 0x15e43a4401f8a5e 0x2ec0af897900e6 0x9c00f81ad0fb2)) (q (w 0x142978037013e 0x1acc116401f802a 0x7c2f1810302da 0x176a00fc015027a) (w 0x7c0cd87cd0206 0x1400a813d0486 0x90c3b182c0803f 0x3bc0f587db027a)))) (q (q (q (w 0x54002852f003e 0x14740bb400580e2 0x12a00ac36502ce 0x63c0f1833905e6) (w 0x1acc042800f00da 0x9a429f82070fce 0x45c121871b0242 0x27c2218595012e)) (q (w 0x35c3e2871a801f 0x10c17882fd0aa2 0x174c21283ef0a4a 0xde41d186fb0882) (w 0x18402e805710b2 0x1400a800f015a 0xa43c181d6801f 0x3c3ec80310cea))) (q (q (w 0x1400a84430ac6 0x7e3598030801f 0x3c008c0110206 0x18b2007c005002a) (w 0x5f40d48859000e 0x11042e9803100c2 0x1bec1218097031a 0x66c2ed871b0cea)) (q (w 0x1e0028015001e 0x178c04c840503a5 0x6344c1800701c6 0xe40028015001e) (w 0x1b5450486ea800f 0x26437d86750cb2 0x3e38b85110b92 0x1f64355803d0ce9))))) (q (q (q (q (w 0x6cc0828065100a 0xd94076800f012e 0x9da00ac005000e 0x3ac1b782ab04b2) (w 0xca4192861111ca 0x22c38d86fb0daa 0x5fc00a819b0efe 0x174c00780970366)) (q (w 0x3b422285fb0882 0x3e0028365000e 0x1cd42b983d11029 0x17ac0ac800f0ede) (w 0xd9400380ed0a36 0x1e29a8189000a 0x19641fa80a90181 0x1a2438382430132))) (q (q (w 0x3e33a86eb03b6 0x1bea00ac1cf0bc5 0x1c00a8005001e 0xab436640078a6a) (w 0x41418260801f 0x1c5c2a6879d0003 0x19d400687110d56 0x1c04080a3000a)) (q (w 0x170c3ec402780d6 0x28c33a854d0372 0x9c035800708ae 0x23a013c03901de) (w 0x340f6402b80de 0x239400e82728063 0x188c36a86eb0a9a 0x3c34486750d56)))) (q (q (q (w 0x174c2f985b10fca 0x110428887170ac6 0x28c01880270886 0x1bec0778005000e) (w 0x9e04385e2800f 0xc620d807f0285 0x15342e487c10db1 0x1e0a019c7d90a22)) (q (w 0xd622185630446 0x10f417084dd0c35 0x1f433c86a909f2 0x163406f801b0db2) (w 0x158c3ec803301ba 0x138c22085d30886 0x1a00dc4450bf6 0x216400040338a52))) (q (q (w 0x1c6432283c1073e 0x106c3c8800180e6 0xd940de84430ac6 0x13e41ea8868806f) (w 0x1c642278091012a 0x56422085d30d16 0xc0401b80290ffa 0x1bb40578365037a)) (q (w 0xde38e87130d5a 0x1c4c35680750001 0x110c2b1803701ba 0x1ab2000c365037a) (w 0x401ac7d9006a 0x1433b8365037a 0x1ff2000c033000e 0x110c2b180df0052))))))) (q (q (q (q (q (q (w 0x34c051867700d6 0xde000803300d6 0x19dc22b81b90069 0xcc0028001006e) (w 0x7c415284768003 0x5ec1f8854d04ee 0x1b5c30888e50e06 0x158c34586ed0e26)) (q (w 0x14442d885d30886 0x17cc007851b0bc2 0x16540c9820d0882 0xe140de844d0886) (w 0xcc00086ad0fca 0x1d640a54035800a 0xcc35680350fb2 0x23942498356806b))) (q (q (w 0x1b5c308812902de 0x110c2b1868b0e32 0x11042f9800f0ba6 0xd435687e50dda) (w 0x1401980010cee 0x407a81dc8003 0x404480068003 0x429784270003)) (q (w 0x1c6422780028003 0x4a428d85eb0e26 0x1bea003c4430ac6 0x6f2007c001065e) (w 0x7d4019c5290a5e 0x6fc090403586ca 0xde15d86b3026e 0x12e40a081d50265)))) (q (q (q (w 0xd840a485db01fa 0x1a2c31781a3065a 0x146c2f084410be6 0xd84313403d889e) (w 0x14a401b803d08c2 0xf201bc4410be6 0x17ec01b84e3003e 0x14a43f286ed088a)) (q (w 0x1c4c01a83650066 0x1acc09b401f8a52 0x14a400f8676806b 0xd9401980110a5e) (w 0x460028001001e 0x5ac09082130fe5 0x1bf200fc2bb013e 0x4600785290022))) (q (q (w 0xde09080b50231 0xc94406828d000d 0x1c4c38c86ed0dae 0x143f285290cee) (w 0x3c1b280330022 0x113c1868002800f 0x14bc0034003858a 0xb142d14007801e)) (q (w 0x1cd40ee8289069e 0xbac3b78573102a 0x17ac0948002807b 0x144428d85490b62) (w 0x1bcc37286f50d96 0x4401e80070cd2 0x3c00283650066 0xc29480768007))))) (q (q (q (q (w 0x1efa000c001001e 0x1054000400387ea 0x1e035877a800b 0x3e1fe831707d1) (w 0xf6a008c0310ce9 0x14442a480e1030e 0xa435980108067 0xfe0bc854c807b)) (q (w 0x1f62021c58d0acd 0x21c052403f807e 0x429880048093 0x19d4043833e8003) (w 0x37c0148168800b 0x2ca025c5110a92 0x15e095805183ee 0x15c09081170e45))) (q (q (w 0x27c2218595007a 0xc4c000876d0fb2 0x3bc04b8243017a 0x341644057882a) (w 0x142036c1210256 0x146221803d0b2a 0x4ac163835b0fb2 0x90c29a819f0a32)) (q (w 0x14d203ac1c7012e 0x560008075002a 0x3e00783310751 0x23541ad83b10751) (w 0x14423f879c80eb 0x71c12180bd007a 0x25c29680750fb2 0x2cc0d48108807b)))) (q (q (q (w 0x144359810880a3 0xf405281010256 0x71c00a852d001e 0x3e0008057012e) (w 0x76200ac1550bb5 0x1c1c344801d02de 0x1c6c09d8209033a 0x20b42ed86fb0daa)) (q (w 0x152412186750d56 0x25c00785110b62 0x5d429a400f882a 0x26c00784150bc6) (w 0x4030806c801f 0x3c0358313013e 0x742007c00f00de 0x34063401d8352))) (q (q (w 0x443ec400f801e 0x2cc23e879c8023 0x109c007403d80d6 0xc4c3b682d8801f) (w 0x3c03580a30cea 0x1c400740518002 0x1b6296862280af 0x19dc37e81b50a99)) (q (w 0xe8c431845b00da 0x21c03186530736 0x14400780a300b6 0x654407407580ae) (w 0x172402b80750fb2 0x28c02885110a92 0x3c024806b001e 0x1924001869e80a3)))))) (q (q (q (q (q (w 0x1f642a6807f0586 0x1c8c29580508007 0x153403f81d680a3 0x1ab203ac7d90cea) (w 0x19d42a6807780fe 0x23dc03ac7d900ea 0x1ee000800f0146 0x18c1cd83a300d9)) (q (w 0x1d403d800f00b6 0x1ab2036c00f0146 0x217433b844302ba 0xe8423f85350776) (w 0xe1c02d80630736 0x1b40288001001e 0x1ee01f853480eb 0x28c03680750cee))) (q (q (w 0x2e409f406d801e 0xa4a03ac051001e 0xf3408e825d001a 0xdf43b0847f0f1a) (w 0x3c440c839b0742 0x16c1c3806300aa 0x14cc00780b900ea 0x4028806d0a56)) (q (w 0x1d401087d880eb 0x3c051806d0a56 0x1b409f80a480db 0x14600780b900a2) (w 0xec02740398072 0x592027c1d10352 0x13c02b80ed033e 0x13e00080510072)))) (q (q (q (w 0x2474036c05b1015 0x19d4051804b00eb 0x3c028803901da 0x28c33a807b00ae) (w 0x35201cc04f001e 0x53c025c12100ce 0x1440d780010626 0xe629587230072)) (q (w 0x36028800d07cd 0x3a01cc0390e45 0x14d2002c039000a 0x7f4033847f0f16) (w 0x1640e280c3011e 0xe601a86b302d2 0x744025811f006d 0x146416340378002))) (q (q (w 0x144037802b00c6 0x42025c00f000a 0x35401488f70486 0x1401c800f07ce) (w 0x2132008c00100a2 0x440d8802b0306 0x21c01c804b0a6a 0x40028051001e)) (q (w 0x19d4036803e8023 0xdc1c3853508fe 0x400280510ab6 0x220201bc00f0146) (w 0xe609081c50186 0x14401b81a9034a 0x35201fc005001e 0x5a409581210716))))) (q (q (q (q (w 0xfc01d80370362 0x12402880010022 0x33c01c4011801e 0x400881df001a) (w 0x160078051000a 0xc4c03580a70391 0x360008005008a 0xa6c13d85230e8d)) (q (w 0x60407d8121036e 0x94180810b040a 0x4c40e584c1013e 0x72c007c1c9053a) (w 0x40028045001a 0x6ec0ff8184801b 0xc4c09684830242 0x34098806b013e))) (q (q (w 0x136a008c001000a 0x6840678163024a 0x3409880110ab6 0x3fa008c001000a) (w 0x440e58419001e 0x4002800d0a56 0xf6c13f8638800b 0x15242d886ad0f22)) (q (w 0x19dc28886fd0836 0x20943a4400d80d6 0xc7c140835d130a 0x5ac01e831b05da) (w 0x14c408b8481090e 0x8c40908061024e 0x400288bf013e 0x221a007c06b0626)))) (q (q (q (w 0xb3c28a8281011a 0x2cc205847d061e 0x129420d40118002 0x43c10e850d0142) (w 0x5ac35984830026 0x49c29880110052 0x7a40f3824301f6 0x8c40908061012e)) (q (w 0x400288bf013e 0xe8c3c284648023 0x28401940258fb2 0x1acc009810f043a) (w 0x9428a803d0052 0x3c14182990022 0x194c07d8531117e 0x7a40f38243024e))) (q (q (w 0x8c40908061012e 0x4002806b0626 0x137434f400f813e 0x10dc3c186a104b6) (w 0x118426e86fc8023 0x2fc18284d48027 0x2400b843d0026 0x1dc339838d0a9a)) (q (w 0x14442df85490022 0xb7c33b84410be6 0x424484950502 0x21c428a4009800a) (w 0x11142fd81150012 0x1c1a5835d0fb2 0x14c408b87db0fca 0x90c093865301f6)))))))) (q (q (q (q (q (q (w 0x484030809703d2 0x400283130462 0x1e035800f013e 0x1d5c1d180a9008d) (w 0x19dc37e882508b6 0x209405487568013 0x1bf400480030023 0x3c00389570cee)) (q (w 0x45c29881270ca6 0xc4c118812100c2 0x27c000800500d6 0x1844198096800f) (w 0x66c04f82310242 0x1ac1898005000e 0x49c2f140078002 0xc4c11881210a62))) (q (q (w 0x1404f800100d6 0x3e0388007800e 0x22001c0030ced 0x194c4ab800311ee) (w 0x28c294800f010e 0x400385310102 0x1c2988027000a 0xc410e4003800a)) (q (w 0x1452003c0290d66 0x108c23d837b0ec6 0x74090816d04e2 0x1c3ed803b037a) (w 0x206c21585210fb2 0x174032824307d2 0x26c04980c70a62 0x40028529039a)))) (q (q (q (w 0x2dc04940078006 0xa6407980098242 0x119402685c0801f 0x9f427e85150746) (w 0xc540cd80c509a2 0x3cc24b81d10506 0x544121816d024a 0x14a40f0814d02ce)) (q (w 0x110c00c86ac8027 0x660b68092802f 0x1f640098313029e 0xc0008005001e) (w 0x18040a5400f800e 0xd3c05480e88027 0x4e33b80130d3a 0x212c2ad87d90246))) (q (q (w 0x17401485f512ae 0x14c432981b300ca 0x14a405e814d02ce 0x1c0018001000a) (w 0xa643954025801e 0x9e189800111aa 0x19dc0d985f5002d 0x1f64294809b0126)) (q (w 0x940018005004e 0x3e00181cd001e 0x5e0a881ef0241 0x5c189814f0011) (w 0x3c00380030002 0xe8400987d88013 0x255c2ad8123123a 0x14c432980290bea))))) (q (q (q (q (w 0x59c0d9806500ba 0x14a40de80bd029a 0x240038003000a 0xe2c014855c8013) (w 0x4e00285290242 0x4189814f0126 0x1c00780090006 0x1e00181cd0b06)) (q (w 0x1b92004c0430ced 0x255c3df86670036 0x14442a480090fb2 0x21c03888f70fb2) (w 0x400285290602 0x3e2004c0070146 0x152406f802900ea 0x1b62007c0a30a22))) (q (q (w 0x153400787b305de 0x6f40518677090a 0x3e294853112ae 0x14442e489570891) (w 0x21c00780a30a62 0x14a4003800900e2 0x740904007800a 0x14c42f1810302a2)) (q (w 0xd435980588013 0x53c00c866a801f 0xc00380090626 0x19aa004c001000a) (w 0x1c0048017810e 0x5c00181cd000a 0x2ca001c005000e 0xc2003c6b30352)))) (q (q (q (w 0x1f6433b8243002a 0x14a414c80070013 0x400280f30256 0x2cc02080d0802b) (w 0x5e0d4802302ae 0x19dc36b802f0c5d 0xa040398053002e 0x1f8c284835f0736)) (q (w 0x2ac1ad8297058e 0x4ac07985290fca 0x5e0008005092e 0x2cc2a980290019) (w 0x36298809f02ae 0x48400681a90011 0x5c14d82b3013e 0x98c00a834d05ba))) (q (q (w 0x14a40ed806f0486 0x125c095800302c2 0x27c09080f30506 0x18ba004c001000a) (w 0x152403f86d70c9a 0x3633b85110d5a 0x26001800901a5 0x19dc04e80790a99)) (q (w 0x3c408787e30a12 0x4fc02d806300aa 0x14c42948299000e 0x20409580b90146) (w 0x400280f30006 0x340d487fe800f 0x14241cd87d90536 0x16c03180f10fc6)))))) (q (q (q (w 0x3cc04080b90a52 0x1c000812b000a 0x2404f81210006 0x23c0438262800f) (w 0x36002852900de 0x39a00ac0b7027d 0x1543f1867704ba 0x20c1c5802900c6)) (q (w 0x5408d85310a52 0x1447b805b0006 0x3c00681190002 0x3600380090006) (w 0x352007c2630055 0x3c08d80710026 0x142988529010e 0x1c004800102c2))) (q (q (w 0x14a40f28003001a 0x172a003c0050a62 0x66c37683d9009a 0x63c23f82bf0166) (w 0xd2c0b086b30f3a 0x255c19580d90486 0x40429885070662 0xc00380db023a)) (w 0x2600080050a52 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,230),(1,16107618419),(2,248),(3,16107618484),(4,8855369500569344548896),(5,136903627546738),(8,4868318108996788120399658461929499),(15,136901479981199),(16,1135007167494225946),(22,9187532518026036691059),(52,12685058205),(82,1277985),(94,15772041370),(108,103365368561778),(109,136904365744242),(114,554663030772336848386302378015),(125,12416622746),(128,1022409484927189106),(131,824252201572737178),(152,15503646887),(173,100616723710066),(179,15772123290),(204,101716906524814),(225,15503646870),(226,12148170866),(249,136905640812658),(269,75264635128894884081279129),(327,15033630753),(344,5111761499046819718875755083128864),(349,16711606441),(350,55616786528941771532173456),(408,14698569842),(643,136903292002418),(685,11812552870),(762,1135011021960126620),(809,1277980),(1004,1753174),(1017,12349530278),(1195,1135030266030686301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456432 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0xaf433b82b101c9 0x82006c7d9021e 0x19dc00486fd0022 0x17c3ec8957001a) (w 0x14c4294800b0662 0x79c12180fb0a0e 0x474080865301b2 0xc002800701b6)) (q (w 0x2403185068013 0x260018005000e 0x29414780690435 0x1c0e281f30012) (w 0x14bc00280030a62 0x41c2fa4003800a 0x156c01680bd02ce 0x7c0ad85290576))) (q (w 0x4c43f982130332 0x160018001000a 0xc002805b0385 0x2) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h32 h55 h59 h60 h61 h62 h67 h73 h79 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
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
  have good : Claims4 f s2456432 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R (R Z1390 u95 95) u123 123),Z2358,Z3854⟩,⟨Z532,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2641 u119 119) u123 123),Z3999⟩,⟨(R u32 Z796 32),Z1958,Z3007,Z4145⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),Z3579,(R u82 Z1109 82)⟩⟩,⟨⟨Z287,Z1447,Z2380,Z3902⟩,⟨Z617,Z1799,(R (R Z2722 u55 55) u61 61),Z4042⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2013,Z3222,(R Z4166 u62 62)⟩,⟨(R u32 Z1200 32),(R (R Z2222 u111 111) u123 123),Z3641,(R u32 Z1200 32)⟩⟩,⟨⟨Z384,(R (R Z1499 u95 95) u125 125),(R Z2458 u64 64),Z3936⟩,⟨Z694,Z1854,Z2782,(R Z4064 u62 62)⟩,⟨(R u18 Z985 18),Z2053,Z3327,(R u18 Z985 18)⟩,⟨(R u73 Z1267 73),Z2259,Z3724,(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z1550 u96 96),(R u34 (R u18 Z2560 18) 34),(R Z3965 u79 79)⟩,⟨(R Z749 u31 31),(R u34 Z1906 34),Z2932,(R Z4122 u60 60)⟩,⟨(R Z1046 u23 23),Z2102,Z3465,(R Z1046 u23 23)⟩,⟨(R u82 Z1323 82),Z2307,Z3789,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1395 32),Z2363,Z3875⟩,⟨(R u73 Z554 73),Z1763,Z2647,(R Z4013 u60 60)⟩,⟨Z818,(R Z1982 u55 55),(R u128 Z3109 128),(R Z4150 u60 60)⟩,⟨(R u82 Z1120 82),Z2179,Z3596,(R u82 Z1120 82)⟩⟩,⟨⟨Z300,(R Z1468 u31 31),(R u63 Z2388 63),Z3911⟩,⟨Z622,(R u34 Z1810 34),Z2745,Z4046⟩,⟨Z948,Z2025,(R u128 (R u127 Z3291 127) 128),Z948⟩,⟨Z1214,Z2230,Z3661,Z1214⟩⟩,⟨⟨Z401,(R u32 Z1503 32),(R u128 Z2475 128),Z3944⟩,⟨Z713,Z1868,Z2789,Z4104⟩,⟨(R u82 Z1000 82),Z2060,Z3337,(R u82 Z1000 82)⟩,⟨Z1274,Z2268,Z3739,Z1274⟩⟩,⟨⟨(R u73 Z486 73),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),(R Z3972 u79 79)⟩,⟨Z781,(R u34 Z1918 34),(R (R Z2938 u59 59) u61 61),Z4129⟩,⟨Z1064,(R u34 Z2119 34),Z3491,Z1064⟩,⟨(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3805,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨Z185,Z1423,Z2370,Z3883⟩,⟨Z599,Z1769,Z2679,(R (R Z4032 u23 23) u60 60)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1988,(R u128 Z3116 128),(R Z4156 u60 60)⟩,⟨(R Z1176 u95 95),(R Z2196 u59 59),Z3617,(R Z1176 u95 95)⟩⟩,⟨⟨Z315,(R (R Z1473 u31 31) u61 61),(R u63 Z2396 63),Z3918⟩,⟨Z634,(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z4054⟩,⟨(R (R Z964 u67 67) u81 81),Z2040,(R u128 (R u127 Z3296 127) 128),(R (R Z964 u67 67) u81 81)⟩,⟨(R Z1234 u96 96),Z2250,Z3686,(R Z1234 u96 96)⟩⟩,⟨⟨Z405,Z1533,Z2511,Z3952⟩,⟨Z719,Z1881,Z2805,Z4108⟩,⟨(R u82 Z1010 82),(R Z2088 u9 9),Z3385,(R u82 Z1010 82)⟩,⟨(R u18 Z1290 18),Z2281,Z3756,(R u18 Z1290 18)⟩⟩,⟨⟨Z498,(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),(R Z3977 u79 79)⟩,⟨(R u32 Z785 32),(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z4134⟩,⟨(R u18 Z1077 18),(R u34 Z2132 34),Z3498,(R u18 Z1077 18)⟩,⟨Z1349,Z2330,Z3823,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1430,Z2376,Z3895⟩,⟨Z612,Z1789,Z2692,Z4038⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2008 u111 111) u119 119),(R u128 Z3216 128),(R Z4161 u62 62)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2218 u111 111),Z3632,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z1490,(R u63 Z2402 63),Z3928⟩,⟨Z654,(R u98 Z1838 98),Z2757,Z4059⟩,⟨(R u18 Z972 18),Z2044,Z3318,(R u18 Z972 18)⟩,⟨Z1248,Z2255,Z3706,Z1248⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1545,(R (R Z2538 u81 81) u97 97),(R Z3959 u60 60)⟩,⟨Z723,(R (R Z1901 u69 69) u97 97),(R (R Z2884 u55 55) u64 64),Z4114⟩,⟨Z1023,(R u73 Z2094 73),Z3460,Z1023⟩,⟨(R u18 Z1305 18),(R Z2297 u61 61),Z3764,(R u18 Z1305 18)⟩⟩,⟨⟨Z522,(R u98 Z1735 98),Z2623,Z3983⟩,⟨Z790,(R u98 Z1944 98),Z2994,Z4138⟩,⟨(R u18 Z1088 18),(R u98 Z2151 98),Z3524,(R u18 Z1088 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2344,Z3835,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z1392 u95 95) u123 123),Z2359,Z3861⟩,⟨(R u73 Z541 73),Z1746,(R (R Z2642 u119 119) u123 123),Z4005⟩,⟨(R u32 Z797 32),Z1962,Z3015,Z4146⟩,⟨(R u82 Z1113 82),Z2166,Z3582,(R u82 Z1113 82)⟩⟩,⟨⟨Z288,Z1452,Z2381,Z3908⟩,⟨Z618,(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z4043⟩,⟨Z917,Z2016,Z3223,(R (R Z4167 u60 60) u62 62)⟩,⟨(R u32 Z1202 32),Z2223,Z3642,(R u32 Z1202 32)⟩⟩,⟨⟨Z386,Z1500,(R Z2459 u64 64),(R Z3938 u60 60)⟩,⟨Z695,Z1855,Z2783,Z4079⟩,⟨(R u82 Z997 82),Z2055,Z3328,(R u82 Z997 82)⟩,⟨Z1268,Z2262,Z3726,Z1268⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1552 u96 96),(R u34 (R u18 Z2561 18) 34),(R Z3969 u79 79)⟩,⟨Z777,(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),(R Z4123 u62 62)⟩,⟨Z1051,(R u73 Z2103 73),Z3467,Z1051⟩,⟨(R u82 Z1325 82),Z2311,Z3799,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1399 32),Z2364,Z3880⟩,⟨Z565,Z1764,Z2653,(R Z4015 u62 62)⟩,⟨Z821,(R Z1983 u55 55),(R u128 Z3110 128),(R Z4151 u62 62)⟩,⟨Z1156,(R Z2191 u59 59),Z3602,Z1156⟩⟩,⟨⟨Z302,(R (R Z1469 u31 31) u61 61),(R u63 Z2390 63),Z3914⟩,⟨Z628,(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),(R Z4048 u60 60)⟩,⟨Z950,Z2028,(R u128 (R u127 Z3292 127) 128),Z950⟩,⟨Z1215,Z2236,Z3670,Z1215⟩⟩,⟨⟨Z402,(R u32 Z1514 32),(R Z2483 u111 111),Z3945⟩,⟨Z716,Z1875,Z2800,Z4105⟩,⟨(R u82 Z1007 82),Z2064,Z3339,(R u82 Z1007 82)⟩,⟨(R u73 Z1277 73),Z2269,Z3741,(R u73 Z1277 73)⟩⟩,⟨⟨(R u73 Z488 73),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),(R Z3974 u79 79)⟩,⟨Z782,(R u34 Z1922 34),Z2946,(R Z4131 u60 60)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2122 34),Z3493,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1337,(R (R Z2326 u111 111) u125 125),Z3806,Z1337⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1424,Z2371,Z3884⟩,⟨Z600,Z1777,Z2680,(R (R Z4033 u23 23) u62 62)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1991,Z3117,(R Z4157 u62 62)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2198,Z3618,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z318,Z1478,(R u63 Z2398 63),(R Z3919 u79 79)⟩,⟨(R Z643 u9 9),(R u98 Z1829 98),(R (R Z2752 u119 119) u125 125),Z4055⟩,⟨(R (R Z966 u67 67) u81 81),Z2041,(R u128 (R u127 Z3298 127) 128),(R (R Z966 u67 67) u81 81)⟩,⟨Z1235,Z2252,Z3688,Z1235⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1534,Z2512,Z3954⟩,⟨Z720,Z1886,Z2872,Z4110⟩,⟨(R u82 Z1011 82),(R Z2089 u9 9),Z3439,(R u82 Z1011 82)⟩,⟨(R u18 Z1297 18),Z2283,Z3758,(R u18 Z1297 18)⟩⟩,⟨⟨Z512,(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),(R Z3978 u79 79)⟩,⟨Z786,(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),Z4135⟩,⟨(R u18 Z1081 18),(R u34 Z2134 34),Z3500,(R u18 Z1081 18)⟩,⟨Z1355,Z2331,Z3826,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1436,Z2377,Z3896⟩,⟨Z613,(R (R Z1794 u67 67) u97 97),Z2699,Z4039⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),(R u128 Z3217 128),(R Z4163 u60 60)⟩,⟨Z1182,(R (R Z2219 u111 111) u123 123),Z3633,Z1182⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),(R (R Z1495 u95 95) u125 125),Z2435,Z3929⟩,⟨(R u73 Z663 73),(R u98 Z1839 98),Z2769,Z4060⟩,⟨(R u18 Z981 18),Z2046,Z3319,(R u18 Z981 18)⟩,⟨(R Z1259 u9 9),Z2256,Z3718,(R Z1259 u9 9)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1546,(R (R Z2539 u81 81) u97 97),(R Z3960 u62 62)⟩,⟨Z735,(R (R Z1903 u69 69) u97 97),(R u128 Z2903 128),Z4115⟩,⟨Z1032,Z2096,Z3462,Z1032⟩,⟨(R u18 Z1306 18),(R Z2299 u61 61),Z3765,(R u18 Z1306 18)⟩⟩,⟨⟨Z529,(R u98 Z1736 98),Z2624,Z3985⟩,⟨(R u32 Z791 32),(R u98 Z1948 98),Z2995,(R Z4139 u60 60)⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),Z3560,(R u18 Z1094 18)⟩,⟨Z1375,(R Z2354 u62 62),Z3837,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1393 u95 95) u123 123),Z2361,Z3866⟩,⟨(R u73 Z542 73),Z1751,(R (R Z2645 u119 119) u123 123),Z4007⟩,⟨Z814,Z1965,Z3016,Z4147⟩,⟨(R u82 Z1115 82),Z2170,Z3589,(R u82 Z1115 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1453,Z2384,Z3909⟩,⟨Z620,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z4044⟩,⟨Z937,Z2019,(R Z3228 u125 125),Z937⟩,⟨Z1211,Z2224,Z3644,Z1211⟩⟩,⟨⟨Z392,(R u32 Z1501 32),(R Z2460 u64 64),(R Z3939 u62 62)⟩,⟨Z706,Z1866,Z2787,(R Z4099 u60 60)⟩,⟨(R u82 Z998 82),Z2056,Z3333,(R u82 Z998 82)⟩,⟨(R u73 Z1271 73),Z2265,Z3733,(R u73 Z1271 73)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u32 Z1617 32),(R u98 (R u82 Z2577 82) 98),(R Z3970 u79 79)⟩,⟨Z778,(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),Z4124⟩,⟨Z1053,(R u73 Z2106 73),Z3488,Z1053⟩,⟨(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3800,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1400 32),Z2365,Z3881⟩,⟨Z588,Z1765,Z2654,(R Z4017 u23 23)⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1984 u55 55),(R u128 Z3114 128),(R Z4152 u62 62)⟩,⟨Z1158,(R Z2193 u59 59),Z3613,Z1158⟩⟩,⟨⟨Z305,(R (R Z1470 u31 31) u61 61),(R u63 Z2392 63),(R Z3916 u60 60)⟩,⟨Z632,(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),(R Z4049 u62 62)⟩,⟨Z952,Z2031,(R u128 (R u127 Z3293 127) 128),Z952⟩,⟨Z1218,Z2241,Z3680,Z1218⟩⟩,⟨⟨Z403,(R Z1525 u62 62),Z2488,Z3949⟩,⟨Z717,Z1877,Z2802,Z4106⟩,⟨(R u82 Z1008 82),Z2067,Z3341,(R u82 Z1008 82)⟩,⟨(R u73 Z1280 73),Z2275,Z3745,(R u73 Z1280 73)⟩⟩,⟨⟨(R u73 Z489 73),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2594,(R Z3975 u79 79)⟩,⟨(R u32 Z783 32),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),(R Z4132 u62 62)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2125 34),Z3495,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1341,(R (R Z2328 u111 111) u125 125),Z3809,Z1341⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1428,Z2374,Z3885⟩,⟨Z606,Z1778,Z2681,Z4034⟩,⟨(R u18 (R u1 Z838 1) 18),Z1997,(R Z3121 u123 123),Z4158⟩,⟨(R (R Z1179 u95 95) u119 119),Z2211,Z3619,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z323 u23 23),Z1479,(R u63 Z2399 63),Z3923⟩,⟨(R u73 Z650 73),(R u98 Z1836 98),Z2753,Z4056⟩,⟨(R (R Z967 u67 67) u81 81),Z2042,(R u128 (R Z3316 u96 96) 128),(R (R Z967 u67 67) u81 81)⟩,⟨Z1236,Z2253,Z3697,Z1236⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1535,Z2525,Z3956⟩,⟨Z721,Z1892,(R (R Z2880 u55 55) u64 64),(R Z4112 u60 60)⟩,⟨(R u82 Z1012 82),Z2091,Z3445,(R u82 Z1012 82)⟩,⟨(R u18 Z1299 18),Z2285,Z3762,(R u18 Z1299 18)⟩⟩,⟨⟨Z518,(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),(R (R Z3979 u60 60) u79 79)⟩,⟨(R u32 Z787 32),(R u98 Z1942 98),Z2965,Z4136⟩,⟨(R u18 Z1083 18),(R u98 Z2145 98),Z3505,(R u18 Z1083 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2333,Z3829,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1440,Z2378,(R Z3897 u79 79)⟩,⟨Z614,(R (R Z1795 u67 67) u97 97),Z2700,Z4040⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),(R u128 Z3218 128),(R Z4164 u62 62)⟩,⟨(R u32 Z1197 32),(R Z2220 u123 123),Z3635,(R u32 Z1197 32)⟩⟩,⟨⟨Z380,(R (R Z1496 u95 95) u125 125),Z2446,Z3930⟩,⟨(R (R Z668 u69 69) u79 79),(R u98 Z1840 98),(R Z2778 u62 62),Z4061⟩,⟨(R u18 Z982 18),Z2047,Z3321,(R u18 Z982 18)⟩,⟨Z1262,Z2257,Z3719,Z1262⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R Z1548 u96 96),(R u34 (R u18 Z2551 18) 34),(R (R Z3963 u23 23) u79 79)⟩,⟨(R Z747 u31 31),(R (R Z1904 u69 69) u97 97),(R Z2908 u119 119),Z4116⟩,⟨Z1043,(R u73 Z2097 73),Z3463,Z1043⟩,⟨(R u82 Z1316 82),(R Z2300 u61 61),Z3773,(R u82 Z1316 82)⟩⟩,⟨⟨Z530,(R u98 Z1739 98),Z2630,Z3993⟩,⟨(R u32 Z793 32),(R u98 Z1950 98),Z2997,(R Z4140 u62 62)⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3575,(R u82 Z1103 82)⟩,⟨(R Z1388 u95 95),Z2356,Z3842,(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1394,Z2362,Z3868⟩,⟨Z548,Z1754,(R (R Z2646 u119 119) u123 123),Z4009⟩,⟨Z816,(R Z1979 u55 55),Z3017,(R Z4149 u60 60)⟩,⟨(R u82 Z1119 82),Z2174,Z3591,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1455,(R u63 Z2385 63),Z3910⟩,⟨Z621,(R u34 Z1802 34),Z2736,Z4045⟩,⟨(R Z940 u23 23),Z2020,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z940 u23 23)⟩,⟨Z1212,Z2228,Z3651,Z1212⟩⟩,⟨⟨Z400,(R u32 Z1502 32),(R u128 Z2473 128),(R Z3940 u79 79)⟩,⟨Z707,Z1867,Z2788,(R Z4101 u62 62)⟩,⟨(R u82 Z999 82),Z2058,Z3335,(R u82 Z999 82)⟩,⟨(R u73 Z1273 73),Z2267,Z3735,(R u73 Z1273 73)⟩⟩,⟨⟨(R u73 Z455 73),(R u32 Z1618 32),(R u98 (R u82 Z2583 82) 98),(R Z3971 u79 79)⟩,⟨(R u32 Z780 32),(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),Z4125⟩,⟨Z1058,(R u73 Z2109 73),Z3489,Z1058⟩,⟨(R u82 Z1331 82),(R Z2324 u111 111),Z3803,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨Z184,(R Z1418 u60 60),Z2368,Z3882⟩,⟨Z590,Z1768,(R Z2671 u60 60),(R Z4025 u23 23)⟩,⟨(R (R Z827 u79 79) u96 96),Z1985,(R u128 Z3115 128),Z4154⟩,⟨Z1167,(R Z2195 u59 59),Z3614,Z1167⟩⟩,⟨⟨Z309,(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),(R Z3917 u62 62)⟩,⟨Z633,(R u98 Z1827 98),(R Z2749 u119 119),Z4053⟩,⟨Z961,Z2039,(R u128 (R u127 Z3295 127) 128),Z961⟩,⟨(R Z1230 u96 96),(R Z2247 u60 60),Z3684,(R Z1230 u96 96)⟩⟩,⟨⟨Z404,Z1532,Z2499,Z3951⟩,⟨Z718,Z1880,Z2804,Z4107⟩,⟨(R u82 Z1009 82),Z2076,Z3382,(R u82 Z1009 82)⟩,⟨Z1288,Z2276,Z3749,Z1288⟩⟩,⟨⟨Z497,(R u34 (R u1 Z1663 1) 34),Z2597,(R Z3976 u79 79)⟩,⟨Z784,(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z4133⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2128 34),Z3496,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1344,Z2329,Z3813,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1429,Z2375,Z3886⟩,⟨Z611,Z1780,Z2682,Z4036⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2005 u111 111) u119 119),(R u128 Z3214 128),(R Z4160 u60 60)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3620,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z336,Z1481,(R u63 Z2401 63),Z3924⟩,⟨(R u73 Z651 73),(R u98 Z1837 98),Z2756,Z4057⟩,⟨(R u18 Z971 18),Z2043,Z3317,(R u18 Z971 18)⟩,⟨Z1242,Z2254,Z3704,Z1242⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1536,(R (R Z2537 u81 81) u97 97),Z3957⟩,⟨Z722,(R (R Z1900 u69 69) u97 97),(R (R Z2883 u55 55) u64 64),(R Z4113 u62 62)⟩,⟨Z1021,Z2093,Z3456,Z1021⟩,⟨(R u18 Z1302 18),Z2294,Z3763,(R u18 Z1302 18)⟩⟩,⟨⟨Z519,(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),(R (R Z3980 u62 62) u79 79)⟩,⟨(R u32 Z789 32),(R u98 Z1943 98),(R (R Z2991 u60 60) u62 62),Z4137⟩,⟨(R u18 Z1087 18),(R u98 Z2148 98),Z3521,(R u18 Z1087 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2342,Z3830,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z1446 u96 96),Z2379,Z3901⟩,⟨Z615,(R (R Z1796 u67 67) u97 97),(R (R Z2721 u55 55) u61 61),Z4041⟩,⟨(R u82 Z910 82),Z2011,(R u128 Z3219 128),(R Z4165 u60 60)⟩,⟨(R u32 Z1199 32),(R (R Z2221 u111 111) u123 123),Z3639,(R u32 Z1199 32)⟩⟩,⟨⟨Z383,(R (R Z1497 u95 95) u125 125),(R Z2456 u64 64),Z3931⟩,⟨Z671,Z1852,Z2781,(R Z4063 u60 60)⟩,⟨(R u18 Z983 18),Z2052,Z3325,(R u18 Z983 18)⟩,⟨(R u73 Z1264 73),Z2258,Z3722,(R u73 Z1264 73)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1549 u96 96),(R u34 (R u18 Z2557 18) 34),(R Z3964 u79 79)⟩,⟨(R Z748 u31 31),Z1905,Z2912,Z4120⟩,⟨(R Z1044 u23 23),(R u73 Z2100 73),Z3464,(R Z1044 u23 23)⟩,⟨(R u82 Z1319 82),(R Z2302 u61 61),Z3787,(R u82 Z1319 82)⟩⟩,⟨⟨Z531,(R u98 Z1740 98),Z2636,Z3997⟩,⟨(R u32 Z794 32),Z1955,Z2998,Z4142⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3578,(R u82 Z1107 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2357,Z3849,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
