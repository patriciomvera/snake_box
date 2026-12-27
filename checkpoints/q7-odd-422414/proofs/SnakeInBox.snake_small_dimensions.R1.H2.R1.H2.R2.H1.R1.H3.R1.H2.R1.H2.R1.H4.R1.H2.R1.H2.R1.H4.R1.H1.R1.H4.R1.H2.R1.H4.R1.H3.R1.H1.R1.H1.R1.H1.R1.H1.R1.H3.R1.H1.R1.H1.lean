import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2088312 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131955220676686) (lf 141838208024582) (lf 141838208024582)) (lf 15637815465) (lf 132505178595533) (lf 139104933028053)) (node (lf 1171471) (lf 106114751783057) (lf 972895731106496662) (lf 3391773)) (node (lf 117108257235091) (lf 12953542837) (lf 15034138830) (lf 3408225)) (node (lf 2214813711) (lf 13490512009) (lf 129758144512202) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 102816082649227) (lf 8855378520966094717072) (lf 136905641107641)) (node (lf 927820697673220230) (lf 1378133375302656018) (lf 119311441764505) (lf 3457327)) (node (lf 83573018345606) (lf 864793395117523100) (lf 1859683) (lf 3391851)) (node (lf 6510092321) (lf 113813212455051) (lf 139104127639757) (lf 105563585773596))) (node (node (lf 900812294115631238) (lf 15906250925) (lf 133055269986450) (lf 3129472)) (node (lf 114910844559497) (lf 1515701) (lf 9150593986187708924056) (lf 3522881)) (node (lf 7969822190145161576596) (lf 1745097) (lf 128108608413863) (lf 3375481)) (node (lf 123705863905425) (lf 14027432077) (lf 13577380161132188794928) (lf 1687630))) (node (node (lf 13624369291) (lf 35737416622125) (lf 16443416725) (lf 3293443)) (node (lf 10403094675) (lf 106115288604825) (lf 68725987057693) (lf 3539279)) (node (lf 102814874558603) (lf 1035945575865450695) (lf 136905372803273) (lf 3506559)) (node (lf 127005338443943) (lf 13893165199) (lf 134706483716275) (lf 133053390143546)))) (node (node (node (node (lf 9799024774) (lf 128657222615126) (lf 9799024774) (lf 9799024774)) (lf 8560118009301034123400) (lf 132506252353743) (lf 1135041812513849524)) (node (lf 3154239499) (lf 132504104607917) (lf 53332287348809) (lf 3440927)) (node (lf 954862087250813074) (lf 12550840477) (lf 12987084341976316444752) (lf 3514795)) (node (lf 157232310435854) (lf 15638143177) (lf 129207784521898) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 136355146301546) (lf 13356032135) (lf 13356032135)) (lf 837765199746654346) (lf 1728595) (lf 136904768684216)) (node (lf 26939175854093) (lf 133603213598867) (lf 136903762043081) (lf 3277107)) (node (lf 1253401) (lf 1581121) (lf 133606435250403) (lf 3244397)) (node (lf 35736342732817) (lf 128656686538890) (lf 139104396091565) (lf 126454307012636))) (node (node (lf 1006739467) (lf 1433647) (lf 6241853525) (lf 8658067521)) (node (lf 7674638247921714299016) (lf 2007221) (lf 190221686292554) (lf 3227973)) (node (lf 1269787) (lf 47834058006599) (lf 127558852591782) (lf 3219847)) (node (lf 1008911880453062808) (lf 8707854109071898132620) (lf 132507057660081) (lf 1917034))) (node (node (lf 24740957921293) (lf 62125695688721) (lf 48934106488855) (lf 3514795)) (node (lf 12013723795) (lf 864792845361676440) (lf 123709890863261) (lf 3473751)) (node (lf 102264984453258) (lf 1035945575865442438) (lf 1080992019110232232) (lf 95667175669776)) (node (lf 126455515512999) (lf 44535523155985) (lf 134156727894194) (lf 117660629778496)))) (node (node (node (node (lf 4764852231) (lf 126458870415456) (lf 4764852231) (lf 4764852231)) (lf 58827831894059) (lf 123709085556881) (lf 66528305946681)) (node (lf 5301985295) (lf 132503030800529) (lf 66526963769429) (lf 3178789)) (node (lf 1677910035) (lf 16980074653) (lf 12987084341976047943712) (lf 3309923)) (node (lf 2214830097) (lf 1663051) (lf 68726792478797) (lf 126454038577176))) (node (node (node (lf 84122371432583) (lf 138554572243056) (lf 84122371432583) (lf 84122371432583)) (lf 3288703019) (lf 5839151123) (lf 1711438235534524524)) (node (lf 88520417992841) (lf 3825639475) (lf 123709622493337) (lf 3391803)) (node (lf 88520954929289) (lf 11806492703664302850080) (lf 1892455) (lf 3457393)) (node (lf 53330676293657) (lf 5436448781) (lf 1135037413930401964) (lf 136349911810076))) (node (node (lf 9597722763) (lf 1360113478899384334) (lf 14564368595) (lf 8657969249)) (node (lf 1204243) (lf 66524816023605) (lf 1810525) (lf 3342663)) (node (lf 3959660571) (lf 47834057990151) (lf 62129454243913) (lf 3473789)) (node (lf 1417385) (lf 1504246261309063238) (lf 132506990543024) (lf 2064508))) (node (node (lf 112711552835723) (lf 62126769446953) (lf 1540279456911376406) (lf 3244301)) (node (lf 14161436819) (lf 1531963) (lf 1135030266232471756) (lf 3359067)) (node (lf 14832345243) (lf 7047028807) (lf 59930565173291) (lf 113259361976336)) (node (lf 2751782921) (lf 62128917192783) (lf 68727597867123) (lf 131954281152576)))) (node (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (lf 96218878664843) (lf 132505178546321) (lf 13872528070710125068344)) (node (lf 96216999387271) (lf 8855301943827363070096) (lf 66526963769369) (lf 3326245)) (node (lf 5838659591) (lf 16980123821) (lf 15101272273) (lf 3506535)) (node (lf 4362346521) (lf 5302214667) (lf 13429788191944845393964) (lf 136349643374616))) (node (node (lf 110511187435657) (lf 1417387) (lf 133605092925651) (lf 16980549869)) (node (lf 114909770817677) (lf 12416622771) (lf 136904298930329) (lf 3375425)) (node (lf 119309428072601) (lf 106115288670369) (lf 1612345848116068390) (lf 3391859)) (node (lf 106113677893777) (lf 15906480331) (lf 62129722695729) (lf 131953073193006))) (node (node (lf 10403045515) (lf 96768768688270) (lf 14832836821) (lf 3187075)) (node (lf 5570224147) (lf 11511308765289616048152) (lf 6510321693) (lf 3408207)) (node (lf 221195) (lf 113812943986823) (lf 132506789404841) (lf 3383707)) (node (lf 1368103) (lf 14027448523) (lf 1666395641519816786) (lf 123157785346106))) (node (node (lf 112711552966797) (lf 132503030849709) (lf 14564384919) (lf 3522833)) (node (lf 46731190542357) (lf 1414162721943142426) (lf 1135028616360984732) (lf 3490139)) (node (lf 121506572181645) (lf 99135754527527676485877768) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 11342766217) (lf 53331750395921) (lf 136905641320661) (lf 117661569302606))))) (node (node (node (node (node (lf 1138823) (lf 133054732320846) (lf 1138823) (lf 1138823)) (lf 12416524425) (lf 114912858316945) (lf 139104933028021)) (node (lf 3154255887) (lf 132504104607919) (lf 1777753) (lf 3490077)) (node (lf 99516339658901) (lf 12953542829) (lf 1843297) (lf 3440993)) (node (lf 1812127759) (lf 14564335817) (lf 129758144512170) (lf 85772107743256))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 129205167055019) (lf 8855446076609906966672) (lf 136905574121688)) (node (lf 927837190414786698) (lf 1378164161628233746) (lf 123709622509769) (lf 3506479)) (node (lf 117657945956498) (lf 1135012671697354924) (lf 63229100089443) (lf 3457387)) (node (lf 18143888220177) (lf 129206375243915) (lf 139104127639725) (lf 113260167282716))) (node (node (lf 900812294652502150) (lf 1417357) (lf 1744981) (lf 8658067577)) (node (lf 114910844690577) (lf 12416622741) (lf 6241804315) (lf 3547567)) (node (lf 7969822186296669536392) (lf 1745101) (lf 127008828350631) (lf 3424633)) (node (lf 123708011454617) (lf 15906611405) (lf 13577380161131920359472) (lf 1753174))) (node (node (lf 13624500363) (lf 35737416622121) (lf 9003002018649834406036) (lf 3326211)) (node (lf 12013707411) (lf 136902151184553) (lf 139103322218709) (lf 3162451)) (node (lf 85772310036618) (lf 963883583378350214) (lf 136905372803241) (lf 3539327)) (node (lf 127004935774343) (lf 936862535504150670) (lf 134706483585203) (lf 136351925076026)))) (node (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 123709085573265) (lf 1135043461982617780)) (node (lf 5301723147) (lf 132503030833297) (lf 66526963769431) (lf 3473695)) (node (lf 954862087519248530) (lf 16980074677) (lf 12986944727638820388896) (lf 3539297)) (node (lf 157231907782670) (lf 14564270217) (lf 1941613) (lf 105563317338136))) (node (node (node (lf 7305658333200028598407) (lf 138554169589866) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053937981860438154) (lf 5839167571) (lf 1121530463204868280)) (node (lf 82209907429036952849072140) (lf 102266662445202) (lf 119311441666201) (lf 3178809)) (node (lf 31338296188951) (lf 1441222253865271344) (lf 15705358563) (lf 3285391)) (node (lf 53328528777233) (lf 1679437) (lf 132507057627309) (lf 128653330300956))) (node (node (lf 1812062219) (lf 26941189349391) (lf 5973385237) (lf 8658034801)) (node (lf 7674638256168252850316) (lf 16443154581) (lf 190221686292506) (lf 3293509)) (node (lf 3959660571) (lf 56630151028807) (lf 127008761233574) (lf 3375485)) (node (lf 1008911880453062800) (lf 1695823) (lf 132506789224625) (lf 1966192))) (node (node (lf 9887797121270329483274) (lf 35737416605713) (lf 47834326425623) (lf 3547567)) (node (lf 14161207443) (lf 1116998273120764072) (lf 139103322218653) (lf 3490135)) (node (lf 10478164982626875818004) (lf 1646665) (lf 1117020816129196200) (lf 1179664)) (node (lf 126455112851590) (lf 53331750412361) (lf 134156727763122) (lf 123158187999296)))) (node (node (node (node (lf 2617434119) (lf 128657893703776) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 132505178579089) (lf 66527500640313)) (node (lf 81605370723237347941498886) (lf 132504104607889) (lf 53332287332377) (lf 3195173)) (node (lf 1677910023) (lf 12953493661) (lf 15101305049) (lf 3342691)) (node (lf 4362346525) (lf 5302231115) (lf 68726792478765) (lf 128653061865496))) (node (node (node (lf 92919001325703) (lf 136355683172466) (lf 92919001325703) (lf 92919001325703)) (lf 3020251149) (lf 63227757748243) (lf 1711438235534524508)) (node (lf 114908697059465) (lf 7852171315) (lf 136903762026649) (lf 3506491)) (node (lf 101715631349911) (lf 12953526449) (lf 57731273482311) (lf 3482023)) (node (lf 88521223381137) (lf 7315628109) (lf 1135039063399170220) (lf 138548935098396))) (node (node (lf 10403029131) (lf 1360112928808026126) (lf 14832804051) (lf 8657969217)) (node (lf 1543675923) (lf 66524816023593) (lf 6510321749) (lf 3375433)) (node (lf 3959644179) (lf 56630687883271) (lf 13282160193960348811304) (lf 3506557)) (node (lf 1482921) (lf 1504246261309063182) (lf 132506722107568) (lf 105565599039546))) (node (node (lf 95118293082253) (lf 62126769446929) (lf 1540278906820018198) (lf 3244303)) (node (lf 7748434236364146507923) (lf 172627285393450) (lf 1008927826794610844) (lf 3391835)) (node (lf 10805813397) (lf 4899528713) (lf 1630362445917470794) (lf 117657408552976)) (node (lf 7046897705) (lf 53331750412305) (lf 68727329415253) (lf 133053792796736)))) (node (node (node (node (lf 11208302727) (lf 128658296356966) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 132506252353681) (lf 13872528070709319761976)) (node (lf 113811198713999) (lf 1466419) (lf 103972048106303450790821912) (lf 3244331)) (node (lf 10256777027746147745798) (lf 16980123805) (lf 15101272225) (lf 3178857)) (node (lf 6509830169) (lf 7181262859) (lf 139104396091627) (lf 138548666662936))) (node (node (lf 110512261177481) (lf 15906218155) (lf 133604958691475) (lf 16980549853)) (node (lf 114910844559501) (lf 1482931) (lf 136903761928345) (lf 3408193)) (node (lf 119309428007049) (lf 106115221553312) (lf 1612345298024710182) (lf 3424627)) (node (lf 123705863938193) (lf 13758980237) (lf 13577380161132188991568) (lf 136351119769646))) (node (node (lf 11476787339) (lf 96768768655502) (lf 16443449557) (lf 3195139)) (node (lf 3422773267) (lf 106115288703129) (lf 8389369941) (lf 3440975)) (node (lf 483355) (lf 127008023060679) (lf 136904835915977) (lf 3408255)) (node (lf 56628003282983) (lf 114912858300559) (lf 1666395641519685682) (lf 126456320278586))) (node (node (lf 774704907479523466) (lf 106114751783081) (lf 14430134471) (lf 3227925)) (node (lf 10182981059645284720658) (lf 12550824107) (lf 1843415) (lf 3539291)) (node (lf 14832345237) (lf 14027399367) (lf 130307900334251) (lf 131951059927056)) (node (lf 15637749927) (lf 62128917192777) (lf 136905641320629) (lf 123159127523406))))) (node (node (node (node (node (lf 1204359) (lf 136353267253326) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 132505178595529) (lf 136905641074869)) (node (lf 5301739535) (lf 132503030849681) (lf 53332287348821) (lf 3359007)) (node (lf 117108525703317) (lf 12953542813) (lf 53332555800657) (lf 3473761)) (node (lf 157232310468630) (lf 15638077641) (lf 129758144315562) (lf 95667712540696))) (node (node (node (lf 11208417415) (lf 131957099724906) (lf 11208417415) (lf 11208417415)) (lf 129204361715851) (lf 8855446076609906933904) (lf 136905574121656)) (node (lf 927837190414786694) (lf 133603213615283) (lf 136904298930391) (lf 3522863)) (node (lf 117657945956486) (lf 1135009372759752860) (lf 194620672491619) (lf 3506539)) (node (lf 35736342732825) (lf 113263389532298) (lf 130307900154029) (lf 117658213859356))) (node (node (lf 900812294652559497) (lf 1941677) (lf 5973385299) (lf 8658067569)) (node (lf 6493974569610265067656) (lf 16443187381) (lf 6241738779) (lf 3178821)) (node (lf 7969822190145161576584) (lf 14228750536) (lf 127558852821190) (lf 3449251)) (node (lf 123708011454609) (lf 14832738445) (lf 132507057856721) (lf 1835104))) (node (node (lf 7453250302387237781643) (lf 35737416622097) (lf 1761367) (lf 3350935)) (node (lf 14161191059) (lf 136902151184537) (lf 123709890928797) (lf 3359063)) (node (lf 102265051635858) (lf 1035941177416278150) (lf 132506789159081) (lf 83572547584016)) (node (lf 127005338427527) (lf 1712209) (lf 133605898215603) (lf 138550948364346)))) (node (node (node (node (lf 2617319431) (lf 133055269191766) (lf 2617319431) (lf 2617319431)) (lf 32438747504683) (lf 132505178595473) (lf 2039929)) (node (lf 3154239495) (lf 106114751733905) (lf 53332287348761) (lf 3490079)) (node (lf 954862087519273109) (lf 12550774941) (lf 12987084341976316444704) (lf 3162467)) (node (lf 1318945) (lf 15638012041) (lf 68727060930667) (lf 113259898847256))) (node (node (node (lf 1122313) (lf 133057014022256) (lf 1122313) (lf 1122313)) (lf 1053944578930204810) (lf 63227757764691) (lf 2072701)) (node (lf 82209907429036952849072136) (lf 133052988022930) (lf 136903762043033) (lf 3211577)) (node (lf 31337759301641) (lf 1441222253865271328) (lf 16242229475) (lf 3375473)) (node (lf 53330676293661) (lf 5436448843) (lf 1135039063399415980) (lf 131951865233436))) (node (node (lf 5033287691) (lf 26941189316623) (lf 7852499029) (lf 8658034785)) (node (lf 7674638256168252850312) (lf 1515577) (lf 190221686226970) (lf 3342661)) (node (lf 237595) (lf 56630687899719) (lf 1908841) (lf 3391869)) (node (lf 1008911880453030032) (lf 44535523139599) (lf 132506990739664) (lf 1982578))) (node (node (lf 86321394720907) (lf 62126769446957) (lf 1540279456911474758) (lf 3383707)) (node (lf 12013756563) (lf 1116998273120764056) (lf 139103053717661) (lf 3539287)) (node (lf 10478164982626875817996) (lf 5436416071) (lf 1117024664621220008) (lf 102264245534736)) (node (lf 126455515504774) (lf 62127843434569) (lf 133605831098546) (lf 126456722931776)))) (node (node (node (node (lf 4764917767) (lf 131956428636256) (lf 4764917767) (lf 4764917767)) (lf 10994736874783114616842) (lf 132506252353737) (lf 13872528070710125199448)) (node (lf 96216999387275) (lf 7084346957107568115856) (lf 66526963769417) (lf 3227941)) (node (lf 5838675991) (lf 16980123829) (lf 15101305041) (lf 3424615)) (node (lf 6509830173) (lf 7181279307) (lf 68727060930637) (lf 131951596797976))) (node (node (node (lf 110512261111943) (lf 138555109113976) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 7718199315) (lf 1711438235534458972)) (node (lf 114909770817679) (lf 3825639445) (lf 136904298930377) (lf 3522875)) (node (lf 119307280490633) (lf 12953526433) (lf 57731273252903) (lf 3506545)) (node (lf 106113677893785) (lf 14027432139) (lf 1974385) (lf 1425454))) (node (node (lf 11476770955) (lf 96218744414351) (lf 16443416787) (lf 8657838145)) (node (lf 1812127763) (lf 66524816023577) (lf 6510321741) (lf 3342667)) (node (lf 221203) (lf 12027736546106405347334) (lf 136905372803303) (lf 3539325)) (node (lf 1482925) (lf 1504246261309030414) (lf 1085497268139327664) (lf 113262180548666))) (node (node (lf 112710479126669) (lf 106114751783085) (lf 14564384979) (lf 3375377)) (node (lf 15944596496403) (lf 172627285393434) (lf 1135030266232471708) (lf 3440987)) (node (lf 10805813389) (lf 5973352521) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 11879653543) (lf 62127843434513) (lf 13724936101522781667380) (lf 136352327729216)))) (node (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 102815948431499) (lf 8855446076609906966728) (lf 136905641238745)) (node (lf 113811198697611) (lf 63225878454323) (lf 123709622509781) (lf 3359023)) (node (lf 118207768879251) (lf 16980025501) (lf 15101206689) (lf 3260777)) (node (lf 4362346513) (lf 12175328513094859710474) (lf 132507057873101) (lf 1277980))) (node (node (lf 110512261243017) (lf 1450157) (lf 133605092909203) (lf 16980484317)) (node (lf 97317584773257) (lf 12148170901) (lf 9150593986187843240136) (lf 3473729)) (node (lf 6789122479188201341064) (lf 178126521466952) (lf 128108608643271) (lf 3309941)) (node (lf 123708011454621) (lf 14832771277) (lf 13577380161132188991536) (lf 1523770))) (node (node (lf 13624270987) (lf 96218677297294) (lf 14564368533) (lf 3227907)) (node (lf 5570256915) (lf 136902151184565) (lf 8389369933) (lf 3457359)) (node (lf 3959644179) (lf 118210990497927) (lf 136904835915945) (lf 3441023)) (node (lf 56628003266567) (lf 14027448463) (lf 1666395090623021106) (lf 128655343566906))) (node (node (lf 918828891648401546) (lf 97318524493969) (lf 14430134423) (lf 3211543)) (node (lf 86321931657363) (lf 12550758555) (lf 1843407) (lf 3318163)) (node (lf 14832345229) (lf 14564270279) (lf 130307900137643) (lf 133050571571216)) (node (lf 12416589993) (lf 53331750363153) (lf 139104664576213) (lf 126457662455886))))) (node (node (node (node (node (lf 1204363) (lf 138552290541646) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 114912858284177) (lf 1117027414004367540)) (node (lf 43433863553039) (lf 106114751766673) (lf 66526426882133) (lf 3408159)) (node (lf 810733705035423890) (lf 16980123835) (lf 53332555800609) (lf 3490145)) (node (lf 157232310468622) (lf 14027399305) (lf 1062978719843958954) (lf 1245208))) (node (node (node (lf 13355901063) (lf 133056611369066) (lf 13355901063) (lf 13355901063)) (lf 129205167022219) (lf 8855446076609772716176) (lf 136905573990584)) (node (lf 927837190347636870) (lf 133602810945683) (lf 123709622509721) (lf 3162419)) (node (lf 117657878806662) (lf 1135012671294636188) (lf 194621209362531) (lf 3539307)) (node (lf 53328528777241) (lf 128656552321162) (lf 139104396091597) (lf 123155772080156))) (node (node (lf 1138699) (lf 15906218125) (lf 6241820755) (lf 8658067553)) (node (lf 7674566190327676371080) (lf 1482901) (lf 5570650139) (lf 3195205)) (node (lf 7969822190145161560200) (lf 1630279) (lf 127558852821158) (lf 3187075)) (node (lf 1008894837687255184) (lf 15906480269) (lf 132507057856689) (lf 1884262))) (node (node (lf 15944059559947) (lf 62126769446959) (lf 48934106587159) (lf 3482023)) (node (lf 10403111059) (lf 136901614182553) (lf 139103322218701) (lf 3424599)) (node (lf 102265051635850) (lf 1035945575462789254) (lf 136904835670185) (lf 85771570872336)) (node (lf 95668787273862) (lf 53331750412365) (lf 134156727894226) (lf 113262583201856)))) (node (node (node (node (lf 1543626759) (lf 138552827412566) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 132506252353741) (lf 66528306077785)) (node (lf 5301723143) (lf 132504104607913) (lf 66526426882073) (lf 3522847)) (node (lf 1237015) (lf 16980074669) (lf 12987084341976316379168) (lf 3260771)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 62129722712141) (lf 123155503644696))) (node (node (node (lf 9740205152083657170950) (lf 136355548954736) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1417261) (lf 7718232147) (lf 14020102025498824900700)) (node (lf 97316511015053) (lf 1482805) (lf 136904298930389) (lf 3359035)) (node (lf 31337759285257) (lf 1441222253865205792) (lf 16242262243) (lf 3408241)) (node (lf 53328528744465) (lf 5167996941) (lf 1080994218401956012) (lf 133051376877596))) (node (node (lf 5033517067) (lf 1360113478899417102) (lf 7852433429) (lf 8658034753)) (node (lf 7674638256168252833928) (lf 35737953542169) (lf 190221015138330) (lf 3162439)) (node (lf 1946378259) (lf 56630687948871) (lf 66528037642343) (lf 3416479)) (node (lf 160532187676712) (lf 43435743043599) (lf 132506990739632) (lf 2031736))) (node (node (lf 95117487743115) (lf 35737416572945) (lf 1540279456911474710) (lf 3293449)) (node (lf 14161240211) (lf 1116998273120665752) (lf 139103053652125) (lf 3211609)) (node (lf 10537361549) (lf 5973286983) (lf 1925227) (lf 105562780467216)) (node (lf 1384489) (lf 44535523123217) (lf 2007157) (lf 128655746220096)))) (node (node (node (node (lf 9597689991) (lf 136354475212896) (lf 9597689991) (lf 9597689991)) (lf 102816082665643) (lf 123709085524113) (lf 13872528070710125199416)) (node (lf 113809185431691) (lf 8855301943827497320616) (lf 53332287234073) (lf 3309861)) (node (lf 5838659603) (lf 12953428125) (lf 15101304993) (lf 3457383)) (node (lf 2214797329) (lf 7181295691) (lf 68727060930605) (lf 133051108442136))) (node (node (lf 92919001391241) (lf 11879686315) (lf 12470512451469814947858) (lf 139104664527069)) (node (lf 114908697043081) (lf 7852204085) (lf 123709622395033) (lf 3350935)) (node (lf 101715631349897) (lf 12953460897) (lf 1612345848116297798) (lf 3539313)) (node (lf 123705863938201) (lf 14832738507) (lf 62129722695761) (lf 105564793733166))) (node (node (lf 13624254603) (lf 96768768688294) (lf 14295916693) (lf 3162371)) (node (lf 3422740499) (lf 11511056563710483300376) (lf 8389402717) (lf 3359055)) (node (lf 3959644171) (lf 127007486189767) (lf 132506789404873) (lf 3359103)) (node (lf 12081004712) (lf 1504245711217672206) (lf 1990771) (lf 117660227125306))) (node (node (lf 112711552868493) (lf 97318524526737) (lf 14564384967) (lf 3457297)) (node (lf 29139004497941) (lf 172627285327898) (lf 1135030266232406172) (lf 3473755)) (node (lf 14832378013) (lf 7047159881) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 12416524455) (lf 62128917192781) (lf 139104933028083) (lf 138551351017536)))) (node (node (node (node (lf 10134610055) (lf 133056342933606) (lf 10134610055) (lf 10134610055)) (lf 129205167038635) (lf 8265082710607389065360) (lf 136905641238713)) (node (lf 113811198697607) (lf 63225878437907) (lf 136903762043093) (lf 3408175)) (node (lf 118207768879239) (lf 16979959965) (lf 1013430876934635680) (lf 3359083)) (node (lf 6509830161) (lf 129206509478091) (lf 132507057873069) (lf 102265050841116))) (node (node (lf 756688309946753158) (lf 11879686285) (lf 117661972979858) (lf 139104597410012)) (node (lf 114909770817673) (lf 16443154611) (lf 9150562459341049888920) (lf 3506497)) (node (lf 7969714099905612644488) (lf 1679561) (lf 128108608643239) (lf 3252619)) (node (lf 106113677861009) (lf 15906513101) (lf 13577312604388730732592) (lf 1572928))) (node (node (lf 11476885643) (lf 1450033) (lf 16443482325) (lf 3260675)) (node (lf 10134659219) (lf 136901614280857) (lf 8389369885) (lf 3490127)) (node (lf 102814874558611) (lf 127008023044231) (lf 128108608430249) (lf 3473791)) (node (lf 96218610196615) (lf 13893197967) (lf 134706483716307) (lf 131953878499386))) (node (node (lf 918828892453707914) (lf 132503030849705) (lf 14430036119) (lf 3375389)) (node (lf 99516071190675) (lf 102816283967642) (lf 1761487) (lf 3375457)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 129207851638955) (lf 136349106503696)) (node (lf 11879653513) (lf 62128917192721) (lf 139104664576181) (lf 128656685744206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ede13482730f6d 0x1edc3b482670edd 0x1ede1c183448ed3 0x1a1241bc083049d) (w 0x20e635c86858eb2 0x153c41dc4990f21 0x20fe3ac86b8907b 0x1e52420c839065d)) (q (w 0x210e41788150932 0x684422c15b0309 0x19ac36048478fc6 0x212624c87868d83) (w 0x20ee410883b1021 0x1a3419886690d7d 0x21363a287429097 0x1512427c3830981))) (q (q (w 0x12ac1a248518a52 0x214e3ac869c8957 0x1c0e3a187450e05 0x215630c87438a22) (w 0x185242bc1a10a21 0x1a1437f48598a9e 0x190242ec18910b7 0x1bfa42fc66d0eae)) (q (w 0x1d643ab48618eb2 0x1904432c6ff10c7 0x1aba434c51110cf 0x21ae37f86af8eb2) (w 0x1d0238bc6670e2d 0x2164320886390c6 0x1a7641f869c90b3 0x1eda436c1fb0ad9)))) (q (q (q (w 0x1d64396486f876a 0xd12439c75710e3 0x1a3a201c403080e 0x1cfc39444078cd6) (w 0x166619e85990d92 0x1602364c22304b9 0x99c19847298bbe 0x21de26c87ac90eb)) (q (w 0x1d8a43cc7610c81 0x1a3e34786410cd6 0x21ee35087330d15 0x68443ec15b030d) (w 0x2206108824e90ff 0x220e0d0819d0ee9 0x1a9a442c2a90011 0x73c15186910e8e))) (q (q (w 0xdfc2a0856a8547 0x221e00d80428d4f 0xdec1b284010689 0x222e13c85ce9113) (w 0x223612c805d0b09 0x223e10d82790b3e 0xaaa448c87b030d 0x1abc35c48938572)) (q (w 0x6d40db87ea912b 0x22662cd85cc912f 0x19c6338873f0cf5 0x17aa33dc4ad0c51) (w 0x166c2c0489b8bee 0xcbc41c8188913b 0x1fdc18287e4913f 0x228e16d81d69143))))) (q (q (q (q (w 0x1f4a452c4b9028d 0x2286450831b0622 0x229e3a6874f0e01 0x75a454c5610c45) (w 0x22b618b88ab85c2 0x1c2438348af8626 0x143c459c6bf1163 0x1b7639986dc916b)) (q (w 0x1a8c36fc7090dbd 0x22e618a81d6916f 0x22ee19d823d051e 0x1aea45ec85b0a1d) (w 0x2245fc74d0e9e 0x1bc2460c15f02c2 0x231637f88c38eb2 0x1ac2463c6690d65))) (q (q (w 0x232e34388c98e9e 0x2062463c8c70df1 0x230c3a548cd8c92 0xcec11e8324919f) (w 0xcf433286cc91a3 0x1d7432048d38d32 0x139c27183448ebb 0x228e17088a291ab)) (q (w 0x1a82255c4a10955 0x1c0b246a18cce 0xa6c17a416582ce 0x1b9e3a286e682cf) (w 0x236623888d78d12 0x1a92372c7590dc9 0x86412c46a58cd6 0x1f0c24587ce91b7)))) (q (q (q (w 0x1b9437f48dd8f8a 0x237e3a7874c8dcb 0x189a334c6690d19 0x7ec0eb48e1895a) (w 0x1ab43a4869291c7 0x13f43e048e5839e 0x23a618188a291cf 0xcf2475c27503ad)) (q (w 0x199434c48ed8d8a 0x17dc3134665839e 0x23ae13d88ea8d33 0x189c31485fb11c5) (w 0x1a4e34981ce91c7 0x95a477c8b3065d 0x88c2c248f18446 0xb6647282d891e7))) (q (q (w 0x160a472c5f70bd1 0x1d6436b48f58a52 0x1bca47cc6ff11ef 0x190c3fa48fb8e9e) (w 0x155441848fd8c92 0xb9445248ff9046 0x24062fb8622914b 0x240e32586530fe9)) (q (w 0xf54482c6dd0d15 0x191c3218816920f 0x192c32888169213 0x1fac32687f49217) (w 0x19543278816921b 0x15642a4490d921a 0x19343e2490f83c2 0x19343e749118f9e)))))) (q (q (q (q (q (w 0x245638b86e89227 0x245e3e286550f7d 0x75a48cc6550f89 0x10bc40f491b8402) (w 0xcbc41f8756923b 0x10bc3f9483f8c82 0x212e4258188923f 0x1e9a490c2bd0215)) (q (w 0x88412c4923829a 0x249e43d8188924b 0x15aa444c8890ba5 0x24a62e885cf070a) (w 0x1d82495c14b0f51 0x1a3634687618e12 0x20ba496c68f0311 0x242e48588150c9a))) (q (q (w 0x24be1c183890ba5 0x14ba498c6670e61 0x2062499c0610b0a 0x161249ac7a709be) (w 0x16ca49bc239048a 0xd0c2134939877e 0x1d6438f493b8682 0x24f610882f68eb3)) (q (w 0xbb617781d305d9 0x1cea177c2650661 0x16c062473b8e8a 0x21c438f493f80aa) (w 0x173c1df85b08e3f 0x250e10289418ba6 0x1d2a4a2c1f703d1 0xb0419249478eb2)))) (q (q (q (w 0x252e11b81d69293 0xbd24a6c6b90659 0x8aa4a7c32d112a 0x195a4a8c2ff0472) (w 0x434889538e8e 0x1d3c39c4955839e 0x117622e810a8e73 0xcba4abc38b0081)) (q (w 0x24acc24f0d3a 0x1cba32bc6590cae 0x17c42ed465991be 0x256e11b822c8e5f) (w 0x1a7e358874f0d3d 0x1ac612e895b04b5 0x1eea44ac89505ed 0xd123ddc7e30422))) (q (q (w 0x19ac35a4405880a 0x1ad62c586348cd7 0x16224adc6af0e95 0x16224aec05f00c2) (w 0x186a4afc05b00ba 0x166c2c149618a9e 0x1b5e43886d692c7 0x962333c6670d79)) (q (w 0x199c39848718446 0x18fa398c3310ccf 0x1ccc39149658b36 0x25a6164863e92cf) (w 0x25ae11d824104b1 0x25b611c823d04b1 0x181a4b7c1f504b1 0x1c82303c63f0592))))) (q (q (q (q (w 0xaec15547218e9e 0x25ce13e825a92e3 0x1b8a1c5c38b0411 0x822371c6c50e8e) (w 0x1dea4bac38106fe 0x99c3dcc7b904ca 0x1da43dc49778492 0x25e62c686348f73)) (q (w 0x1c524bdc58d0b81 0x11641a247158e8a 0x25f60ea82988e8b 0x17342e882010ad5) (w 0x127425183448ad7 0x25fe20485d0893b 0xab24c0c4b50689 0xd124c1c2ff0576))) (q (q (w 0xb14304498588a6 0x8224c3c6230c52 0x153431449898a9a 0xae4174498b859a) (w 0x189c1028568931b 0x804314498f8c46 0x264e4b385769323 0x18fc4cac2450b5d)) (q (w 0x26661228938932f 0x18d24cdc2c10675 0x19b6336899d8e96 0xcf400089530d89) (w 0x267e164860a92a7 0x7f40eb49a18c76 0xc1c18284f89347 0x269e20a8344934b)))) (q (q (q (w 0x73a4d4c4170689 0x8f419d48d391a6 0x26b622d863e9357 0x1fda4d7c03b0689) (w 0xd8a4d8c6470caa 0x23bc28649b386fa 0x13d41a184f6936b 0x13de1ff851089eb)) (q (w 0x179a39ac7090e69 0x8400449b788be 0x12a431149b980b2 0x81431349bb8ace) (w 0x20c3b549bd8c46 0x116c30549bf8f6a 0x270e08a81849383 0x20ba4e2c74f0d0d))) (q (q (w 0x19543278815094a 0x19044318618938f 0x14324e4c5f110c7 0x23ec3ad49cb90ce) (w 0x273e32084c9139b 0x254a4e8c64709ae 0x15224e9c3930732 0xbda4eac38506f6)) (q (w 0x91431f49d79196 0x276e12281d693b3 0x16c24eec6490659 0x19b437849df8786) (w 0xa3c2e7466d8992 0x27862c685728de3 0x1bca4f1c5550ba5 0x133442286f3938a))))))) (q (q (q (q (q (q (w 0x10ac4a949c582b6 0x12c41a249e58862 0x12bc4c049e7896e 0x269e20789a69303) (w 0x27a61cb814d0999 0x174c2e6824113bd 0x1c8c39986f693bf 0xe5c2bc84c90e47)) (q (w 0x2410c81d693d7 0xd124f6c1e503c2 0x27be49785cf0b56 0x27c60c3885b0a21) (w 0x6124f9c08507e6 0x1d0c30d49f58296 0x1e0a3a1c54f0932 0x10a4fbc7650322))) (q (q (w 0x27e606780cb002e 0x1efa4b7c96f04b9 0x231428649fb8342 0x61a4ffc4cb13fb) (w 0x1b52346c6410d1a 0x41ce86630d6e 0x1b5639a8706873b 0x15142a581fb03cd)) (q (w 0x1cd614d85ea8e0f 0x280628888f907a1 0x16ea39ac5ef0e69 0x23640c24a0387e2) (w 0x28161f5851091b3 0x1d8632087610dd5 0x272a503c75b0c81 0x135c4e54a0989c2)))) (q (q (q (w 0x1d343a7875a9417 0x1d6e317874d8c82 0x18c2366c6cd0679 0x17143114a0d8e96) (w 0x284611d8588941f 0x1d5e3ab88610a11 0x2212375c7090dd5 0x1c1144861844e)) (q (w 0x19ac3b14a138556 0x285e0d889ca942b 0x170250cc2050675 0xd9c1f14a1b87e2) (w 0x2314287436789fe 0x17d615b85f4943b 0x1b12439c8730c81 0x1b1619e870d0e8e))) (q (q (w 0x18a250fc54f0a6d 0x28862ae854703ee 0x288e2a3802906c5 0x21b42a54a258a8a) (w 0xbec155486d8a8a 0x28a62aa8622944f 0x15a2515c5f70c7d 0x7ec2b44a2d8402)) (q (w 0x28c62f78632945f 0x1332519c10902fd 0x1b2c19e4a3582b6 0x17b415f860a8d97) (w 0x8d42cc4a378bce 0x1c0e38186149473 0x8a251dc4130ba1 0x1d5c3204237846e))))) (q (q (q (q (w 0x28f62b181d68eaf 0x2141e988f90a1d 0x1b8e371833c947f 0x190237cc7090df1) (w 0x18c1d24a15942a 0xbd2520c5830b02 0x138c31f4a15942a 0x75a522c5fd1487)) (q (w 0xa2c0eb4a478512 0x21942874a498522 0x292e26b88658c82 0x273632089cd0995) (w 0x8a2526c34f07a1 0x22527c2fb0472 0x15542e64a5181d2 0x2956042818694a7))) (q (q (w 0x295e0428907030d 0x2482443c1f9110d 0xca43dc492181c6 0x268622f89a08f73) (w 0x215a4e3c653138d 0x70c45248578caa 0x13de32884f6914b 0x1d0a4dac6551369)) (q (w 0x198400047438c9a 0x198e33180008cc3 0x232dc65b0001 0x197c000465d8cba) (w 0x197e34881ce8003 0x73a348c695039d 0x1b1c19e41cf8d2e 0xde63698378867b)))) (q (q (q (w 0x190234ac7630c81 0x1d3c34046418ebe 0x19de39986768d03 0x19e2341c7090d05) (w 0x1d1c38646798d86 0x1b0e3a386ce8d2f 0x1a4a32dc7490cb5 0x1d2419e46938e92)) (q (w 0x197639f865c867b 0x1c3a348c73f0d21 0x1cac38e46c78e56 0x639580008d9f) (w 0x1982337c6fd0cdd 0x1bf436546618dfa 0x198e35b86628d97 0x24ca353c1fb0d4d))) (q (q (w 0x67c4f946b780be 0x1bf63238a0a8da7 0x14da384c6471495 0x60c1eb470d922a) (w 0x1b9c36e84cf08e6 0x281c3ae864111f6 0x1c761cb8a4c8e1f 0x174236cc8fb0db1)) (q (w 0x217c35c472b8786 0x1cfe43985c08e67 0x75a3a3c6f3030d 0x1d3e1448749851e) (w 0x26da3afc5a70ad5 0x11542f6476388a6 0x24140c349158bd2 0x16c24dbc3d71267)))))) (q (q (q (q (q (w 0x16c62e685d30482 0x198a4cac9951485 0x6244f9c119022e 0x18d446784cc9417) (w 0x28a2521c4df02a2 0x23ec5034a4b8bf2 0x296626f89e8949b 0x17aa52dc0f1087d)) (q (w 0x19643184a5d8c16 0x298635c832e94bf 0xa6c531c4290bd5 0x24ce49983d294cb) (w 0x270a533c08507ea 0x15544ef4a69829a 0x1cfe2c6873e94d7 0x270a536c23d0529))) (q (q (w 0x12bc5254a6f8d1e 0x21e4334818494e3 0x1a1c46f863294e7 0x16341cb866c94eb) (w 0xb7417181d68cdb 0x29e6399832c94ef 0x274a53dc58b0b01 0x5541a88a7d8692)) (q (w 0x14842f785d894ff 0x2a0e2cd8a409503 0x4b419d825f0159 0xc4c0eb412d859a) (w 0x2a1e146823d150b 0x2a26144828f1509 0x16ea545c25f0b85 0x16342dd4a8d90e6)))) (q (q (q (w 0x2a4616081d6951f 0x1b4633186d106a9 0x2892549c6010c7d 0x137c2654a958aaa) (w 0x8f40eb4a97829a 0x10de37184369533 0x1d5a371c397139d 0x7cc2a9475787e2)) (q (w 0x13b427783448aa7 0x22ae455833a939f 0x26b2500c3971401 0x2a6e30389ad88b2) (w 0x18ba54ec1b10659 0x16343174a9f91be 0xd6c2ab85449543 0x2a9604786629547))) (q (q (w 0x1732553c35b0a89 0x173a554c37f06f6 0x174a555c5d1070a 0x14a42c04aad8526) (w 0x17d62fa861a955f 0x186e2fe84390bcd 0x17a22fac5f50c29 0x154c30c4ab18bfe)) (q (w 0xa340eb45538c2a 0xc740eb4619862a 0x170c1d98a389567 0x143251cc54f0b76) (w 0x1432453c633114e 0xf4a55ac32d1166 0xafc1554ab78722 0x152c1bf85469573))))) (q (q (q (q (w 0x166c39489649577 0x2af604589528e53 0x14a455783b71481 0x2b0645e8184957f) (w 0x2b0e1c183891131 0x22562c6b90661 0x79a563c11f023a 0xd3c2364ac98052)) (q (w 0x184630886329597 0x16242c0821f0b65 0xcfc2ab85b0959b 0x51c06f810a8b63) (w 0xc3c0eb40df828a 0xcea568c30b159f 0x1a6c10a4ad38526 0x169c31f42158d22))) (q (q (w 0x151c56485448d23 0x2b2624186268d37 0x2b5619689cb059a 0x1a6a56bc0f10559) (w 0x16742c04ad99442 0x2b762b0834495b7 0x2b7e254849f0689 0x2a9a570c55b0a89)) (q (w 0xdf45124aa78ab6 0x12cc1a24ae38a8a 0xb9419d4ae58976 0x2ba622f898695cf) (w 0x1ede22c83bd0f6d 0x2bae1a08561130d 0x75a576c59d0b99 0x16841a24aef85ce)))) (q (q (q (w 0x2bce172862895e3 0x261a56cc55515b1 0x176257ac341070a 0x151257bc75d0e76) (w 0xe4453d4af98a9a 0x2bee0fe862894f7 0x182257ec60303ad 0x226257fc56903a6)) (q (w 0xf942e94b01934e 0x2c1623b85449607 0x2bb2565c42f1595 0x1d845654aed934e) (w 0x149e36285268ec3 0x2a3a362c3171509 0xa942f54a8587e2 0x169c5154a8f8bf6))) (q (q (w 0x296c2f44acb868a 0x16741a24a5b8bce 0x2c2616481d6960f 0x189a585c201047a) (w 0xa2c2e84b0d8c0a 0x2a4c1a24b0f8b3e 0x11b400a83549527 0x1684303435588de)) (q (w 0xe7c56d4b11868a 0x2c4e0e3833a95b7 0x186258ac5f10c65 0x22e230cc33b050e) (w 0xd0427948b98632 0x9b41388664962f 0x2c661a3853684db 0x1d1258dc5fb03ad)))))))) (q (q (q (q (q (q (q (w 0x17e42f34745876e 0x101258fc439163b 0x3a444944018802 0x2b0c4d68344880b) (w 0x7f42e949ad8b36 0xcfc1a184bc9587 0x2c8e2ac86f09643 0x17aa592c2a905fd)) (q (w 0xedc4c24b27854e 0x2ca635482a0930b 0x1a6a39ec6cb0e79 0xe244364b2b8aaa) (w 0x1c0c2884b2d8a8a 0x2cbe16281d68e07 0x2cc61a185a70c0d 0x1574599c2e70c51))) (q (q (w 0xd5e1ab8ae0966b 0x170a570c43d0555 0xc5c0eb4b378daa 0x2cee217846e9673) (w 0xbda59ec42f08d9 0x235458848c7918e 0x2cfe2d0863e9623 0x29625a0c6df0e49)) (q (w 0x1d1c4f44b438e8e 0x2d1e33582f6968b 0x18a25a4c3390c51 0xc040eb4b4b85c6) (w 0x189422d8608969b 0xa3414381d6969f 0x2d4e0a884ca96a3 0x21b25aac30314ed)))) (q (q (q (w 0x179c3e64b578a52 0x2d6e12d87b496b3 0x13643e883110f39 0x17ac3e64b5d89ae) (w 0x2d862c687c896bf 0xbfa5b1c2d50f9d 0x22d41974b658446 0x14a42c448b589ae)) (q (w 0x2da6140825a96cf 0x1ed25b5c20b04b1 0x12643e74b6d90e2 0x126416a8ab496df) (w 0x1a7634e824e956b 0xc345b8c30903ad 0x2dd6168832c96e7 0xade19682b70c65))) (q (q (w 0x198244ac895065d 0xd125bbc15502b2 0xcb25bcc4e909ca 0x98c0e74b7b859e) (w 0xfcc3b54b7d84c2 0x2e0626c89fe96ff 0x179a57cc52115f1 0x96a5c1c45b08a2)) (q (w 0x6543ce4b858132 0x2e261428258970f 0x9625c5c1cb0279 0x2e3e0eb8b8d84f2) (w 0x10fa4b5c96b0b9d 0x7ac12e4b9188a2 0x2e0c3e64b9392de 0x2e5e0f081d6972b))))) (q (q (q (q (w 0x26025ccc04d0739 0x96a5cdc4af15da 0x7842a34b9d850a 0x2e861da83a4973f) (w 0x16242c183b90749 0x2e9647c83d29747 0xcea2fac73d0be9 0x1e1a39ec28d05c2)) (q (w 0x195443c4ba78336 0x2eae0fd81ea9753 0x2eb615285fb0bd1 0x95a307c60f0c5d) (w 0xc0c5a64baf83c2 0x2ece26b850e9763 0x15aa5dac23d0ba1 0x90c03e4bb78786))) (q (q (w 0x5340c34bb982fe 0x24f44ad89789777 0x2ba6574862292b7 0x2bfe4c38aff131d) (w 0x2ef60e882791251 0xc9a5dfc3b5083d 0x179a5e0c23d0576 0x18c255cc5ed1572)) (q (w 0x6a419745938b26 0x2f0e1ad87068353 0x76e0ee81db12a9 0x1db20eec2110f91) (w 0x297c2de4bc584d2 0x18a4313854d0bde 0x176e39c85da94bf 0x16ca5e3c32d0f7d)))) (q (q (q (w 0x8c2a54bc9848a 0x24bc5834bcb8042 0x19c0348954960f 0x53c07a816a80cf) (w 0x53e2b085cc80d3 0xedc15d8a270b0d 0x296a2c3c5a10c7e 0x179c078858715be)) (q (w 0x161e5c185f70bd2 0x26f444982b9159d 0x179c07885870c4e 0x16222c3c5f70bd2) (w 0x295a1dcc5830772 0x11d452d495587ea 0x2440418770944f 0x2f3e13387be979b))) (q (q (w 0x170a5e8c3610055 0x12943e24bd387ea 0x2f5e048892c97ab 0x19441f88ba50a21) (w 0x220e44187be974b 0x289e5c18a270bcd 0x1f545c1c14b0f45 0x2f6e0fe862497b3)) (q (w 0x1c1a5eec59f0b05 0x2f7e1d2800306c6 0x20c25f0c2670f95 0x9142c14be38ca6) (w 0x75c449821f17cb 0x289c4de86270572 0x289e2f485e701e2 0xf4a5f3c6450b75)))))) (q (q (q (q (q (w 0xd3c1eb4be987e2 0x280a5f5c801103a 0x2f242c14a038ca2 0x2443f34bed8772) (w 0x287650e84cc97df 0xf4a5f8c5d10f95 0x26e412b46d98db2 0xc0c0eb49b984b2)) (q (w 0x2fd610b81d697e7 0xbaa5fbc23905fd 0xd8a5fcc1f70572 0x14a42a54bfb9576) (w 0x1fb41a787e897fb 0x3006294854697ff 0x300e0fe81f704ad 0x2ef2602c453087d))) (q (q (w 0x168c2c14c078b52 0x2002605c21b1813 0x1eca606c3f307fe 0x1e0a607c4d709b2) (w 0x174a608c7b10932 0x13643cf4c13934e 0x13643ce4c158fb2 0x306647b83d2982f)) (q (w 0xf4260dc59b0b9d 0xe5c1e94c1d872e 0x308618681d6983f 0x75a611c4d70fa1) (w 0xab417f4c2585ba 0x30a60fe894a984f 0x1fa615c34f0f81 0x30b606280cd0782)))) (q (q (q (w 0x11760a2845d0279 0x96a617c2231745 0x17b43e64c3191d6 0x30d611185889867) (w 0x1f12531c5ef14c5 0xe241c54c3789ae 0xcfc1a084f88717 0x24d6607893489f3)) (q (w 0x1f3261cc2e30675 0x88c4a04c3b8552 0xc1c3e84c3d84ae 0x310627d843e987f) (w 0x310e5e581e504b5 0x75c622c1df1709 0x311e10b82210012 0x264624c0950011))) (q (q (w 0x26a2623cc4704b2 0x9412d49a98822 0x8ec0eb4c4b803e 0x2f7610d8bdc989b) (w 0x18943138389145d 0x19be33781ce945f 0x108e211833f0849 0x95a20fc343083d)) (q (w 0x143a212c23b0482 0x16c1164c4f87e2 0x7446018c5184b6 0x16f2629c1fd03ee) (w 0x315613385bd8a9e 0xcba62bc5e10a59 0x269c2d84c598d82 0xb244b24c5b8682))))) (q (q (q (q (w 0x317e2aa85ce98bb 0x18fa2eac1fd0ba9 0xe5c2664c618b8a 0x319620c834498c7) (w 0x2a36322858d1519 0x1a6a633c55d0a8d 0x3c4155469b83ea 0x5a2634c5e70bd2)) (q (w 0x63419d4c6b80c2 0x2064326883498db 0x23343f549099212 0x123c3c348cd9362) (w 0x2c2c19d49b18f9e 0xe142b64b0b8c52 0xd041a1842098df 0x31ce1cb882a98e3))) (q (q (w 0x16ea63ac38d0191 0x276c2e84c778e5a 0x16e02d825698f3 0x31ee21486f916a5) (w 0x31f6019811f0289 0x96a446c2251119 0x106c5e6405b80b6 0x116c5834c7f8812)) (q (w 0x116e31489410c4a 0x2c1e10081fb04b5 0x14aa640c5631281 0xc141554c83972e) (w 0x1f02642c0e31242 0x32263e58c8787e2 0xd12645c14b0f39 0x102646c5610c0a)))) (q (q (q (w 0x40c0a340198032 0x324604887c0991f 0x324e36680890cc5 0xcba64ac1bf0e79) (w 0x19144bd4c978c92 0x2c563218b1492f7 0x32124bcc64512f1 0x63c5344c85857a)) (q (w 0x2dd63218b7494d3 0x315264cc651189d 0x195454e4c558c96 0x2a163288a84953b) (w 0x32024adc64512b5 0x192c42c4c8183a2 0x272632189c890b3 0x2ad23abc6510ead))) (q (q (w 0x192415b4ab58c9a 0x1c0e3268702856f 0x4b250bc655142d 0x191452f412b8256) (w 0x28c00180a4825b 0x48c00281248147 0x48e3248894814b 0x2ad2092c6551169)) (q (w 0x192441f48958362 0x28e63258a38916b 0x24e32e86730125 0x197640c81950f65) (w 0x19ce48a860b0bd1 0x214642885291445 0x1e02511cb0703ad 0x1e8a52fc80707e6))))))) (q (q (q (q (q (q (w 0x8b255ac76707e6 0x15f40318c9b8476 0x95c02d8c9a8afb 0x290e1cb8a429937) (w 0x208a64ec34f0a71 0x15d264fc807069e 0xfc450045758b1a 0x328602f89b89403)) (q (w 0x328e2a38abb0ad9 0x1a4e34986ad05ad 0x8a2356c76314b5 0x32962c1858100c6) (w 0x23d45578063046d 0x329e1648624846f 0x32a63ba83f50ff5 0x32ae2c183b90b65))) (q (q (w 0x32b640d854f1051 0x133a5fdcbfb0a95 0xe5c2bc4caf872e 0x32ce07381629963) (w 0x27a265ac38d0085 0xe5c3e44cb79186 0x32ee1e3807e9973 0x2ec265ec09b0191)) (q (w 0x15ec2e74cbf960e 0x1c8e39185789983 0x200a661c42f0bb1 0x254a662c77d07ea) (w 0x137c3d8458f8b1e 0x1f342f887ce998f 0x26c64d887c29993 0x162c2c688f30f91)))) (q (q (q (w 0x33362a786169997 0x5ac07a80f700cd 0x44c331406782da 0x28c6518862681eb) (w 0x19664bc865912f5 0x15224bdc48f1675 0x18a2667c52b06be 0xf8a668c3850706)) (q (w 0x1644b6435986b2 0x8f402d4cd385fe 0x335e4af86c899ab 0x336665582410b05) (w 0x2c5266dc58b0ad5 0x18ca66ec6430e9a 0x1d2c531c4cb14c6 0x337e43c885f0df2))) (q (q (w 0x3386111827b175d 0xb84671c1c30675 0x3094171862499cb 0xba43134c258c4a) (w 0x33a6347887c99cf 0xc640eb4ceb810a 0x8440a587aa99db 0x1a1c46482f305ea)) (q (w 0x18e43784cef90fa 0x33c62fb86248de3 0x1bc2679c3970ff5 0x158c31288b90ac6) (w 0x1bc618c8a771172 0x21920eec1dd0f79 0x69c3b24cf58c9a 0x193443441a78356))))) (q (q (q (q (w 0x33de0a6879e8357 0x33e63c481150fad 0x33ee3c381150f85 0x33f63e48c1f0f81) (w 0x33fe0cb819b0ee9 0x21ee127887b10f9 0x22de12788b707a5 0x8440cf808310f5)) (q (w 0x340620685d290f7 0x217664c809110b9 0xf5a681c6470f89 0x3152682c34f0122) (w 0x972398c2670e62 0x87c6044c5583ea 0x341e133832e9813 0x2d2a684c3c70b65))) (q (q (w 0x1bcc54b4d0b8aba 0x994041884a9a1b 0x14342f78ac89097 0x2cc0204d0f8c66) (w 0xe5c40d4d11870e 0x344e1ea83d3069e 0x1da64bb87690fe1 0xa5a68ac8810f91)) (q (w 0x193c4174d1783fa 0x1c1554d198ca6 0x31c0ff82969a37 0xb7c5774d1d8196) (w 0x347e1a783d495df 0x348632283f50e7d 0x96a691c8c70999 0x20c0c34d2583be)))) (q (q (q (w 0xb5454e4d2782b6 0x96c04c888485ab 0x9f40eb4a9d80b6 0x12545024d2984ee) (w 0x183e3078508940b 0x334a695c4910d95 0x135c4bc4cd38442 0x34b619786bb11be)) (q (w 0xd12697c15f0011 0xecc2cc4d319576 0x34d611282589a67 0x2fea492c0951249) (w 0x29ec5f44d379796 0x18444e54a7b9406 0x217c4a6885f0e96 0x55e0ab86568c23))) (q (q (w 0x189a69cc5550c49 0x7846334d3b8972 0x1a5269ec52918cf 0x68453c4b47968e) (w 0x16741cf85849a7f 0x2f4e1398bd2873f 0x35062f68915087d 0x350e105825f04b1)) (q (w 0x298a6a2ca71134d 0x2daa531c8df11f6 0x22b419d4b6b8102 0x31445d748ad8626) (w 0x352637f8c989a8f 0x232c0c54d4b8d0a 0xb7431348cb85ee 0xffc5d94d4d8bf6)))))) (q (q (q (q (q (w 0xdd44a94bb38c8a 0x113c069800f1a9f 0x143c31983b10092 0x5ac0c381850a1a) (w 0x19a4458874b02da 0xbd435986af0d06 0x113e323814b09c2 0x152a6a8c5591835)) (q (w 0x174a6a9c25b07c2 0x49a6aac38d070e 0x355e0a2814701fa 0x27a26acc4830a3d) (w 0x357652a8d5b8de6 0x2d4a6afc0211755 0x2b943144d6189b2 0xb9c2d385631ac7))) (q (q (w 0x359e2b08c129acb 0x18046b4c9a90a3d 0x1a3c52a4d6b8972 0x1a543608ad49adb) (w 0x24bc1e1834495ab 0x54c0ab4d6f8ba2 0x14920abc65f02a7 0x18042004d718d2e)) (q (w 0x35ce12f82508c03 0x34c26bac59b0ba1 0x35ba698c5290bfa 0xb9469d4d6f88b2) (w 0x135c0ad8a629aef 0x59e0ad81671af3 0x126a6bdc3971469 0x34b219ec33d0dde)))) (q (q (q (w 0x2b7224dc65504ce 0x1bbe2e885d30b56 0x1bbc56ec41318c9 0x34b610882f298cb) (w 0x28b26bec0730195 0x28b634c8cf10712 0x34c26bfc10f0285 0x1c842bc4d318b42)) (q (w 0x21f22bcc523140e 0x15941a24d818122 0x220434f82f69b07 0x116c2e7469f8422) (w 0x220637e87d088b7 0x22026c2c4d71069 0x361e23288dd031a 0x1f320e7cb77039d))) (q (q (w 0x26c2804d89910a 0xbfc11c83269b17 0x363e04f825a9b1b 0x1f126c8c839030d) (w 0x158c3e54d879b0e 0x17bc56a4d9383ae 0x1d2c26b8ad58c66 0x237c6874d9590be)) (q (w 0x343e34286ff0d0e 0x2d6a3a6c74d15a9 0x97c04081d9049a 0x2b562b185d2849b) (w 0x36526cbc2650ed5 0x361e4668d87031a 0xcc26cac4830df9 0x361c3e8426f84de))))) (q (q (q (q (w 0x366626b86329b0f 0xee26cdc083113d 0x16942c24d9d8a52 0x367e2b1845a8b4b) (w 0x2446d0c96d0f69 0x17945134da38102 0x8f462f45e58bc6 0x9f46224da5848a)) (q (w 0x31961458c649b4f 0x1efa2d2c21f0b49 0x27c12e4d879b0e 0x366e1328d9a9b53) (w 0x1f426c3cd870f89 0x20c3b34dab8c8e 0x143442d8bba9b5b 0x216e46e879d137e))) (q (q (w 0x36be49a890908ca 0x2eea6d8c8dd1395 0x1e744df8db38d1e 0x2eec0408cbe9b6b) (w 0x1f446ca868f15e6 0x36d40da818d0f3a 0x32fe0c681b5037e 0x367a6dac4831395)) (q (w 0x36ac65f4d9f851e 0x6342328db0997f 0x6d465f89351212 0x1dc41f8877a997f) (w 0x10bc54b4c0d981a 0x1f1465f8d869b63 0x361e2ae8548997f 0x20526dbc2a50f99)))) (q (q (q (w 0x135c2864db98c8a 0x158c14885d29b77 0x9dc12c4dbd881a 0x31d26e0c2171b7f) (w 0x2d8c3c34c7599a2 0x370e048818896c7 0xb7c3134dc5822a 0x17dc52d4dc78c06)) (q (w 0x1be423384ca9b93 0x37364de81d69b97 0x2f8441f4dcf8bee 0x371c3da81d71b7a) (w 0x37463df8483061e 0x1f2c5ae82671369 0xc2c18781d71b7a 0x1f140c687bf0f6a))) (q (q (w 0x32fc18881cb1ba2 0x21cc2e14dd1831a 0x374648b8dd090e7 0x324a6e9c4ff0f85) (w 0x10d422283ad011a 0x101c26584cd1776 0x1a544e588fb06ea 0x53426c8a0710ca)) (q (w 0x46c32d867c886b 0x196e6e88dd28237 0x19f63bd859b0ef1 0x10d641384350f55) (w 0x122c3ce84d91395 0x63418888278f9e 0x196e65f865b121a 0x272c43c8dcb14e5))))))))) (q (q (q (q (q (q (q (q (w 0x1bac261846e9927 0x130e43c89cb14e6 0x13fc3e1865b0f89 0x158c14885ce8cb7) (w 0x14026e8c1d71b97 0x372a6e9c65b08ca 0x17043e54d659aca 0x365e6cb832e9b97)) (q (w 0x174a6eac3f10f95 0x99c50d4dd78aca 0x376618681ca9437 0x1f9c40082670259) (w 0x1b5464c412d900e 0xe5c4db46d59436 0x2fba4dbc8250122 0x24c41ea85c304ce))) (q (q (w 0x326437f870511ee 0x42a4dbc9b707e2 0xd0401c814301c2 0x384230810a9bb7) (w 0x20042c6812c9bbb 0x14ba096c8070ffe 0xd1c240854b0bbe 0x17442b4812d136e)) (q (w 0x50c01880bf03ce 0x63411e82451bb6 0x15340a481d10f6a 0x12b43138ddd0cf6) (w 0x32624dbc1d50366 0x1fc259bc3f1166e 0x97c59b8091113e 0x15342b4812d18ea)))) (q (q (q (w 0x17842fc870718ca 0x7440ea87b5055a 0xf94560412d8c4e 0x1bc02c823d0192) (w 0x43c08e813102c6 0x6cc0a4818d136e 0x15a429e84808263 0x50c05f80bd0ba2)) (q (w 0x6cc0e881d51bb6 0x160c0b180ef023a 0x87c49b824500c2 0x26de0ea81b31bba) (w 0x1e9c40980911689 0x189c4db81310ff6 0x140449a84ad0cf6 0x6cc0a488cd031a))) (q (q (w 0x4c632d87b51bb2 0x2cda4dbc4d70f01 0x343c4184ac184ce 0x2b043d680911776) (w 0x31d62308920968b 0x1e843f88d4b1775 0x4b25a2cb4517de 0x43c08f811d08fe)) (q (w 0x2d420981431482 0x174462b80bf0172 0x1f045a2828b0aaa 0x19ec2a687b5031a) (w 0x6cc256862718ea 0x4b653a8bba817f 0x20643fd87a70122 0x12b431385ef017e))))) (q (q (q (q (w 0x1ed40c68501126a 0x174205fc1b3119a 0x91405f44139492 0x4c46ec81b31b1a) (w 0x61a05fc1d50cb6 0x91420941318d0a 0x143c64c83e51016 0x13844ee86bf1162)) (q (w 0x1fa43fc880f0f4a 0x4c44a6441383aa 0x4c604887bf0292 0x21d2270c14d0f59) (w 0x192459cc991166 0xac0788009043a 0xf541c883470902 0xf9405c80b507a6))) (q (q (w 0xa2c62f85d103d2 0x61a05ac24503a2 0x23dc45980b509c2 0x36346d1894d0d0a) (w 0x1ed420987c10262 0x1fc205cc1d5031a 0x1b7437f80b51932 0x1e845dd868b0d0a)) (q (w 0x4c46c680b917de 0x63420989350f82 0x2d60ea88cd0f6a 0x248c0488d9113b9) (w 0x2d440c87eb0ff6 0x4cc09b8dd90366 0x63405f82cd0272 0x2d63da8dd30cb6)))) (q (q (q (w 0x1a1437f8b7f0a1d 0x15345608d928173 0x2fe3e083090f6a 0x5cc1038d7f1b35) (w 0x4c60c682c903ae 0x26da099c56316e1 0x12b431380bf0262 0x1efc3da818d0cf6)) (q (w 0x233432d850115de 0x2fe0e587c5016a 0x2c22098c3650901 0x189c2a68b450ac6) (w 0x1f0457784ad0cf6 0x1f144668501126a 0x63405a80bf0366 0x1c2205ac7b50cb6))) (q (q (w 0x1f043e8876b07e6 0x63409bc7c5017f 0x1f4430887ce8273 0x1f1446689350f7e) (w 0x63405a81390366 0xc440e540b58cb6 0x13646ad4139816a 0x13844128091030e)) (q (w 0x356c5dd421d8f5a 0x75a53ac4d90827 0x24c42e1854d1666 0xfc4133832f0d7a) (w 0x19ec2b187cb0f7e 0x1f0418781d705ce 0x6343e184ad1b8e 0x35946e38ace8d7b)))))) (q (q (q (q (q (w 0x19443f487f1095a 0x1af63e286bd0caa 0xfac469c3e711a5 0x143415a844b04c2) (w 0x5ac196832f0a1e 0x1a1434086b90dfe 0x5345dd81ef0d0e 0x2443d881d709b2)) (q (w 0x112c13088d29583 0x2814287850d056a 0x1bfc0b5832d065e 0x1a1c34286810d72) (w 0x13645dd814d03de 0x244560879d03ae 0x2434187830b0f7e 0x1f043e282b58f6a))) (q (q (w 0x2d409c81b30d7a 0x374c32d818d0f6a 0x4e60ec8252816b 0x324a32dc4071775) (w 0x1ef461186bd82b6 0x2b060ad8a7291a7 0x2cce4df8ce90f79 0x246648c80b5031a)) (q (w 0x1af25a2c6bd0f79 0x1f1432a87bd182e 0x63448c81b30f86 0xcba62bc7bf016a) (w 0xa6c50a4d0f8d7e 0xa5610082949a97 0x2efa6adc1f50b9d 0x166c2c28d751556)))) (q (q (q (w 0x35fe27f87c09acb 0x1acc197824b05ed 0xec46a74da38d7e 0x143c286844b01a6) (w 0x22c40b5816d108a 0x13646d186830cd2 0x2440448b830f46 0x23632a84ff011a)) (q (w 0x21f4069c6691751 0x34aa046c7b5011a 0x281451a850d0726 0x135426986ca8763) (w 0x1ef21d8ca050762 0x315c05a818d011a 0x1efc3e289190366 0x2d62aa8628811b))) (q (q (w 0x20fa225c3110fa1 0x994341c1a10caa 0x254a365c7b50ed6 0x237437e491982aa) (w 0x2eea225c44b0342 0x2e0e35c879d0d0a 0x343c62bc6691775 0x1e7426c885a9a1f)) (q (w 0x353e13386829a57 0x1f426bec28b1af9 0x35f45b84da38616 0x2043e5840d1b7a) (w 0x68432a892d1a9e 0x120c37e8da296e3 0x75c16f81030282 0x364a6bec40d1afa))))) (q (q (q (q (w 0x174468082af048a 0x1a0c5bb825f16fa 0x1a0e3e5840d0232 0x20434180d3030d) (w 0x43c3e58dbd1afa 0x1ed40d08d4f16e2 0x136464940d38f86 0x68432a879d029a)) (q (w 0x1f0c04686cb01a6 0x1332069c44b011b 0x281c43288fb075a 0x195441343ad89aa) (w 0x23406987c30342 0x122c37e408d8f82 0xc002816281a7 0x2341e585008897))) (q (q (w 0x2aac5df85d0811b 0xc00281688d07 0x209e12283c88d97 0x49a5b8c15b0f79) (w 0x1d40bf4bbf803e 0x34062b186289927 0xa562e882950b99 0x2d1a6a7c10502fd)) (q (w 0x19a40c3883f0496 0x1ed43de815b1752 0x1f8a125c1a10caa 0x1af2069c7e501a6) (w 0x1eec4144ba989ae 0x236046824a9afb 0x8e44b1424b9afe 0x554009811a92c7)))) (q (q (q (w 0x214c0c3825102b2 0xcbc44f86b90d0a 0x68432a81290027 0x227e3da809108ca) (w 0x135c0d086550e99 0x2b4461087b28e9b 0x1f441878d929b47 0x12b433d86270592)) (q (w 0x1a145dd8da29b7b 0xb7c173832d0d72 0x19543a68dbd059a 0x227c13380910342) (w 0x92e3da808d0496 0xe94240800306c9 0x92e12587ce8e9b 0x227e32a84d70c21))) (q (q (w 0x227c3e883110569 0x92c6bf81a10c1a 0xac416c424b811a 0x232435c82f5065a) (w 0x98413186870d0a 0x1ef4009815b1b02 0x68432a81290122 0x2341258d7f08ca)) (q (w 0xac45be42618f6a 0x1bfc17a832d0762 0x1a1446488fb0d72 0x4c0ad8d810d0e) (w 0x19543e080910f7a 0x4a427f84650342 0x23412582610f6a 0x7dc2a340138f8a))))))) (q (q (q (q (q (q (w 0x33cc409408d840a 0x9865718ad88497 0x189a131c2e71a01 0xad616f82b18bf6) (w 0x200216cc59d1475 0x5021d8c7ff0b1a 0x32c244fc4b3020a 0x6b43d14a3b8422)) (q (w 0x173c122894095c7 0x368e26b882a9a03 0x36f6191824302fd 0x32926e9c24d0a71) (w 0x224a6ecc5830472 0x224e2f385e901e2 0x9826edc5fb1a71 0x22843d042618aaa))) (q (q (w 0x7646b980cc9bbb 0x1c1c2a58bcb0036 0x218643083b89ae7 0x2b626efc33f16ad) (w 0x1efa130c261095a 0x10b44a940138026 0x37860ca87a095b3 0x27a26f1c4d90f41)) (q (w 0x1c8c51a4de589b2 0xe6c26747238422 0x233c317439b82b2 0x2f346068cfc9bcf) (w 0x37ae100894a9bd3 0x37a6147828d1bd1 0x36043ee8de50f3d 0xcec0c681b50f82)))) (q (q (q (w 0x37b46f488b89bdb 0x1a542038a0711f6 0x1f1418386410dba 0x1f2a6f6c7b50026) (w 0x24443288def8de2 0x37b63e28ded0026 0x1ef451dca3b0f81 0x1f1c50387210a46)) (q (w 0x24446f8c7cd0f92 0x4c6f682e5060e 0x29643ce4ded8f6a 0x23ec3e087c90fa2) (w 0x37b46f88305140e 0x1f126f8c7b50026 0x37b46f88df39b56 0xc6c6f2879c9bdb))) (q (q (w 0x1f2450388fb0f82 0x52c0c34df18026 0x28d26fbc1951beb 0x1f043e8839709ae) (w 0x281c47d87c90f7a 0x379455a4df19be2 0x1b7421a839707a6 0x2f34503864111f6)) (q (w 0x2ad41a38d72886b 0x37941e983d707ca 0x1ed400983050122 0x6fc21a4d73872e) (w 0x23ec6b9818d036a 0x1b7434a86a5140e 0x37b46f887c90c82 0x1f0400987b50a5e))))) (q (q (q (q (w 0x35ce474833a886b 0x37940ca865b0df5 0x1f126f8c0910cb7 0x1bc44144435886a) (w 0x1f3a6fcc82b104a 0x10d4328864d1bde 0x9844184def8026 0x37bc32386511212)) (q (w 0x1f1421a8ded0a5e 0xe5c0a68a6684c3 0x31a40e98568886b 0x1a642fb8cf10976) (w 0x33b26f6c2e50de2 0x22ee45d82e105b6 0x37be3ee8d270ef1 0xe5c1e98a751569))) (q (q (w 0x349c3b84ab5979a 0x6fc6f78ab50faa 0x1b7418d88bb031a 0x37ee34a8641080e) (w 0x1ffc3d580911bed 0x33344144df78fba 0x1f8a6fec81b104a 0x37fe3ed87df199a)) (q (w 0x2446f28be90f59 0x281c47d87c1072e 0x38066fb86410dba 0x37ec34a84070636) (w 0x24446fdc0130f6a 0x984009852b1bda 0x33c42ae88b89bdb 0x21f43ea4e0385ca)))) (q (q (q (w 0x101c36e8df7156a 0x2ad65e686950c82 0x2408e843d0901 0x6d40df8ab49c0b) (w 0x22f45dd4e07831a 0x382e3ce8e0989b2 0x6d40df8c0d179a 0x7d42a34e0d831a)) (q (w 0x383e170833b0402 0x38460ca819f0ecd 0x380e45d8e031215 0x52c4ebc9d7030d) (w 0x2f343f187b10f76 0x87440047bb8f6a 0x6d40df87bb0de2 0x19346fc8e03031a))) (q (q (w 0x4c6f68dfb0ca2 0x87631682610f6a 0x8723ddc025027d 0x17a210ec013060e) (w 0x37b63a785fb0576 0x37b42958ddb03ad 0xb94573828f0512 0xaec16485e89bb7)) (q (w 0x11f423a81409bdb 0x1ed47088ab49bf7 0xa3c14981d70626 0x2ad6009833b047a) (w 0x230c6fb89e90f81 0x143c38586ff080e 0xf9449a879d032a 0xa2418b82450ba2)))))) (q (q (q (q (q (w 0x2ad417082db03ae 0x381c10e87b50026 0x29d255ac7b50026 0x6d40df87b3179a) (w 0x201c4158ddb031a 0x4c55a86471212 0x98610e82610f6a 0x20c253ac19f0ed5)) (q (w 0x37a255ac6510c8e 0x2ad436286410dba 0x84441248ad915a 0x29d40c34ddb8fbe) (w 0x101c7004a75880e 0x1ed400988ad0d2a 0x383410e8261156a 0x1ed40098261156a))) (q (q (w 0x1d244554261843a 0x1d2600983030602 0x18d2455cc8117e5 0x1d2c1f28a5f19b6) (w 0x24d4456c85f10ca 0x25040eb85590aca 0x63445583031212 0xc043a781bf036a)) (q (w 0x98410e80130e92 0x30345e68e088e93 0x1e740ca81d7051a 0x35cc1808ab5060a) (w 0x1ed410e82610e92 0x98400983030026 0x8743a48ab51c1a 0x8763e287b50026)))) (q (q (q (w 0x1f52130c1bf15a5 0x2f143ef47498122 0x1e745bf8e089157 0x2f345448e1115a7) (w 0x4c19d87b504c2 0x1f0400988bb1b56 0x19443e542618f8a 0x186630c80129513)) (q (w 0xc6c7088c0d1c15 0x98430c8a89179a 0x18663e280130f6a 0x2443e583f11c11) (w 0x2ad4189879d032a 0x16142c58dca96ff 0xf4c12783910416 0x190436f86a51262))) (q (q (w 0x30345e688790d2a 0x8745bf81d70e7a 0x1ed419d825f047a 0x18641308ab50026) (w 0x2d1a130c7c50f82 0x38243cf461982b6 0xf944898bcd0c32 0x1bc46b28d750416)) (q (w 0x244e3da818d066e 0x1a0e2cf8683126d 0x382205cc0b910f9 0x2e43b6879f07e6) (w 0x2f340c687c1126a 0x6d40df89130f6a 0x2e6009821d04c2 0xb2464f88e10f85))))) (q (q (q (q (w 0x1a0c22d83250aaa 0xbc157866e96ff 0x8cc00681f106e6 0x2b4127825103ae) (w 0x97c14782890156 0x1a2c33b86a116fe 0x1ecc0a5818714ae 0x1f94403878114be)) (q (w 0x244c05c86471212 0x6d40c6821d0252 0x1ed413081bf179a 0x2eec3cf400d8026) (w 0x634705402f90fa 0x30343da8bcd036a 0x340098261037e 0x1ef2006c00d1512))) (q (q (w 0x343e240ab9916 0x75c11c8d64801b 0xb8445d81bf0672 0x6545dd40b985b6) (w 0xf4c37084070f3a 0xe440f8c7c10122 0x2524587893707ca 0x22bc1924233915e)) (q (w 0x1ed411982db0d06 0x4c10e800d0172 0x4c00682db0e9e 0xe420e40b98f8a) (w 0x8ce06580c5076a 0x29c00b8ba1019d 0x90c49b823300ba 0xb8410e81bf03ae)))) (q (q (q (w 0x4c00680b905b6 0x1f1460681f08467 0x75c18b89370722 0xb8410e82330f6a) (w 0x4c00680b905b6 0x36009800d0666 0x2e60df873d1761 0x7c65558b231159)) (q (w 0x219442f899d14bd 0x242449a81f10b16 0x75c6cf818d0172 0xc0c19d83050602) (w 0x7c647487c5060e 0x2d3210eccbf0f85 0x7c60f8828f0512 0x32119c891049d))) (q (q (w 0x4a0f8c01303e2 0xbfa130c00d1762 0x51410584a1190a 0x97c0ff824f027a) (w 0x1dc2157c2e10676 0x7644c4437395a6 0x2b412885c3005a 0xabc19b837304d2)) (q (w 0x6240a484e1021e 0x101c33c8931030e 0x143c38587050d4a 0xc1455a8c0d1c22) (w 0xc1c64a8bcd05c2 0x7c428089350f8a 0xc1c3da8261060a 0xbfa006c00d0026)))))))) (q (q (q (q (q (q (q (w 0x1e9a0f8ccab0bc2 0x266c63c42618322 0x234a157c1bf081a 0xcec0c687d10c8e) (w 0x3427f87c30026 0x2ce47088dae86e7 0x1f0c1b982e505b6 0x3427f88b9055e)) (q (w 0x189a157c7c50026 0x191c1648daf1b6a 0x24d470887d1064a 0x13fc45c87c30d8a) (w 0xa4c11e8333001a 0xabe3e28013055e 0x1b1449a8b871689 0x13fc3e188b9156a))) (q (q (w 0x3400982af0f8a 0xb6e7088b44855f 0x34a1b9c19f1a4d 0xaba069c76d033e) (w 0x2cca157c0131762 0x2a2464a831b1c22 0x19be00982af0de2 0x244427f8e111a55)) (q (w 0x4c157831b192a 0x4c183866f001a 0x874192466f8f8a 0x74c147833b036a) (w 0x234a10ec2e103a2 0xc143e1876b033e 0x19e655a8c9509fe 0x30e41008db515e5)))) (q (q (q (w 0x384455a82db197e 0x13fc10e8679126a 0x29d438542db992a 0x1dcc0a68bb30106) (w 0xb6c3d2880f1016 0x87464a86791c22 0xdcc3b542db89fe 0x1f0c43c866901a6)) (q (w 0x216a069cab5060a 0xb6c06989351c22 0x3427f821d156a 0x4c1578c950f6a) (w 0x1fc2006c7c50cde 0x1e2a009c7950362 0x2882069c1a10336 0x45426141b1960a))) (q (q (w 0x6543c1421d891a 0x166c59142af8336 0xdce1a7881c85b7 0x12363c684991009) (w 0x1f8a261cd810fbd 0x12643b2466f8932 0x143c24683f30efe 0x6bc3b346798a1a)) (q (w 0x2aba0d3c1a70f06 0x1db20d7cb670476 0x126441a46838106 0x19bc3c4473d8f36) (w 0x143426b8a5e8cdf 0x135c39e47738a22 0x30e23b9c7730cf2 0xcea42dc28d0372))))) (q (q (q (q (w 0x2eea0dcc28d0372 0x22b63d988070122 0x143c24683f11085 0x1d92246c5030a1a) (w 0x18d2421c19f0336 0x29ca457c8070762 0x17d245dcbd717b2 0x166c652444d889a)) (q (w 0x2cec46b88448beb 0x23a61f8886891a7 0x13c2489c15b0fc9 0x56c3b64949877a) (w 0x20d422787b09313 0x2445d2444f8fc6 0x1bfc1f98c18933b 0x29d6113858894bf))) (q (q (w 0x28ba544c3971339 0x15644a04ad38bee 0xfdc1fd844c960b 0x6ac4e588590e82) (w 0x1d6a1fbc54f10be 0xe1c021444d8b1a 0x32d2587c0c50196 0x91c65d4b33840e)) (q (w 0x2dfe00b8d10968b 0x1da25c3c2471a11 0x194c5e947698492 0x6c62ae81b0978b) (w 0x16f243ac65310e9 0xd046b345bd8c96 0x2f660ce8d9a97a7 0x10d2425c19d1095)))) (q (q (q (w 0x193442a44358322 0x1cc6329873090ab 0x22ca60cc6551a7d 0x1bc46cf48b38caa) (w 0x183e326860e98f3 0x179a033c1a300cd 0x193450241a38a52 0x32163238d98940b)) (q (w 0x2bd24cac5fd1329 0x194459b4af58706 0x286e3298a1a966f 0x1b5239fc6450e7d) (w 0x65470446d58ca6 0x59e32381669917 0x107a65ac3f307a5 0x13643b3441f8682))) (q (q (w 0x2e060a88b809977 0x204a65fc347071d 0x4544fa4cdb8b1a 0x344636e8d1e9a13) (w 0x8446ed82690ef1 0x34ae0cb87669a4f 0x1ebc04181911775 0x63c3d64d3f8efa)) (q (w 0x35ce0c789f49acf 0x27de4fb818f1a55 0x347a695c66910f9 0x45944d9987ea) (w 0x2ca66aa80408003 0x98670882610ee9 0x1e9a6aacd670f29 0x9a43bb4d67831e)))))) (q (q (q (q (q (w 0xffc4db4d9b903a 0x304660887a69b3f 0x962227c44f102d 0x29945a94dab8436) (w 0x1abe35788c305ea 0x36be3cb818f0f5d 0xd1258ac4df1629 0x20c5dd4c5b98b6)) (q (w 0x28da6dac79f0eda 0x232449e4dcb8ec6 0x34b26f4c15b0d0e 0x314412b4df78536) (w 0x11a6234853698a3 0x318a700c27b0675 0x54426c8c99118a 0x380e0a88c62918b))) (q (q (w 0x32269ac0951a69 0x229a0bac0cd02ea 0xfc460e4e0789ae 0xbfc10589589c13) (w 0x3f40d9813c92b3 0x383621c85ea9c17 0x1f9a6f0c1a11bc1 0x6843f64e118342)) (q (w 0x1fbc65787e69c27 0x5044ab813c9c2b 0x34be6978de092af 0x10da70bc039018d) (w 0x1ccc1774e1981b2 0x38760e5813e9c37 0x9ba5c4c0951711 0x1d7c1a2426f85a6)))) (q (q (q (w 0x17d64b185f48ebf 0x2ef2109c21305ed 0xe040a149638b3e 0x2ffc3f3437d86fa) (w 0x15944d7838e8703 0x3b407785ec977b 0xf6e1ed83a49c3f 0x34be6f081611a5d)) (q (w 0x2b62710c76309e1 0x23240b344338866 0x2b660fe829882cf 0x2fd2711c1990f19) (w 0x389612d825d03fa 0x75a706c5fd1c19 0x17b246dc8eb11b6 0x9643da4e27887a))) (q (q (w 0x38ae1bf83649c53 0xfa54fc58d153d 0xfe2e9838f03fe 0x17a211fc23f00fd) (w 0x38b631389bd131a 0x1f043b58bc50f95 0x38c62c687dc9c5f 0x15542a381f51901)) (q (w 0xba43144b2b9656 0x28a451085550c0a 0x2e4e1108b929c67 0x42a71acc3903ad) (w 0x38de09f81450586 0x1f443e4895b0f95 0x192c321883092b7 0x20ac63188069c73))))) (q (q (q (q (w 0x38f64ad87b49c77 0x256a71fcc9b0ba1 0x1914521495b82b6 0x1fbc3f387f70b1a) (w 0x1daa521c7f10f42 0x1daa720c7c114aa 0x39163e08e43810a 0x391e3218645105d)) (q (w 0x39260ce81930ecd 0x2040488b690f69 0x392e0ad84ca96d3 0x2522726c8450de6) (w 0x56c52a4e4f883e 0x101c4618d7b0ef2 0x1f1433c870b0dfe 0x1ffc43d87708cf3))) (q (q (w 0x33fc3c7487b8ff6 0x38443fd48439086 0x38464fd87c499ff 0x394640981a10fdd) (w 0x394e3f581990f1d 0x348a72ac20503ad 0x1e2a72bc39702b6 0x1e0a72cc7a1031e)) (q (w 0x5446914e5b8332 0x352c66f4d23872e 0xcfc1a084f099bf 0x21c52f850e9a97) (w 0x17ec514408787e6 0x39761478c3894bf 0x28d272fc20303ad 0x1bcc631424b8496)))) (q (q (q (w 0x14a41e18e209cc3 0x6843e24e21957e 0xfcc45e8a549cc7 0x28c61668a30917b) (w 0x392a395c3bd0e55 0x372a463c15b118e 0x292c4a44dcb8a42 0x21ec3da494994d6)) (q (w 0x21ee12f82930506 0x173a525c3bd176d 0x134466f4a199432 0x13ec3e24bb782b6) (w 0xce415881d69ccb 0x340c5db42b18512 0x3a4098433989f6 0x2ede1558131800a))) (q (q (w 0x337a19cc3390fa1 0x1b8c3e44cdf82a2 0x1e340cd848c9a07 0xd1c57c4e678ff6) (w 0x24c460e8573150a 0x1d2c3a888f70eb2 0xe5c4bc858d07e2 0x16346f38c628ea3)) (q (w 0x379e0ad82f695f3 0x19243f84e698416 0x59c3434e6b8c8a 0x19ac6fb85e89cdb) (w 0x318c39186fb0a42 0x1ed2391c15b072e 0x264461c4df78122 0x39be59c899185c6))))))) (q (q (q (q (q (q (w 0x396a71cce391069 0x336c40a4e5b8326 0x39c613d8c3899b7 0x272c3ab819b0f29) (w 0x38061708e009ce7 0x39d6189831703ae 0x35ec4124e77836a 0x27861cb89e09af7)) (q (w 0x39e651b84290dc5 0x27f60d089fd1469 0x39ee3f3819d0ee1 0x240e4818d190fe1) (w 0x230c3ce8e030f91 0x380e50b878c9a33 0x1e743e488c50f89 0x39f63e088c58f96))) (q (q (w 0x1efc68c8b631299 0x37866f087c4929b 0x13cc19f83bd0ebd 0x17b273fc52b0c36) (w 0x27d2740cab901d2 0x27d63d1843701b2 0x2dae17b825f16d5 0x395c0408d43065d)) (q (w 0x253432d86b9001a 0x1e743df87c91a32 0x13443e287c1121a 0x2934125494d89f6) (w 0x12040878ac08497 0x10a44e7835b1a33 0xce450388fb1c96 0x134427d890d129a)))) (q (q (q (w 0x18dc5548d189a87 0x35ec21485e7139e 0x219447d83f11c96 0x92c6a1852b140e) (w 0x243419c84d10f82 0x2aca554c94d09f6 0x254062827704fa 0x47408f800900da)) (q (w 0x23ec72584290902 0x37840c6835b140e 0x92c0698039001a 0x346627d8883121a) (w 0x350e07e811d027d 0x23ec72584291572 0xe468c852b140e 0x134412580d3139e))) (q (q (w 0x63448682f10672 0x13ec5548de11106 0x2aa62cd8aaa8497 0x14a41e1861b09e5) (w 0xcfc58b4aab957e 0x27d41e6887c962f 0x19a426584cd088a 0x21e41d6837511f6)) (q (w 0x56c4e58865140e 0x27d62eb84d108ca 0xe7268cc503121a 0x13400780d9079a) (w 0x21f47258a35075a 0x19a437c815b1582 0x24342b7887910ca 0x92c73284d10a06))))) (q (q (q (q (w 0x2aa61428aa8873b 0x35ee3d38a4d16a5 0x28d411a83930b31 0x1be42488a030b86) (w 0xfc43ab854f0e5a 0x1fd43f8885f10f2 0x224c6478c688b33 0x395e55f85290c6e)) (q (w 0x395c70981a10b31 0x34c00680391552 0x13b41a2836b1cca 0x33fc4418de109de) (w 0xe740c684fb121a 0xbc4268824b0ade 0x1fc2125c3390c5a 0x226a1cec6510caa))) (q (q (w 0x32202c47d080a 0x8f4276c23904ae 0x14fc160832105d2 0x26f431184fb1126) (w 0x166617886990bee 0xae40eb823d0e55 0x263c30d85e909e6 0x1a6458b85990a56)) (q (w 0x166627d85f7137a 0x2aa640987230ff5 0x156c72bc52b1125 0x1a641788599139e) (w 0xce412585f70c46 0xedc4c2874c8b33 0x2aac16081d7126e 0x17dc4de8699162e)))) (q (q (q (w 0x230c6a4474d89f6 0x1f2c72587c1130b 0x1f126a4c4290f8a 0x371c6a48e8381a6) (w 0xdfc240831f1b9e 0x16643a689cf0ac2 0x1a6431184fb080a 0xbc4268824b0bee)) (q (w 0x1c8c6fc424b8672 0xdfe554864d100a 0x1016414864b1049 0x1f3a2ccc74f0e55) (w 0x2072391c7cb0c96 0x1dfa3a6c8210c96 0x173a554c64b07ea 0x120429e85431936))) (q (q (w 0x383415d82ab01d2 0xa0c39584f30ec6 0x37c43e04d4989f6 0x37c63e287c90f3a) (w 0x17f42ff859909e5 0x35246f887b48b33 0x17b26a4c2f109f6 0x35242958ab90262)) (q (w 0x352627d8b1705e2 0x3433c859906fd 0x21ec14182610f6a 0x114c279872b0526) (w 0x92c31684d11a92 0x16662da84fb0672 0x114c7068315176d 0x16645558a4b09e6)))))) (q (q (q (q (q (w 0x2c5c19c824b05e2 0x32540eb459989f6 0x19e613083150632 0x1e743e081951189) (w 0xabc4fa487b8f8a 0x19e44fa4bb78f8a 0x13ec4858bb70f8a 0x92c2cc86798672)) (q (w 0x166619c824b0636 0xce249ec15b1279 0x56c17a49f58636 0x17dc4de88b8976f) (w 0x92e19c824b0b32 0x1f9a251c4a311a9 0x2aac525459995c6 0x128c3e24ae3962e))) (q (q (w 0x1eb2251c3390496 0x16643ab87f1035a 0x1cd450a4d499396 0x20440a8842910b2) (w 0x205c3d388151af6 0x380c3f347359206 0x272c25580130eae 0x346439a47578906)) (q (w 0x13444a68aab15c6 0x116427984830672 0x1cd612585131bc2 0x1efc481cb630661) (w 0x1d5c3db8d6f04be 0x34c286870b0d82 0x12ac3e28483121a 0x92c289873509de)))) (q (q (q (w 0x35ba39ac4d10672 0x130439a800d0506 0x116427983bd162e 0x21ec25185030496) (w 0x272a3abc4a30a06 0x18dc42187b506fe 0x24bc2e68aad0506 0x120c31684d10b6a)) (q (w 0x12ac3db84a30a06 0x1cd44e7838909de 0xdfe12587570672 0x21e44588e731ccd) (w 0x12ac1bf85031216 0x120c268875709de 0xdfe25183390496 0xce42798ae30cf1))) (q (q (w 0x140c39a824b08b2 0x1cd44fa837f0946 0x16641f8801286ff 0x4e1ce850d0a12) (w 0x56c5db8a650995 0x1bfc461870b0cd6 0x14ac52980128947 0x120c23a85e70946)) (q (w 0x13cc1e183bd095a 0x12942fb845917aa 0x134419c824b06fe 0x140e0a886ae89df) (w 0x75c295855d1849 0xc5418c84750bce 0xdfc19c85f709de 0x12a419c89cf0496))))) (q (q (q (q (w 0x1aca277c24b06fe 0xaec17b85eb18f6 0x161449b81d70416 0x5442fb88990ac6) (w 0xd2c2a883788a13 0x9b409786cd07da 0x20544e3832f065a 0x5ac07b80f90a12)) (q (w 0x69435786b90cfe 0x1e9c40887eb02a2 0x129424187fb0f1e 0x17aa07bc4ad0bee) (w 0x24dc0eb82bb08ea 0x4be2fb88990ac6 0x3dc09784a30025 0x4e25685f70906))) (q (q (w 0x392a07bc5030f39 0x1a1c07c88fb086e 0x130c1f5816b00d2 0x194440087ad0f2a) (w 0xabc0ad850d0a16 0x175c07b867f0dfe 0x315c3d6406985e2 0xbdc32880810d66)) (q (w 0x82c2868ad304b6 0x56c25182e304f6 0x1ed40eb8585055e 0xc6418a87c500d2) (w 0x120c23280130de2 0xedc25685f7094a 0x13cc1d583bd0786 0xce42778aab08b2)))) (q (q (q (w 0x92c1bf84a509a2 0x92c1bf84a9139e 0x5343ce40138672 0x20d432787f680d3) (w 0x5346ae40f791fa 0x4be72d8e5881f3 0x1e720d2c4fb09e9 0x1ef2125c7bf0326)) (q (w 0x391c71c426d8026 0x1e8c0c7878c8673 0x1ecc4f4882a86f3 0x2eec3ce437f900e) (w 0x1e7c6868db48947 0x2a5c3d144c38fca 0xe5c54b87aa89df 0x1f2a281c4c909de))) (q (q (w 0x13845a1450996c2 0x1914317450b904a 0x1e722a8c3b11002 0x13a462d412d825a) (w 0xe5c043459989ca 0x116453584c0810f 0xfcc51f46799a96 0x1cd60e88b048d5f)) (q (w 0x1f043b58cb90d5d 0x7945c247578f8a 0x2421e85ea90f7 0x7845d7805b05f6) (w 0x1d5e466875691fb 0x1f9c3f780870edd 0x24be7308186810f 0x8aa4a6c88512a1)))))))))) (q (q (q (q (q (q (w 0x18424e3c06d00e6 0x23343e287cf09a2 0x1f443df81a50b32 0x13c41de867893eb) (w 0x27d44a48459095a 0x1f1233cc1a50b32 0x69433c89fb0b32 0x352c52584f08b33)) (q (w 0x1664295876309f6 0x277c2b18c208cf3 0x13ec27883bd175a 0x1d8c0d2867904da) (w 0x9b22ccc5990a56 0x6942cc8679860a 0x1d2c3078a848b33 0x1c943ac88b10e5a))) (q (q (w 0x2782307c3f10b1a 0x13ec3ec860f1b96 0x1f7c3f1866d0852 0x13443ea87dd0fca) (w 0x220c3ab460f81ee 0x9f443d88fc8cdb 0xc344d081d70cda 0x183e30784d10612)) (q (w 0x1f243e583971749 0x2d8c45987ca8cdb 0x1f043e287bf01a6 0x183c26887b5001a) (w 0x4c0d2859909f6 0x1f7c3a887d88c1f 0x1c963ea87dd0fca 0x20544f0894712f1)))) (q (q (q (w 0x9723abc8191026 0x152400f855d17ea 0x23f61af81e50902 0x11fc11080f30011) (w 0x18a42a485e11806 0x75c0f0855d137a 0x23f40b8817b061a 0x26f45b9417b951e)) (q (w 0x361a0bdc17b0bbe 0x2a3c61088fd83c2 0x1c940bd847508ee 0x152a0bdc4d109f6) (w 0x75a4a3c35f03ca 0x5ec5d6830d18ce 0x166400984d10e4a 0x5ee0d2860f09f6))) (q (q (w 0x1ed413383f10cb1 0x1f943e987df0fb2 0x206232cc7d50fba 0x2564043472599b6) (w 0x24fc0698769179a 0x80c3ab895105fe 0x18a43e085e11a2e 0x1574466800d137a)) (q (w 0x4c29086590f6a 0x23dc67e494989a2 0x32c4453882a92a3 0xbfc2f5820b0bde) (w 0x25e628686ff0eb2 0x15242f081f70c49 0x11d423b80d312f2 0x120c25687c10eae))))) (q (q (q (q (w 0x5dc0b888cd1292 0xc3418481d70aba 0x69427d85210cb2 0x183c26880130b32) (w 0x23bc043417182f6 0xb9c0a340878a1e 0x1d5e460894c82ef 0x19645d681b11841)) (q (w 0x5ec0b884d109f6 0x16640d280130c1e 0x5ee18287bc82e3 0x5c60b886790349) (w 0x1f02307c19f0d5d 0x166419c84d11a06 0x14ac3b18a370852 0x2f8c3fb465982e2))) (q (q (w 0x80412b46af9cd6 0x75c601862911c6 0x1d2c3ac85770416 0x1f2c2c6862f061a) (w 0x1f242958bad072e 0x381a466c98f0bde 0x179c2f787c501a6 0x233424184ad08ea)) (q (w 0x1f043578d4b0fa2 0x4c3de84fb0a56 0x6942cc81710cb2 0x2a7c38048cd89a2) (w 0x1fac0cc8d069293 0x25340698c98929b 0x1d543a986c11162 0x38b23a9c58d0c5e)))) (q (q (q (w 0x1d4c2f785e708ea 0x1f443e487cb0f0e 0x1f0446687b5001a 0x14ac27d865909a2) (w 0xc142cc86af02e2 0x5c60d280130f7a 0x16661e183b711e5 0x2eac04a8e4f0ba5)) (q (w 0x95c12c81df0012 0x19664b181d704fe 0x220c2a78a8b188d 0x1f041f88c991c26) (w 0x1cb443c88b10f8a 0x3262357c0f710be 0x1fd440b87538342 0x22c43e586af100a))) (q (q (w 0x196418280f710f2 0x117c2f582a50552 0x38842cc84f108a6 0x694268822309f6) (w 0x285a07bc26d02e2 0x1efc3e2878716de 0x1d4c3e24659801a 0x1962357c7c10f96)) (q (w 0x3de27d80f709a2 0x3da32ccbcd049d 0x3de0d2826d060a 0x20623a9c091049d) (w 0x3082466cab51b72 0x114c22f8a8f137a 0x25362cc84f115be 0x117c54789bd19cd)))))) (q (q (q (w 0x4cc2e6496388a6 0xf0c1db85a5077a 0xa52099c96309e2 0x16941e18a8f1ba2) (w 0x1d1456f87b708ea 0x6944a6800d0266 0x3dc27d87bd1a96 0x263a099c01302e2)) (q (w 0x352c2788adf08be 0x22cc4c58b36852b 0x1f2c3e281a104ce 0x8ca22fc7c10f7e) (w 0x44c0f78597039e 0x1b544598091059e 0x99c3c381d710ba 0x1f443e58a8f01a6))) (q (q (w 0x117c3e084750f8a 0x343da820b0f7e 0xedc2cc85a50b0a 0x1ef409982950786) (w 0x388407b801309a2 0x69433c84fb02e2 0x3de0cf8cf48027 0x2212099c091125d)) (q (w 0x6b4432417180b6 0x221470641a587e2 0x96443d84f30442 0x1dac3da82850e56) (w 0x196c30780810122 0xe5c3e2879d09a2 0x39f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140056527769685803014),(6,15033811097),(9,1135040711592960206),(12,900812294585450633),(23,1288131758478589966),(31,4888635183947949998675866315522182),(45,96768768655499),(51,703177749083817277195007696902),(52,1277979),(67,318538526953469072707086126898563107905568),(70,127008761127081),(73,23575750664013640577925126),(81,113261375783055),(82,14362542231),(85,12483526683),(90,1121528813870317752),(92,106115422691473),(95,1135020365459496992),(105,105563317608481),(111,534854176828936409132123234440),(122,1841985993033531402),(123,544988887400448017),(124,3948017606372419149841),(141,3172948079714691530758),(145,37781330205425513064038426),(146,4612122911576070422560),(149,5517293305408403032455648127361038),(150,47152829894467138728755214),(151,105563586494497),(152,569517707998579937309007175827),(153,3948017606373425807386),(155,1135030265225281568),(156,1360178899841269774),(167,1121528814205796553),(169,213858971246598),(171,2176950012070290743302),(178,12483526811),(179,1878134643665674299),(184,73449143430113391803678854),(186,7674638254518985408648),(187,75263602025646816876462216),(189,12953296954),(209,1099011915513651410),(210,38689795628728538641211421),(211,702645114417979425),(212,11806492703663765823505),(213,544988887132012576),(215,1094503917571096749),(216,1121523315976626345),(220,869295894494945425),(231,2821375062122450143893727653029842927833931855),(237,31131758528153741401669642),(238,128655343083563),(248,5111773884190569820362239156502682),(265,1414189110826057739),(266,32038452888361113923944458),(270,576514084456103961),(281,1771099123350495248398),(283,73450951463264431780536494),(287,918831641232777354),(293,12886179873),(294,3288653839),(304,123155772473377),(305,1121528812863299737),(310,1094496219915993274),(311,96718788480624495413166097),(337,4206091864026900660242),(343,85772108308513),(344,616567590699964492784394895521),(346,1121529912375025817),(347,114859759342597481028821024),(362,1441218407722131481),(364,1085496716571312273),(365,9335137998015349399721),(374,136352328261784),(375,96718788228417968880746513),(412,138555110064257),(414,36271058496239748084465688),(426,846849518089030855946956030024),(427,1121523315976560841),(428,7674777890850203615367),(435,69520909405732027682111622),(441,8855473044873370263623),(444,927827295346475041),(446,7416487435122425118868),(447,104581381609634146198454364),(448,8486466157489234174016),(453,8006792252681929171110),(461,190222692925451),(462,131954281291873),(463,1085496716705767594),(470,576514083785015322),(472,8855491110951476633678),(476,129207784546474),(493,941364485930737802),(507,2596455474971368998528150712025120),(512,132505379938511),(513,116562259992721),(514,1117024664687747178),(515,3547423),(521,3948017606372419149838),(527,1008923428546789520),(529,1080987069898670224),(530,130303873360038),(537,34759827421229969580310534),(538,508965587066789905),(539,34457559077345613054541842),(549,10470252679),(550,4722929496602325114972),(551,623996741465626865880520867872),(557,76171514199765411257778348),(558,455616342022563348727372857480),(564,108202698242201286385262615),(582,7140022271288023457899419850735648),(589,37783101309056310873284640),(590,123709622509772),(593,157240632016910),(597,119311441690777),(609,623978000606476453233373339680),(624,131951865233435),(630,1008903085165428889),(631,12766074726300544286798),(634,138553499295900),(635,12987016787981636993041),(636,138553297805468),(641,104580717400719213216890962),(644,131957099831405),(645,4868357707967505615151549422739470),(659,4206317070399232901192),(680,940906974040069923420387377230),(681,7627077366491404415415201427030088),(693,9150670557827942711496),(698,13356005721448725102634),(700,4722884455657577725994),(702,130305752514731),(707,1139547611231772898),(711,279807396055062014498382626822),(713,14020102025498824892461),(728,9298244509318174605513),(734,13577348635934797389872),(746,8892393620597372297385),(749,1878064824006098994),(754,1121529913650340019),(762,9335137998015013798062),(768,9335174032310597722319),(771,9335169527061367455956),(775,4722803382616337235985),(776,38690238458675448378826784),(780,8590417962),(781,1139544311555875029),(800,3473536),(811,213856219643910),(812,11142761241211866308650),(813,481938491744428046),(814,1135030261869674529),(815,213308745809960),(816,222652312666118),(817,224851335921670),(818,224853617901608),(819,3023169),(820,3514655),(821,3547451),(822,72544182690001794220949518),(823,9150422813660022513722),(824,2269453),(825,9298276039463032750258),(827,3481873),(829,1121523864993988761),(830,9335119933581074186256),(832,3416349),(833,837748699420811279),(834,3383583),(838,70370891874318),(839,2351232),(840,1139544862318362829),(841,2361439975203838165016),(842,3539072),(843,3187043),(844,1139547611231617208),(845,8560329705971848167591),(846,1445681871819456526),(847,3947868970543292301326),(848,3481903),(850,3547439),(851,136355079839911),(854,1099011914909589718),(855,12987588814961220747329),(856,8633913992245169733770),(858,1711498159119638620),(859,1090000867430719627),(862,4722803382616873984032),(864,3547457),(865,3187015),(866,12953387165),(867,3285347),(868,1058448728514674830),(869,12483518599),(870,224306009833544),(871,3285353),(872,30830486416546749686562822),(873,4722803380417313587217),(875,3023183),(876,1562793056464879630),(878,3481935),(879,3514703),(881,576519582350196815),(882,2892119),(883,3449175),(885,3514711),(887,9187564032779745624237),(888,139104932995265),(889,2842911),(892,3514715),(894,68725987016736),(897,36574286156395326617550880),(899,1040455772025503878),(900,68725986951200),(902,1544791853705740358),(903,4722758341122505392198),(906,3449191),(907,3481959),(910,12322906983028797079631),(911,3023211),(912,3416427),(913,16644964481),(914,9298240005718076661856),(916,76473524293741835720483018),(917,132505983885488),(919,13651153631026661179442),(920,299615645646426766220542205984),(921,2629760),(922,9298244509318174343337),(924,3416435),(925,3449203),(926,9298275989428407902297),(927,563012083009585200),(929,299615645461932312132019552281),(931,190767415115790),(932,927843781712404495),(934,1117024664419311718),(935,132504104632497),(936,69820078277728850502451279),(937,1360130521396797482),(939,73450877460084016800678022),(940,3383659),(941,576529479565672540),(942,3440768),(943,76473708761179823500034248),(944,4722884453457547944015),(945,133605831188693),(948,1080969473349263407),(953,7140032177226189380179675566579744),(988,1080959577744744497),(989,65288156192370657376403591),(1043,8117504253868195029132),(1051,1360113478899417105),(1052,2629919),(1053,9150621011629736509529),(1054,69518842983037269615321177),(1055,70373106647072),(1056,1292603466161979424),(1057,123155504037921),(1058,157234122457110),(1059,86447346525242053827764246),(1060,83571004678233),(1061,4722659247634904170513),(1062,3449209),(1063,9150593986187708997784),(1064,73450914556265487358607560),(1065,3383599),(1066,36574286124865180886564896),(1067,1585320401054597185),(1068,544999334170386520),(1069,1121502421430018193),(1071,3383424),(1072,73450914529229594131062918),(1073,576527280542253112),(1074,576514084792041504),(1075,2891904),(1076,576514084523606048),(1077,2892091),(1078,9150666051479267770566),(1079,119311240405195),(1080,1058448728581857422),(1081,576522881690370096),(1082,11806425149669892284448),(1083,1080949679992873053),(1084,3506304),(1085,1040428282691068039),(1086,157234122457102),(1087,1288082824104468494),(1088,138544975380512),(1089,123158188392481),(1090,1094477525801844870),(1091,109962371203209),(1092,72846340956976084891861126),(1093,1085497268139057325),(1094,1062978716488294539),(1095,1085496714558021771),(1096,166578159304718),(1097,1099011914909302969),(1098,544988887400325145),(1099,725165861937872960),(1100,1139543212648366288),(1101,1139547611231568050),(1102,1139543212648317130),(1103,75263491412736369298186390),(1104,86319984803898),(1105,106115288629401),(1106,9187491964736656015496),(1107,38690238436157450242162720),(1108,1121530463808848073),(1109,8855274904080005603375),(1110,86447494189286429072678944),(1111,940910601039015841513018720334),(1112,3514721),(1114,68723839205408),(1115,24181431311148993462222862),(1116,16980123816),(1117,62266542601580736218923030),(1118,38689205310393031818690577),(1119,3121473),(1120,102814874558598),(1121,3383643),(1122,72544183261996330292568096),(1123,50583038287914),(1124,3416379),(1125,265735469504053262),(1126,138554573062273),(1127,3121499),(1128,76169447916704787734986908),(1129,4243147501553120968726),(1130,139103322218696),(1131,2810143),(1132,3247018808625516986390),(1133,7121253956603356496011),(1134,136354475982937),(1135,3416445),(1136,1121530462063755417),(1137,9187573042176412975271),(1138,1139547611231699122),(1139,1843278),(1140,4722875442959758254112),(1141,106114953126063),(1142,213310893555784),(1143,1589841041568432160),(1144,1058448728581857446),(1145,1062978718233223343),(1146,1094504467595583658),(1147,3383631),(1148,2892111),(1149,3416411),(1150,1121523314097250473),(1151,9298280537558256320614),(1152,1139547611231748312),(1153,96723215838848410381058080),(1154,2744607),(1155,1292577078822617102),(1156,138555109933185),(1157,136355549806721),(1158,136354475802753),(1159,1085494517078286505),(1160,16644833409),(1161,138550948364315),(1162,133605831123122),(1163,15033958529),(1164,3099395317539115450374),(1165,128105185681580),(1166,1089997560506671187),(1167,1089976668779077696),(1168,116560246309013),(1169,123155772080155),(1170,842269899086766219),(1171,166578159271950),(1172,9150670557827942449320),(1173,1035913683047768091),(1174,70370891841550),(1175,3948017606372419125262),(1176,3481969),(1177,2951834876848168452110),(1178,138553498763357),(1179,15772237997),(1180,1135039063399211180),(1181,1080987070167130256),(1182,172630506692655),(1183,6494024117452704669832),(1184,9298244509318241452204),(1185,76171219020309195453202601),(1186,126456253759655),(1187,1040455773166362759),(1188,106692426510487626992935004),(1189,98967926169768),(1191,38688024570140883528450074),(1192,1860115302789545998),(1193,3099395317538511470598),(1194,4169319983513975603217),(1195,455612715245090992391564951686),(1196,3793251349085214679062460162637838),(1197,9298240005709217882159),(1198,129207784136843),(1199,129207784038539),(1200,113643749955255696299327544),(1201,616567589962094740832135897240),(1202,1139544862318485724),(1203,3481963),(1204,139104060407989),(1205,8892375575410322546830),(1206,11745468558),(1207,96218677321870),(1208,12483715218),(1209,788222854663643278),(1210,7416487435123968778406),(1211,1080943079768596527),(1213,12618117945200002408470),(1214,8855301946026721869968),(1215,1085497267669557424),(1216,136904298930380),(1217,1089973925570625682),(1218,12802549347244810297376),(1219,9298280542513307254996),(1220,102264245280784),(1222,864792845294567576),(1223,9187577558973267247304),(1224,1121515067424448672),(1225,1914089222441615402),(1226,76473524289237686672859340),(1227,9335151511563212128460),(1228,138554573168849),(1229,106115020226720),(1230,34155733468823776722804768),(1231,138555110105300),(1233,101716906614956),(1234,995412079573213371),(1235,132506252378321),(1236,123709286916241),(1237,106115221528736),(1238,1139543212648243404),(1239,954875282531164297),(1240,136353804386393),(1241,977398780709625990),(1242,3579082729848245190688),(1243,1134986277444886544),(1244,792729753094414482),(1245,1121530462063894697),(1246,136905573990569),(1247,11678121999),(1248,1135043461982658740),(1249,1288077324331466777),(1250,414371851607998486),(1251,8633859946850014077069),(1252,563016481593032760),(1253,576514084792107040),(1254,70374918864922),(1255,139103053611165),(1256,68725986967626),(1257,3099408829990284967942),(1258,127007620407462),(1259,265735469906739214),(1260,139104597278893),(1261,15906275496),(1262,1441220604597829664),(1264,13356005721448725102671),(1265,1121528813870252208),(1266,3210107309380807507974),(1267,123709622419609),(1268,1558304301116940317),(1269,3948044635120364806186),(1270,8523206506205483950226),(1271,8892375597952793968813),(1272,38689205292379183065022478),(1273,224855966539786),(1275,85772108693537),(1276,515043509127709532471063355532),(1278,38689205310397982439907387),(1279,38689205310397982976507930),(1280,316946806159501592969874030624),(1281,13577312604388730871887),(1282,12987052816778052313120),(1283,3408000),(1284,4722929486155286315037),(1285,15090724729618744590346),(1286,1855553423610380396),(1287,9187577559523492823249),(1288,1067482319471329453),(1289,6862999541770848927915),(1290,70372704010266),(1292,8892393599154747941024),(1293,111225344855148633803726895),(1294,38689205310393584393125914),(1295,13208413754460270772294),(1296,1121523315976634537),(1297,1049437680969285774),(1298,8560329705974331457736),(1299,1121530463943221474),(1300,1121530463808970968),(1301,1139547611231781084),(1302,76473745663680668939780273),(1303,9187577558973266985127),(1304,114857140314786375599358009),(1305,4462655053787590042416666524139660),(1306,190221686227003),(1307,9298276039463033012434),(1308,61147003124512628533347499552801423432),(1309,13356370509719402930223),(1310,1121528814004240556),(1312,1062978719843991756),(1313,623994323983012609882535231547),(1314,1139544312227045589),(1315,1085473625149415592),(1316,132503232192657),(1318,2842752),(1319,98417969029258),(1320,98416425255046),(1321,1121528814205984976),(1322,1288072926284955665),(1323,2951834874649145196561),(1324,1558314197728223261),(1325,1099011914909532372),(1326,76171477315273469722001586),(1327,9187573055923462799541),(1328,1855553419583291424),(1329,126039482614156025110691866),(1331,4169319985712998858769),(1332,157236001480729),(1334,864788446912512144),(1335,576508583206928409),(1336,9187573055923462873301),(1337,70370891874326),(1338,1058470170803527819),(1339,136902151184556),(1340,70373106712608),(1341,7464753749122787689680940827271182),(1342,26297235985448174767718406),(1343,3210111814629904146459),(1344,1666466567536140370),(1345,9335137998015013961932),(1346,111225787599529900205940815),(1347,106114751635601),(1348,34156102444242595698040864),(1350,563012083009781840),(1351,1121529911972421813),(1352,12416549032),(1353,9335174027361386070216),(1354,75264524642109967228846280),(1355,190223900885021),(1356,12081045672),(1357,9335169527061367455961),(1358,73449143430113391803678865),(1360,114852675792886373922201692),(1361,1085494518957662409),(1362,1842015679511912458),(1363,1121523315976626377),(1364,9150233649832362909775),(1365,5132051339615880619121600372523164),(1367,1094504467595583690),(1368,1139544311555596466),(1369,139099765014685),(1370,138554572284001),(1371,1504313881341321230),(1372,1094498968359354514),(1373,127008761258150),(1374,25390357139784014084825094),(1375,8966180598543021744334),(1376,70372703862806),(1377,1085495067505270953),(1378,15200693613226860347424),(1379,118207768879242),(1380,136905573728345),(1381,76473745663681218024734920),(1382,76171182131347189529133243),(1383,139100771745960),(1384,16980074664),(1385,76473745663680668939780263),(1386,1121528812326486185),(1387,133055068405939),(1388,8855301948225745158288),(1389,1085496717980852429),(1390,132505379938449),(1391,136903762043084),(1392,8966086009753687195827),(1393,344406966321081349235943626169716429136028),(1394,136903761952921),(1395,1121502421899804825),(1396,9298280542513307295960),(1397,9298280542513911234761),(1398,8892389116998885998797),(1399,136901614207129),(1400,1139541013624946888),(1401,1121523865061171353),(1402,1135044011537080521),(1403,576524531696156754),(1404,316950433269073898224440959002),(1405,1121523865061040297),(1406,1139547611365474472),(1407,623997044361407791259610415304),(1408,9335137998015416770772),(1409,132506721845329),(1411,128104850071694),(1412,16443080872),(1413,9187582049376271794336),(1414,1121515068766748853),(1415,435805674616520401644369838214),(1416,76473708765686172778922184),(1417,67706967170390784600113296),(1418,1711436585998639133),(1419,123160135016604),(1420,1612398074985767010),(1421,1121531013698519208),(1422,1121529913046376658),(1423,1121529913046393045),(1424,1117015867454570701),(1425,1085497268072095913),(1426,1094477525197996179),(1427,1099011913835520147),(1428,8892123369431062618246),(1429,76171514199766513923932334),(1430,9150666051479267909830),(1431,134702590951592),(1432,9335169527061703000269),(1433,128103306305670),(1434,1121523315305160857),(1435,34155991763780352463994912),(1436,106114953052317),(1437,1540294300385599510),(1438,1540294300385599558),(1439,1139544861915709645),(1440,2974031),(1442,130302598029450),(1443,70372703944730),(1444,9187523502581115920545),(1445,1121523865061171369),(1446,106115422847144),(1447,76171514204269013099806900),(1448,106114953126033),(1449,1558296054108479517),(1450,136902151200953),(1451,74962367014719950362837190),(1452,134155586912370),(1453,96768164479022),(1454,12550152285),(1455,134154512908402),(1457,136349642924089),(1458,1058448728716075162),(1459,1094503917571096746),(1460,869285997279043599),(1461,11585343440663269818383),(1462,1058448728581586990),(1464,1523739),(1465,12550733981),(1466,11806479223652350337056),(1467,27179311110),(1468,123709890822301),(1469,11806492703664101392409),(1470,1819489987075645487),(1471,114910240563337),(1472,38689205292380284388638749),(1473,176482085502990),(1475,138554573168781),(1476,1085463728873414795),(1477,4543735175809403536546901261418632),(1478,1085463729074946190),(1479,8892141387679607881870),(1480,119311374639250),(1481,8486344543253510054022),(1482,124259378307186),(1483,1040430481714544807),(1484,32039412254177976394047494),(1485,9187564045425740357849),(1486,1085463728604979342),(1487,1044962122311000233),(1488,114912791191690),(1489,1058470171071824010),(1490,34155733468823776722681870),(1491,10201341985),(1492,4722929486155219427360),(1495,1040428282691272873),(1496,12953542824),(1497,12987070839973862440977),(1498,132506990543021),(1499,21072666674),(1500,544755278406032920444406988938),(1501,157232310493198),(1502,4888595568657767060404891605606545),(1503,117657878806671),(1504,1135012671227568284),(1505,8523413693780588871814),(1506,13577312602188029632529),(1507,1441257442465218592),(1508,138554573168844),(1509,127008760782983),(1510,113259361722383),(1511,105560699969583),(1512,4665484109443757495728421985124487),(1513,1121528813467541680),(1515,576504186167099414),(1516,576496489585623057),(1517,1121530463204548777),(1518,1085496717980590253),(1519,571996610354788230786503475374),(1520,131945757810735),(1522,129207784284330),(1523,13577366650333306880080),(1524,12322934001327489499150),(1525,827016490278240978391219650574),(1526,1135039063265132714),(1527,927847080649941007),(1528,129756332163184),(1529,106115422912680),(1531,102816283992218),(1532,1116998273120755879),(1533,8523413693231168536710),(1534,1094503917571063974),(1535,8486466149785069477952),(1536,1094503917638443174),(1537,101716571013289),(1538,121510397894802),(1539,9335169526511208620205),(1540,1139539913509134509),(1541,1139539913509036205),(1542,1080977169931051089),(1543,138548934877277),(1544,9150593952648576835612),(1545,1085495068646342832),(1546,1008908581582118970),(1547,10469777501),(1548,6510092344),(1549,1139543212648366256),(1550,1504261104783188038),(1551,1504261104783187982),(1552,102816418168989),(1553,16912228445),(1554,1121530463204679852),(1555,8929066403773197533330),(1556,101716906614955),(1557,113256610586695),(1558,435806883542358030672054009992),(1559,8670987641421523443850),(1560,869293695874416782),(1561,124258908258418),(1562,1058470170803527855),(1563,15033409629),(1564,1121502421899878560),(1565,102816350888050),(1566,623994626140594960057253593254),(1567,12953542780),(1568,123709286932626),(1569,1040455770549117063),(1570,792729753027223687),(1571,6899893028269067485329),(1572,788210208870621318),(1573,96768768532615),(1574,130304208887976),(1575,106390195001530327400833056),(1576,8633913992795529773222),(1577,1053944579802652841),(1578,797233352721899662),(1580,1950129011758071840),(1582,1139543212648267957),(1583,1121528814205984944),(1584,9335151512112900833489),(1585,1558304301116940314),(1586,1121528812594897041),(1588,1099011914909302964),(1589,111612913737874),(1590,106115221553185),(1591,1117024664621293736),(1592,1080981022584717456),(1593,1135035757279961163),(1594,134702188167317),(1595,15200693639618629533776),(1596,9187564022332774514857),(1598,65289927187896921448718471),(1599,1085491219280551951),(1600,9298280541963685331113),(1601,8634098642579275219111),(1602,208915598835809),(1603,113257281757265),(1604,131955220553809),(1605,576514083986317326),(1606,9187582063122851659957),(1607,65288783476248604570755208),(1608,13824811023),(1609,66498483964537087903039633),(1610,106114214731921),(1611,1441220604597764128),(1612,12987016787981905813536),(1613,8744810635517526139046),(1614,13208337187767973437478),(1615,9298194954321929101383),(1616,792729752087707787),(1617,9150666051479267508390),(1618,8707921672960638042284),(1619,136904768422069),(1620,8265069165717538734161),(1621,9298240006267967209642),(1622,9150639029324163661929),(1623,1558304300445851674),(1624,1630361895557521450),(1625,85772310077578),(1626,12322861933837510909966),(1627,1860045476150763549),(1628,15704121419),(1629,702640713217318928),(1630,62871780364736984255660168),(1631,8560262142083443261511),(1632,8892389116999019921579),(1633,1666395641519816791),(1634,8929151952371149840465),(1635,1116978477884440669),(1636,136355683213429),(1637,7453326875124634099821),(1638,113643749955257346237980728),(1639,8634121186418619629703),(1640,136903225057464),(1641,842270998598623371),(1642,96218878623883),(1643,8670987630975357599883),(1644,9298240006267967250602),(1645,8855491120847081283680),(1646,68727597850716),(1647,8965694149300796743709),(1648,8671010152272834715817),(1649,1013416031379914905),(1650,1013416030842986649),(1652,70372703862798),(1653,576504186972405777),(1654,139101174399144),(1655,70727916097346673060347918),(1656,1139547611231748280),(1657,1008919573410086987),(1659,102265050841115),(1660,963872585039691799),(1661,14362542103),(1662,1504330932227276814),(1663,1008919579114192929),(1664,1135039612953886896),(1666,12322888959833657655343),(1667,11806492730053185888288),(1668,10551929455767185498137),(1669,1121523315305357481),(1671,4722659243235851083790),(1672,15680196381248863199246),(1673,100953940049923780578500622),(1674,11142887295272188502030),(1675,8855301948225745174700),(1677,102266662445195),(1678,4868293345967603203088656224075916),(1679,12322888959833724805134),(1680,4612194984014454849553),(1681,3948017606374231195677),(1682,792729753027199111),(1683,594281947880267333963476230187),(1684,98967926202513),(1685,235849203843086),(1686,1414189110826254383),(1687,7084391982655930638369),(1688,76473598089726430331855014),(1689,37480722275694266527842348),(1690,1058442681200550027),(1691,8523413693231168536719),(1692,1121530463808970936),(1693,1121530462734844057),(1694,9187573052624927580329),(1695,10552627567043258761263),(1696,1094498968627724434),(1697,65289927079803932852248712),(1698,9187573055923462873297),(1699,579425760714622238660811366566),(1700,594273485620945041575669104728),(1702,1121529912375124149),(1703,66498779112442267255906444),(1704,9335137998015349260457),(1705,8523413689380864647334),(1706,1080949682677350433),(1707,534854781291756142804694270086),(1708,1013430876397371481),(1709,1085497268139008167),(1711,128108541042831),(1712,1558298802887548957),(1713,1121523864255791257),(1714,626470506330012834728263368848),(1715,1008892084880678937),(1716,8302025743848803926161),(1717,626472924550591456755938697361),(1718,576504185160417297),(1720,213862125977699),(1721,1288061930967343126),(1722,1139543212648169648),(1723,1121530462734917785),(1724,126039482614156025110732859),(1726,9150639005139001606187),(1727,1761358),(1728,1288072928097067040),(1729,1085495617529675945),(1730,1135043453593067613),(1732,842271545871089778),(1733,1008923976020402319),(1734,76169411027718040785748122),(1735,932341891634348167),(1736,176473763954702),(1737,1121524412400894064),(1738,119305401016352),(1739,11806564795893561024544),(1740,100949475365900790123339790),(1741,8855473062466562695215),(1742,1094503917571121322),(1743,9297807593624872656977),(1744,11610996782),(1745,1135035756072149085),(1746,136905372786861),(1747,96218610016391),(1748,932341341542989959),(1749,1058442681200779406),(1750,702640709861343247),(1751,1089956881932107809),(1752,1558314198265159709),(1753,70370891898894),(1755,102816485367922),(1757,12987084357369814777888),(1758,5111711971772808855189187672096916),(1759,788225053955334286),(1760,842269349196734606),(1761,1288072927291637782),(1762,10551929466763308433433),(1763,1139547609419391129),(1764,9335174031210079502548),(1766,1121530462130831532),(1767,9335174031209408135340),(1769,13208337187766832341007),(1770,131947905556559),(1771,1085481872895901865),(1772,1062978719843827886),(1773,8855491099955487432747),(1774,864759302471499804),(1775,74962367014719950362878150),(1776,123158188490785),(1777,864776896872423488),(1778,1558304301452484637),(1779,21072666666),(1780,157787099717679),(1781,128105185681579),(1782,16309305525),(1783,86446830016421184703684640),(1785,16913268865),(1786,1288061931168702478),(1787,11677589519),(1789,7933050312382290796692),(1790,7626800101776696917023053826572344),(1791,7626800101776549144912080545464376),(1792,869290946692645017),(1794,73450213503411346694291590),(1796,12322934006826255638598),(1797,55616380669045303061651592),(1798,1139544310817661106),(1799,8523413681683813367961),(1800,15033958433),(1801,1035933474257379361),(1802,104580717400739001540280346),(1803,62871558931738411075223692),(1804,34457559077345613054541847),(1805,4722659247634904252433),(1806,4543794599349140874029354768793736),(1807,133605830647955),(1809,927825091357057057),(1810,6899915548466227757198),(1811,1094498968694833299),(1812,96768432914478),(1813,1049465170840576134),(1815,13577884615420161097793),(1816,8633913964753821999162),(1817,616566985868164852638690050200),(1818,9187347842403298279584),(1819,534854175943384603354314457224),(1821,104581381609634144050708506),(1822,76171182126814995082076186),(1823,72846414644858892733243558),(1824,1288142752789561370),(1825,9664323599),(1826,13825605647),(1828,85771571175457),(1829,190221686292539),(1830,414376249654509590),(1832,1053965470992777249),(1833,1008911879848591393),(1834,128105521250476),(1835,9003105611338009231545),(1838,1121528811319795872),(1839,101716906573961),(1841,15032918049),(1842,1761376),(1844,21073584187),(1846,1292666692107509819),(1847,9187451432341821718685),(1848,1121502421832769696),(1850,869290946088640665),(1851,106114617417881),(1852,5111781311830288920194593298546767),(1853,927847086018904097),(1854,72544183262023823250645024),(1855,42041866005991375602286809778935750812),(1856,1094498968359354519),(1857,123158188458017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088312,get4 s2088312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2c64c8cb70dfd 0x1f243df81ad039e 0x13443e0879d0f8a 0x13ec486826d0026) (w 0x73e27d80131cfe 0x1f143df81a50f95 0x13440e787c10f3a 0x2aaa0d2c4fb121a)) (q (w 0x34d20e7c01309f6 0x23cc20f83a5050a 0x31214ac59b0ad6 0x81c1d2805700ba) (w 0x3460d85850392 0xa5452481d705f6 0x107c185830f1c1a 0x166c571856b09e6))) (q (q (w 0x2db214ac013162e 0x2cdc040809104be 0x1f2c1f8854f1916 0x1f3c3ce87c50f8e) (w 0x9b426887c1052a 0x13ec48681a5039e 0x205a0d2c4fb1bc2 0xc4413641cf8342)) (q (w 0x1daa0d2c013034a 0xf5214ac7cb12aa 0xc1c0d242cf8122 0x183a0d2c01304da) (w 0x1f243b583c3872e 0x117e0fe8a2c883f 0x204c40a84350ee9 0x11644b144f18f4e)))) (q (q (q (w 0x69c60680868b33 0x33c2043c769073a 0x69e0eb85630baa 0x1f04067808709e1) (w 0x15746788d170406 0x14ac47e81c90f6a 0x26f423a84770bce 0xef41e281d7034e)) (q (w 0x13cc31e830b061e 0x13ec2fb84d10b32 0x69e4de8ace810f 0x9b404384ad1b8e) (w 0x21e00981a50bee 0x26f41cec4751135 0xedc2c281d705f6 0x13cc31e830b061e))) (q (q (w 0x69a1dec4fb0bee 0xef42298459151e 0x6942fb826d010e 0x4c13683070026) (w 0x4e009826d0622 0x21e1cb86d90991 0x6963248a4d14b1 0x1ed20d3c6f30999)) (q (w 0x840f5426d9c4a 0xf162b18b4a877b 0xf1216ec2dd1619 0x74c2b182e3169e) (w 0x7f44c644538de2 0x155469c85d3184a 0x11662d5859d0a56 0x13ce3df86490fa1))))) (q (q (q (q (w 0x11c22ccc4b51596 0x1542c244718dd6 0xac00483a30792 0xa9c0f480a3014a) (w 0xa0c144804503ae 0x13f41b085990526 0x294c2e6852b0ac6 0x269c4c084590ba2)) (q (w 0x12d425285eb0bce 0x65c6e240458972 0xf5c1a787910eee 0x82c3e085850722) (w 0x1a9420386dd049e 0x2f3423786ed0dd2 0xa0c3da8cfb0f86 0x12e425284830526))) (q (q (w 0x19243f4405584be 0x1c3423642a7901e 0x166664f882308b3 0x19241c084590fd9) (w 0x174402a82a70b32 0x2e6c27e859d0a9a 0x148425284830a56 0x13ca02ac981134e)) (q (w 0x294c2aa85ab184a 0x2b2c4d3898100aa 0x296c0228429096a 0xa3c2794045894a) (w 0x304c2e685ab03ae 0x12d456589a71302 0x116022861d0bf6 0x2d2202ac9a70a3d)))) (q (q (q (w 0x1742153cbd30ac2 0xa9c1a2859d0562 0x1561e28055134e 0x296a153c2890ddd) (w 0x297c0eb42b19636 0x13ec15382b10a56 0x11402a83c5134e 0x17dc4548aca80ab)) (q (w 0x18a42fd89a2854f 0x53c2b082410c46 0x310455c445997a6 0x15415384f28b33) (w 0xb046e74045808a 0x13ca02aca2b0b52 0x189c28f8055066a 0x15602284af0bf2))) (q (q (w 0xa9e34388fb099d 0x10a4261884502b6 0x223408387b508c6 0x16141c883a5000e) (w 0x31a44fb82390a56 0x75c67d8303062e 0x35dc20d84fd0686 0x13ec4de8a7105ba)) (q (w 0x283c51586230b96 0x11425785f900aa 0x1545078a2b09e6 0x1f3402284af0bf2) (w 0x1562fc89bc808b 0x116216ec24103ad 0x139c4d388d51302 0x2ce427c433589c6)))))) (q (q (q (q (q (w 0x158431185fb078a 0x1f34022833509e6 0x167c28a85d088b3 0xa2453887630a56) (w 0x13cc1e28d4d03ae 0xd1402287cd066a 0xf140eb82890e56 0xcd42798d4d08b2)) (q (w 0x1e7a19ac7cd008a 0xf163ea87dd0826 0x11602285130669 0x96a19ac9050311) (w 0x104e0f5805b0142 0x116620785c51481 0x13e612b8d5f04b1 0x13ba2d2c52d08b1))) (q (q (w 0x13be3fc8807085e 0xf4c1cb8d131011 0x6144228cf68bab 0x28a454085448cf3) (w 0x2cec2398483068e 0x1a1c34487390dce 0x11942aa8cfb0cf2 0x10bc0c681bd0386)) (q (w 0x2a5c3d446d5808a 0x11942778c9f069e 0x1b9c23984fd085e 0x19e4343868911f6) (w 0x114378842f0daa 0x119467d818d037a 0x13ec3e146d58386 0x2ec236ac6d50db3)))) (q (q (q (w 0x1b5402285d708a6 0x1ba6493824e8dab 0x347a376c6450f95 0x207c6628085066a) (w 0x1df4406882d1006 0x1bbe0428188866b 0x124e24984970d99 0x22da24bc2c505d1)) (q (w 0x34ca379c3970422 0x20e4196470d89a6 0x86c297472b90fa 0x9dc43d825717f6) (w 0x1d8e01383628e8b 0x6a60a58d910351 0xf9e1f384d50a1d 0x2ed2098c4ff0261))) (q (q (w 0x9044f1477d8b52 0x167c62f479194a6 0x200e334818a8f6f 0x147a406c0071941) (w 0xf6a40fc1c113ce 0xf8412d43db876a 0x20de13488369073 0x370242ec0a112d9)) (q (w 0x1b5c1e9489b812a 0x22ce21789cc9153 0x317c2e785a50ba1 0x24413645a589fa) (w 0x2445ad490d8102 0x2f6c2e949278102 0x2b94131494d8ac6 0x2bb42ac875e92ab))))) (q (q (q (q (w 0x1d7e19f8343081e 0x2cf24b1cd831601 0x5346ee49798dd6 0x10bc267498b82b6) (w 0x26861608626931b 0x90c06746038c06 0x14644de49a3847a 0x146457d494d929a)) (q (w 0x277e2b185cd0b9e 0x180a4f1c64f0f9d 0x18e44a681d71302 0x1efc4f182450b4e) (w 0x25a40eb494d922e 0x144c30181d692d3 0x1054549496992d2 0x25a43be8515081e))) (q (q (w 0x245c3df89e313be 0x1efc32987cb129a 0xedc1d244f389e6 0x245e13c896a876f) (w 0x241e04289070ddd 0x26f44a6c23903ad 0x2b0a4b4c6270582 0xc443ef496b8ac6)) (q (w 0x27d65b187be93c7 0x27ee3e385230f91 0x241a507c1991b89 0x18c6134907822a) (w 0x1b7c38e4a17800e 0x148c1a785370e32 0x9ae13586648e33 0x19961e9890514a9)))) (q (q (q (w 0x241a2b0c5610ba5 0xa9c43e4905869e 0x318431542a782b6 0x241e42f8ac48c57) (w 0x188c2d4896b15f9 0x25ae51e85cd0c52 0x25aa516cd150f79 0x204496496b8efa)) (q (w 0x25ae301896a947b 0x219251fc42f15ed 0x1024206888307ca 0x25ac20487c509e6) (w 0x13cc19687ea881b 0x292e34786789493 0x13440eb85a90c7d 0x180431582c1137a))) (q (q (w 0xcb46f1460189a2 0x1032315c4f31492 0x2902206c96b0c02 0x1f02300c581076a) (w 0xdec2a2440d881a 0x2de428f496b944a 0x33c01c813b1493 0x71419d413b80e6)) (q (w 0x138c31b8a5a94a7 0x14a427d84fd157e 0x123c08a846e8c6f 0x7645e6825094b3) (w 0x299626f8cde94bf 0x335c4b68ded172d 0x14a45b38ba300ba 0x151a535c22309fa))))))) (q (q (q (q (q (q (w 0x2a066518d37160e 0x298a545c645100d 0x86c6df4a9389be 0x2aae1468a52953f) (w 0x18c2556c1991385 0xec640383b10eaa 0x26023aac6eb08e5 0x2afe3138513167e)) (q (w 0x24622edc5db140d 0x137426d84cf0736 0x1b8c1a8834911f6 0x1c3e1cb870f140e) (w 0x246616482bb0bd5 0x1c3a561c21b17c9 0xf3c239470f885e 0x2b1626783cf8316))) (q (q (w 0x26ae28081c31355 0xcb2565c1911ad9 0x95a571c32909e6 0x332576c5cb0a7e) (w 0x323a57dc0990062 0x1d44f38afd8582 0x264e4c98640960b 0x174a586c4e91925)) (q (w 0x30541e24b1b8ab2 0x2d0e1608ca6967f 0x61a5a4c02306c5 0x125c3144b4b8122) (w 0x217c50644978c46 0x1a72506c58d0c8a 0x1a7613388750122 0xef612c83bd04ad)))) (q (q (q (w 0x36a21ffc3ff0a1d 0x1b7c43c4b4f83ca 0x264a5b0c3d316b7 0x2b742e94993872e) (w 0x96c4ea8b4896db 0x2dbe0eb8c83121e 0x38525c2ce2f0f7d 0x10bc657491f923e)) (q (w 0x1f345cbc7c10f92 0x94c69388aa9737 0x1344a948ab84a2 0x2d4c51a80d9088a) (w 0x61c00786f9075a 0x52c53988790cd2 0x3e43289cb06ea 0x36624284890d99))) (q (q (w 0x1f1a242c0850cc9 0x19963e7864b12c2 0x1f4238ecb5b0e39 0x11c443c49538de2) (w 0x1f3a4b0c34f08e3 0x17c43ad4bab99ba 0x2ed64f2846c975b 0xfe61fc83fd11d9)) (q (w 0x281a1fec5291745 0x56c3ef4bd589e6 0x13cc18c890897b7 0x2fd6026865697c7) (w 0x2fee0e885a91251 0x2eba612c64510f1 0x26b42064c2784fe 0xe0e1c18426881b))))) (q (q (q (q (w 0x17d2213c6671435 0x14403f45f58a5a 0x312333c0cd019e 0x31740eb4a1b83f2) (w 0x22a645485c098af 0x2262213c4271a0d 0x8ca62dcd750402 0x7d43644c618106)) (q (w 0x30ba633c22304b2 0x26c04a8baf0a5a 0x31ee633822304fa 0x2c60a180b10281) (w 0x2c421edc05d07b5 0x1d0a647c4b1096e 0x13f4006474387e2 0x20645f488069927))) (q (q (w 0x9cc4208a54993f 0x19663b486589083 0x3482650c9390c01 0x208c40e87771b36) (w 0x22fc6424ca79036 0x247423748bf865e 0x13cc43c491d92c2 0x20c413387f6996f)) (q (w 0xe8e1d1858499af 0x1fec3f38267117d 0x205266ec801100e 0x1dda66fcc0d1952) (w 0x2f6627987ed17b2 0x2c3a5f6c22717d9 0x160a037c00300de 0x13fc0094ce78446)))) (q (q (q (w 0xf942e88c0c8027 0x201c1f8883099eb 0x340e3198cf78a1e 0x24ca686c1150311) (w 0x14b46524d13872e 0x99c2c687ee9a33 0x13cc2e185bb19ae 0x1eb4048850a9a43)) (q (w 0x61a285c8011062 0x1e42693c15b1bd2 0xfd41ea4d379a8a 0x1ed46e0876a9a97) (w 0x35760408091010a 0xcea6afc30d0f39 0x1f326b6c1c50502 0x20c6864d6f964a))) (q (q (w 0x20e3b387830f4a 0x2002686c14902fd 0x37d40414a8b9516 0x56c0d3887c8107) (w 0x6240418cf8834f 0x31860a58c608107 0x174404083e51915 0x2a4c3434cf98f46)) (q (w 0xcb43d087f7030e 0x304a549c4f31b22 0x9f44a54d7b9b06 0xfc451c8c989b07) (w 0x1e840c8876e9473 0x17dc2f34d879c92 0x1b5636a84f29b23 0x2652356c0130d59)))))) (q (q (q (q (q (w 0x63c68449958686 0x194e3298d069a13 0x36ea1ffc65107fd 0x6ec5864d078c8e) (w 0x348e26f8d22961b 0x339a137c64f04dd 0x744037464f848a 0x31e61718c7880df)) (q (w 0x22f2453c647114d 0x19544fe48bd833e 0x24160cb890493fb 0x285a324c6490e55) (w 0x3c40984a1780c2 0x6a60c981a88263 0x1032213c655084d 0x12e4647440d8de2))) (q (q (w 0x8760cd821c991f 0x1132457ca8b115d 0x191c504444d8c8a 0x2ef61a08bbc9413) (w 0x3da45fc655117d 0x13cc6a440f787e6 0x184632a861099cf 0x2c1232aca8b19b9)) (q (w 0x74463c4a8b8366 0x2eb63218bac960b 0x23a263cc4051bf9 0x10645de48e98ca2) (w 0x19163228af88833 0x35aa204c40908b1 0x6cc09d44598382 0x1d4626b87508277)))) (q (q (q (w 0x349257cc55508b5 0xcfc25f4bbd813e 0x33760e58146897f 0xbd2692c55d15a1) (w 0x2aa43e54d499192 0x1dfc325877a9553 0x331c07c88289ad7 0x3e641a87b10efe)) (q (w 0x2040488dab0f69 0x35d462d8a46998f 0x1f8c32187e4948f 0x200e0ad88029b37) (w 0x1eb43b38d990f51 0x62c23584ce9b57 0x24f43eb879f029a 0x1f5e1cb83d7072e))) (q (q (w 0x24f63d8864b0f59 0x17042df85350e99 0x16145b382510b16 0xe4410589310d42) (w 0x299c52b82330d16 0x14d613483f5030e 0x16fe3ef864b0fc5 0x101c4828df50f11)) (q (w 0x2e8a482cd1f0dc2 0x366252bcbed043e 0x34443204a6796b6 0x344640e880b16cf) (w 0x1ba57ccda515f1 0x21ac696406f80b2 0x1fac3f787d31a0e 0x2b74050486b8fee))))) (q (q (q (q (w 0x36e62ea8e7a9b6b 0x1f1447d81671c75 0x56c49a887d0d0e 0xabc6b3878e9b77) (w 0x1e3c6dd83c48f1f 0x272a6dfc9351acf 0x319a6e5c4fb0f1e 0xaec0eb4dd192be)) (q (w 0x257c47a82590482 0x152c00481e1044a 0x10f423d85e9128e 0x30ba0d1c1a30a52) (w 0x346c339495f9ba2 0x86c3278c0b07fa 0x161268dc52903ae 0x223c13c85d11742))) (q (q (w 0x1eaa447c59f0436 0x37467288195062e 0x169c4428e0d0689 0xd6c1af8c9b00b6) (w 0x243c0f085cf0e6a 0x132a64dc55904fe 0x59c35d47478e8e 0x91467c46bb992e)) (q (w 0x9e410b8259061a 0x21fe736887e992f 0x2902617cbed185d 0x37ac2e645b38b66) (w 0xee42ce86010ba2 0xa471281428773 0x47c240801d0046 0x1f1464287d0803b)))) (q (q (q (w 0x242461b86328053 0x242442f874b0fa2 0x179c2f784fb163e 0x285230dc61b0872) (w 0x18ce48487d902b6 0x113c3df86110fa1 0x1f2470487ca889f 0x123437f88f70f82)) (q (w 0x33e64898e3a963f 0x359e27d84ff1acd 0x37760698305055d 0x1e6c3cc86110f15) (w 0x184444a87be8c23 0xc0c64b8b8901f2 0x230c281837e81f3 0x24d407c848d0dfe))) (q (q (w 0x27b40d181d71842 0x11ec2a5870703c2 0x182c48488850852 0x186c27d84ff146e) (w 0x5c207ccddd0552 0x5c60f08b9f0402 0x242c58f4503959e 0x15646ad85468c23)) (q (w 0x225618785a703ae 0xd6c1a288610c22 0x13fc2818707068e 0x3e46ee861b09f6) (w 0xd144af8bc28a07 0x13fc604886103ae 0x2cb42404b1f8c36 0x265c1a285e306b6)))))))) (q (q (q (q (q (q (q (w 0x2a243e549978026 0x1f3c24c87c10f92 0x1f2450087ca9513 0x1ec2500c4990f82) (w 0x1e1c50084d90622 0x265c19f886d068e 0x48427d84ff1216 0x22541a24a018552)) (q (w 0x186c58f8a011546 0x3e628180f91bba 0x140e2f3861d0901 0x140c23a85e30c4d) (w 0x75c2a2830305d2 0x225615481210362 0x24d432a8bcf166d 0xc0c15787b50a16))) (q (q (w 0x15342aa854119aa 0xc0c24b4a018bde 0x11ec2f38d911402 0x3084430889508ee) (w 0x2a9c0eb8885068a 0x13ec27f80f90362 0x10470e40f98c36 0x308463a889b10c3)) (q (w 0x1514579888508fe 0x12b455384fb001a 0x337244ac1b103ae 0x308444d8c750082) (w 0x240eb800d0606 0xaa42f388950c3e 0x3e40d884ad154e 0x2484430489589f6)))) (q (q (q (w 0x22141818c211136 0x12b40eb889508fa 0x3430d81b1154e 0x28da430c4fb01f2) (w 0x72c5fc8dfb061e 0x335444d83031242 0x13ec006861b1842 0x218407c888503ae)) (q (w 0x13ec07c800d02e2 0x2e7c1008bae81f3 0x13ec07c87c482e3 0x218603980c881f3) (w 0xfcc6f2876b0f3a 0xff467e87c907ca 0x944129825f0416 0x1a2c47d86a10dba))) (q (q (w 0x357a44ac7c10d0e 0x1f046ae88951776 0x152c0ec84ff0336 0xabc5dd8782912b) (w 0x21843b2489b861a 0xf4c65a878307ca 0xff43c983971bca 0x944129825f0416)) (q (w 0x1a2c47d86a10dba 0x1e34048889b0d0e 0x6c5e58003112a 0x7640f181d70f8a) (w 0x343da835f0a96 0x13fc27d80f9128e 0x94e6e087b481f3 0x34842878081136e))))) (q (q (q (q (w 0xfc464f81a1178a 0xd7e2a688ff0fee 0xd7a3c6c3a90791 0x1b7437f874b190a) (w 0xe5c26786f71186 0x132a1afcbf70292 0x368c7288825130a 0xd7e5fb814906be)) (q (w 0x135c26588cf0aa1 0x1cb41af4551900e 0x17bc298855110be 0x2fdc0a485e90606) (w 0x2ad427f84fb0852 0x17b423d85450aaa 0x87c1fe435f861e 0xc3449a479392ba))) (q (q (w 0x206440a88130c8a 0x15543c9835f0ff6 0x2fdc0a4830f0c16 0x15142a581fb03ae) (w 0x17b42f4847b0bde 0x186c27d84ff01f2 0x90421183c881f3 0x86402989b904ee)) (q (w 0x1b2c63581690e0e 0x1dbc092878086bf 0x218624285508f27 0x2146d1858d1151) (w 0x183e307891317b6 0x244c30781250fcd 0x220c606879310c2 0x236c12c825f04ee)))) (q (q (q (w 0x496466839100ba 0x209a307c15b0fa9 0x49403280950846 0x75c00180710e0e) (w 0x1962a5854503f6 0x1c642188911155 0x1b741cb8c9f11fd 0x1d1c3458da309ae)) (q (w 0x5fc1574125830e 0x1c403b8125031a 0x155429885510122 0x21c3ee407191ca) (w 0x2441f8815b09ae 0x1554038891317b6 0x194004407791ca 0x17bc214894713da))) (q (q (w 0xd142f4835f11ca 0x75c2aa861b154e 0x11ec2a5854503f6 0x4c07c85ed087a) (w 0x183a032c4ff09f6 0x1ed4084807100ee 0x17bc2148065001a 0xd142f4835f03b2)) (q (w 0x75c2aa861b154e 0x11ec2a5854503f6 0x4c07c85ed087a 0x3672032c4ff09f6) (w 0xd1403280718472 0x7ec0eb861b154e 0x17b423d854b0a8a 0x27841f6852680cb)))))) (q (q (q (q (q (w 0x1bdc49889670b76 0x33cc32284cf09b6 0x56c0388cdb1026 0x1fec3ec8819102a) (w 0xd1446683ab00ca 0x175c55388e50aaa 0x14c430d84fb09fe 0x17a42f7842901f2)) (q (w 0x15140fd81d70a9a 0x1962f6847b0a96 0x280a038c15b195d 0x1c44128e4b0e1a) (w 0x1cb450388fb0f82 0x155c48587bd10be 0x18aa03bc54d06d6 0x72c2878dfb13ea))) (q (q (w 0xf9456e82eb1bc2 0x1df418c88b10d82 0x2f8c08588790d2a 0x8bc03b886d063e) (w 0x7ec0eb87c50c5a 0x10a423d854b0a8a 0x1e7203bc4ff09f6 0x3762043c4d9063e)) (q (w 0x19cc03b8d1b0b46 0x152c0fd81d700ca 0x17b421e847b0a8a 0x19607c861b09fe) (w 0x1de3fd86bb0fa9 0x49603280f915c1 0x8be23b85410c51 0x34a1afc5030a89)))) (q (q (q (w 0x1e1c544818d0676 0x8b40b887b50f8a 0xfb60ad89d682e3 0x1f543ef866f1749) (w 0xbcc69586b28a4f 0xbcc29387d885e7 0x20405080cf031a 0x2c1c1c883bb0416)) (q (w 0x32943008aaf11ea 0x34c42ac82070402 0x804103814302e2 0x17dc14d81d70ab2) (w 0x33bc59f42f38a8e 0x378412b87b5179a 0xc6411c823d15ba 0xc7c65183b90efa))) (q (q (w 0x17dc14d82f303a2 0xbaa179cabb068a 0xbcc10281d70632 0x13fc2a3854b08ee) (w 0x1c002861b09f6 0x3e455c80e901c6 0x4942f385f700ca 0x2346768bf885e7)) (q (w 0x1df46da896c8a4f 0x356a2a2c1d703ce 0xd142d385450ab2 0xff40b845459546) (w 0x7d40f0800d0452 0x1caa046c1d1011a 0x1efc59f80b116c6 0x25b46f080810142))))) (q (q (q (q (w 0x21b423b85270632 0x302c4cb833f063e 0x242c04681d703ce 0x13fc2fb82f30a8a) (w 0x142f3861b09f6 0x2ae407480e3000e 0x23603280f9024a 0xc5c04089351acd)) (q (w 0x19120b8c4fb12da 0x1f743ef879f029a 0xba2179c7d50fca 0x290a0b8c1e702e2) (w 0x3784179815b129e 0x2172293c8cd126a 0x2bcc2938dbd0366 0x4c27d84ff02e2))) (q (q (w 0xff20b8c2cd03ce 0x16ac44545278436 0x1504117852702e2 0x5c623b84ff03ce) (w 0x9dc117c23904ad 0x149e27f86b10142 0x13fc49a895b05e5 0x34843e5454189f6)) (q (w 0x2441ea88f70e5a 0x8f40ba83e50caa 0x5fc18b81cd031a 0x29c021854100f2) (w 0x13fc293800d0f6a 0xff2021c01309f6 0x15342aa80430472 0xd7c1a381710a8e)))) (q (q (q (w 0x6c455381d7068a 0x38c074808d146e 0x2ae400280071c3e 0xa6c09285e70bde) (w 0x186c27f80f900ca 0xcfc1228a408087 0x1eca032c1d10ad2 0x326440c4079825a)) (q (w 0x1a1437f87c114c6 0x1e40a681870d0e 0x2401580810f96 0x17b423e843d08f6) (w 0x1e3c1928bed05f6 0x238c00688cd126a 0x75c1038cab0c3a 0x10c513861f00ca))) (q (q (w 0x34a03cc4ff09f6 0x394a046c18d1872 0x2360c6808d1872 0x1c1447b893114f5) (w 0x1f0407ccc990dfe 0x13ec3e2808d0f96 0x2e1c520412589fe 0x2045e680c900ea)) (q (w 0x9a445b87c0825b 0x335a0b8cc0d136e 0x5c442d88b709ae 0x13140c3417187e2) (w 0x162c5018737080e 0x5c40bac3910b02 0x4b43e581251afe 0x80403c808d0f8a))))))) (q (q (q (q (q (q (w 0x32840eb820b040e 0x343da80651956 0x153427d804309fe 0x24cc26b891280cb) (w 0x1f2c3e283f102ea 0x1f1407c87ca80f3 0x1e627d8d7f00f2 0x4960eb821b0779)) (q (w 0x360c66c412d811a 0x13ec03c8843025a 0x336203cc4ff185e 0x389c08541719bd6) (w 0x56c420417598ea 0x205444b87d90eea 0x6cc0c688cd0ff6 0x135c67587e48363))) (q (q (w 0x1fc207cc0f9136e 0x9a641887df10fe 0x6c413480f90f81 0x6340ba81b3036a) (w 0x1e45638143028a 0x13ec46680430c36 0x20427f8c2f144e 0x7ec1038b0700b6)) (q (w 0x187c0328171024a 0x289c021854d0c3a 0x1e66148cd880cb 0x3364475821b0645) (w 0x21a207cc4ff185e 0x4b46bf87c51baa 0x2334314867b0906 0xb8c191412d89f6)))) (q (q (q (w 0x3e409281d1025a 0x3e602184ff185e 0x35fc3df869d0f95 0xb3403c82e3011a) (w 0x744655820b09f6 0x17b417d8a1280f3 0x32ac03c862908ea 0x1ed427d800d03a2)) (q (w 0x23e464c407981f2 0x2f9207ccd7f17d2 0x19403c81d7129a 0x30bc5278ba280cb) (w 0x19cc3058c6917da 0x19630d84ff00ca 0x1bfc3178cf71031 0x2334343868511be))) (q (q (w 0x4b6561832280f3 0x17bc27f8c2f18d1 0x2fb4634417180ca 0x17a46558a4f0363) (w 0x5c603285ef02e2 0x19603285ef0361 0x744032894d1745 0x17b2032c4ff02e2)) (q (w 0x28c015847d149e 0xd743148419128a 0x10c1a28adf006a 0x75c2b1861b1746) (w 0x1941dc8a410b3e 0xaa42f6417189fe 0x1a9409c41b1887a 0x28c5e6870b0056))))) (q (q (q (q (w 0x1f1420c8ddd0ee6 0xd41ae847508fa 0x5c41a28a371212 0x8a410581b10012) (w 0x167c0eb861b1746 0x3427f83b91482 0xd603287b509f6 0x31a43058b050645)) (q (w 0xee4520859f03ae 0x89c30d84ff00ca 0x1bfc3b94139806a 0xf4c49988f71246) (w 0xbb41558d7f060a 0x13fc5e686731212 0x24ca0b8c4fb1086 0x35fc6de84c302b6))) (q (q (w 0x2c142f281cd05fe 0x17241c3820902e2 0x2f34421803f07ca 0x10a423a847b0832) (w 0x4244ae87b50026 0x159427d800d000e 0x167c0eb861b068a 0x19427f83b91482)) (q (w 0x7b409c85890722 0xfe01a80030086 0x18a424081fd1111 0x48401f8a3715be) (w 0xc00383450aca 0x186c27d800d006a 0x29042cf81d70086 0xd627f80650772)))) (q (q (q (w 0x31a43058b050259 0x75c01a895f0c36 0x1941dc8a410b3e 0x126c400403589fe) (w 0x1fec3ff880719fe 0x9a440a403f8122 0x48602c816880cb 0x4b6358821904b9)) (q (w 0x1f944158397054d 0x21fc3f74139900e 0x2a1467c41718fba 0x1bfc38288c31262) (w 0x143c3e587c10f92 0x8a64988b8483db 0x4e2134c41f0f81 0xdbc19e413989ae))) (q (q (w 0x844b642a78a72 0x74402181e903d6 0x4b609687b483d3 0x9a2154c081179a) (w 0x1f1463282a90272 0x4e461181ec8273 0xd427d84ff0f8a 0x186c634860b03d2)) (q (w 0x38ac28141398a9a 0x17b455c800501d2 0x10c27f81390852 0x3a630d8c690c16) (w 0xef43da865310d5 0x74418b823d0472 0x24d45508cf88273 0x7346de41398272)))))) (q (q (q (q (q (w 0x27bc15482891b7e 0x237c09c87cb18ca 0x1bfc38086c11186 0x1f1428887c90e16) (w 0x13ec27f8483095a 0x7a401a80430026 0x186c634860b0bde 0x17b4071829b01d2)) (q (w 0x48209ccab91c3e 0x1741d441ed9c3e 0x1bfc681872484d3 0x1a1c342807911be) (w 0x20401f812c80f3 0xbcc5218079005e 0xfe6f084f3126a 0x38fc2e783e501d1))) (q (q (w 0x36fc006842504f2 0x378401f8c650552 0xd427d84ff09e6 0x31a430585ef03d2) (w 0x13b46df403f8c36 0x4b663282890552 0xaa60068275045d 0x56c0408c311c79)) (q (w 0x4b41548d6705e6 0x13ec27f8935007e 0x182c2f781e9006a 0xc5c01fc61b18d2) (w 0x1400380a0825b 0x36f4179c1090553 0x7a411e822e86bb 0x4240718e26845f)))) (q (q (q (w 0x125c67a80e886bf 0x2ae423a823d048a 0x7343e28dbd1c3e 0x74400984ff1106) (w 0x13cc01f8c690c16 0x8bc006835f025a 0x15420e6c61b09f6 0x1f143e580e907e2)) (q (w 0x15a41c280c7031a 0x10a423a84971666 0x1b2c70f81ed1572 0xd402184ff0292) (w 0x4b427985ef03a2 0x319427d822f001a 0x1cc30d8c690c16 0x4e21fec03f039a))) (q (q (w 0xfc4074849708ea 0x6343e287cb0caa 0x73463283fd1b7a 0x8bc00687b506be) (w 0x182c01f812d09e6 0x13ec27f8c690bde 0xfe0e8861b0026 0x1f0437f809112a1)) (q (w 0x3a63e284f30a1e 0xf942e88c870a15 0x1f141de87b501d2 0x1e3c1818bc105f6) (w 0x2fdc122830d126a 0xd402184fb09fe 0x3032074c03f03a2 0x9140b185d100de))))) (q (q (q (q (w 0x13fc1f2830d047a 0x1be074803f0362 0x4b66bf8cb91265 0x2f343da821704b9) (w 0x32443da41398102 0x4b404081391b82 0x1f14037830301a6 0x7a401a84fb09fe)) (q (w 0x1be0748149007e 0x94a096c30309e5 0x1a3404081390122 0x4b427f87c109fe) (w 0x3a40a4806f031a 0xef2037c03f03d2 0x34074c217047a 0x13ec0e8803f00de))) (q (q (w 0x5cc490403f8086 0x7f40ff8143028a 0x28dc23a847d03ae 0x1be01f861b0ce6) (w 0x12b433d8af315b1 0x1be01f806f1236 0x31f40a1817302e9 0x12b40eb8aef137a)) (q (w 0x264a096c11f0c36 0x23343fd88130e4a 0x20c46398c9e839b 0x67c38441e9900e) (w 0x1de2117c771033f 0x307c4148da301ee 0x73460681e9045e 0x5c09688790dbe)))) (q (q (q (w 0x16c040820b0142 0x2334037825b04ae 0x3401f803509fe 0x6041e9406f89f6) (w 0x26dc4328c63072e 0x1b7c50388fb033e 0x4b63e4864710f2 0x320436e89090c81)) (q (w 0x1e04042827f196a 0x39e20c0c1d718e6 0x75c4db827f15aa 0x191c09683e507e6) (w 0x1f143e087c90302 0xd430d84ff00de 0x1be27d800d007e 0x34096c27d188d))) (q (q (w 0xfc03781d709f6 0x2c14484406f8362 0x32020c0c4f3119a 0x10a43e58a370522) (w 0x135c0cd89d101f2 0x1f443c38091072e 0x1ed427f87c10f92 0x75c0d8861b025a)) (q (w 0x3e601a803f00de 0x13fc07c8843017d 0x13ec3e2806f09f6 0x308c64c88ae80df) (w 0x21e44588a0711be 0x374222843681f3 0x1c244e884cd06ea 0xe5c1f384d71a0e))))))))) (q (q (q (q (q (q (q (q (w 0x3e440088251062 0x281c43c88fb1162 0x7ec0fa8941119a 0x1efa06ec1d70bae) (w 0x6340fa81f70676 0x399406e81d70342 0x13ec27f846500de 0x232037c03f006a)) (q (w 0x7ec0fa81f70cf6 0x312206ec4fb03ae 0x12b412d8d4318fa 0x3784006803705ce) (w 0x13ec61c808d1106 0x6e4157408d831a 0x7f433d884301a6 0x37427d808d0402))) (q (q (w 0x135c4a48c98811b 0x1f2c3e887c10f92 0x233427f81d7011a 0x23627d87c509f6) (w 0x1a943da8bcd1459 0x1a5412f827f0522 0x2340eb81811902 0x1bc63485ef0c16)) (q (w 0x13ec27f8035007e 0x23ec03840358c36 0x23ec5b884ce807f 0x1be4888397140e) (w 0x96427c8b6d0551 0x34b43de408d84fe 0x281c464808d0f6a 0xa6c003822d1222)))) (q (q (q (w 0x1bc21485ed1572 0x13fc27d87c90f82 0x31a42fb861b03ae 0x2fea037c043006a) (w 0x31a42fb806f047a 0x375a037c0350086 0x28aa046c34515ba 0x11f474040f993b6)) (q (w 0x67e43a87be825b 0x1f2c3e38ccd0f9d 0x1d7442685ef13ea 0x31a42fb890b0086) (w 0x73603784fb006a 0x2134431883d0c2d 0x1f143e587cf0eba 0x73c3fa41e99216))) (q (q (w 0x21642838a34839f 0x39443f887d3072e 0x33fc70981cf0342 0x242c3e28a0711f6) (w 0x10dc0688ab8845b 0x34cc038842901a3 0x280c2e182350766 0x8be2eb8c9907e2)) (q (w 0xf54410824d054d 0xecc117836f140a 0x281c47d8a030b86 0x1cb43ae87150dbe) (w 0x23a422483f110be 0x8be43c88b11932 0xddc129c3e70679 0x23a411784490c26))))) (q (q (q (q (w 0x1f2c43c88b11932 0x1f1a153c7c10f7a 0xcf63ae884d199a 0x37fc117837704a6) (w 0x23a4224875d109a 0x94e43c88b11932 0xd7e3fe8ccd1009 0x8b415387cb04a6)) (q (w 0x11940e681290f8a 0x21342f7862d09fe 0x17dc48580430eba 0x1bc27d803518d2) (w 0x20446668816839b 0xd2c26a80d0845b 0x30746318429088e 0xcf4410815b00e2))) (q (q (w 0x175c1af822d07e2 0x21e436f8a0711f6 0x37fc3e5875d109a 0x242c3ae884d18f2) (w 0x97c636886880e3 0x1cb450185c10c26 0x3461f882cd10be 0x126464c822f1829)) (q (w 0x16e419d8615031a 0x213443c88b104be 0x1ea2116c90b0eba 0x184c2a78869032a) (w 0xc6c068822d0b86 0x217c396862d07e2 0x1f2c3e282cd1216 0x17bc2fb846500e2)))) (q (q (q (w 0x7343e784ff09f6 0x1bc63485f70086 0x1be27f87c1006a 0x1862007c4d9001d) (w 0x242c31c85830416 0x13ec01a806f18d2 0x19bc0df814080e3 0x654381876d0906)) (q (w 0x1e7c2a783f101ee 0x1c43ed87df182a 0x1f04096861b02ea 0x13ec0218c690bde) (w 0xc6c03887e309fe 0x302c0eb4071806a 0xb340f4800d05c2 0x1bc63485ef00e2))) (q (q (w 0x1c627d8043006a 0x1cb424a84911471 0x21e442f88e91162 0x18b43e787cb0f8e) (w 0x34648587c10ade 0x333424182cd0289 0x75c4268859006e 0x68418f875d0fe2)) (q (w 0x378406981cf1c26 0x1c4068818d1106 0x4b4037803509fe 0x242c63485ef0086) (w 0x1c627d87c509f6 0x1c4068c3b91505 0x161c27f803500de 0x26f2037c03500de)))))) (q (q (q (q (q (w 0x17dc6c880f908ea 0x1ff2038c0350026 0x1efc3e584270e62 0x1ed44fa87c50f9e) (w 0x13fc068895f001a 0x18fc2c5804300e2 0x4c18383111bc2 0x34627d803500de)) (q (w 0x1b8a07ccc190f7d 0x30643f787e71bc6 0x13cc27f89f50f8a 0xdc0e5412d89f6) (w 0x3460181430282 0xbec08580d1025a 0x13ec2f483070622 0x1bc0d880350c36))) (q (q (w 0x34623e842900e2 0x58c02c8c551371 0x2640e5412d85fe 0x77c019802b027e) (w 0x5d409682210012 0x11f403781b10c36 0x3406885e308f6 0x1bc01a831109f6)) (q (w 0x3460378035060e 0x1f12096c3f11265 0x13ec18389f501f2 0x1c403780f9806a) (w 0x1e2c3a187f08363 0x1fac3f387ed0fea 0x34606881b0839b 0xbec1768c030019)))) (q (q (q (w 0xd427d822d860e 0x1bc06885ed00e2 0x7fc0e580de845f 0x16c188830704fa) (w 0x22140374253801a 0x2540e542a78bda 0xc44183825901be 0x88412981f503f2)) (q (w 0x13ec006811f054e 0x1bc06880350c36 0x1c407c411f845e 0xd9207cc06f023e) (w 0xc440ba837d003a 0x3e424081b1001a 0x13ec06885e7045e 0x13fc01a80430c36))) (q (q (w 0x2545c5401d80de 0x34612b825903f2 0x3e60ff827d1715 0x95c06881df054d) (w 0x5d4183847901f2 0x8b417d861b0622 0x7423a85ed0bce 0x13ec01a806f00e2)) (q (w 0x3e660c81cc81a3 0x27d43e283890b9a 0x378427f84c1109e 0x344006411f89f6) (w 0xc441838639023e 0xd4021861b09f6 0x11d403785e700e2 0x321c43b401d803a))))) (q (q (q (q (w 0x1bc00e8ace8087 0x32a4242401d806a 0xd63fd88150eea 0x4ca037cbe10f7d) (w 0x1f443e087c909ae 0x1f043a887c880e3 0xd2068c7cb0fa2 0xd63fd8813072e)) (q (w 0xe5c50e8485136d 0x16141dd83a4823f 0x372a099c24700a6 0x219c24641759592) (w 0x88606887c48363 0x7429584fb09fe 0x1a4038422d95a2 0x173c57687b50f8a))) (q (q (w 0x13fc295822d0ba2 0x2b441228bc105f6 0x75c181830d1bc2 0xcb2116c4fb003a) (w 0x12340e6870b0d82 0x8be279892913ea 0x12a443785d10ad1 0x8bc3138625093e)) (q (w 0x49400682e90f8a 0x37841168529126e 0xc345e08245126a 0x13fc2f08ad10606) (w 0x8b600e81d709f6 0x2f3460689330ca9 0x1f1409289f90f6a 0x182c24084ad0392)))) (q (q (q (w 0xd0c2f583650bde 0x32cc21e85d1067e 0x1840048ba1074a 0x24dc6f0844b0722) (w 0xc0c186823d048a 0x13fc10f85290266 0x2fdc0a4830f09f6 0x4ce00e81d7045a)) (q (w 0x13cc03c8b4b0ca9 0x1ed417481750bde 0x4cc0a484ff001a 0x13ec187893509e6) (w 0x5d60eb822d17ee 0x17ac2f78079030d 0x244b6843d0102 0x52427f817519a6))) (q (q (w 0xc3c49a84f30266 0x8b45fb844b09f6 0x75c6d2830d03ae 0xc0c00e81330a56) (w 0x2646e0417583ae 0x34bc0698883001a 0x120204ccbf70606 0x10f42a185eb1382)) (q (w 0x8f40b18cb304ae 0x7410b8cd3061a 0x1ed210fcbf7061e 0x2640ba821f00e2) (w 0x2fdc0a484fb09fe 0x14ac0eb822d061e 0x1c6732801d0266 0x20404cc8c5167d))))))) (q (q (q (q (q (q (w 0x9d4122896d0b9e 0x5d64b681d68267 0x1c427f853f0265 0x13ec00e81d70a56) (w 0x82c1f68b3e8267 0x87e12d82570102 0x8b623a84a114b9 0x13fc10f81330f81)) (q (w 0x13ec0eb827500e2 0x492099c1d7062e 0x9d4099821f8a52 0x1f02099c01d03ae) (w 0x28ec39384071b02 0x1d2418b8b3e845f 0x24418b8dba848f 0x1484123822f0ffe))) (q (q (w 0x1a1c6bc87d0845f 0x37cc3e287bd10fa 0x1ed43e084fb0122 0x4ce03884ff0266) (w 0x1fec0ca83170f45 0x2542a18e04848f 0x25b41de82570042 0x2344172800d045a)) (q (w 0x984143823900e2 0x4cc0c684fb062e 0xc5c3c7801d03ae 0x4ce0eb84fb0266) (w 0x1eb2116c4fb0f1d 0x1f140ca8dd10ea2 0x95c29f85cf048e 0x8b4006821f077a)))) (q (q (q (w 0x19741438239048a 0x13ec27f831704c2 0x3522123c01d03ae 0xbc59f868702b6) (w 0x25b427d84ff0102 0xa6c0eb8275043e 0x91c0998071003a 0x1f2c6278d7e84a7)) (q (w 0x82c2c2859f119a 0xe4446486ff05f2 0xbc0d386870d0a 0x32440ad84fb126a) (w 0x13ec3e287bd09fe 0x13fc12987b5045e 0xa6c00e81d709f6 0xc5c12380710266))) (q (q (w 0x4ce0eb831903ae 0x1f020d3c2451455 0x20429f85cf0132 0x9144b68de104ae) (w 0x13fc295831f0472 0x1c427d800d0266 0x75c11e801d03ae 0x201c03b87e68133)) (q (w 0x16341cb88a880ef 0x1e4c042806502e2 0x220c03b84f3181a 0x1f640ad8034845f) (w 0x244c08f882a806b 0xd4606822f048f 0x9dc441807709e6 0x1f5201ac25f04f2))))) (q (q (q (q (w 0x262408f407782ce 0x59c3ee411f8786 0x143c3808077023e 0x201a08fc4f309ae) (w 0x47e279811f048e 0x1f043e483970ae5 0x14fc2e78220845f 0xd411c824504ae)) (q (w 0x75c27f852b0132 0x340998071003a 0x8f410f403589f6 0x75c27d800d006a) (w 0x135c45e4035803a 0x1ef40ad87d10ed6 0x35fa123c7c50133 0x4cc27987c50132))) (q (q (w 0x2bb204cc4fb00e2 0x14ac2e785d10472 0x31cc096425384ee 0xf4a096c8071226) (w 0x1da153c5731682 0x1bfc380875913c2 0x1f5443f87e680ef 0x5c426b80771932)) (q (w 0x94c03287c5025a 0x1c429084fb13b6 0x75c13b821f0266 0x19627f801d0132) (w 0x96c29f89170441 0x14ac27d80650102 0x2640eb8277043e 0x1efa032c01d09fe)))) (q (q (q (w 0x2443de807790fe 0x1ed43e287d10f82 0x3a0c03884ff00ca 0x19627d8133006a) (w 0x8f42f78bfb03d1 0x13ec29585a30c7e 0x1f2204cc013034e 0x4b604887bd1a4e)) (q (w 0x21c4fe41718f6a 0xe5c3e784990f7a 0x14a43c387c90f7e 0x13fc3e089f50132) (w 0x19400e81d7034e 0x4c0388133006a 0xd9201ac4fb0f8a 0xe2c260406592ea))) (q (q (w 0x13fc17680650902 0x218c0e7406589f6 0x1f62038c4f313e2 0xf241f28071168e) (w 0x120c255814902de 0x382c6a180f3059a 0x19401b81b301fa 0x82c6d384f309f6)) (q (w 0x9f412d808104ae 0x24b2032c63f0bde 0x194087811d1d06 0x18fc19085e10bfa) (w 0x15ec2bf80811456 0x13ec12b825b0446 0x14a427981d10026 0x746d38009087a)))))) (q (q (q (q (q (w 0x19601a827d1a6a 0xc84038c11d1c15 0x1f144fa80f8810f 0x13ec27f80871d06) (w 0x7e46d3800903a2 0x7ec0fb8cf11836 0x34d400e852900ca 0x1432043c03504fa)) (q (w 0x1bfc3e285110086 0x120424181870d0a 0x23cc1d2833f06ca 0x37840a48cb30c72) (w 0x2041888b250bd6 0x21c4388223110a 0x13fc03281fb1836 0x10f429484f309f6))) (q (q (w 0x34d400e8da70012 0x2c92021c03504fa 0x1f42032c2231182 0x1943e287bd00ee) (w 0x240e884fb064e 0xd413e8d351b4e 0x23a43e040658086 0x19ba043c48300ef)) (q (w 0x1dc5ea873d02ce 0x3a0c3e2808711c6 0x74427d84ff00e2 0x1de01a81f903ee) (w 0x120c14d8ce70c65 0xd9430584810bd6 0x24d427f833f0686 0xdec20e408789f6)))) (q (q (q (w 0x1fc25580c90902 0x72408e867b010e 0x7dc0fc8077185a 0x204583887104b6) (w 0x74427d84ff00ca 0x369c004843d0a52 0xd413e8d35003a 0x6cc6a140658086)) (q (w 0x19603287ca80ef 0x17442e9857b09f1 0x12040878a72810f 0x21a438484831226) (w 0xdc2558d428133 0xd404c818d01a6 0x13ec3e284f3087a 0x9f4046834106ca))) (q (q (w 0x26627f80351b4e 0x219202ac49f00a9 0x2d943e28099126a 0x120408e80e71d06) (w 0x10f427984fb0262 0xd041b280430012 0x21c1f284ff1b4e 0x14a403282d9011a)) (q (w 0xd413e8d35003a 0x3a0c43487c48087 0xf9402184830942 0x19416c808d010e) (w 0x7429484f309f6 0x2bc2021c03504fa 0x17dc51580551376 0x1f4a032c0350026))))) (q (q (q (q (w 0x13cc3f3876f19d6 0x33a404287c0811b 0x13cc139883e8133 0x33a44f188768193) (w 0x2004417808501ee 0x13cc3b580c9102a 0x3dc1888de28193 0x1f9c3fa876f011a)) (q (w 0x13fc03280c90fd6 0x23602184fb1106 0x1f1413988ef1765 0x1efc3e887cb0ed6) (w 0x13ec44184f3011a 0x1ca405f408d8086 0x13fc43484830902 0x13ec44184f30026))) (q (q (w 0x32467487d88193 0x2840408c4b0046 0x16c12d82230afe 0x220c27984ff04ae) (w 0x306c09b40c989f6 0x9fc44180c903f6 0x13fc00e8035011a 0x21c1f284fb0086)) (q (w 0x14a401a808d04fe 0x1b045714043803a 0x1cf2046c7730e16 0x1f42064c8690e12) (w 0x34e74187c50e12 0x1f143e7884910a9 0x25942f789f51d06 0x13ec006801301a6)))) (q (q (q (w 0x82c11940d38086 0x256443781490b0a 0x35fc2ce82470b9a 0x18a45e685e115be) (w 0x97c0fe82910c4a 0x158c00e84fb09fe 0x3de032803500aa 0x1204087884b0ed5)) (q (w 0xd144de837b0bbe 0xb3456e859d15be 0x3dc22d85d30b9e 0x7427981d10f7e) (w 0x10c0068e830f6a 0xd402a856309f6 0x1732069c0d300ca 0x35fa07bc5d10402))) (q (q (w 0x13ec74184f317ae 0x1c5458c848081f3 0x1bf43ae84831076 0x10e407c810f0fa2) (w 0x158c2b283450f8a 0x14a427985210a9a 0x10c0068e830f6a 0x167400e8c5b09f6)) (q (w 0xd406983e501ee 0xfcc046876e81f3 0x3a0c27989f50f8a 0x23456f8628811b) (w 0x174c0fe82911afe 0x316c07b859d01f2 0xd427f80d307ca 0x23627d8043001a)))))))) (q (q (q (q (q (q (w 0x135c62c870b0d5d 0x1efc03787d10f8a 0x13ec27f8e8309e6 0x34e0488d7e80df) (w 0x7343e58267120d 0x13fc037806513ea 0x1ed400e852909e6 0x13ec021800d1d06)) (q (w 0x4b43e04043811a 0x10c046c4ff00df 0x18a207cc4fb1d06 0x4762ae88fd08ee) (w 0x204096c9730ed5 0xe5c0ad8ba50da6 0x1e1c3e587bd0932 0x13cc3e787c50f92))) (q (q (w 0x4743e081e11d06 0x13fc07c87b518a6 0x10c295803509f6 0x21409640f9803a) (w 0xfc4689412d8102 0x56c3e287cb0f92 0x4c63e0812d0f7a 0xdc02d80710011)) (q (w 0x3784038c27d10f6 0x314c0f081311106 0x13ec27f80f9001a 0x74021852b006a) (w 0x37840388e8281f3 0x1c60f084fb1106 0x4c63e0866d0f89 0x10f429e84810906)))) (q (q (q (w 0x21ec01b80090412 0x2b1c03884fb09fe 0x78412d808100b6 0x74021852b006a) (w 0x5be0e5845c8267 0x120c63e81730285 0xaa4019816f0262 0x2b1c04081330142)) (q (w 0x13ec27f805b04b6 0x10c295807103c2 0x72a099c01d006a 0x11dc0a2814302e6) (w 0x7fc13e854908fe 0x78427d81330402 0x74021852b006a 0x1f2447b8c1c8267))) (q (q (w 0x378c48186b90f82 0x1fea0b9c4f30c22 0x884188817309e2 0x97c1008549068e) (w 0x14ac03881e101f2 0x4cc00e80350086 0x5ce27f84fb19be 0x13ec6088c8b0f89)) (q (w 0xc4411041c989e6 0x20409881c9039b 0x13fc66f817304b6 0x1c40f080f909f6) (w 0x7401a80430a56 0x73429540718266 0x1f2432d879c8263 0x4c4099c7c50f82))))) (q (q (q (q (w 0x13fc13e825b0102 0x14ac0f080f909f6 0x1c400e80350086 0x28403b813280e3) (w 0x333c04084770012 0xbb4712805b0a92 0x1c40fe82050406 0x78407c84fb09fe)) (q (w 0x74021852b006a 0x36340a48a9280e3 0x3a0c2ae8901059a 0x389404084fb05ce) (w 0x178407c81e1023a 0x14ac47e8477137a 0x7403880350086 0x23dc1ea83b080ef))) (q (q (w 0x2282098c6b90d82 0x1f9c3f787f10ea2 0xf241f28131065a 0x13cc009807700ea) (w 0xd14166834705e2 0xb9c741805506b6 0x16b4134808109f6 0x26f42f781d11202)) (q (w 0x16c05088fd08ee 0x47471284ff03fa 0x1c42ae8ccf01f2 0x10c295803503c2) (w 0x2d041eb4055803a 0x1fec4098cf31962 0x3894105808100aa 0x23f408e83471806)))) (q (q (q (w 0x13ec27f81e100e2 0x10c29580350a42 0x1b8202ac0f9003a 0xfc41338cfd18b2) (w 0x1f143df84f309fe 0x10c3e584fb1d06 0x13ec02a800d0f6a 0x1ed406984ff0f82)) (q (w 0x326c6fb405580aa 0x10c00e852b00aa 0xcc43df4071806a 0x1de279870b0d82) (w 0x27d403b87730f89 0xa442a48477016a 0x1cd412f81fd03ea 0x3a0c2ac84f309fe))) (q (q (w 0xc44099407789f6 0x13fc27d800d00ee 0x7429580551936 0x1bc03880350086) (w 0x1ed427d800d1d06 0x14ac01a80551936 0x1f0427f8043003a 0xc6c157404389fe)) (q (w 0xa9a02ac7c102e2 0x24402a881319e6 0xc1c3e087b50b16 0x326c58d800d07ca) (w 0x13fc29587351646 0xd4147852109f6 0x18d202ac043003a 0x217c3a587d1186e)))))) (q (w 0x162c01a84fb0302 0xf9410285d280e3 0x1f143b980c90372 0x1de42f86ff051e) (w 0x1dc0c680711431 0x10c582828f09fe 0x1c627d80350302 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2140056527769685803014),(6,15033811097),(7,576514082577055773),(9,16309264599),(12,900812294585450633),(14,133605831139508),(20,208924122546292),(23,1288131758478589966),(26,133605092655272),(31,1878059873989156923),(33,133605092753588),(34,1121528813466951794),(42,1094507216307413172),(45,96768768655499),(50,9335174031210683490484),(51,703177749083817277195007696902),(52,1277979),(55,1053955574984990752),(56,76171292838827180625731736),(60,47691166110285926443870057674828382240),(65,5801299041201998564864136048803854),(67,72846451637448774090358959),(70,1053960522787315744),(73,23575750664013640577925126),(76,927811895942184977),(81,113261375783055),(82,14362542231),(85,12483526683),(88,65288783350142316842197135),(90,1121528813870317752),(92,106115422691473),(95,1135020365459496992),(100,76171476905399716558798880),(104,9298240005718547218529),(108,1837521980254511180),(110,9187446921594831953953),(111,534854176828936409132123234440),(116,1035930730377879720),(122,1841985993033531402),(123,132506990543017),(141,3172948079714691530758),(142,9187518998431128740009),(143,41875611072176742502038536642687008800),(144,102264984453263),(145,37781330205425513064038426),(146,8671005641525643567272),(149,5517293305408403032455648127361038),(150,788222854663102479),(151,105563586494497),(155,1135030265225281568),(156,7600900826617550602255),(157,557135888647129120346935074961),(167,1121528814205796553),(169,213858971246598),(171,2176950012070290743302),(178,12483526811),(179,1878134643665674299),(183,37222278560237887437003879249375002760),(186,98967791927438),(187,75263602025646816876462216),(189,12953296954),(192,138553498869889),(207,11806780960428733620256),(209,9003105611887832391855),(210,563008782595530781),(211,1139547611231649965),(212,38688024570136484072529934),(213,544988887132012576),(215,1094503917571096749),(216,614090802635468669987398058016),(237,31131758528153741401669642),(238,128655343083563),(246,1094498966748487823),(248,5111773884190569820362239156502682),(265,1414189110826057739),(266,32038452888361113923944458),(270,70375254450201),(276,15680813439826271535208),(278,118207970213921),(279,1630431721793880162),(283,73450951463264431780536494),(287,918831641232777354),(293,12886179873),(294,3288653839),(304,123155772473377),(305,1121528812863299737),(309,15089729414860783288337),(310,6899915548465623580718),(311,11806461178465904492561),(330,8855085717162333306906),(337,4206091864026900660242),(339,32644945174223510810738702),(340,113259563843727),(344,75264598406561666725937320),(346,1121529912375025817),(347,114859759342597481028821024),(359,1504246261309030447),(362,1441218407722131481),(365,9335137998015349399721),(366,130304208937128),(375,96718788228417968880746513),(377,64080669308865220405493903),(410,4908937404823691987252607350734870),(412,138555110064257),(426,846849518089030855946956030024),(427,1121523315976560841),(428,7674777890850203615367),(430,23021104158527237994784095648260819785136991240335),(435,69520909405732027682111622),(441,8855473044873370263623),(444,927827295346475041),(446,7416487435122425118868),(447,104581381609634146198454364),(448,8486466157489234174016),(449,8855446081008154804368),(461,190222692925451),(462,9335174031209475530930),(463,1085496716705767594),(465,1062978718434410635),(470,576514083785015322),(475,121509860958346),(478,1035924683063902376),(482,579418204928159529598537957390),(487,846837428277405361447641497622),(493,14027415695),(499,12987084341975443939360),(502,32438411853838),(507,2596455474971368998528150712025120),(508,1747449987371507729),(511,12987016787981905428497),(512,132505379938511),(513,116562259992721),(514,1117024664687747178),(515,3547423),(516,8892389117548709028049),(518,9335174030111171772494),(521,69520835479129298840977542),(529,1080987069898670224),(537,34759827421229969580310534),(538,508965587066789905),(549,10470252679),(550,563013732679901276),(551,41875712459461728512818336966654705696),(553,1121529364297031849),(556,76473745672679621185970321),(557,76171514199765411257778348),(559,76473745663680668939722921),(564,108202698242201286385262615),(568,576509136654090262),(582,7140022271288023457899419850735648),(585,1837521980254421017),(587,9187523502581048737944),(590,123709622509772),(593,157240632016910),(597,119311441690777),(607,9150562459341049929880),(624,131951865233435),(631,104581381519562153650970702),(633,1572993),(634,138553499295900),(635,12987016787981636993041),(636,1049465168827113642),(644,131957099831405),(666,337600488154303093425241295552009690292238),(681,7627077366491404415415201427030088),(688,1121528812326690992),(693,9150670557827942711496),(698,13356005721448725102634),(700,4722884455657577725994),(702,130305752514731),(711,279807396055062014498382626822),(713,14020102025498824892461),(716,8966135557047914545298),(722,75264561580639609889235120),(728,9298244509318174605513),(729,76171182131347189663367340),(734,13577348635934797389872),(735,1117024661466521658),(746,100953940049993599566864398),(749,576524531696025650),(762,76473487400253688972263598),(768,1062978719844016334),(769,139104932790453),(771,9335169527061367455956),(775,113262180548635),(780,8590417962),(795,9335147005214604402909),(800,3473536),(804,4611978784842518364174),(807,1058470169796796589),(809,1441214007527989280),(811,213856219643910),(812,91282754745906969293742122),(815,213308745809960),(816,222652312666118),(817,224851335921670),(818,13873068562588591915064),(819,515044718053547161499015979144),(820,3514655),(821,3547451),(824,2269453),(825,9298276039463032750258),(827,3481873),(828,1288131758478589974),(830,9335119933581074186256),(832,3416349),(833,837748699420811279),(834,3383583),(838,70370891874318),(839,2351232),(840,1139544862318362829),(841,2361439975203838165016),(842,3539072),(843,3187043),(844,1139547611231617208),(845,8560329705971848167591),(847,3947868970543292301326),(848,3481903),(850,3547439),(851,136355079839911),(854,134156727894237),(856,8633913992245169733770),(858,1711498159119638620),(859,1090000867430719627),(862,4722803382616873984032),(864,3547457),(865,3187015),(866,12953387165),(867,3285347),(868,1058448728514674830),(870,224306009833544),(871,3285353),(872,30830486416546749686562822),(874,1121528813467213953),(875,3023183),(876,1843286),(878,3481935),(879,3514703),(881,576519582350196815),(882,2892119),(883,3449175),(884,1771099123350495215630),(885,3514711),(886,16107184253),(887,1288072926284922897),(888,139104932995265),(889,32341717509559933328547854),(892,3514715),(894,68725987016736),(897,36574286156395326617550880),(899,1040455772025503878),(903,4722929496052166484047),(906,3449191),(907,3481959),(908,34760565385583354551337039),(910,4722848424660461813839),(911,3023211),(912,3416427),(913,16644964481),(919,13651153631026661179442),(921,2629760),(924,3416435),(925,3449203),(926,9298275989428407902297),(927,563012083009585200),(930,599232802376341099175820443793),(931,414376247842521102),(934,1117024664419311718),(935,132504104632497),(937,1360130521396797482),(938,1932092074401251350),(939,73450877460084016800678022),(940,3383659),(941,576529479565672540),(942,3440768),(943,76473708761182573151494313),(944,4722884453457547944015),(945,963883583378350231),(948,1080969473349263407),(966,584378428820651199977258844298),(968,1121528813870252205),(987,9187564045425672847533),(988,1080959577744744497),(989,65288156192370657376403591),(1003,471006297456787635604494182065464955756558),(1025,235849203761166),(1030,96768768565387),(1039,8302025739450220486801),(1051,1360149213027319825),(1052,932354536085250214),(1055,70373106647072),(1056,38689795547648898787131409),(1058,157234122457110),(1059,86447346525242053827764246),(1062,3449209),(1064,73450914556265487358607560),(1065,3383599),(1067,1585320401054597185),(1068,544999334170386520),(1069,1121502421430018193),(1071,3383424),(1074,576514084792041504),(1076,576514084523606048),(1078,9150666051479267770566),(1081,576522881690370096),(1083,1080949679992873053),(1084,3506304),(1085,1040428282691068039),(1086,157234122457102),(1088,138544975380512),(1089,123158188392481),(1090,1094477525801844870),(1091,109962371203209),(1094,1062978716488294539),(1095,1085496716638412973),(1097,1099011914909302969),(1100,1139543212648366288),(1102,1139543212648317130),(1103,75263491412736369298186390),(1105,106115288629401),(1106,9187491964736656015496),(1107,4612208489316651565088),(1110,86447494189286429072678944),(1112,3514721),(1113,576523980396748826),(1114,68723839205408),(1116,16980123816),(1117,62266542601580736218923030),(1119,4612208489314839298080),(1120,102814874558598),(1121,3383643),(1123,50583038287914),(1124,3416379),(1125,265735469504053262),(1129,4243147501553120968726),(1130,139103322218696),(1131,2810143),(1132,3247018808625516986390),(1134,136354475982937),(1135,3416445),(1136,1121530462063755417),(1137,9187573042176412975271),(1139,1843278),(1140,508960090113040416),(1141,106114953126063),(1142,213310893555784),(1144,1058448728581857446),(1145,1062978718233223343),(1147,3383631),(1149,3416411),(1150,1121523314097250473),(1152,1139547611231748312),(1154,30907634083300994280117762705705803790),(1155,576496490189815840),(1157,136355549806721),(1158,6899915548465623064591),(1159,1085494517078286505),(1160,16644833409),(1161,138550948364315),(1162,133605831123122),(1163,1085495065290580110),(1164,16309174453),(1166,846824135369365576139118600214),(1167,856727655831573908873527427098),(1169,123155772080155),(1170,842269899086766219),(1171,96768163962895),(1172,9150670557827942449320),(1173,1035913683047768091),(1174,70370891841550),(1175,3948017606372419125262),(1176,3481969),(1178,138553498763357),(1179,15772237997),(1180,1135039063399211180),(1181,1080987070167130256),(1182,1117024659453255708),(1183,6494024117452704669832),(1184,9298244509318241452204),(1185,76171219020309195453202601),(1189,98967926169768),(1190,12080996520),(1193,136905372475516),(1194,1121528812057993369),(1195,455612715245090992391564951686),(1198,129207784136843),(1199,8670987641421523443881),(1200,4722830402015615115286),(1201,76473450479738445022986409),(1202,1139544862318485724),(1203,3481963),(1204,136905573990571),(1205,8560329705974331482318),(1206,11745468558),(1207,96218677321870),(1208,12483715218),(1210,7416487435123968778406),(1211,1080943079768596527),(1212,1932107467966832710),(1213,12618117945200002408470),(1214,8855301946026721869968),(1215,1085497267669557424),(1216,136904298930380),(1217,1089973925570625682),(1219,9298280542513307254996),(1221,105561438289947),(1222,1558308698827866138),(1223,9187577558973267247304),(1224,1121515067424448672),(1225,576520133112619050),(1226,9335147007963584798933),(1228,138554573168849),(1229,106115020226720),(1230,34155733468823776722804768),(1231,138555110105300),(1232,136905573990581),(1233,936843840987472008),(1234,995412079573213371),(1235,132506252378321),(1236,123709286916241),(1237,7896134311186147942553),(1238,1139543212648243404),(1239,954875282531164297),(1240,136353804386393),(1241,977398780709625990),(1242,3579082729848245190688),(1246,136905573990569),(1247,11678121999),(1249,1288077324331466777),(1250,414371851607998486),(1251,8633859946850014077069),(1252,563016481593032760),(1253,576514084792107040),(1254,70374918864922),(1255,139103053611165),(1257,3099408829990284967942),(1258,127007620407462),(1260,139104597278893),(1262,1441220604597829664),(1263,1121528814205935785),(1264,13356005721448725102671),(1266,3210107309380807507974),(1267,123709622419609),(1268,1558304301116940317),(1269,3948044635120364806186),(1272,38689205292379183065022478),(1273,224855966539786),(1274,136352327991353),(1275,85772108693537),(1276,515043509127709532471063355532),(1277,128658296430691),(1279,38689205310397982976507930),(1283,3408000),(1284,563003285641101341),(1285,15090724729618744590346),(1286,68727262290027),(1287,10551929466764516515865),(1288,1067482319471329453),(1290,70372704010266),(1291,1089982722804711563),(1293,53198971814729705948561548),(1295,13208413754460270772294),(1296,1121523315976634537),(1297,1049437680969285774),(1298,8560329705974331457736),(1299,1121530463943221474),(1300,1121530463808970968),(1303,9187577558973266985127),(1304,114857140314786375599358009),(1305,4462655053787590042416666524139660),(1306,190221686227003),(1307,9298276039463033012434),(1310,78623671582742),(1311,576524531696156759),(1313,623994323983012609882535231547),(1314,1139544312227045589),(1315,9335137998013805895860),(1316,8302007725051442626717),(1317,837755301188075542),(1318,2842752),(1320,98416425255046),(1321,1013416031379914897),(1322,1288072926284955665),(1323,76171182131347189663228077),(1324,1540297598853333017),(1325,1099011914909532372),(1327,11142761253862692487215),(1328,1855553419583291424),(1330,1094445086584299549),(1331,38689795655747387625971726),(1332,157236001480729),(1333,8966176092743968186543),(1334,864788446912512144),(1335,576508583206928409),(1336,9187573055923462873301),(1337,70370891874326),(1338,1058470170803527819),(1339,136902151184556),(1340,70373106712608),(1342,26297235985448174767718406),(1343,3210111814629904146459),(1344,614090803558139187331616596134),(1345,9335137998015013961932),(1347,106114751635601),(1349,68008755781826837803540616),(1350,563012083009781840),(1351,1121529911972421813),(1352,12416549032),(1353,5111768917014320726633079627792398),(1354,75264524642109967228846280),(1355,190223900885021),(1356,12081045672),(1357,9335169527061367455961),(1358,73449143430113391803678865),(1359,1058442131310518414),(1362,1842015679511912458),(1364,9150666003644001427535),(1365,1013416031379857553),(1366,1288077326546059289),(1368,1139544311555596466),(1369,139099765014685),(1371,1504313881341321230),(1374,25390357139784014084825094),(1375,9335174031760439386296),(1376,70372703862806),(1378,856757880894989669439354650646),(1379,118207768879242),(1381,576504184959090705),(1382,76171182131347189529133243),(1383,139100771745960),(1384,16980074664),(1385,76473745663680668939780263),(1386,1121528812326486185),(1387,133055068405939),(1389,1085496717980852429),(1390,132505379938449),(1391,136903762043084),(1393,175926222979104),(1394,136903761952921),(1395,1121502421899804825),(1396,9298280542513307295960),(1397,9298280542513911234761),(1399,136901614207129),(1401,1121523865061171353),(1402,1135044011537080521),(1403,576524531696156754),(1404,9298280541963484070064),(1405,62870636662092568835793031),(1406,7969808679346547925128),(1407,623997044361407791259610415304),(1408,9335137998015416770772),(1409,132506721845329),(1410,136905372475561),(1411,128104850071694),(1412,16443080872),(1413,9187582049376271794336),(1414,8301958157414907936913),(1415,435805674616520401644369838214),(1416,76473708765686172778922184),(1417,67706967170390784600113296),(1418,1711436585998639133),(1419,123160135016604),(1421,1085494517749383337),(1422,1121529913046376658),(1424,1117015867454570701),(1426,1094477525197996179),(1427,1099011913835520147),(1428,8892123369431062618246),(1429,76171514199766513923932334),(1431,134702590951592),(1432,9335169527061703000269),(1434,1121523315305160857),(1436,106114953052317),(1437,1540294300385599510),(1438,1540294300385599558),(1441,16712007861),(1442,130302598029450),(1443,70372703944730),(1444,963883583378350223),(1446,106115422847144),(1447,1040445325121503367),(1448,106114953126033),(1449,1558296054108479517),(1450,136902151200953),(1451,74962367014719950362837190),(1452,134155586912370),(1453,2744448),(1454,12550152285),(1455,134154512908402),(1456,576504738070741006),(1458,1058448728716075162),(1459,4722830401465389539342),(1460,869285997279043599),(1461,11585343440663269818383),(1463,328071086316460095474590004743319542161580),(1464,1523739),(1465,12550733981),(1466,11806479223652350337056),(1467,27179311110),(1468,123709890822301),(1469,11806492703664101392409),(1470,1819489987075645487),(1471,114910240563337),(1472,38689205292380284388638749),(1473,176482085502990),(1474,13577884615423382650984),(1478,1085463729074946190),(1479,8892141387679607881870),(1480,119311374639250),(1481,8486344543253510054022),(1482,124259378307186),(1483,12766200854577230307354),(1484,32039412254177976394047494),(1485,12766236898773518966810),(1486,1085463728604979342),(1487,1044962122311000233),(1488,114912791191690),(1489,1058470171071824010),(1491,10201341985),(1492,4722929486155219427360),(1493,136347831394396),(1494,563016481593196636),(1495,1040428282691272873),(1496,12953542824),(1498,846777586449307411857102946310),(1499,21072666674),(1500,544755278406032920444406988938),(1501,157232310493198),(1502,932341891634372743),(1503,117657878806671),(1506,13577312602188029632529),(1507,1441257442465218592),(1508,138554573168844),(1510,113259361722383),(1511,105560699969583),(1512,4665484109443757495728421985124487),(1513,1121528813467541680),(1514,3408064),(1515,576504186167099414),(1516,8486367044206531567638),(1517,131953878499355),(1518,1085496717980590253),(1519,571996610354788230786503475374),(1523,13577366650333306880080),(1525,827016490278240978391219650574),(1527,927847080649941007),(1528,129756332163184),(1529,106115422912680),(1530,1751941487941246982),(1531,102816283992218),(1534,1094503917571063974),(1535,8486466149785069477952),(1536,1094503917638443174),(1537,101716571013289),(1538,121510397894802),(1539,9335169526511208620205),(1541,1139539913509036205),(1543,138548934877277),(1545,1085495068646342832),(1546,1008908581582118970),(1547,10469777501),(1548,6510092344),(1549,1139543212648366256),(1550,1504261104783188038),(1551,1504261104783187982),(1552,102816418168989),(1553,16912228445),(1554,28723617905),(1555,1085494515534741673),(1557,113256610586695),(1558,435806883542358030672054009992),(1561,124258908258418),(1562,1058470170803527855),(1564,1121502421899878560),(1565,102816350888050),(1566,623994626140594960057253593254),(1567,12953542780),(1568,123709286932626),(1569,1040455770549117063),(1570,792729753027223687),(1573,96768768532615),(1574,130304208887976),(1576,8633913992795529773222),(1579,9335137998014611030184),(1580,1950129011758071840),(1581,1139543212648169641),(1582,1139543212648267957),(1583,1121528814205984944),(1584,17833426938439130822189073),(1585,1558304301116940314),(1587,1058448728514699406),(1588,1099011914909302964),(1591,1117024664621293736),(1592,1080981022584717456),(1593,1135035757279961163),(1594,134702188167317),(1595,15200693639618629533776),(1597,8929282580403937681553),(1599,1085491219280551951),(1600,9298280541963685331113),(1601,8634098642579275219111),(1602,208915598835809),(1604,131955220553809),(1605,576514083986317326),(1606,9187582063122851659957),(1607,9335142501614574313625),(1608,13824811023),(1609,13892960409),(1610,106114214731921),(1612,12987016787981905813536),(1614,13208337187767973437478),(1616,76171182131347189864710316),(1618,8707921672960638042284),(1619,623994323983120669881689301039),(1621,9298240006267967209642),(1622,9150639029324163661929),(1624,1630361895557521450),(1625,85772310077578),(1627,3506368),(1629,702640713217318928),(1630,62871780364736984255660168),(1631,8560262142083443261511),(1632,8892389116999019921579),(1633,1666395641519816791),(1634,8929151952371149840465),(1635,1058442681065791503),(1636,136355683213429),(1637,7453326875124634099821),(1640,136903225057464),(1641,842270998598623371),(1643,9298239982621621100591),(1644,9298240006267967250602),(1647,1080987069696835665),(1648,8671010152272834715817),(1649,1013416031379914905),(1650,1013416030842986649),(1652,70372703862798),(1653,576504186972405777),(1654,139101174399144),(1656,1139547611231748280),(1661,14362542103),(1662,1504330932227276814),(1664,1135039612953886896),(1666,12322888959833657655343),(1667,1585335794821431328),(1668,1288077326143430681),(1669,1121523315305357481),(1670,8117288054694178029595),(1671,4722659243235851083790),(1672,594280739987393359007137259534),(1674,11142887295272188502030),(1675,8855301948225745174700),(1676,73148720008360224731021484),(1678,4868293345967603203088656224075916),(1679,12322888959833724805134),(1680,7464550728467797665528642026471471),(1681,4612167947022185611293),(1682,1139547610560651451),(1684,98967926202513),(1690,1058442681200550027),(1691,9187573055923462873261),(1692,1121530463808970936),(1693,1121530462734844057),(1694,9187573052624927580329),(1695,10552627567043258761263),(1696,1094498968627724434),(1698,9187573055923462873297),(1699,579425760714622238660811366566),(1701,12322933991431280402446),(1702,1121529912375124149),(1703,66498779112442267255906444),(1704,9335137998015349260457),(1705,8523413689380864647334),(1706,1080949682677350433),(1707,534854781291756142804694270086),(1708,1013430876397371481),(1712,1558298802887548957),(1713,1121523864255791257),(1714,626470506330012834728263368848),(1716,8302025743848803926161),(1717,1117024658647949328),(1718,1013416031379906705),(1719,842266599142613106),(1720,213862125977699),(1721,1288061930967343126),(1722,1139543212648169648),(1723,1121530462734917785),(1725,8892344070006086434985),(1726,9150639005139001606187),(1727,1761358),(1730,1135043453593067613),(1731,105563586428961),(1732,842271545871089778),(1733,1008923976020402319),(1735,932341891634348167),(1737,1121524412400894064),(1738,119305401016352),(1739,11806564795893561024544),(1740,100949475365900790123339790),(1741,1135043458022514746),(1743,9297807593624872656977),(1744,11610996782),(1746,136905372786861),(1747,96218610016391),(1748,932341341542989959),(1749,6774919088357505564688688833855502),(1750,702640709861343247),(1751,1089956881932107809),(1752,1558314198265159709),(1753,70370891898894),(1755,102816485367922),(1756,55500015477384595388160786204945817614),(1758,5111711971772808855189187672096916),(1760,842269349196734606),(1761,1288072927291637782),(1762,10551929466763308433433),(1763,1139547609419391129),(1764,9335174031210079502548),(1766,1121530462130831532),(1767,9335174031209408135340),(1769,13208337187766832341007),(1773,8855491099955487432747),(1774,102814538539041),(1775,74962367014719950362878150),(1776,123158188490785),(1778,1558304301452484637),(1779,21072666666),(1782,16309305525),(1783,86446830016421184703684640),(1785,16913268865),(1789,7933050312382290796692),(1792,869290946692645017),(1798,1139544310817661106),(1799,8523413681683813367961),(1800,15033958433),(1803,62871558931738411075223692),(1804,34457559077345613054541847),(1805,4722659247634904252433),(1807,133605830647955),(1809,927825091357057057),(1812,96768432914478),(1816,8633913964753821999162),(1817,616566985868164852638690050200),(1818,9187347842403298279584),(1819,534854175943384603354314457224),(1824,1288142752789561370),(1825,9664323599),(1826,13825605647),(1829,190221686292539),(1830,414376249654509590),(1834,128105521250476),(1835,9003105611338009231545),(1838,1121528811319795872),(1839,101716906573961),(1841,15032918049),(1842,1761376),(1844,21073584187),(1847,9187451432341821718685),(1848,1121502421832769696),(1850,869290946088640665),(1851,106114617417881),(1853,927847086018904097),(1854,72544183262023823250645024),(1857,123158188458017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9439e86b501ed 0x1d2c3e280c90a1a 0x8b449a885f0dfe 0x6040218b0500e2) (w 0x2c4a038c4fb006a 0xc6c2fe820515ba 0x1c462d89651836 0xd4147801309f6)) (q (w 0x1f8a038c0550086 0x120c1f687d90e06 0x28404080230902 0x1534583820b158e) (w 0x359444685ef0bbe 0xc1c2cd89651836 0x984582801309fe 0x21c1f28e77192a))) (q (q (w 0x15429484fb001a 0xd41478071003a 0x39dc13081370086 0x13fc038800d192a) (w 0x156021803509f6 0x39dc64a8261017d 0x13ec00680350086 0x2b2c3ba407189fe)) (q (w 0x1c43fd87a71246 0x39dc0c08c9509fe 0x10c27d8035001a 0x14ac6418d4680e3) (w 0x24ac17b407783a2 0x1c543358c150a76 0x21e3ae869510ca 0x21c38a853b1021)))) (q (q (q (w 0xd1c4ba81d90eba 0x17f42558481068a 0x1ec31f83c90bbe 0x8942bd857f158e) (w 0x74429080130416 0x337c2118e7704c2 0x15448584ff192a 0xc1c03b852900ca)) (q (w 0x3413d82e100e2 0x10c00e803509f6 0xe3c23e837c810f 0xd1408584ab0bd6) (w 0x223470685a10c72 0x77c15480a10556 0x95c12c81fb03f2 0x1c41838077010e))) (q (q (w 0xb8413d8e770846 0x13ec27f800d192a 0x1540218035003a 0x21e347802e80e3) (w 0x19e4086810f01e5 0x18fc2f0868f0bfa 0x21c04082590af6 0x34d46d38009087a)) (q (w 0xc6c0c681c702ca 0x242c03880130676 0x9ec032805509f6 0xd4021801d060e) (w 0xc6c1168086817f 0x2fc0fb825b0102 0x1c401a827b060e 0x19402a84fb1216))))) (q (q (q (q (w 0x24404340bf8086 0x13fc11687c1010f 0x15427d890b00e2 0x10c3da80650636) (w 0x1960218307017e 0x10a05fc397054d 0x9ec03b40c9860e 0xc6c116806e81a7)) (q (w 0x19406480d30f6a 0x10c01a801d09fe 0x2343da406580e2 0x10c00e803501a6) (w 0x2345d387c4811b 0x22b2046c4fb00e2 0xc1449a88a700f2 0x17bc2a487b501ba))) (q (q (w 0x18942418477023a 0x7442ae8d0b05c6 0x2343e2852b0302 0xd4021805500ca) (w 0x1e627f84fb003a 0x1d641bf8509045d 0x24d424686ff1186 0x1f1403c8ddd060a)) (q (w 0x1c402a852109fe 0xd400e81810086 0x1e6046806509f6 0x2672046c071174d) (w 0xbec3da85850722 0x120c23a85eb153a 0x17bc2c589bd145e 0x216c1928c850c6a)))) (q (q (q (w 0x237c17181d1051a 0x1f043e58c990e02 0x1940c080710362 0x10c27d803500aa) (w 0x7403c852909fe 0x1e7200ec4d7011a 0x214645887d02f6 0x1c2c203801d0ed6)) (q (w 0x1f043e583f11932 0x15427f84d7011a 0xd403281810086 0x1f1403287d109f6) (w 0xe74301401d89f6 0x20d201ac01d0576 0xd43e840439172 0x191c00e81d30086))) (q (q (w 0x266a021ce650c9a 0xc543e840558502 0xb2400e4065803a 0x1e60b387bc80e3) (w 0x126468387010602 0x2363e787870336 0x2346a684751231 0x23600e8e6500ca)) (q (w 0xeb426584451c31 0x19a433c802f0306 0x21941ba88790df2 0x175c23280c98dfa) (w 0xc0431689351cca 0x10c00e84fb0626 0x154130404380ca 0x341898043031a)))))) (q (q (q (q (q (w 0x10e00e84fb011a 0x17ac16082c71bf5 0x19600e82bb00ab 0x24d4046c0c90fa1) (w 0x175c23280650bfe 0x37842798e65003a 0x152064c4fb0086 0x32402ac2a500e2)) (q (w 0x11f40a14071803a 0x246400e40c988ea 0x37416380c881bb 0x2f400e82c1003a) (w 0x11e40a3407180e2 0x11f40a240bd827a 0xb2c15e85eb08ea 0x19205ec01d017a))) (q (q (w 0x10c27d80710396 0x1f4445f87be80e3 0x7403885ef0bfe 0x13ec12f8de11cca) (w 0x15400e40718086 0x3ce45387d080ab 0x104c594852901a1 0x3cc24181411896)) (q (w 0xafc1658dfb0bda 0x740e984ff0bde 0x1c40068de11cca 0x13ec0e580bd126a) (w 0x68c06840f38086 0x74c27f84131652 0x96a068ce65003a 0x47a00bc01b002e)))) (q (q (q (w 0x104c59481a319be 0x13fc05e80f3002e 0x3784732801d03a6 0x72c02a8071001a) (w 0x34202ac04309f6 0x11d423e813f002e 0xb1415c82c30bd6 0x1c4006801d00aa)) (q (w 0x15602184fb0396 0x72c02a85ff00c9 0x156021801d09f6 0x231c3ea89eb0fb9) (w 0x19473e8c1480cb 0x2410582250d22 0xe40188259068a 0x11f421e80c90162))) (q (q (w 0xb1c290842908ea 0x38342f5830b0582 0x4c27f82bb1562 0x340218de1003a) (w 0x4e02a807109f6 0x14fc4a08c8910c9 0x14ac43d800900b6 0x24d46f084f303aa)) (q (w 0xef4111808c80cb 0x74c2eb84650346 0x37842798e65003a 0x24d4038800d0086) (w 0x2c9a046c4fb0026 0x192058c01d087a 0x399400e84ff011a 0x1c427d800d0086))))) (q (q (q (q (w 0x156058801300aa 0x17a414d82a5089d 0x3784732801d00aa 0x13ec00989350086) (w 0x4c16f88e08027 0x4e00e82c9003a 0x27743e784990f15 0x217c4e586b90e7a)) (q (w 0x378473289f509e6 0x13ec49a80130086 0x30644c589cc80ab 0x10a460b89f509e6) (w 0x18b42ff82bb0bd6 0x10c732801d00aa 0x11d44d040138026 0x4c00e85fb0bd6))) (q (q (w 0x1c0403c87d080ab 0xae431384830a1a 0x13cc7328055054a 0x742fd80431bc2) (w 0x13ec0098035126a 0xd600e83090027 0x74009831d1845 0xf343e040559cca)) (q (w 0x21943de8ce9146a 0x2f5447d805509e6 0xd427f8e650086 0x3741608dfa806b) (w 0xd40c68e830206 0x7427d80430026 0x7618982608027 0xd62c08c4d0b11)))) (q (q (q (w 0x37a021c3731001 0x26043144055807a 0x14a4510803480cb 0x1e613f8ad480e3) (w 0x1f1a046c5fb144d 0x4ba058c46d1856 0x300a05ec3070622 0x39c070813d05fa)) (q (w 0x13f43c640c9806e 0x170a068c41100ea 0x3762a78d1f0dae 0x334067809500fd) (w 0xc540eb89a90406 0x13ac1408d6d0632 0x2352079c4e709c6 0x74c17089e700aa))) (q (q (w 0x3e627384e309d6 0x1ea449e80dd0f61 0x1e8a06ec1910f5a 0x2f343b580dd0322) (w 0xfd40c887ac81bb 0x228c4d88664821b 0x347c36d884d059a 0x1f2208ec09108ca)) (q (w 0x1f2c3ce876b086a 0x4c61148640823f 0x4ce3e48a4d18c5 0x75a09bc58d17cd) (w 0xb465f405580aa 0x2f140568d4b0a9a 0xfd449886770dba 0xb0c09f402d84e6))))))) (q (q (q (q (q (q (w 0x7f402a40ad828a 0x268c03f416583ae 0x145427384eb00a2 0x2b443cf40518a2e) (w 0x5c60fe814d02b6 0x2b4087868f0315 0x20427985130a2e 0x5ee02e83b682e7)) (q (w 0x7f40b881731531 0x14542758051019e 0x49c71b40518a2e 0x33411f8003000e) (w 0x13ac27d8051018e 0x145c28a84e709c6 0xc09340518a26 0x2efc0ea80c700fe))) (q (q (w 0x51c0a280df01fe 0x138c27584fb00a2 0x144c28b851509ce 0x13cc7218d0e80a3) (w 0x1442758d8704be 0x2b20b8c7bf11ce 0x1bbc11e8165021e 0x144c28b84e30d0a)) (q (w 0x1443b388d51b0e 0x298427584fd0f46 0x361c27981710f42 0x2b6028825f09d6) (w 0x5960a382c701bd 0x292a0b8c6b905dd 0x144c28b8145021e 0x13ac0288d8709e6)))) (q (q (q (w 0x174408f88e682e7 0x7dc0eb823b0436 0x13ac28a825b04b2 0x19a465b41818586) (w 0x361c27e8bcd005e 0x6043da41a389d6 0x13cc5e341818346 0x19e434286b9059a)) (q (w 0x5cc0c0813f021e 0x1446c385130a2e 0x39520b9c0ad09d6 0x17442e985a90582) (w 0x361c279833112ee 0x1efc5c187b5059a 0x145427e87b5179a 0x2a420c0c4eb1b0e))) (q (q (w 0x96c12c81f7042e 0x2b40b981650302 0x144289851709c6 0x2efc71b40ad89d6) (w 0x13f402880ad0552 0x145c27184eb09f6 0x2c043ef40518a26 0x21434583c5005a)) (q (w 0x1b045e340ad94aa 0x5962798b530df6 0x17ac214879d0f7a 0x240417582b9058a) (w 0x80c26888d5071a 0x13ac1668d870a26 0x214217874682e7 0x6063ea876d0fc2))))) (q (q (q (q (w 0x5942178a790fe5 0x6043ce84f309a2 0x13f46c380ab02e6 0x13ec3e184eb09a2) (w 0xe446a4165859a 0x596028816502e7 0xe3401c80ad0ed9 0x1f543e988d5029a)) (q (w 0x13ac26884fd0f3e 0x144289851509c6 0x9bc168826a815b 0x20bc19681a90d9a) (w 0x6a43d541818f5a 0x6042e9889904be 0x1ae42158a350726 0x24bc3a388fb005a))) (q (q (w 0x214343868b0d0a 0x13443b5836b14aa 0x56c27985130a2a 0x14401c838d09d6) (w 0x144c1c6862911ce 0x59427d87c300a2 0xb63df88d5015a 0x2b627581731b0d)) (q (w 0xb446a803d159d 0xb41858051015a 0x22e2016c051015a 0xb6016851701f2) (w 0xf63bc81910f55 0xde404880f30f09 0x6140c58a5913ee 0x1bec37a84070dce)))) (q (q (q (w 0x33ec3e184d10996 0x13ec2758517005a 0x10bc3e6405189fa 0x14627d87c300a2) (w 0x1e643f1818f1c99 0x235c52c40ad8f62 0x17ac18384290cf2 0x2edc3de40f38f86)) (q (w 0x3cc343829b1192 0x26bc33340f38cf2 0x192c56540f9851a 0x3cc3b287830f2a) (w 0x3ce4fb80ab19f6 0x21403383511a95 0x1dfc3d88799105e 0x1a2c34086dd01e6))) (q (q (w 0x3e44fb86790d0e 0x269407b80ab11ce 0x7bc4c8863b0c7a 0x33ec3e184d103ae) (w 0xb418c8515062a 0x138c27385170a26 0x2b2033c4fb09d6 0x2ac0288833085e)) (q (w 0x1f0c2688991134a 0x145c289802d19f6 0x13ec27584e309ce 0xc6418a81d700ce) (w 0x4bc2798a4a80a3 0x13ac016805100cf 0x2732079cacf015b 0x1e5c3c1842f029a)))))) (q (q (q (q (q (w 0x134407986d9022a 0x144279802d09d6 0x1b8c63387aa81e7 0x1ebc6e2842f0f6a) (w 0x5343d287a30f06 0x2b44968a730102 0x4bc26884fb09fa 0x21e433484eb005a)) (q (w 0x1e0a056c05109e6 0x2445dd87a51b8a 0x13ec67d80ac82cb 0x27d2056c0f3005a) (w 0x1e2a079c2cd0d32 0x4543608173865a 0x4bc2798a730d2a 0x13ec01680510f86))) (q (q (w 0x6062758acf0156 0xb4056851301e5 0x26f2079c18100a2 0xcb44c541818bee) (w 0x239c09986950d82 0x4bc27984d10c5a 0x14401689f509d6 0x144c05680f30302)) (q (w 0x6161b4838e8267 0xb467d84eb00cd 0x2ffa033c4fb00a2 0x13cc24788d9065a) (w 0x68e3e187cf0d7e 0x2b20b9c4f302e5 0x16120d4c1330c6e 0x319c111863d02f6)))) (q (q (q (w 0x5ec0cf87b482f7 0x1afc0b981a309c2 0x5ec3da417393ea 0x6a40b986691b86) (w 0x316c4738cfb00ce 0x2b407981810266 0x144c28a84fb09fa 0x13ac0168051025e)) (q (w 0x1f0a016c0670616 0xcba028c4fb14de 0x1b040c98ce916d6 0x33a2033c6950cd6) (w 0x19c0c987b50122 0x2ac27987bd0f3a 0x247a033c4fd0f82 0x1efa056c4f3149a))) (q (q (w 0x244714406780ce 0x26a440f40f38102 0x5ce20d881e8267 0x5ee43c86691c81) (w 0x317452289a7148d 0x3da0cfc02d0b36 0x24143a641a3934e 0x21c6d58d6b1552)) (q (w 0x29ca043c0910f86 0x8dc6ed8d7d0c96 0x1ba434586dd010e 0x2ac67d89f70106) (w 0x20e3da809104be 0x16fc2028aa90de5 0x19ac3eb803c810f 0x5ec33486df0df2))))) (q (q (q (q (w 0x2ac04388790d2a 0x21643bb403d8122 0x372043c77b0efe 0x14d43e540dd821a) (w 0xf4600808701ba 0x24404180df0906 0x7fc10083370f6a 0xccc13d828d03ea)) (q (w 0x20e05587c304be 0xa52043c74d10f1 0x37e04380dd869e 0x14a465281e11501) (w 0x26a46ac88d8821b 0x21c06f834f038a 0x6a605586790cd2 0x26a428f84bf01f1))) (q (q (w 0x1ed207cc18d13ee 0xbdc1058211175e 0x232443c85bf080a 0x6a43438669021a) (w 0x339467d80f90cf2 0x75c0d188e70106 0x17dc2fe83190c72 0x13ec3e184fd0bde)) (q (w 0xb403383150156 0x34c03787b48107 0x1be63484fd0a52 0x21a0d8c9810301) (w 0x19e446c8669069e 0x2ac24189e719f6 0x118c0d441b98f86 0x10a42f582ab01c6)))) (q (q (q (w 0x1b9c043834f08e6 0x6a633c86890cd2 0x33ec3e38c9501b9 0x16840d881b90352) (w 0x1f0c037852b033e 0x75c31f8c690156 0xc5427d808313b2 0x1082037c02d00ce)) (q (w 0x32541708c7100aa 0x474043405583ae 0x300c0c587b50cd2 0x35541468aab01e6) (w 0xf9402a8cfb13ee 0x75c05587c30a3e 0x15627e84fb031a 0xaac067800700fd))) (q (q (w 0xa3455585eb0406 0x279c07c89f708a2 0x14a42bd80550a32 0x31a431f819f0b42) (w 0x13ec04189d903ae 0x6340168067062a 0xa3c58d405580de 0x339412f803c810f)) (q (w 0x13f44ca80f9192a 0x15406987b500de 0x20c4ec81d718d2 0xb4033831509f6) (w 0x339420d89f6807b 0x14ac01e828f010e 0x27640eb8c6900aa 0xb403383150106)))))))) (q (q (q (q (q (q (q (w 0xa344fb403d80de 0x63401e8d771872 0x20c4ec81d700de 0x239c0168067062a) (w 0x1b9c4bd87ce807b 0x35cc3e680558d12 0xf43e187870f3a 0x1bc467284fb19f6)) (q (w 0x1f6a037c7bd00ce 0x11cc241834f1a16 0x14437385bf1676 0x29a4217818f0d12) (w 0x2ac3c487e10f3e 0x13ec67d87c3007a 0x1bc0338ce511ce 0x342c06e87c680a3))) (q (q (w 0x30e40c681c50a36 0x20e27d80ab0f86 0x20c02a8d090f39 0x13ec6728cfb0f86) (w 0x146c685833480ab 0x192c4198c39038a 0x13f46d7882d14e6 0x20e27d8ce519f6)) (q (w 0x14404180550f0d 0x19c67288e700de 0xb3a028c03d0156 0x1be2a48055868e) (w 0xcd2041c0df1552 0x236459d83470a92 0x13f404186290906 0x1a2437386690f86)))) (q (q (q (w 0x33ec0c5868b0dba 0x22ec473809109f6 0x2ac27e8cfb13ee 0xf9428f408389f6) (w 0x14bc1a38c8f059e 0x70c0168e0f0a92 0xa7c0ed87c6810f 0x33141e940d3853a)) (q (w 0x16241c880d317d6 0x944043852d1a2a 0x232435086dd05ea 0x1a2c105820d041e) (w 0x13f40c588cb0d0e 0x7f410080830f7a 0x1ed4048825f03ea 0xa3414788e704f6))) (q (q (w 0x19c055803d00a2 0x1f22043c4fb0f86 0x21c0878145191e 0x20c0e187bd0d3e) (w 0x8043da88e70122 0xa3c0fa81fd03fe 0x14412f827b051a 0xf601e80ab00ce)) (q (w 0xf601e88b900cd 0x19e40c58b6913ed 0xc6c27940518156 0x19e334803d10f2) (w 0x1efa041cb510ed5 0x56c55680878636 0xf427d87c300ce 0x29144b140678f0e))))) (q (q (q (q (w 0x19c3de40d38b36 0x37618d803c80cf 0x152206fcb5b0ba9 0x14ac10081f51692) (w 0xf1c52d80c7019e 0x3e619f8343077e 0x18e407c81730b5d 0x6dc01684fb09fa)) (q (w 0x19c01b803d063e 0x31c02e83c881f3 0x4cc4d4807501a2 0x6dc01680f9148a) (w 0x3460338037007a 0xd243ed820f13c9 0xf5c68280b1049e 0x1a5436f86eb0d4a))) (q (q (w 0x1ed4053800b10f2 0x97c13e84830102 0x147c063839100ba 0x239c08683c9019e) (w 0x1d7c2d080750822 0x1f0c01684fd0756 0x13cc01e81b709f6 0x2e033803701ba)) (q (w 0x17040c582671315 0x1cb443c8d110cd2 0x4fc2c5810f10be 0x279c522810507ca) (w 0xb43168133103e 0xf403381b709f6 0x239c04880dd09e6 0x312c42887b501a6)))) (q (q (q (w 0x3ac0fe8205024e 0x41409f8463028e 0x4cc4f383410bfa 0x13f401b80d10016) (w 0xc7c03381b7005a 0x21f2005c4fb007a 0x19a43ed87ed033a 0x214279887914ce)) (q (w 0x1dec0ce8cea8163 0x34627987df0fe2 0x56c3df819d1081 0x3443b584f30f7a) (w 0x279a07cc0dd11ce 0xb428f80f70b4e 0x43601e8067036e 0x307c3f7819d1bdd))) (q (q (w 0x21e404286690dbe 0x37c4b58b6f0f6a 0x17241f284f3010a 0xfc5ea411d8b8a) (w 0x16d408e876d0cfa 0x183c73d817a807f 0x118c214803f023b 0x17f4522810501a6)) (q (w 0x43428c89a7081e 0x13f40eb800b01f2 0x13cc03384fb005a 0x2e01e831f01ba) (w 0x1daa01fc4f30239 0x1daa04cc4f30132 0x26407cc7bf033a 0xf4c2218a7e8133)))))) (q (q (q (q (q (w 0x6744d3818707aa 0x1f4c3b6810d010a 0x19a427e803f0132 0x37427988790dbe) (w 0x19c0b984fb0f86 0xfe005802d1662 0x75c01f83e50219 0x152201fc03d063e)) (q (w 0x4fc10281f70ec6 0x2661a08105028e 0x27540fb81e31aad 0x13ec27e80991622) (w 0x6dc0168c8f0a3e 0x2c42086c03d00ce 0x13f41c3803718e2 0x118c0758440823b))) (q (q (w 0x1dda099c105027e 0x16ec058877f0a9e 0x18e409989a901a2 0x43429686010b16) (w 0x323c28f83e5023a 0x19c0db802d09fa 0x24c401f88e7007a 0x2c06e84f30c82)) (q (w 0x2e6a01fc4fb0f86 0x2f5447d84fd16e2 0xfc27d87c301ba 0xf418f81d70016) (w 0xfe18e803c8017 0x14b2058c6391b99 0x3460eb8601166a 0x244086cb070f69)))) (q (q (q (w 0x2cd431485d50102 0x12e428f83e505ce 0x34443c86df03ae 0x13cc27e88e70162) (w 0x2c25c851f01ba 0x19c0db802d007e 0x373c27d803d063e 0xfc00584b9063e)) (q (w 0x1dda005c03d00ce 0xd3c1c08043178a 0x24c422c8b84807b 0x18a4279854d0c82) (w 0xb9c13189bd060e 0xfe016800b09fa 0x432021c3110015 0x24b46e180678102))) (q (q (w 0x33ec058c8790cd2 0x4bc27984fb11ce 0x376486892c81a3 0x18a447381f709e6) (w 0x13ec09780d119f6 0x2c18581d7007e 0x374473403f8086 0x13ec0fb8cfb017a)) (q (w 0x2c18384f30616 0x349429540438972 0x37246788abf01a3 0x37600584fb0bee) (w 0x1f0c67d86eb1239 0x4762ae810d90f2 0x12e425780dd0219 0x2c18384f30906))))) (q (q (q (q (w 0x14ba099c04309f6 0x4cc51289810b42 0x37408e84b509fa 0x120c25c8043095e) (w 0x13ec005830709e6 0xe8c01180a08267 0x78412e8c7b11fa 0x19a40b240a18446)) (q (w 0x14bc05087b510f2 0x47425a8a251302 0x2f408684830972 0x13ec27e81330622) (w 0x120c005830709e6 0x12bc02180dd0972 0x75c183803f11ce 0x260a01fc00b0616))) (q (q (w 0x1524011800900b2 0xaa40f08baf0402 0x31ec4af8c670a5a 0x2fbc6d940438446) (w 0xc440c686530f42 0xd8c4d9837b0a3e 0x1ae4005802d09fa 0x28627d84f310be)) (q (w 0xec063851b071d 0x146c23140bd882e 0x37640f8d1d020e 0x13cc2dd854d00dd) (w 0x14225898280df 0x15243b48a5e820f 0x43627e855f017a 0x4765e68d87030d)))) (q (q (q (w 0x1704037825f1435 0x47406e83e50a3a 0x168431c810d1622 0x257435b852d0b16) (w 0x5240b1805300b2 0x1b7c33484411306 0x1a9442f872d196e 0x41c05084f30d2a)) (q (w 0x75c02187b50622 0x2c27d88e7005a 0x3472029c03f09fa 0x18e423185190a36) (w 0xd0c1d2807f0b0a 0x2c188802d09fa 0x2d142af80bc80df 0x1be03786071622))) (q (q (w 0x52407080ef023a 0x1ed465b8669005a 0x2c188803f0086 0x13f40038ba30a5a) (w 0x10c016806e80ff 0x14b40058311007e 0x1772037c4fd1746 0x38c0378d3f085e)) (q (w 0x1fc17f829b01e2 0x1c5d180a70a42 0xc4408380a100a6 0x19a45ea87390f86) (w 0x75c02187b5196e 0x14e27d84fd0016 0x1da43bd819d18b1 0x36ca037c7f109e6))))))) (q (q (q (q (q (q (w 0x2643d6807f8326 0x147c1f289a91a22 0x323c03780370382 0x1fc40488a0f0f2a) (w 0x1a5433480531016 0x10c3da84f3196e 0x13ec473802d03ae 0x2c18384fd0016)) (q (w 0x1efc133875280a7 0x1a5435288e70f96 0x75c02187b509e6 0x13f4029820b0016) (w 0x1eb4048807e8087 0x10a029c4f30fe2 0x2c185800b060e 0x23ec0348b9a8087))) (q (q (w 0x1f0c27e806f97aa 0x1bc3e1407f89f6 0x13ec021800b0622 0x10e005830709fa) (w 0x1be09781731b0d 0x2c183831100fd 0x1f9c6e2878a80ff 0x20fc3da81470fd2)) (q (w 0x97c0fe827f03fe 0x1bc28e8d510cd2 0x118429688790622 0x181c54d81d701ee) (w 0x25945418c5d09e6 0x2cc403f83070b36 0xb427d84fd0086 0x2eea021c03f0016)))) (q (q (q (w 0xbec3e0879d01e6 0x19a412f8d7b122a 0x1bc2798879107e 0x10c18581d709fa) (w 0xb400583070622 0x1fe00583070f7e 0x106c5b78d970f69 0x20fc360825f1636)) (q (w 0x1fc3df852b0d2a 0x13ec27e80d300de 0xc2c0eb83110086 0x2c18384f3005a) (w 0xd0c2d381a2805b 0x2c18581d7005a 0x95406482fe805b 0x369c6168009110a))) (q (q (w 0x1dac3da81c1124a 0x1f2c4fa82730ca6 0x10c01f832d065e 0xb418384f30622) (w 0xc2c0eb81f503f2 0x244251403f8016 0x13cc399803e8087 0x1f2a01fc00b060e)) (q (w 0x1a14021406f8ca6 0x128a037c06f0d72 0x1ed443c812d0cd2 0xb4473803f00de) (w 0xc2c0eb830709e6 0xc44125800b0622 0xc1c3df800b060e 0x64c3d6402d8016))))) (q (q (q (q (w 0x1ae44298658807f 0xb34102832d017a 0x1efa037c4f309fa 0xc3c005407f860e) (w 0x1c3c405400b805a 0x99c400882d104a 0x1f9a016c4f319ae 0x175c57540999c46)) (q (w 0x2f644986268143 0x1f6a064c6470eb5 0x21a206ec7dd0a46 0xef400640e38916) (w 0x4364428b6481e3 0x93c105858519f9 0x1cdc39686a511ee 0x4b62f7844c823b))) (q (q (w 0x208a099c0310f75 0x5962bb85790b1a 0x4fa0b9c26518b1 0x5cc3bb419f88a2) (w 0x6a63dc89068347 0x1e520b9c1730d29 0x270a0d8cbdb155a 0x67a0dcc79b1226)) (q (w 0x2745c9419f88ae 0x386c3b841c58006 0x2f342ea81c78fce 0x72627986410dba) (w 0x15b20e6c1d312f9 0x1b320e7c38d040e 0x193c65541db89ba 0x17cc2928af683c7)))) (q (q (q (w 0xe5c33089d30e22 0x97c07941e98732 0x1b8a0f7c73f183e 0x55a0ffc4db0856) (w 0x88c0f1415796f6 0x134c1f586cc83c7 0xf9c24989cb10d2 0x2922104c8791162)) (q (w 0x51a106c4b915d6 0x7c364420f82f2 0xb7c6b1421f804a 0x7440fd8c508443) (w 0x10c408b8ac4844b 0x9641ef85888453 0x8be0da8e00845b 0x8ce10081f50a91))) (q (q (w 0x26a211bc5c709f1 0x1c7c09b423f8bf2 0x56c0c541378aea 0x148438b8536848f) (w 0x93e3168a370c82 0x174a129c5f11419 0x2d6c60e4255844a 0x9cc0ce88b484bb)) (q (w 0x9a651889dc84cb 0x23b2135cbfd0f99 0x1f32137c4d309aa 0x19443e2416782ce) (w 0x193428842958f96 0x24b40a586828537 0x52e4968dad14e6 0xa96279830703b9)))))) (q (q (q (q (q (w 0x1f42153c6ed0fa1 0x13ca157c7cf0c86 0xa3c4a142b98602 0x13cc19c830303ae) (w 0xb8c5f984f2857b 0xa9427982b9057a 0xae43a782a6857b 0x13cc15e833b054a)) (q (w 0xc1c27942a583ba 0x30fa15cc1dd054e 0x13cc36a87cf0c86 0x24443238952857b) (w 0x13cc3de82bd0f8a 0x1f2410882a50572 0xa9637889108423 0x318215cc6d5055d))) (q (q (w 0x2c15342bd8322 0x348c4bf87c0857f 0x1f4436282450f3a 0xabc17187c903ae) (w 0xb042798df30422 0xf9438c87d48587 0x17442a687c309fa 0x1143ee8d0109f6)) (q (w 0xb8c0eb82451b36 0x13cc16082c31b36 0xae4279833b1be6 0x2d5419d42c39be6) (w 0x13cc6f982b90586 0x2cac3e342b9855e 0xae402285d70a5e 0xae615782491be6)))) (q (q (q (w 0xc4c3de82bd0f39 0x97c3b5874f0602 0x13cc10882b90526 0x842149c00b0423) (w 0x84614984f3054a 0xa52149c6df1a3d 0xa9c10882a58016 0x14a466c42118422)) (q (w 0xaf629485688573 0xa26144859f0b49 0x2d0c2aa85c71a31 0xa240eb899b0602) (w 0x13cc72e82110492 0x11615f80450bae 0x11602286d5057d 0xc542794289855e))) (q (q (w 0x11439142bf8512 0xafc67684f28587 0x1c8a15fc045055e 0x84402284f305b6) (w 0x17d2162c289057e 0xb0c3af80d3060e 0x11415f8289058a 0x116108824909e6)) (q (w 0xa52069c28f19c9 0x1bc46f94211808a 0x84627980450422 0x2442123c091048d) (w 0x2442022c0450422 0x2146cc42118016 0x84437882a48513 0xa3e157821189e6))))) (q (q (q (q (w 0xef214ac211054d 0xcec72e8a771b4a 0xabe1088df2854b 0xa0c15786d50549) (w 0xa3c27980450f6a 0x29da152c211054e 0xa94147833b0472 0x1143da84f30506)) (q (w 0x11436a8df2808b 0x1161478211052a 0x1ab2108c0130f99 0xf9428f84d1025a) (w 0x264c290820b03de 0x259c36e858d13c2 0x62a096c0450c82 0x19c403541ef8156))) (q (q (w 0x8d402480a901f6 0x5ac31a82b70856 0x137c54b883f02da 0x217c3a5867f0d72) (w 0x29a45dd8a0711f6 0x29cc08b88790cd2 0x1f44024c045029a 0x92c3ce83ab0016)) (q (w 0x694407406b8f7e 0x1ac3d287f91012 0x2c27e87bf0026 0x1241c984cc80d7) (w 0x202441584df029a 0x11450388fb0f56 0x9741f2881e8153 0x1344235879b0f02)))) (q (q (q (w 0x133c53989c314aa 0xe5c0a689e9101e 0x19a450388fb034a 0x2c009804510f2) (w 0x1efc03580a90f3a 0x1ae005824b0026 0x53402483950999 0x1e8c3fc87ff09be)) (q (w 0x281c47d806b100e 0x13f43df80130496 0x1332035c0450016 0x19fc47d816d075e) (w 0x53442f8a070092 0x1efc125804509be 0x1f443ce80130f86 0x24434640138016))) (q (q (w 0x377c2d94049808a 0x25b471a40a98a52 0x348c3de40fb91d6 0x1f243e881dd0f3a) (w 0x5b61408ae682d7 0x75a0d2cd8b0019 0x33c039817902ee 0x12e428f8b790072)) (q (w 0x263a0bbc4b9056a 0x105c20d8071047e 0x26a40308d4e80e3 0x18620883a500ae) (w 0x1f440ee81370f95 0x35144b687b50f92 0xc3463485210a56 0x35dc2a681d700d6))))))))) (q (q (q (q (q (q (q (q (w 0x17e415a8623137a 0x4de005851907ca 0xb340c5810f113d 0x1ae4334832b01e6) (w 0x2b4016885f10f2 0x17c40687c30f6a 0x1b4082817f0292 0x239c005851509f6)) (q (w 0x147457384fd0836 0x2442ea402d808a 0x1b7c690854d12d6 0x217c43c80530e5a) (w 0x14bc00583e509f6 0x17e02284fd11ce 0xdc69d860503ad 0x96410c893f15de))) (q (q (w 0x2b9c016805f0f6a 0x1b64d4841b0a3a 0x2b616f86051a75 0x1ed420d8b5100bd) (w 0x8f468b41dd9a52 0x77408288a5028e 0x146428e80c11a52 0x1ed20eec0ad0836)) (q (w 0xb4036805f012a 0x106c4d481dd15ce 0x36840eb402d8a3a 0x1754036c08118fe) (w 0x23ec1f284fb09de 0x13f443c86df17aa 0x4fa04ac0450016 0x8661548b7f177e)))) (q (q (q (w 0x39ec3b881730fcd 0x5d43da8bcd0baa 0x1b7c04a81050432 0x1f342978a9510f2) (w 0x2b41a083e509f6 0x146427e8c7104c6 0x256022851d15ce 0x1ed45e68db90391)) (q (w 0x86443c81750dbe 0x1ac3138105059a 0x13ec04a85f914e2 0x31c413180ad07ca) (w 0x1474573851909fa 0x39ec0e3406b808a 0x1fb204ac04509fa 0x1a5436f8d1f0346))) (q (q (w 0x5ce02287c310f2 0x347c3bb819d0fd9 0x25443c81730dbe 0x17e431387c3059a) (w 0x1ed42d28c5f179a 0x1ac0eb888f0b3e 0x14741f284fb15ce 0x13f46388263015a)) (q (w 0x29b2035c0450a32 0x188c2308219171e 0x1ac2e5894b15e6 0x13f40568c7104c6) (w 0x1ae28c851d09f6 0x18a415a82e71531 0x1ac28c800b130e 0x1f4466580be812b))))) (q (q (q (q (w 0xaac09c87c90f96 0x296c2f585210a7e 0x13f400584fb11ce 0x8f414c40bf9882) (w 0x25410082e50273 0x4e20d1c06b134e 0x26ac58441398402 0x13ec27e8d3b0272)) (q (w 0x254100806b134e 0x2f340b940958346 0x49c62587b501f2 0x81c0a3814501fa) (w 0x13f457f85690026 0x25457383e50016 0x269c4738cd10a3a 0x1ac27d85190c52))) (q (q (w 0x1da408e8b848273 0x5ce3da811d979a 0x68e27e854d1896 0x68c0a2801702e5) (w 0x147404a8ae707ca 0x10841da83bf0a9a 0x146431489a719a2 0x355a00bc4fd00d6)) (q (w 0x2b9c00980170082 0x334427d851d012a 0x5e28c8139166a 0xb2c0a08019028d) (w 0x4e459a80170c12 0x14640058d3b19a2 0x4c200bc06b0a3a 0x15344d3804509fa)))) (q (q (q (w 0x1ac28c800b130e 0x6628e809515ce 0x96a08ec4fd0239 0x4743da80bf0552) (w 0xefc1da85290a7e 0xe1430f842114b6 0xf9427d84fd0a9a 0x19243de40bf9a6e)) (q (w 0x30843df87d101f2 0x25b4009800b0102 0x27541b1411d83ae 0x13f408e81e70a92) (w 0x3e4198411d89f6 0xf5437086c10f7e 0x96c3da8bcd0ed2 0x13f42a483470046))) (q (q (w 0x5c2098c04511ce 0x214c3b587bf01f2 0x1ed45e6876904a2 0x47409881d903ca) (w 0x640eb8d37017e 0x2b9c03583e509fa 0xb7c166851d012a 0x66022801705ce)) (q (w 0xef400282170b31 0x17545e687b50826 0x13ec29588790dbe 0x2fe02284fd11ce) (w 0x1efc3b5819d0351 0x269c02280bf024a 0x2fe16683e503ae 0x2fc57a89a715fd)))))) (q (q (q (q (q (w 0x5c16f82e70032 0x2c035809515ce 0x29e200bc51d0a32 0x4cc0f54019808a) (w 0x96c04085d480d7 0x175204ac4fb024a 0x13ec04083db006a 0x2f2430040bf87ca)) (q (w 0x13f420d84110016 0x77404a87b4823b 0x1ac08e85d50122 0x239c28e83e505ce) (w 0x263c23080ad0a5a 0x1b7c28c841715fe 0x2c00b841b10f2 0x15a2035c04509f6))) (q (q (w 0x1ac3148147006e 0x2c57f898f08c2 0x105c20d851d0a32 0x28fc3e6406b802e) (w 0x25ac2908095808a 0x1ac27e85ef0c3e 0x21ca056c4fb0f86 0x15343da8053179e)) (q (w 0x38c43f24133808a 0x1efc01f86190b76 0x290c3e9403f808a 0x217c396803f0032) (w 0x4cc54f82590416 0x4fc6de80c10166 0x3bc07581d717ee 0x118c2a6844115ae)))) (q (q (q (w 0x2c27e80ad0c46 0x239c28e851507ca 0x1ac59a80170836 0xb9416f82cd0a32) (w 0x2200cc04509f6 0x77402f87b51886 0x414172852f005a 0x1ac1a280190202)) (q (w 0x5c20b84110836 0x2f7c1208d3480bf 0x13ec01a86011742 0x13f40eb8411082e) (w 0x14fc3a28132815b 0x188c02f81d7015a 0xd1400c810508c2 0x13ec27e82df05ca))) (q (q (w 0x239c208841707ca 0x1ac59a80170836 0x2543e140198a32 0x31dc029405f8a42) (w 0x1804030858b10be 0x2a7c3da805f006a 0xf9427d84fd03ae 0x2cd420d88e70a2a)) (q (w 0x18a42a685ef00d6 0x51c0608ae70166 0x34ec005860908c2 0x147400b80190a32) (w 0xfc5394053808a 0x217c10580ab0e5a 0x1c1c5fb817f04b2 0x29440eb800901ce))))) (q (q (q (q (w 0xd8c029852f005a 0x2cc01880b715ce 0x5040a3810f0182 0x13ec27e860908c2) (w 0x147428a83e50016 0x2cd400b84170836 0x18a42a68d3b00d6 0xb602285190032)) (q (w 0x34ec01686051351 0x34ea00cc0170032 0xb600c8017047e 0x10ec1868121026d) (w 0x17e4082846302fe 0x18403980711352 0xb9c17281d70026 0x5c00c82b5005a))) (q (q (w 0x146428e851509fa 0x95c0b587b4802f 0xc0c63489690a7e 0x5c1748287062e) (w 0x263c311800b11ce 0x26f40eb841b082e 0x6c43f840198a32 0x26a42fc8018805b)) (q (w 0x263c15c8b0e8033 0xc03185f9137a 0x2e841ed8057068a 0x105c208801900e2) (w 0x147400584fd0836 0x52a00cc0170a32 0xba418b830313ee 0x223c3da804519f6)))) (q (q (q (w 0x6400b84fd18e2 0x146427d89bd03ae 0x296c4d382bc807f 0x188c4de8385007e) (w 0x2d8201fc51909f6 0x2e8444687b5179a 0x8f449b82450722 0x11427e88e707ca)) (q (w 0xc34181801280a7 0x1efc07c806e80bf 0x1b2459287b50416 0xda4609834500fa) (w 0x1400382a902be 0x300400981fd09fa 0x24e2030c4fb03ee 0x2ee417e8585134e))) (q (q (w 0x145400584fd1742 0x304c0f840638a3a 0x1ae005822702c2 0x1ac030810900c5) (w 0x4c00580170646 0x75c0fe851d1322 0x17e430f801900a6 0x1a8a030c519007e)) (q (w 0x19645e68bd90526 0x1614479820b0f6a 0x18420783bf11ce 0x33ec191806b1742) (w 0x7f40098c010f86 0x14c0eb899103ee 0x13f401f85f90c3e 0x14741f2800b09f6))))))) (q (q (q (q (q (q (w 0xfe00c80170a32 0xbf412d82f302fd 0x145428e84fd0456 0x13f40988bd080a7) (w 0x300c051875709f6 0xb341f284fd00a6 0x2504009820303ee 0x29400581fd040a)) (q (w 0x14e1e0833f09f6 0x14c00381611465 0x4c28e85150782 0x2045e6826c80a7) (w 0x275443c86df0baa 0x17e447380530842 0x7dc0fe89bd1282 0x13f40eb8991040a))) (q (q (w 0x146428e83e509f6 0x2c01f8019002e 0x5c1744053808a 0x17c029406183a2) (w 0x239c18b811e80a7 0x29c472b405f934e 0x13f402f8c710bf2 0xba4029803f0032)) (q (w 0xc8a00cc01703a2 0x14c00c81d71322 0x6628c851d0016 0xfe00580610645) (w 0x15ec17f81490315 0x14e02288790cd2 0xac0048a1714e9 0xab40298e3306c2)))) (q (q (q (w 0x13ec67d80a509fa 0x3434097402b93be 0x1c03e81890316 0x2f3443c86690056) (w 0x30f464080a30f6a 0x118467d834318e2 0x7f410189bd130e 0x13f40e8820503ee)) (q (w 0x147428c851509f6 0x2c00c8af5002e 0x5c1748045007e 0xfe0228bd68057) (w 0xfc3da8a3d01f5 0x13f418b89f70f82 0xac00b8cfb0a3a 0x26440eb804509f6))) (q (q (w 0xae28e85190056 0x239c062888700a1 0x7ba028c4fb19f6 0x21e433480510102) (w 0xc0c14383170486 0x13ec4c88cfb03ae 0x2bd400b85190a3a 0x114015800b0032)) (q (w 0xb3a029c06100a3 0x21ec3da88790dbe 0x14b42a4834706c6 0x17e02284fb09fa) (w 0x21e436f89270ba9 0x7f402f85b31442 0x14c174820503ee 0x106c20888e700a2))))) (q (q (q (q (w 0x13f400c8af50056 0x14641f2800b09f6 0x20c200cc045002e 0xae02288250e1e) (w 0x1f343e8870f0f91 0x2c47384fb0f86 0x1144394051808a 0x17e022892c80a7)) (q (w 0x24b200cc2c10031 0x1b7c03685d50132 0x18142fc85a510f2 0x13ec27e8cfb134e) (w 0x2d4313801707ca 0x172c19d85630b8a 0x6428e85190c52 0x295c6504061808a))) (q (q (w 0x1c3c57b87ef0a42 0x2c27e87f7085e 0x146400c86270bde 0x1f0c3e6806111ce) (w 0x142031c04509f6 0x13f42dd858b0c02 0x64314854d07ca 0x11442f872d0a32)) (q (w 0x328432787b480a3 0x1443ca802b141e 0x2c27e88790cd2 0x1f3403088e7002e) (w 0x11403184fb0f86 0x1442908a3e80a3 0x189c2f784fb0f86 0x1143e685190032)))) (q (q (q (w 0x1f4c08a824680a3 0xb402982670f16 0x15343da88790cd2 0xf3c4c64063808a) (w 0x1f4c08a815b085e 0x2f5447d87cd0f16 0x21e4334875d0dce 0x55c3ee406b808a)) (q (w 0x2a3412d853f0c02 0x6e42b48081011e 0x66455680b1125a 0x334400b84fd022a) (w 0x19a435c84fb0f86 0x8d42c5825f10f2 0x9c442f872d0b76 0x153403088e700a6))) (q (q (w 0xf9428c80190c52 0x852036c0450016 0x28544c6804f053a 0x1e6c546815b05ee) (w 0x9243e6806d0f12 0x2f5447d88c900c6 0x217c39685bb046a 0x239c029806b04e2)) (q (w 0x146400c86290a9a 0x21e4334802d07ca 0x13ec02887c30016 0x2c2c022801700c2) (w 0x146400c86270a3a 0xcec4c88a98805b 0x189c01685fb0a3a 0xd72027c5190032)))))) (q (q (q (q (q (w 0x96429f81ed1352 0x8e43e1806304ae 0x15a40eb823d061a 0xf9400584fb09fa) (w 0x18a400b851d0a2a 0x17ec03088e719a2 0x146400c86270bf2 0x5e016804f0026)) (q (w 0xf41ea82cf00cd 0x217c43c872d0dbe 0x239c2a683e509f6 0x18a400b855d009e) (w 0x13f403085190032 0x5e27d87c3008a 0x64313823f0059 0x1f1a00bc0170a32))) (q (q (w 0x391467e82890a52 0x21e436f87cb0ed6 0x239c3e183e509fa 0x5c4cf8a5b134e) (w 0x6602284fb0016 0x9ec11980550f69 0x10bc6648af6805b 0x1f343e185210fa2)) (q (w 0x2c00b84fb0032 0x391467e4019808a 0x266400c8601007b 0x2c43c86df134e) (w 0x6602284fd07ca 0x13e294840910a1 0x1ef40ad822913a5 0xf541e9834906a2)))) (q (q (q (w 0x1b9c27d87c3010a 0x1be436f86690eba 0xf943e0804510f2 0x1dac27e80190886) (w 0x14609687cc8033 0x1f0c28e85190e1e 0x2d9a02ac04509f6 0x29f41e94061808a)) (q (w 0x21e422186df07aa 0xf9408b8119134e 0x36c0c54063808a 0x332433489d30bb6) (w 0x13c43c84430f9a 0x1f443e389e5134e 0x18c20a83e500c2 0xe643e183510692))) (q (q (w 0x1b7c1e980450726 0x11cc02283e510f2 0x1b7c0c583d3098e 0x1d7443c86e70cd2) (w 0x5c3b5808500c6 0x2c1f284fb0f86 0xf52027c04509fa 0x2a2031c04516b6)) (q (w 0x19e00584fd035e 0x196441b83050f59 0x23cc2c287b50416 0x2c27e89371272) (w 0x274a00cc76b0032 0x64400c406b890e 0xe4434a892d0d4a 0x1143b58085009e))))) (q (q (q (q (w 0xf943b5808516c2 0x19c3e64019808a 0xd24235839103d2 0x1b7c1ea83d3068e) (w 0x4643e387d110f2 0x1840278019022e 0x1f0c00b876b010a 0x11400583e509f6)) (q (w 0x21e436f803c8033 0x1141f284fd0032 0x328200cc4fd0f82 0x37c1c886011422) (w 0x2c27d84fd07a6 0x6420d88e707ca 0x4b440e404f808a 0xf94005871d1046))) (q (q (w 0x106c473851d0a32 0x2092033c0450032 0x2664300406d995a 0x15344b5806700da) (w 0x5c27d800b09fa 0x62037c0190836 0x1c546e94071823a 0x206c3ae8053069e)) (q (w 0x19c03880df104a 0x106c47383e509f6 0x1be022806f0032 0x2a043da809100c5) (w 0x15b443681fb068e 0x13ec27e806f12d6 0x239c20b801707ca 0x2ada031c0190836)))) (q (q (q (w 0x8ec120803501e6 0x180465081d503a2 0x239c1f2800b09fa 0x37201ac0190836) (w 0x34a46e082591cd2 0x13c05f80910f6a 0x7540e88c6f12d6 0x19ac00b84fb09fa)) (q (w 0x21e436f80350d2a 0x106c47380630f9a 0x206a037c0450032 0x592038c06d193a) (w 0x14a03ec045072e 0x1f40368071049a 0x1c5400b83e5009e 0xac32089670eba))) (q (q (w 0x1f3443c86df006a 0x2c00c841b11ce 0x2a044e3406d808a 0x804062893f185a) (w 0x73c35383630046 0x1b44b5886d0ada 0x147427d84fd0416 0x6420b841b002e)) (q (w 0x11443c86df006a 0x80407983d480e3 0x25ac436856d068e 0x5c1f284fb09fa) (w 0x6420d88e7082e 0x14c2b88cac80fb 0x1b4079825f0b82 0x1bc038807d009e)))))))) (q (q (q (w 0x1cb436f80350056 0x18c3e6885f10f2 0x239c00b83e50016 0x1f0c02280190836) (w 0x17c457b402b89f6 0x1f34027c045085e 0x25ac03388211046 0x1ed4079827d18de)) (q (w 0x307c65880910416 0xf9427d84fd0e3a 0x6420d88e7002e 0x19044b386d90056) (w 0x11401a87c90016 0x133a015c04516b6 0x8a201ac1590732 0x165431a405382aa))) (q (q (w 0x22c33186cd09ba 0x207402989d307a6 0x1b7c37c87cd0a52 0x13c3a586e70cd2) (w 0x148442f875d10f2 0x1141a88349069e 0x198c0ed84c880c7 0x1be4029803513a6)) (w 0x1d7443c86e70cd2 0x208429487cd085e 0xd3c1a4835100c6 0x35808a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2140056527769685803014),(5,2072801),(6,15033811097),(7,576514082577055773),(9,133605763842204),(11,16711950545),(12,15101206672),(14,1008912431550955553),(20,208924122546292),(21,15168446673),(22,100953829202875636104429647),(23,1288131758478589966),(26,41210936229537698077389503397079146567),(30,1504330932227801168),(31,43433863675926),(33,1288115260636913696),(34,129),(36,43433863675930),(39,563016481593114711),(40,557138305576201429900264824911),(41,12766687287315572318227),(42,8301976154218479575119),(45,96768768655499),(47,2147663886),(48,463918595744325646),(50,1121523865665241272),(52,1277979),(53,299608391316637746457267552262),(59,70730536107033769406750889),(60,1121528812326477993),(63,16980074560),(65,106114953125904),(67,16979828800),(70,1121529913650462901),(73,23575750664013640577925126),(80,9298280541962477576307),(82,14362542231),(85,12483526683),(88,8596943917059722706966),(90,1121528813870317752),(92,106115422691473),(94,9187577560622266253498),(100,563013732344275036),(104,9335174026262747046075),(105,1085491218207809689),(108,1837521980254511180),(113,4722911471756710117408),(116,1035930730377879720),(120,8486511176991357862041),(122,1841985993033531402),(123,132506990543017),(124,12886081569),(131,1089973925570642055),(134,73450914353572713774268550),(141,3172948079714691530758),(145,37781330205425513064038426),(146,8671005641525643567272),(149,5517293305408403032455648127361038),(157,557135888647129120346935074961),(167,1121528814205796553),(169,213858971246598),(179,1878069771741438011),(182,9187347839653445312657),(183,37222278560237887437003879249375002760),(186,98967791927438),(187,5050921698178110621955526680060049),(189,927820696665718810),(192,1139547611231617193),(194,4706088545755149215797724698443910),(207,7859263322892843270280),(210,1008923974544007311),(211,1139547611231649965),(213,544988887132012576),(226,1035941726299480203),(230,1080969475833340048),(241,9298240006267967332527),(255,4722929491652777779279),(260,15053119678230913351705),(262,5111783787408689496964476267896985),(263,547234786147519752868272906376),(264,1761394),(265,1414189110826057739),(270,70375254450201),(271,1058448728514551943),(272,1121523864255766681),(274,8634125667475641458857),(278,8670987641970541060266),(279,869290946692620441),(283,8892398124748231794858),(293,12886179873),(295,5030639284645523608568302324736070),(297,563016481593237611),(298,72846414644858892733243561),(302,576519581544865862),(304,123155772473377),(305,1121528812863299737),(306,68727060570129),(308,7708108006276379245455877534654496),(309,1058472919313989746),(311,213311766110280),(324,12322934004626561294353),(333,12987052816778656350240),(337,4206091864026900660242),(344,75264598406561666725937320),(346,1121529912375025817),(359,1504246261309030447),(362,1441218407722131481),(366,130304208937128),(426,846849518089030855946956030024),(427,1121523315976560841),(428,7674777890850203615367),(435,69520909405732027682111622),(449,8855446081008154804368),(461,190222692925451),(463,1085496716705767594),(470,576514083785015322),(502,32438411853838),(507,2596455474971368998528150712025120),(508,1747449987371507729),(511,12987016787981905428497),(512,132505379938511),(513,116562259992721),(518,9335174030111171772494),(537,34759827421229969580310534),(553,1121529364297031849),(557,76171514199765411257778348),(559,76473745663680668939722921),(564,108202698242201286385262615),(568,576509136654090262),(587,9187523502581048737944),(590,123709622509772),(593,157240632016910),(597,119311441690777),(634,138553499295900),(635,12987016787981636993041),(681,7627077366491404415415201427030088),(688,1121528812326690992),(693,9150670557827942711496),(702,130305752514731),(711,279807396055062014498382626822),(713,14020102025498824892461),(728,9298244509318174605513),(734,13577348635934797389872),(800,3473536),(807,1058470169796796589),(811,213856219643910),(815,213308745809960),(816,222652312666118),(817,224851335921670),(820,3514655),(821,3547451),(825,9298276039463032750258),(834,3383583),(841,2361439975203838165016),(842,3539072),(843,3187043),(845,8560329705971848167591),(854,134156727894237),(856,8633913992245169733770),(862,4722803382616873984032),(864,3547457),(865,3187015),(866,12953387165),(867,3285347),(868,1058448728514674830),(870,224306009833544),(871,3285353),(872,30830486416546749686562822),(876,1843286),(878,3481935),(879,3514703),(881,576519582350196815),(882,2892119),(883,3449175),(885,3514711),(887,1288072926284922897),(888,139104932995265),(892,3514715),(894,68725987016736),(903,4722929496052166484047),(906,3449191),(912,3416427),(919,13651153631026661179442),(924,3416435),(925,3449203),(935,132504104632497),(938,1932092074401251350),(942,3440768),(944,4722884453457547944015),(968,1121528813870252205),(987,9187564045425672847533),(1025,235849203761166),(1039,8302025739450220486801),(1052,932354536085250214),(1055,70373106647072),(1058,157234122457110),(1059,86447346525242053827764246),(1067,1585320401054597185),(1071,3383424),(1074,576514084792041504),(1076,576514084523606048),(1083,1080949679992873053),(1084,3506304),(1085,1040428282691068039),(1086,157234122457102),(1088,138544975380512),(1089,123158188392481),(1100,1139543212648366288),(1102,1139543212648317130),(1113,576523980396748826),(1114,68723839205408),(1116,16980123816),(1120,102814874558598),(1121,3383643),(1129,4243147501553120968726),(1134,136354475982937),(1135,3416445),(1136,1121530462063755417),(1137,9187573042176412975271),(1139,1843278),(1140,508960090113040416),(1142,213310893555784),(1144,1058448728581857446),(1145,1062978718233223343),(1149,3416411),(1150,1121523314097250473),(1155,576496490189815840),(1159,1085494517078286505),(1162,133605831123122),(1163,1085495065290580110),(1164,16309174453),(1170,842269899086766219),(1172,9150670557827942449320),(1178,138553498763357),(1180,1135039063399211180),(1181,1080987070167130256),(1189,98967926169768),(1190,12080996520),(1194,1121528812057993369),(1195,455612715245090992391564951686),(1199,8670987641421523443881),(1200,4722830402015615115286),(1202,1139544862318485724),(1203,3481963),(1206,11745468558),(1207,96218677321870),(1208,12483715218),(1212,1932107467966832710),(1216,136904298930380),(1222,1558308698827866138),(1225,576520133112619050),(1229,106115020226720),(1231,138555110105300),(1235,132506252378321),(1236,123709286916241),(1238,1139543212648243404),(1240,136353804386393),(1241,977398780709625990),(1242,3579082729848245190688),(1246,136905573990569),(1247,11678121999),(1250,414371851607998486),(1252,563016481593032760),(1253,576514084792107040),(1255,139103053611165),(1264,13356005721448725102671),(1267,123709622419609),(1272,38689205292379183065022478),(1273,224855966539786),(1274,136352327991353),(1276,515043509127709532471063355532),(1277,128658296430691),(1279,38689205310397982976507930),(1283,3408000),(1284,563003285641101341),(1285,15090724729618744590346),(1290,70372704010266),(1295,13208413754460270772294),(1297,1049437680969285774),(1300,1121530463808970968),(1303,9187577558973266985127),(1307,9298276039463033012434),(1321,1013416031379914897),(1322,1288072926284955665),(1325,1099011914909532372),(1330,1094445086584299549),(1331,38689795655747387625971726),(1333,8966176092743968186543),(1337,70370891874326),(1339,136902151184556),(1347,106114751635601),(1349,68008755781826837803540616),(1351,1121529911972421813),(1353,5111768917014320726633079627792398),(1355,190223900885021),(1359,1058442131310518414),(1362,1842015679511912458),(1369,139099765014685),(1374,25390357139784014084825094),(1376,70372703862806),(1382,76171182131347189529133243),(1383,139100771745960),(1384,16980074664),(1385,76473745663680668939780263),(1389,1085496717980852429),(1391,136903762043084),(1393,175926222979104),(1394,136903761952921),(1395,1121502421899804825),(1396,9298280542513307295960),(1403,576524531696156754),(1404,9298280541963484070064),(1405,62870636662092568835793031),(1406,7969808679346547925128),(1409,132506721845329),(1411,128104850071694),(1414,8301958157414907936913),(1418,1711436585998639133),(1419,123160135016604),(1422,1121529913046376658),(1424,1117015867454570701),(1431,134702590951592),(1432,9335169527061703000269),(1434,1121523315305160857),(1436,106114953052317),(1437,1540294300385599510),(1438,1540294300385599558),(1443,70372703944730),(1446,106115422847144),(1447,1040445325121503367),(1448,106114953126033),(1451,74962367014719950362837190),(1452,134155586912370),(1454,12550152285),(1455,134154512908402),(1458,1058448728716075162),(1464,1523739),(1465,12550733981),(1466,11806479223652350337056),(1467,27179311110),(1468,123709890822301),(1470,1819489987075645487),(1472,38689205292380284388638749),(1478,1085463729074946190),(1480,119311374639250),(1482,124259378307186),(1483,12766200854577230307354),(1484,32039412254177976394047494),(1486,1085463728604979342),(1487,1044962122311000233),(1492,4722929486155219427360),(1493,136347831394396),(1494,563016481593196636),(1495,1040428282691272873),(1496,12953542824),(1498,846777586449307411857102946310),(1499,21072666674),(1502,932341891634372743),(1513,1121528813467541680),(1518,1085496717980590253),(1528,129756332163184),(1530,1751941487941246982),(1531,102816283992218),(1536,1094503917638443174),(1538,121510397894802),(1539,9335169526511208620205),(1541,1139539913509036205),(1543,138548934877277),(1546,1008908581582118970),(1547,10469777501),(1549,1139543212648366256),(1551,1504261104783187982),(1553,16912228445),(1554,28723617905),(1555,1085494515534741673),(1561,124258908258418),(1562,1058470170803527855),(1565,102816350888050),(1568,123709286932626),(1570,792729753027223687),(1573,96768768532615),(1576,8633913992795529773222),(1579,9335137998014611030184),(1580,1950129011758071840),(1581,1139543212648169641),(1587,1058448728514699406),(1588,1099011914909302964),(1593,1135035757279961163),(1594,134702188167317),(1600,9298280541963685331113),(1606,9187582063122851659957),(1608,13824811023),(1609,13892960409),(1610,106114214731921),(1619,623994323983120669881689301039),(1625,85772310077578),(1629,702640713217318928),(1630,62871780364736984255660168),(1632,8892389116999019921579),(1633,1666395641519816791),(1635,1058442681065791503),(1641,842270998598623371),(1644,9298240006267967250602),(1648,8671010152272834715817),(1649,1013416031379914905),(1650,1013416030842986649),(1652,70372703862798),(1656,1139547611231748280),(1661,14362542103),(1662,1504330932227276814),(1667,1585335794821431328),(1684,98967926202513),(1692,1121530463808970936),(1694,9187573052624927580329),(1696,1094498968627724434),(1701,12322933991431280402446),(1705,8523413689380864647334),(1712,1558298802887548957),(1716,8302025743848803926161),(1719,842266599142613106),(1720,213862125977699),(1722,1139543212648169648),(1725,8892344070006086434985),(1727,1761358),(1730,1135043453593067613),(1732,842271545871089778),(1735,932341891634348167),(1737,1121524412400894064),(1738,119305401016352),(1743,9297807593624872656977),(1747,96218610016391),(1748,932341341542989959),(1752,1558314198265159709),(1755,102816485367922),(1760,842269349196734606),(1761,1288072927291637782),(1763,1139547609419391129),(1764,9335174031210079502548),(1778,1558304301452484637),(1779,21072666666),(1782,16309305525),(1792,869290946692645017),(1800,15033958433),(1803,62871558931738411075223692),(1807,133605830647955),(1819,534854175943384603354314457224),(1826,13825605647),(1829,190221686292539),(1839,101716906573961),(1841,15032918049),(1847,9187451432341821718685),(1848,1121502421832769696),(1850,869290946088640665),(1851,106114617417881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088312 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18e00b8de70fc5 0x379c3ef8a1f0fb5 0x18c02787cd0a52 0x1d7434a87150cd6) (w 0x161410588f30a42 0xb3c3da8a9f1272 0xf441c883d50102 0xac4d48443006a)) (q (w 0x5c00c841b11ce 0x5e022800b07ca 0x5c01ac00b0fa1 0x1f0c02288790dbe) (w 0x1543e4401789f6 0x2af202ac01711ce 0x15cc1e980530b22 0x1be44b3834906a2))) (q (q (w 0xe5c37386690dbe 0x1d7443c864104ba 0x148436c8055104a 0x239c01589a90886) (w 0x5c1f280190836 0x22c2c74055808a 0xd4460f80530ae6 0x1b7c37c89670692)) (q (w 0x190412e86e70cd2 0x20ac639875d10f2 0x5c02a880f1062 0xac4d484430a42) (w 0xf9400c841b11ce 0x5e022800b09f6 0x1f32015c5290119 0x17a43e640558bf6)))) (q (q (q (w 0x19e29487cc80c7 0x1f32036c5d70a5d 0x114288406f8bc2 0x1f6022850c80e3) (w 0x1f32046c5f70f99 0x11430a40918bfa 0x2662eb8440812b 0x18c2051c0450c5d)) (q (w 0x11428740a9808a 0x2ce47187cc815b 0x272a05bc5d70a59 0x28dc3e640bf808a) (w 0x31602289fe8183 0x154a06dc04510bd 0x11434a40dd808a 0x39e022875c81bf))) (q (q (w 0x21e2079c045140d 0x11432040fb808a 0x42602286e28203 0x29ca08ec9150f99) (w 0x296c3e6411f808a 0x4b602287608243 0x1f32097c5d71661 0x114434413196ae)) (q (w 0x4de2eb8ae88267 0x1f3209cc04515ed 0x11441f41418ce6 0x55e02288648297) (w 0x1f320afccf10f99 0x11450a4161951e 0x5ae6a087cc82cb 0x1af20b8cd3d0f99))))) (q (q (q (q (w 0x1141d64173808a 0x68e0228b46833b 0x1f320d4c0450439 0x1141fb41af98d2) (w 0x6e60228ce88363 0x1f320e3c0451701 0x11456041c995a6 0x76670f87cc839f)) (q (w 0x76e3e6804514c9 0x114a0eec45f0f99 0x11462c41e58bae 0x7a602288b283cf) (w 0x1f320f6c045120d 0xac43e641ef9b92 0x7de6f687cc83e3 0x1f32101ca6b0f99))) (q (q (w 0x1144b042059802 0x856022870e840f 0x1f3210cc0451325 0x114007421d9232) (w 0x89e0228470801f 0x1f32114c0451751 0x114533422b8d5a 0x8d654987cc8467)) (q (w 0x1f3211cc0450b25 0x1144f8423b963a 0x69e0d387cc847f 0x41a0bdc04502f5) (w 0x11405841078bae 0x6060c087cc8163 0x832104c0450411 0x4343e6420d8bae)))) (q (q (q (w 0x2f605e87cc821b 0x38a0ffc04503fd 0x11412740e3808a 0x11413442418f9a) (w 0x90e15a87cc808b 0x1f32009c0130f99 0xac3e6417782ee 0x6600c851e8057)) (q (w 0x91e378828315f1 0x1f02126c4d9102d 0x2fa10cc7c90432 0x7a2127c7d9182a) (w 0x6b403f415182a2 0x6b66708bb080ff 0x1f04128c8e90f95 0x13640ca807c84b3))) (q (q (w 0x13ec3e280db0dfe 0x1ef212ec79d0906 0x305c0a880bf00fe 0x9743e1879d0906) (w 0x54600587c480ff 0x120c59d407f80fe 0x9743e180fb0dd6 0x1f140ca8a0884cf)) (q (w 0x9a63e8879d0906 0x99c13484b919f5 0x1e7212ec25d00fe 0x1f3c06d874b162a) (w 0x1fe03f87d104ba 0x10cc0a9808b0315 0xdc41a8842d11da 0x1bac334822708de)))))) (q (q (q (q (q (w 0x8e46b8418b81f6 0xa7416b86930d56 0x11ac1a7872f0272 0x1f043de818b12f2) (w 0x3ec19484fd060a 0x7cc073873b0e96 0x17c406d8741012a 0x1f0c09484831392)) (q (w 0x279c1d5807f094e 0x54c10985248317 0x3720a9c6970cae 0x54c38d865f0b2e) (w 0x94c06e41538152 0x1aa436386cf0a4a 0x4e429981530542 0x1d2c23583710e5e))) (q (q (w 0x37c33580e70e76 0x36c3a0809503e6 0x120c4e482d10be2 0x1f0a06ec1170232) (w 0x37459d4139967a 0x1f0c0c587bf0272 0x120c07d86eb094e 0x65c095818881bb)) (q (w 0x1f2c3b589bf0b6e 0xcec3a78b5104f6 0x6f418986c50152 0x25406e878713ea) (w 0x19d43a0874b0cd2 0x272406d80fb059a 0x1fc241860d0be2 0x3ec3758b3a812b)))) (q (q (q (w 0x12e43e18cfb0153 0x120c04a87cf094a 0x2d7405f4035806a 0x120c18287bf0342) (w 0x25601a87c500fe 0x61c026c04d1319 0xdb4137865702b2 0x45c08c81ab017e)) (q (w 0x3ec37c86690152 0x4ae18287be81bb 0x4cc1f288e917e1 0x4e624180350f8a) (w 0x21a0a8c19502a1 0x1e72043c00b1cc6 0x1ef2043c08702a2 0x325401a81db1762))) (q (q (w 0x1e1c3b584110a3e 0x1f440c6818f0322 0x1f120a8c79d010e 0x5463ce8151032a) (w 0x1dac0a9c017103d 0x6540c887870f8a 0x5463ce8151031e 0x6260a8808709e9)) (q (w 0x1ef43e181e903b5 0x134404387d10172 0x1dac0a8814d09f6 0x6240c787870322) (w 0x64c3df40b98f3a 0x147a05cc79d0172 0x1b120a6c9e7041e 0x2c344f34151992a))))) (q (q (q (q (w 0x1f4421f82408313 0x3b45af418b810e 0x4140bc8d6881db 0x41409a8d6882f3) (w 0x1efa09ac03916f2 0x13f4731818f9cea 0x64605c818d1926 0x64e05c818d1ce9)) (q (w 0x5320d0c00d1c22 0x31c066807503fa 0x16f43e340c7806e 0x1f3c2a4858b0e5a) (w 0x12e44d983c901b6 0x49c0a2851313ce 0x1f2c053800700ba 0xa44100827d03ea))) (q (q (w 0x5c12f81fd015e 0x54a003c03709f6 0x1c067807502fa 0x5c06380370322) (w 0x1e0c680b90342 0x1d44f38179027d 0xd3c2a7818a80bb 0xd425c87c70f9e)) (q (w 0x5143e58549020a 0x7f41488201027a 0x84002805d019e 0x31c003801f0046) (w 0x1f0405c818d006e 0x13ec3e180170322 0x1b7408040078342 0xfd411987c7005a)))) (q (q (q (w 0x391467280d30f96 0x1f04003876b01f2 0x68427d87c30322 0x2e436280f8800f) (w 0x8f414b4021800e 0x8454380070b6a 0xe457e40238172 0x5c016c51f16f2)) (q (w 0x6340d080b90042 0x29e0778c4080bb 0x62405380350439 0x40c02e80af8962) (w 0x8c3e5828b03ae 0x8400381a10172 0x8405781a08047 0xb402ec0b90206))) (q (q (w 0x634011827703ae 0x1c0d080170172 0x2a2c06740238042 0x17428f8b790072) (w 0x68400b80b9031a 0x3b2016c0230042 0x12e44cf8009014e 0x147c02c80350962)) (q (w 0xc409a8b7902fe 0x1cc06780cb0072 0x84011802d03ae 0x6340d08017000e) (w 0x397a003c0b9010e 0x6643df8a53062e 0x8600387870172 0x3ea011c1990f7d))))))) (q (q (q (q (q (q (w 0x33ec18287bd1006 0x127401180070172 0x33c06680750102 0x2e40c68021002e) (w 0x8a010c0070f0e 0x1c3c3802116a2 0x1c0cc87868043 0x840cb876a8047)) (q (w 0x1efa010c0070f0e 0x1e1c0cc81970106 0x19c115402d800e 0x14430587c70f92) (w 0x26c427280a9040e 0x239c67d851f0f86 0x1f440c6801709f6 0x8400380b9010e))) (q (q (w 0x13946bd86c48063 0x1dac20d851f09d2 0x6340cc81970f7e 0xe600387870172) (w 0xc40cc8e6f0f7d 0x8401680390f96 0x1c3c380b9031a 0x840cd87c48043)) (q (w 0x1efa003c0070f0e 0x1c05c80230626 0x1efc4fa8ae2800f 0x45442287bd060a) (w 0x2b8a010c0070252 0x8e06d86b9000e 0x3f401b8189028d 0x2bec460800916e6)))) (q (q (q (w 0xb600b81bb124a 0xb6016827d16e5 0x56c15182310345 0xb43de88b5176e) (w 0x2dd401182cd05a6 0x37c33587cf000e 0x1e1c37c86eb00a6 0x1ae407d86690042)) (q (w 0x1f0c00587d101b6 0x63c27e87c109f6 0x3ec33480210f0e 0x13ec3e180db0d72) (w 0x2df40f340238376 0x19840a887bf16ea 0x1246e181590232 0x843c380230f6a))) (q (q (w 0x19a437586f900a6 0x36c07d80df0d72 0x1f0c27e87c1000e 0x13ec3e7800b0fa2) (w 0x8e14285608043 0xb659a813b03ad 0xc60eb8317092d 0xec01cc17d019d)) (q (w 0x147c5bc802d0062 0x15431480170376 0x612016c0210c46 0x1f24092803b188a) (w 0x188c02a802d00a2 0x1f0400587d109f6 0x2de401187cb09fa 0x5c01081bb0a3e))))) (q (q (q (q (w 0x8c1c680388047 0x5c0dd851f16f2 0x189c16681ec8047 0x9dc3df81d700aa) (w 0x8c12f828104fa 0x3ca011c021000e 0x14843e489e10e42 0x75c0f887cb0056)) (q (w 0xb613e8277050a 0x27e443d89b311f9 0x1d410387c7005a 0x12d44c084af19f6) (w 0x6ec01184830972 0x1f0c27e87c1002e 0x8400587d109f6 0x17c0bb8cfa8047))) (q (q (w 0x13ec00b81bb000e 0x8c3da8c910042 0x4ac3de402189fa 0x1c06f81b903ce) (w 0x1ed4648802104be 0x2b32010c4fd0046 0x4dc050855b016e 0x392c1c887bd1756)) (q (w 0x2de427486f90992 0x147c3e480fb09a2 0x8401a8215085e 0x13ec3e887c10f86) (w 0x6ec00584fd002e 0x13ec67d805e8043 0x1dac04280070047 0x13f4016c7c10042)))) (q (q (q (w 0x239c14486d88063 0x1b7c3e580210ed6 0x1f443e387cb184a 0x1efc139814a8073) (w 0xe600580388077 0x1c27e8e450045 0x1322011c021036e 0x4b408c87cf00d6)) (q (w 0x1f0c0508053085e 0x13ec33486eb0df2 0x2de402f836b01f6 0x1f0472284d109d6) (w 0x8401184fd0032 0xd400387c70072 0x1f3c292804e8047 0x282c0db820d0e26))) (q (q (w 0x1f443e18cfb042a 0x14c4005801709f6 0x29540ac86ef0046 0x3ec33480210ed6) (w 0x1f040108e45000e 0x177415980008073 0x2ddc38885250bb2 0x3540ac8015098e)) (q (w 0x352c0dc8c1f07a6 0x1dac72286ef14aa 0x1b7c33487c1000e 0xfd4073873b01f6) (w 0x1f2c01087c10ed6 0x13f401185310072 0x13f472281b88003 0x8e01087bd000e)))))) (q (q (q (q (q (w 0x4c201cc66901f5 0x352c01e87c7068e 0x1dac2da83f50466 0xf672287c10f86) (w 0x5c01180f716e5 0x7fc1f788ec8093 0x1242ce87c919fa 0x56432b803d0f96)) (q (w 0x5ec06a81190dba 0xc443e8805f0202 0x1f0c1d587c11c8a 0x129c25b89e709fa) (w 0x1dac00380190972 0x6600080230042 0x42429584290181 0x1b3201ec7c90b62))) (q (q (w 0x5643318bb5090e 0xfa406a81190dce 0xd3c02f80e702f6 0x1a6c102404980c2) (w 0x155c10180670ba6 0x1f3c01e80490f8e 0xdac268876b000e 0x1f0c72287c1134e)) (q (w 0xb740a7403d89f6 0xf4121826317a6 0x8c01084fd134e 0x12dc27284eb0002) (w 0xea000c01916f2 0x1dac0118007060a 0xc401080010f96 0x13f4722805e8003)))) (q (q (q (w 0x6dc0164019800e 0x1ec2000c4fd0002 0x860ab80e3049a 0x220a011c1b90f79) (w 0x6945ce401d803a 0x394619402d801a 0x11841658c750216 0xee0d487c28063)) (q (w 0x1f14572878715be 0x10bc1aa403d806a 0x9ba024c26f0d86 0xc6c03f404f8cae) (w 0xd43e286fd0fa2 0x2cf2028c0070906 0xb543c3405381ba 0x1efc02987c30956))) (q (q (w 0x1b9c35c87cf00a2 0x120c07380db007a 0xf601a87c5000e 0x14614f815d02c9) (w 0x14432b808910f9 0x134c00a836d11da 0x4cc05f80a9167a 0x3ec33480e70dce)) (q (w 0x120c3e180950f7a 0xeac01a87c5000e 0x8fa028c03d0f6a 0x1f0464883f302b6) (w 0x1ef43da800709fe 0x75c148813880a7 0x1f2c18f85a7063a 0xd43e2800707e2))))) (q (q (q (q (w 0x1dac6bf803d00fe 0x1f44028848300a6 0x120c09980350f8a 0xc4401a87c5000e) (w 0x3652028c07f0fa2 0x14401a87c5000e 0x23b45fa898c80a3 0x56c1b68015022e)) (q (w 0x2cf405481b909a6 0x3cc09986e711f6 0x120c3e180bf01ce 0xeac01a87c5000e) (w 0x5604a87bd007a 0x1c0dc808b1afd 0x8241fc809280a7 0x44402986630cae))) (q (q (w 0x6e40e784d30226 0x120c00380bf0266 0x14412480350f8a 0x12b43c380950f7a) (w 0x4bc12c4051802a 0x1bf43e8800709fe 0x14459080bf09a2 0xd43e280070906)) (q (w 0x9443e24035807a 0x1f1201ec0070f82 0x1b9414d40519102 0x16660b81e880a7) (w 0x9e405a8b2f1451 0x1c091405d84fe 0x112030c7bf0fa2 0xf8a022c6c10e96)))) (q (q (q (w 0x3ea033c0970806 0x70428f406b8eaa 0x14c23740738816 0x13f449d40538916) (w 0x25c408e407587c6 0x346d4821f0afe 0x29403a83a709fa 0x7c01380250006)) (q (w 0x10fc1a18099024e 0x2f42b5407581d6 0x7c1f1857f0afa 0x1fe013802504d6) (w 0x11bc056848b1b09 0x1a2434286e70dfe 0x14c42387f48107 0x56c09140538106))) (q (q (w 0x14c3f588190fb2 0x1fc1f285cb0c46 0x97c141820b1106 0x940878c4b1b52) (w 0x1f0c214800d043e 0x2e4427e8341014a 0x10fc22a807512ca 0x3ac0938099180a)) (q (w 0x20e29581f680ff 0x9fc2e5894b0a92 0xf8c0068c4b1b52 0x9c0128003074e) (w 0x1d427e807f003e 0xd0c04c8127014a 0xb203ac0eb087e 0xaec08e402d804a)))))))) (q (q (q (q (q (q (q (w 0x14c0bf824a80ff 0x18fc1f280bb0186 0x1fc2bf857b07c6 0x3469482430502) (w 0x87c0b487c500e6 0x90c2b685490106 0x312c6d38da91a52 0x1d4039802d001a)) (q (w 0x2641a0845708aa 0x7c5c88c05087e 0x2940018025004e 0x10a408781270f86) (w 0x1e7200fc4ff01d6 0xffc3e24025952e 0x9e37f876b0f96 0xe8402b8e170689))) (q (q (w 0xb6201809700ce 0x15645d78cc1173d 0x91c3db8a7680a7 0x9fc12d40578506) (w 0x1ce5ca812080cf 0x61a03ac8c1064d 0x3d203fc08b02b2 0x55455240838222)) (q (w 0x19e0f08066810b 0x7aa043c2110a01 0x2de2044c6c918ce 0x12e4314851f0ace) (w 0x892045c2e70026 0x12cc090820101a2 0x8440c0808d02be 0x367c418409385ce)))) (q (q (q (w 0x1bfc03886fd017e 0x120c3e2807181b6 0x9f410080958c52 0x23f204bc00704fe) (w 0xa204cc1e11072 0x363c6c480630bde 0x2540fd822500b6 0x14ac64080db0e96)) (q (w 0x25c00380870132 0x2b941dd8cbc8053 0x12cc04d840306ce 0x2c1c314805b8976) (w 0xb9c01b8da70136 0x25c014800d0132 0x21c00682e70126 0x74c73b83248053))) (q (q (w 0x99440a403783a2 0x1c43f587751032 0x16c22d803700e3 0x57c0fc81df0906) (w 0x2c1c12d8c670c52 0x21c173800703a2 0xde006802902e2 0x7440e980750219)) (q (w 0x2062011c0070046 0x120c2f780a300fa 0x28bc2c588df0dfe 0x23cc34386850166) (w 0xc9449a84a311e2 0x74c0118ae7036a 0x5c4173800703a2 0x27404f80810052))))) (q (q (q (q (w 0xdc1ee807907be 0x93a011c00d010e 0x15ec31f89cf07da 0x95c47881ef0416) (w 0x72424184b30976 0x1e40118181011a 0x1c01b808107ba 0x5c4043821105ce)) (q (w 0x1c2011c00d0052 0x8040ee86290906 0x8c13f827b04fa 0x1c006802902e2) (w 0x6dc045402385ce 0x18a41008ce30026 0xb9c01180170972 0x4e00080128047))) (q (q (w 0x33ec28d80b10c51 0x239c00982e30676 0xa61088023000e 0x39c41038ca70f69) (w 0x2c00987c3051a 0x120c108802319f6 0x7f410086290a36 0x1ea01bc8e70052)) (q (w 0x4c0e8828d0002 0x26cc00183a90792 0x16b401b854900ca 0x13f400b800b03a2) (w 0x18a428981f50422 0xe01481fd0402 0x33ec00182910031 0xe10880230052)))) (q (q (q (w 0x146c19280b311e1 0x74c13d8e71037a 0x5e171800b03a2 0x5c3da803f11cd) (w 0x844001801319f6 0x1e1a001c023000e 0x8443e187c50352 0x1ca001c0030046)) (q (w 0x341c3e840178422 0x1f0c24580508033 0xf7c4af40238422 0x30d432781d718ce) (w 0x44368402983ee 0x1ac244804b02aa 0x10bc054805f023e 0xfe0df816c806f))) (q (q (w 0x2ce2025c1d300ed 0x6540074051845e 0x25b40408234801f 0x17c042811e80b7) (w 0x19a403f82090106 0x96a032cd7f01f6 0xdbc027406b9a52 0x13141e883d30022)) (q (w 0x592008c07f02aa 0x2d743de811b01ae 0x4408f8187011e 0x11946bf806500fe) (w 0x3ec36f86690266 0x135c064401182ae 0x371c47087d10bde 0x21c01a8d9305be)))))) (q (q (q (q (q (w 0x162c2e984fb09fe 0x2eb2027c7cb0ba2 0x309c559407189ae 0x3794105879d046e) (w 0x1f446ba87c90432 0x1f3c07d86f900e2 0x17442c585d3009e 0x1943c3800d050a)) (q (w 0x1dac27d84ff010e 0xfc43e583e507e6 0x17441228d7f0022 0x343e5876b050a) (w 0xf9427d80650f0e 0x35fc00883f307e2 0x4600384fb0f8a 0x1f0a027c1930019))) (q (q (w 0xb2431340658022 0x4401d40718582 0x24a41ee8b068077 0x1ce2cd8d751836) (w 0x47a01dc03b0f89 0x4467d800100d2 0xee3c380070076 0x75a034c4d1034d)) (q (w 0x1d661a83df18ce 0x1de10b823d04ad 0x1bac59e836d0091 0x12607d80bf0266) (w 0x1e6137839b0cad 0x140203dc01111b9 0x1243e2407f8022 0x19403f80838796)))) (q (q (q (w 0x5d2042c07b0a62 0x17e02f808100e2 0x2142418b35001a 0x2e640c340718076) (w 0x1be4334819d131a 0x2dcc251408b81f6 0x15bc045818316e2 0x46408b80fb0cd2)) (q (w 0x9bc1ca84c8811b 0xe6c331865701b2 0x1f14244808d0f92 0x1c423381170232) (w 0x120c59a807f0796 0x3ec37c80850076 0x2c0a038c0110f86 0xf442b855500ba))) (q (q (w 0x343df80350f8a 0x36c37f80850076 0x1f0c038808300e2 0xf600385310022) (w 0x8b2029c27f00a5 0x189a02ecc0b19b2 0x75c16f8221191a 0x1c601d895515ca)) (q (w 0x50c08789c50f79 0x134458b82c10206 0x15ac62b81d7071a 0x26b42068c5b1132) (w 0x166c44e839107b2 0x1fc5ee8adb0796 0xec006803d016e 0x56c61180c48107))))) (q (q (q (q (w 0x443de842f11ba 0x1efa041c08300ca 0x392c37d88c3008a 0x11621787d109ae) (w 0x1fc56d80710105 0x3401e80b717ba 0x50a038c7c50076 0x87c00d8103006a)) (q (w 0xf7c04486c9020e 0x88c61a80750582 0x3403f8bdd00e2 0x6e01e80b70076) (w 0x22a01ac21b00b9 0x56c46981170232 0x15bc00887bd11ba 0x17603f80650796))) (q (q (w 0x6e431480811445 0x371c01d81d705ce 0x6c01a8065008a 0x3401e80b700fe) (w 0x443de80150076 0x78a00ac7c500ba 0xd400a80750616 0xec006807f0036)) (q (w 0x36200ac03d016e 0x12401b819d13e6 0xd613f82548037 0x1f0c08b80790f91) (w 0xd341a9846b0df2 0xde05480bf167a 0x26f42a6846900bd 0x120c07387150c46)))) (q (q (q (w 0x1142f78cc2808b 0xec00688dd13f6 0x443e180f30e72 0xf400a87c7008b) (w 0x3ec37587c7006e 0x443e18015007a 0x10a00ac0070f8a 0x36c43ce40378002)) (q (w 0x1be400587d10002 0xf600887c301f6 0x303c0624015802a 0x10bc3e288dd1172) (w 0x2ac00880150f86 0x39dc02b80531762 0x6e2021c0150076 0x1ef45b8801b009a))) (q (q (w 0x1f0c07d86f90f8a 0x230c01f80268037 0x13640e38d6100f6 0x443e1842f0076) (w 0x1e72013c0150f8a 0xec3de80271cee 0x6b400a4027802a 0xea013c043004e)) (q (w 0x2ce4130403f9cee 0xec0c68e01003a 0x9e0038026803b 0x13f44cd828102f5) (w 0x2ac00a803b0386 0x331c01c802e8087 0xfc02181d704ea 0x239c01d81c31c02))))))) (q (q (q (q (q (q (w 0x2ec2017c027002a 0x10e01d81c31c02 0x9c0218007005d 0x14c400d4027802a) (w 0x6e00885010796 0x52017c3010029 0xbc0eb40498606 0x78413d8d52805f)) (q (w 0x140400d8049005e 0x54013806d0022 0x6e00a803b009e 0x70c70080491699) (w 0x2e5a017c03b002a 0x3ec37c802f0156 0x9c00d84fd007e 0x6e00880150f86))) (q (q (w 0x1ed44738039006d 0xec00d800d004f 0x1643e2401b800e 0x39dc05580110f86) (w 0xbe01d800d002a 0xa044cd894d01e1 0x340c6801d1c02 0x122c05f401d8076)) (q (w 0x2ec40f287c50f9e 0xc1c3e18e77126a 0xec0068011002a 0x1f1c02280be806f) (w 0x2dc18381e30f8a 0xbc01b803b001a 0x6e00a801b003a 0xc1c00d83051269)))) (q (q (q (w 0x5601e8015005e 0x1ef43ce84d902e5 0x6e00887c30f8a 0x1f143de800f0f39) (w 0xb7c02a8d38801f 0x245a00ec0150076 0xbe3c8855507ba 0x1f14114831d0fa1)) (q (w 0xde00887c30f7a 0xd1c02383fb1769 0x152410286b10f96 0x75c51181e100ce) (w 0x25b400887c3002a 0x1bac46e87cf0536 0x67404081190dfe 0x73c3e280db01f6))) (q (q (w 0x343de815b0372 0xdc00887c30076 0x1c040b387d0806f 0x6603d8019002a) (w 0xe603383e1121d 0x100201bc0370035 0x12c01a81af0122 0x301c0eb827f00e6)) (q (w 0x6c43e74035802a 0x23743e5803d8f8e 0x64316831d006a 0x6c043803b001a) (w 0x1ef401b8011002a 0xbc0eb40198f8a 0x7600a8003003a 0x6cc0d2802d0d61))))) (q (q (q (q (w 0x14f429f8c51039a 0xac25980170c4a 0x754121805505be 0x54043801d0022) (w 0x1f4200ec03b001a 0x54114817300d2 0x74015c1d70f8a 0x1ef400180110f86)) (q (w 0x7600a801b0032 0x174412f815b00c1 0xe7c2ce84010416 0x189418e852b0ad2) (w 0x12ec2598ae5002e 0xec121805505be 0xac3de80150006 0x6400187bd003a))) (q (q (w 0x21c00887c30036 0x3a00cc007002a 0x3a00dc0190626 0xec006801b00a2) (w 0x13c01d400f8032 0x6e01c8ad08033 0x1f4200ec8dd017d 0x5410e8429004a)) (q (w 0x237403e86ff1186 0x6c49a824b0022 0x340078015010e 0xf742e8401b8076) (w 0x85c13c8b8d048a 0x3401c801b03ae 0x54043800f0076 0x9649a801c8037)))) (q (q (q (w 0xae00780110616 0x3a016c1cb12ad 0x694035402f959e 0xd601d800d0022) (w 0x21dc28284f71975 0x36c010801d0dfe 0x92c00d80110f86 0xec00681e1006a)) (q (w 0x9200dc24b0056 0x92c015801b005e 0x8c3e7401b8022 0x78401a88830622) (w 0x5400d830916e6 0x6e007803b001a 0x96c011c09b0059 0x3fc29f89b504be))) (q (q (w 0x2e443128935000a 0xb7c185801f0906 0x5840fb824300aa 0x92c001800f0022) (w 0x6c00a80870f7e 0x2b42002c03b001a 0x16a012c0150006 0xb340378bf70292)) (q (w 0x5412586290c46 0x384011896c8057 0x2fdc6698cb302c6 0x2b8c166862500de) (w 0x120c03e870b0d82 0x92c03b853f0056 0x75c10b8b4f0f7e 0x24d400a80870006)))))) (q (q (q (q (w 0xec0068005004a 0x8ea011c00f0036 0x440938e37033e 0x35ba012c0150076) (w 0x5a015c01503b2 0x104012816f0c42 0x85c01581270396 0x3400a800303ae)) (q (w 0x5e008800f0076 0xd5c00b81a51b81 0x75c10b8b4f0046 0x340088087000a) (w 0x6c001803b001e 0xc0078b73002a 0x58a002c0150036 0x2d945af80ef038a))) (q (q (w 0x7dc6db852b0592 0x3a40eb4017802a 0x18e45af401b802e 0x3624479832701de) (w 0x27c1ef8009021a 0x5c00a852b18ce 0x8e00d81c503a2 0x100407b86390281)) (q (w 0x2461d811d00c6 0x540e2827f177a 0xe9c1c18358804b 0x51c5908b95097a) (w 0x5bc00f8b590062 0x369c01981fd0396 0x440048bbd013e 0x540078029010e)))) (q (q (q (w 0xf200fc03b001a 0x50428288770c5a 0x7c61d8021003a 0x1f0c0e28023004a) (w 0x21c12580170036 0x3c01d800d002a 0x21a00bc0050022 0xec00680150036)) (q (w 0x5400b8003001e 0x3c5b98017800a 0x27c460810c8037 0x25ba00fc52b18ce) (w 0x5ac004809f05f6 0x6c0e2801f0022 0x3c0028017010e 0x2601d800d002a))) (q (q (w 0x2461d83110281 0x6c00181c5003e 0x5c1848015010e 0xec006800f000a) (w 0xc0400740058f8a 0xc00e4009800a 0x54181800903ae 0x1418389350032)) (q (w 0xc143e28011001e 0x4c001c00f000a 0x76c3ce4005802a 0x2c3e880150f7a) (w 0x600180010006 0x1401380430005 0x380010006 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h31 h55 h59 h61 h79 h91 h94 h95 h109 h119 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3964 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2088312 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4110,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1009 82),Z2040,Z3003⟩,⟨Z300,Z1216,(R Z2220 u123 123),Z3452⟩,⟨Z489,(R u94 Z1527 94),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3759⟩,⟨(R u15 Z726 15),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125),Z3917⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1063,Z2060,Z3113⟩,⟨(R Z348 u79 79),(R (R Z1256 u17 17) u27 27),Z2253,Z3540⟩,⟨(R (R Z559 u79 79) u91 91),(R u94 Z1547 94),Z2488,Z3803⟩,⟨(R u15 Z787 15),Z1882,Z2787,Z3946⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1115 82),(R (R Z2116 u97 97) u109 109),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z398,(R u94 (R u82 Z1325 82) 94),Z2275,Z3619⟩,⟨Z614,(R u98 Z1736 98),Z2630,Z3858⟩,⟨Z821,(R u98 Z1944 98),(R Z2883 u55 55),(R (R Z4038 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z238 65),Z1184,(R u98 Z2163 98),Z3325⟩,⟨(R u65 Z437 65),Z1437,Z2345,Z3688⟩,⟨Z652,(R Z1793 u97 97),Z2690,Z3885⟩,⟨Z950,(R u111 Z2002 111),Z2947,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4119,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1021,Z2045,(R Z3016 u114 114)⟩,⟨(R u15 Z314 15),Z1223,Z2228,Z3463⟩,⟨(R Z509 u66 66),(R u94 Z1532 94),(R Z2456 u47 47),Z3763⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1070 u81 81),Z2064,(R (R Z3122 u123 123) u128 128)⟩,⟨Z356,Z1280,Z2257,Z3559⟩,⟨Z565,Z1606,Z2525,Z3813⟩,⟨Z791,(R (R Z1904 u97 97) u109 109),Z2794,Z3955⟩⟩,⟨⟨(R u1 Z195 1),Z1129,(R u34 Z2128 34),(R u63 Z3268 63)⟩,⟨Z402,(R u94 (R u82 Z1332 82) 94),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3635⟩,⟨Z618,Z1751,(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨(R Z826 u79 79),Z1955,Z2901,(R (R Z4045 u27 27) u91 91)⟩⟩,⟨⟨Z261,Z1192,Z2179,Z3337⟩,⟨(R u65 Z446 65),(R Z1441 u91 91),Z2370,Z3721⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1798 u97 97),(R Z2696 u114 114),Z3900⟩,⟨(R (R Z965 u81 81) u91 91),Z2015,(R (R Z2960 u123 123) u125 125),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4135,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1038,Z2052,Z3087⟩,⟨(R u15 Z320 15),Z1227,Z2235,Z3488⟩,⟨(R u15 Z513 15),(R u94 Z1536 94),(R Z2460 u47 47),Z3773⟩,⟨(R u15 Z779 15),Z1852,Z2761,Z3934⟩⟩,⟨⟨⟨Z172,Z4164,Z172,Z172⟩,(R u18 Z1077 18),(R u45 Z2077 45),(R (R Z3199 u30 30) u61 61)⟩,⟨Z384,(R u18 Z1290 18),Z2262,Z3591⟩,⟨Z596,(R Z1631 u31 31),Z2594,Z3829⟩,⟨Z796,(R u34 Z1918 34),(R Z2804 u114 114),Z3959⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),(R u63 Z3272 63)⟩,⟨Z406,Z1407,Z2329,Z3651⟩,⟨(R u45 Z628 45),Z1764,Z2653,Z3877⟩,⟨(R u82 Z906 82),(R (R Z1979 u47 47) u55 55),(R (R Z2909 u119 119) u128 128),(R (R Z4049 u27 27) u91 91)⟩⟩,⟨⟨Z283,Z1200,(R (R Z2195 u47 47) u59 59),Z3375⟩,⟨(R u65 Z452 65),Z1447,(R Z2376 u109 109),Z3733⟩,⟨(R u94 Z707 94),(R u34 Z1802 34),Z2707,Z3906⟩,⟨(R u18 Z973 18),Z2019,Z2966,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4140,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1052,Z2056,(R Z3094 u59 59)⟩,⟨Z332,Z1234,Z2242,Z3496⟩,⟨(R u15 Z530 15),(R u94 Z1541 94),(R u111 Z2466 111),Z3791⟩,⟨(R u15 Z783 15),(R u45 Z1867 45),(R Z2778 u50 50),Z3938⟩⟩,⟨⟨Z185,(R u94 (R u82 Z1107 82) 94),Z2093,(R u94 Z3221 94)⟩,⟨Z394,(R u82 Z1316 82),Z2268,Z3614⟩,⟨Z610,Z1649,(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨Z817,(R u98 Z1937 98),Z2872,Z4030⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3318⟩,⟨(R u1 Z421 1),(R Z1418 u27 27),(R u45 Z2333 45),Z3682⟩,⟨(R u45 (R u15 Z633 15) 45),Z1779,Z2680,Z3881⟩,⟨Z917,(R u111 Z1986 111),(R (R Z2933 u59 59) u61 61),Z4056⟩⟩,⟨⟨Z293,Z1212,(R u111 Z2203 111),Z3399⟩,⟨Z472,(R (R Z1473 u31 31) u61 61),(R Z2380 u109 109),Z3739⟩,⟨Z715,Z1824,(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R u82 Z999 82),Z2026,Z2994,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4111,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1010 82),Z2041,Z3004⟩,⟨(R u15 Z308 15),Z1217,Z2223,Z3456⟩,⟨Z497,(R u94 Z1528 94),Z2435,Z3760⟩,⟨(R u15 Z735 15),(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1064,Z2061,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z350 u79 79),(R (R Z1259 u17 17) u27 27),Z2254,Z3542⟩,⟨(R (R Z561 u79 79) u91 91),(R u94 Z1548 94),Z2499,Z3806⟩,⟨Z788,Z1888,Z2788,Z3949⟩⟩,⟨⟨(R Z191 u66 66),(R u94 (R u82 Z1119 82) 94),Z2117,(R u63 Z3265 63)⟩,⟨Z399,(R u82 Z1328 82),(R u45 Z2283 45),Z3620⟩,⟨Z615,(R u98 Z1739 98),Z2636,Z3860⟩,⟨Z822,(R u98 Z1948 98),(R Z2884 u55 55),(R (R Z4039 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z239 65),Z1187,Z2166,Z3327⟩,⟨(R u65 Z440 65),Z1438,Z2367,Z3697⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1794 u97 97),Z2691,Z3886⟩,⟨Z953,(R Z2007 u119 119),Z2948,Z4063⟩⟩⟩,⟨⟨⟨⟨Z88,Z4120,Z88,Z88⟩,Z1023,Z2046,(R Z3017 u114 114)⟩,⟨(R u15 Z315 15),Z1224,Z2229,Z3464⟩,⟨(R Z510 u66 66),(R u94 Z1533 94),(R Z2457 u47 47),Z3764⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1840 98),Z2753,Z3925⟩⟩,⟨⟨⟨Z139,Z4161,Z139,Z139⟩,(R Z1072 u81 81),(R u45 Z2065 45),(R Z3123 u128 128)⟩,⟨Z377,(R (R Z1282 u81 81) u91 91),Z2258,Z3581⟩,⟨Z571,(R (R Z1628 u30 30) u31 31),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3823⟩,⟨Z792,Z1905,Z2795,Z3956⟩⟩,⟨⟨(R u1 Z205 1),Z1132,(R u34 Z2132 34),(R u63 Z3269 63)⟩,⟨Z403,(R u82 Z1334 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3639⟩,⟨(R u15 Z621 15),Z1752,(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨(R Z827 u79 79),Z1958,Z2904,(R (R Z4046 u27 27) u91 91)⟩⟩,⟨⟨(R Z270 u2 2),Z1196,Z2185,Z3339⟩,⟨(R u65 Z447 65),(R Z1442 u91 91),Z2371,Z3722⟩,⟨(R Z694 u30 30),Z1799,(R Z2697 u114 114),(R (R Z3901 u27 27) u91 91)⟩,⟨(R (R Z967 u81 81) u91 91),Z2016,(R (R Z2961 u123 123) u125 125),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,Z2053,Z3091⟩,⟨Z323,Z1228,Z2236,Z3489⟩,⟨(R u15 Z517 15),(R u94 Z1538 94),(R u111 Z2462 111),Z3774⟩,⟨(R u15 Z780 15),(R u45 Z1854 45),Z2762,Z3935⟩⟩,⟨⟨⟨Z175,Z4165,Z175,Z175⟩,(R u18 Z1082 18),Z2080,(R (R Z3200 u30 30) u61 61)⟩,⟨Z386,(R u18 Z1297 18),Z2265,Z3595⟩,⟨Z597,(R u94 Z1643 94),Z2597,Z3830⟩,⟨Z814,(R u34 Z1922 34),(R Z2805 u114 114),Z3960⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),(R u63 Z3273 63)⟩,⟨(R u1 Z408 1),Z1412,(R u45 Z2330 45),Z3652⟩,⟨(R u15 Z630 15),Z1766,(R Z2670 u50 50),Z3878⟩,⟨(R u82 Z907 82),(R (R Z1982 u47 47) u55 55),(R (R Z2910 u119 119) u128 128),Z4050⟩⟩,⟨⟨Z287,Z1202,(R (R Z2196 u47 47) u59 59),Z3385⟩,⟨Z455,(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2377 u109 109),Z3735⟩,⟨(R u94 Z709 94),(R u34 Z1803 34),(R (R Z2721 u55 55) u61 61),Z3907⟩,⟨(R u18 Z985 18),Z2020,Z2971,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4153,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,Z2057,(R Z3096 u59 59)⟩,⟨Z336,Z1235,Z2247,Z3521⟩,⟨(R Z536 u27 27),(R u94 Z1542 94),(R u111 Z2468 111),Z3793⟩,⟨(R u15 Z784 15),(R u45 Z1872 45),Z2781,Z3939⟩⟩,⟨⟨Z186,(R u82 Z1109 82),Z2100,(R u94 Z3222 94)⟩,⟨Z395,(R u94 (R u82 Z1319 82) 94),Z2269,Z3615⟩,⟨Z611,(R (R Z1657 u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨Z818,(R u98 Z1938 98),(R Z2880 u55 55),Z4032⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3319⟩,⟨(R u1 Z423 1),Z1432,(R u45 Z2335 45),Z3683⟩,⟨(R u45 (R u15 Z634 15) 45),Z1780,Z2681,Z3882⟩,⟨Z924,Z1988,(R (R Z2935 u59 59) u61 61),Z4059⟩⟩,⟨⟨(R Z294 u66 66),Z1213,(R u111 Z2207 111),Z3415⟩,⟨(R Z483 u2 2),(R u94 Z1478 94),(R u127 (R u111 Z2414 111) 127),Z3741⟩,⟨(R u94 Z716 94),(R u98 Z1826 98),Z2733,Z3914⟩,⟨(R u82 Z1000 82),Z2028,Z2995,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),Z2043,Z3007⟩,⟨(R u15 Z309 15),Z1218,Z2224,Z3460⟩,⟨Z498,(R u94 Z1529 94),Z2446,Z3761⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1065,Z2062,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z351 u79 79),Z1268,Z2255,Z3543⟩,⟨(R (R Z563 u79 79) u91 91),(R u94 Z1551 94),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3808⟩,⟨Z789,(R (R Z1900 u97 97) u109 109),Z2789,Z3950⟩⟩,⟨⟨(R Z193 u66 66),(R u94 (R u82 Z1120 82) 94),(R u34 Z2119 34),(R u63 Z3266 63)⟩,⟨Z400,(R u82 Z1329 82),(R u45 Z2285 45),Z3632⟩,⟨Z616,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z823,(R u98 Z1949 98),Z2897,(R (R Z4041 u27 27) u91 91)⟩⟩,⟨⟨Z244,Z1190,Z2170,Z3328⟩,⟨(R u65 Z441 65),Z1439,Z2368,Z3716⟩,⟨(R (R Z667 u79 79) u109 109),(R Z1795 u97 97),Z2692,Z3895⟩,⟨Z962,Z2011,Z2958,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4121,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1025,Z2047,Z3071⟩,⟨(R u15 Z317 15),Z1225,Z2230,Z3465⟩,⟨(R Z511 u66 66),(R u94 Z1534 94),(R Z2458 u47 47),Z3765⟩,⟨Z777,(R u98 Z1841 98),Z2755,Z3928⟩⟩,⟨⟨⟨Z141,Z4162,Z141,Z141⟩,(R Z1074 u81 81),Z2067,Z3177⟩,⟨Z378,(R (R Z1285 u81 81) u91 91),Z2259,Z3582⟩,⟨Z573,(R (R Z1629 u30 30) u31 31),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3826⟩,⟨Z793,(R u34 Z1906 34),(R Z2801 u114 114),Z3957⟩⟩,⟨⟨(R u1 Z207 1),Z1135,(R u34 Z2134 34),(R u63 Z3270 63)⟩,⟨Z404,Z1394,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3641⟩,⟨(R u45 (R u15 Z622 15) 45),Z1754,Z2647,Z3874⟩,⟨(R Z828 u79 79),Z1962,(R (R Z2906 u119 119) u128 128),(R (R Z4047 u27 27) u91 91)⟩⟩,⟨⟨Z275,Z1197,(R (R Z2191 u47 47) u59 59),Z3341⟩,⟨(R u65 Z449 65),(R Z1443 u91 91),Z2374,Z3724⟩,⟨(R Z695 u30 30),(R u34 Z1800 34),(R Z2699 u114 114),Z3902⟩,⟨(R (R Z969 u81 81) u91 91),Z2017,(R (R Z2964 u123 123) u125 125),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4137,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1046 u17 17),Z2054,(R Z3092 u59 59)⟩,⟨Z329,Z1229,Z2240,Z3491⟩,⟨(R u15 Z519 15),(R u94 Z1539 94),(R u111 Z2463 111),Z3787⟩,⟨(R u15 Z781 15),(R u45 Z1860 45),Z2767,Z3936⟩⟩,⟨⟨⟨Z177,Z4167,Z177,Z177⟩,(R u18 Z1089 18),(R u45 Z2083 45),(R (R Z3201 u30 30) u61 61)⟩,⟨Z388,(R u18 Z1302 18),Z2266,Z3596⟩,⟨Z606,(R u94 Z1644 94),Z2604,Z3831⟩,⟨Z815,(R u98 Z1932 98),Z2859,(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z226 65),Z1167,(R u98 Z2151 98),(R u63 Z3274 63)⟩,⟨(R u1 Z417 1),Z1413,(R u45 Z2331 45),Z3670⟩,⟨(R u45 (R u15 Z631 15) 45),(R Z1769 u33 33),Z2678,Z3879⟩,⟨(R u82 Z910 82),(R (R Z1983 u47 47) u55 55),(R Z2911 u128 128),Z4053⟩⟩,⟨⟨Z288,Z1210,(R u111 Z2197 111),Z3392⟩,⟨Z460,(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2378 u109 109),Z3737⟩,⟨(R u94 Z711 94),(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨(R u82 Z997 82),Z2021,(R Z2990 u50 50),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4154,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1057,Z2058,Z3111⟩,⟨Z342,Z1242,Z2250,Z3536⟩,⟨Z542,(R u94 Z1545 94),(R u111 Z2470 111),Z3797⟩,⟨(R u15 Z785 15),(R Z1875 u33 33),Z2782,(R (R Z3944 u27 27) u91 91)⟩⟩,⟨⟨Z187,(R u94 (R u82 Z1113 82) 94),Z2106,(R u94 Z3223 94)⟩,⟨Z396,(R u82 Z1322 82),Z2270,Z3617⟩,⟨Z612,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2623,Z3848⟩,⟨Z819,(R u98 Z1942 98),(R Z2881 u55 55),(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3321⟩,⟨(R u1 Z424 1),Z1433,(R u45 Z2337 45),Z3684⟩,⟨(R u45 Z637 45),Z1781,Z2682,Z3883⟩,⟨Z936,(R u111 Z1993 111),(R (R Z2938 u59 59) u61 61),Z4060⟩⟩,⟨⟨(R Z296 u66 66),Z1214,(R u111 Z2209 111),Z3424⟩,⟨Z486,(R u94 Z1481 94),(R u127 (R u111 Z2416 111) 127),Z3756⟩,⟨(R u94 Z717 94),(R u98 Z1827 98),Z2736,Z3915⟩,⟨(R u82 Z1007 82),Z2029,Z2997,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4113,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),Z2044,(R Z3015 u114 114)⟩,⟨Z310,Z1222,Z2226,Z3462⟩,⟨(R Z506 u66 66),(R u94 Z1530 94),Z2448,Z3762⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1838 98),(R Z2751 u125 125),(R (R Z3923 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4159,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1069,Z2063,(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z352 u79 79),Z1271,Z2256,Z3553⟩,⟨(R (R Z564 u79 79) u91 91),(R u94 Z1552 94),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3809⟩,⟨Z790,(R (R Z1903 u97 97) u109 109),Z2793,Z3952⟩⟩,⟨⟨Z194,(R u82 Z1121 82),(R u34 Z2122 34),(R u63 Z3267 63)⟩,⟨Z401,(R u94 (R u82 Z1331 82) 94),(R u45 Z2294 45),Z3633⟩,⟨Z617,Z1746,(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R Z825 u79 79),(R u98 Z1950 98),Z2898,(R (R Z4044 u27 27) u91 91)⟩⟩,⟨⟨Z249,Z1191,Z2174,Z3335⟩,⟨(R u65 Z443 65),Z1440,Z2369,Z3719⟩,⟨(R (R Z668 u79 79) u109 109),(R Z1796 u97 97),Z2693,Z3896⟩,⟨(R (R Z964 u81 81) u91 91),Z2013,(R (R Z2959 u123 123) u125 125),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4123,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,Z2051,Z3085⟩,⟨(R u15 Z318 15),Z1226,Z2233,Z3467⟩,⟨Z512,(R u94 Z1535 94),(R Z2459 u47 47),Z3771⟩,⟨(R u15 Z778 15),Z1850,Z2756,Z3931⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4163,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1076,(R u45 Z2076 45),(R Z3198 u61 61)⟩,⟨Z382,Z1288,Z2261,Z3589⟩,⟨Z579,(R (R Z1630 u30 30) u31 31),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3827⟩,⟨Z795,(R u34 Z1912 34),(R Z2802 u114 114),Z3958⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1153 u31 31) u55 55),(R u34 Z2137 34),(R u63 Z3271 63)⟩,⟨Z405,Z1406,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3642⟩,⟨(R u45 Z625 45),Z1763,Z2652,Z3875⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1971,(R (R Z2907 u119 119) u128 128),(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨Z276,Z1199,(R (R Z2193 u47 47) u59 59),Z3357⟩,⟨(R u65 Z450 65),(R Z1445 u91 91),Z2375,Z3726⟩,⟨(R u94 Z705 94),(R u34 Z1801 34),Z2700,Z3903⟩,⟨Z970,Z2018,Z2965,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4139,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1051,Z2055,(R Z3093 u59 59)⟩,⟨Z330,Z1230,Z2241,Z3495⟩,⟨(R u15 Z525 15),(R u94 Z1540 94),(R u111 Z2465 111),Z3789⟩,⟨(R u15 Z782 15),(R u45 Z1866 45),Z2768,Z3937⟩⟩,⟨⟨Z184,(R u82 Z1103 82),(R Z2088 u33 33),Z3220⟩,⟨Z392,(R u18 Z1303 18),Z2267,Z3613⟩,⟨Z608,(R u94 Z1646 94),(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨Z816,(R u98 Z1936 98),Z2871,Z4019⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3317⟩,⟨(R u1 Z420 1),(R Z1415 u27 27),(R u45 Z2332 45),Z3680⟩,⟨(R u15 Z632 15),Z1778,Z2679,Z3880⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1984 u47 47) u55 55),Z2912,Z4054⟩⟩,⟨⟨Z289,Z1211,(R u111 Z2201 111),Z3395⟩,⟨Z471,(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2379 u109 109),Z3738⟩,⟨(R u94 Z713 94),(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R u82 Z998 82),Z2025,Z2992,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4155,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1058,Z2059,Z3112⟩,⟨Z345,Z1254,Z2252,Z3538⟩,⟨Z547,(R u94 Z1546 94),(R Z2487 u128 128),Z3801⟩,⟨(R u15 Z786 15),Z1881,Z2783,Z3945⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1114 82),(R (R Z2112 u97 97) u109 109),(R (R Z3224 u125 125) u128 128)⟩,⟨Z397,(R u82 Z1323 82),Z2273,Z3618⟩,⟨Z613,(R u98 Z1735 98),Z2624,Z3854⟩,⟨Z820,(R u98 Z1943 98),(R Z2882 u55 55),(R (R Z4035 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z237 65),Z1182,(R u98 Z2160 98),Z3323⟩,⟨(R u65 Z434 65),Z1436,(R u45 Z2339 45),Z3686⟩,⟨Z650,Z1792,Z2683,Z3884⟩,⟨Z949,(R u111 Z1999 111),Z2946,Z4061⟩⟩,⟨⟨(R Z298 u66 66),Z1215,(R u111 Z2214 111),Z3451⟩,⟨Z488,(R (R Z1499 u95 95) u125 125),(R u127 (R u111 Z2425 111) 127),Z3758⟩,⟨Z719,(R u98 Z1828 98),Z2745,Z3916⟩,⟨(R u82 Z1008 82),Z2031,Z2998,Z4109⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
