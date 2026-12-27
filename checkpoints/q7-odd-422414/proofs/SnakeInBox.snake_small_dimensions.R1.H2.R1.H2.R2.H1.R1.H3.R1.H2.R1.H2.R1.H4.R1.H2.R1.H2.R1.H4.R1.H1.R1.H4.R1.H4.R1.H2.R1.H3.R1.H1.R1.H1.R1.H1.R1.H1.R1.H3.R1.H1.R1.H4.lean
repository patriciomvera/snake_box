import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s978631 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 127008828350631) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 8043618171440365453450) (lf 2072701) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2007221) (lf 102264782405656) (lf 2007221) (lf 2007221)) (node (lf 132506252353741) (lf 136351656640566) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 43432789811215) (lf 68727060930667) (lf 43432789811215) (lf 43432789811215)) (node (lf 1368227) (lf 3547567) (lf 1368227) (lf 1368227)) (node (lf 68723570860061) (lf 119857371365406) (lf 68723570860061) (lf 68723570860061)) (node (lf 2040021) (lf 16241942642) (lf 2040021) (lf 2040021))) (node (node (lf 15944596496403) (lf 1080992568866095278) (lf 15944596496403) (lf 15944596496403)) (node (lf 8633859947400709554314) (lf 3342691) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679561) (lf 1876131) (lf 1679561) (lf 1679561)) (lf 1810525)) (node (node (lf 1261025489527685140) (lf 2007157) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1417361) (lf 3473785) (lf 1417361) (lf 1417361)) (node (lf 8043708269824413548682) (lf 126455514972206) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 193520556703776))) (node (node (node (lf 1335435) (lf 66528037642313) (lf 1335435) (lf 1335435)) (node (lf 1302559) (lf 1711436585126035516) (lf 1302559) (lf 1302559)) (node (lf 1499289) (lf 95667980976156) (lf 1499289) (lf 1499289)) (node (lf 16309248211) (lf 119859250413626) (lf 16309248211) (lf 16309248211))) (node (node (lf 113810124972175) (lf 130307900154029) (lf 113810124972175) (lf 113810124972175)) (node (lf 10773348927599370633250) (lf 3408207) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 483375) (lf 126454441230366) (lf 483375) (lf 483375)) (node (lf 2040009) (lf 126458870415456) (lf 2040009) (lf 2040009))) (node (node (lf 87421443301523) (lf 202317723664464) (lf 87421443301523) (lf 87421443301523)) (node (lf 1417357) (lf 3457387) (lf 1417357) (lf 1417357)) (node (lf 1876181) (lf 16241680498) (lf 1876181) (lf 1876181)) (lf 68725987057693)) (node (node (lf 50029859676187) (lf 136905641320629) (lf 50029859676187) (lf 50029859676187)) (node (lf 102816619602099) (lf 3391869) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832771277) (lf 136351119769646) (lf 14832771277) (lf 14832771277)) (lf 106994141352965631956762658))) (node (node (node (lf 11208351879) (lf 1630362445917470794) (lf 11208351879) (lf 11208351879)) (node (lf 87421510402190) (lf 16980476124) (lf 87421510402190) (lf 87421510402190)) (node (lf 2039961) (lf 10603487262) (lf 2039961) (lf 2039961)) (node (lf 14832804051) (lf 133053390143546) (lf 14832804051) (lf 14832804051))) (node (node (lf 113810124955783) (lf 1974503) (lf 113810124955783) (lf 113810124955783)) (node (lf 127005875298439) (lf 3490139) (lf 127005875298439) (lf 127005875298439)) (node (lf 385055) (lf 136350046027806) (lf 385055) (lf 385055)) (node (lf 1558296054712647754) (lf 136354475212896) (lf 1558296054712647754) (lf 1558296054712647754))) (node (node (lf 100615985488019) (lf 134706483716307) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452175) (lf 3457393) (lf 11745452175) (lf 11745452175)) (node (lf 15503777927) (lf 102266258800686) (lf 15503777927) (lf 15503777927)) (lf 139103322218709)) (node (node (lf 87421711769739) (lf 9150688575524852891828) (lf 87421711769739) (lf 87421711769739)) (node (lf 133602945163411) (lf 3383707) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523139655) (lf 113261912113206) (lf 44535523139655) (lf 44535523139655)) (lf 1876195))) (node (node (node (lf 10403045515) (lf 15772442827) (lf 10403045515) (lf 10403045515)) (node (lf 53328528777241) (lf 3482023) (lf 53328528777241) (lf 53328528777241)) (node (lf 102816283967642) (lf 102265185058846) (lf 102816283967642) (lf 102816283967642)) (node (lf 16443482325) (lf 1876163) (lf 16443482325) (lf 16443482325))) (node (node (lf 12013723795) (lf 1925295) (lf 12013723795) (lf 12013723795)) (node (lf 102816082665643) (lf 3473761) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728707) (lf 12215148598) (lf 1728707) (lf 1728707)) (node (lf 121510733373595) (lf 16108003440) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 10671546503) (lf 134156727894194) (lf 10671546503) (lf 10671546503)) (node (lf 11745419407) (lf 3375481) (lf 11745419407) (lf 11745419407)) (node (lf 1908937) (lf 119858445107246) (lf 1908937) (lf 1908937)) (lf 1843297)) (node (node (lf 102815008776339) (lf 25233924212) (lf 102815008776339) (lf 102815008776339)) (node (lf 8929061900174174208146) (lf 102264245534736) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62128917192783) (lf 126456051843126) (lf 62128917192783) (lf 62128917192783)) (lf 1892455)))) (node (node (node (node (lf 1138823) (lf 15503777959) (lf 1138823) (lf 1138823)) (node (lf 86321998758028) (lf 1711436585663037532) (lf 86321998758028) (lf 86321998758028)) (node (lf 12282388631) (lf 119856968712216) (lf 12282388631) (lf 12282388631)) (node (lf 123709085556881) (lf 138550679928886) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 43433863553039) (lf 132507057873101) (lf 43433863553039) (lf 43433863553039)) (node (lf 1400995) (lf 3178821) (lf 1400995) (lf 1400995)) (node (lf 68723570810909) (lf 123155906297886) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843401) (lf 16644595832) (lf 1843401) (lf 1843401))) (node (node (lf 46731190542357) (lf 1657386792527921232) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 3359079) (lf 1417261) (lf 1417261)) (node (lf 1745097) (lf 15436374118) (lf 1745097) (lf 1745097)) (lf 68725987057755)) (node (node (lf 1261025489527685128) (lf 68727597867123) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1974445) (lf 3506553) (lf 1974445) (lf 1974445)) (node (lf 1679437) (lf 128654538260526) (lf 1679437) (lf 1679437)) (lf 15101296848))) (node (node (node (lf 1335443) (lf 66528037642281) (lf 1335443) (lf 1335443)) (node (lf 10671571094) (lf 139104597410012) (lf 10671571094) (lf 10671571094)) (node (lf 2039991) (lf 100066027552796) (lf 2039991) (lf 2039991)) (node (lf 16309182611) (lf 15369453626) (lf 16309182611) (lf 16309182611))) (node (node (lf 96217938911371) (lf 139104396091565) (lf 96217938911371) (lf 96217938911371)) (node (lf 1417379) (lf 3359067) (lf 1417379) (lf 1417379)) (node (lf 483359) (lf 128653464518686) (lf 483359) (lf 483359)) (node (lf 2039961) (lf 128657893703776) (lf 2039961) (lf 2039961))) (node (node (lf 87421443301511) (lf 1974509) (lf 87421443301511) (lf 87421443301511)) (node (lf 1941677) (lf 3539307) (lf 1941677) (lf 1941677)) (node (lf 1026937276964864194) (lf 16644333688) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 68725718556701)) (node (node (lf 50029725442059) (lf 139104664576213) (lf 50029725442059) (lf 50029725442059)) (node (lf 133602945179827) (lf 3416479) (lf 133602945179827) (lf 133602945179827)) (node (lf 15906513101) (lf 138550143057966) (lf 15906513101) (lf 15906513101)) (lf 8634112179769926238370))) (node (node (node (lf 13355835527) (lf 1630362445917470762) (lf 13355835527) (lf 13355835527)) (node (lf 53328528793629) (lf 3162371) (lf 53328528793629) (lf 53328528793629)) (node (lf 136351657132184) (lf 10940039198) (lf 136351657132184) (lf 136351657132184)) (node (lf 16443416787) (lf 136351925076026) (lf 16443416787) (lf 16443416787))) (node (node (lf 113811198828687) (lf 1974447) (lf 113811198828687) (lf 113811198828687)) (node (lf 819750800901554310) (lf 3318163) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 811075) (lf 138549069316126) (lf 811075) (lf 811075)) (node (lf 1558296054712647706) (lf 138553498501216) (lf 1558296054712647706) (lf 1558296054712647706))) (node (node (lf 10671546515) (lf 134706483585203) (lf 10671546515) (lf 10671546515)) (node (lf 1433771) (lf 3482023) (lf 1433771) (lf 1433771)) (node (lf 8486430125394151096454) (lf 11677491246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139103322218701)) (node (node (lf 102815008792731) (lf 9298276040562678857908) (lf 102815008792731) (lf 102815008792731)) (node (lf 133603213598867) (lf 86871082516496) (lf 133603213598867) (lf 133603213598867)) (node (lf 1504246261309063238) (lf 119858981978166) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 1908965))) (node (node (node (lf 11476787339) (lf 15772442795) (lf 11476787339) (lf 11476787339)) (node (lf 53328528777233) (lf 3522841) (lf 53328528777233) (lf 53328528777233)) (node (lf 12550815914) (lf 10603749406) (lf 12550815914) (lf 12550815914)) (node (lf 1728663) (lf 15436636262) (lf 1728663) (lf 1728663))) (node (node (lf 12013756563) (lf 1892559) (lf 12013756563) (lf 12013756563)) (node (lf 102815948431499) (lf 3490145) (lf 102815948431499) (lf 102815948431499)) (node (lf 1859779) (lf 12483584058) (lf 1859779) (lf 1859779)) (node (lf 120960977617098) (lf 16242221170) (lf 120960977617098) (lf 120960977617098))) (node (node (lf 12282224791) (lf 134156727763122) (lf 12282224791) (lf 12282224791)) (node (lf 1433773) (lf 3408249) (lf 1433773) (lf 1433773)) (node (lf 1663051) (lf 123156980039726) (lf 1663051) (lf 1663051)) (lf 193520556802128)) (node (node (lf 102815008776331) (lf 25233924200) (lf 102815008776331) (lf 102815008776331)) (node (lf 7852236853) (lf 119856431841296) (lf 7852236853) (lf 7852236853)) (node (lf 62127843434513) (lf 128655075131446) (lf 62127843434513) (lf 62127843434513)) (lf 1612345848116297798)))) (node (node (node (node (lf 1204359) (lf 1044962122311188646) (lf 1204359) (lf 1204359)) (node (lf 120956816408716) (lf 1711436585663037500) (lf 120956816408716) (lf 120956816408716)) (node (lf 100617260679318) (lf 138548666662936) (lf 100617260679318) (lf 100617260679318)) (node (lf 1728595) (lf 13087752250) (lf 1728595) (lf 1728595))) (node (node (lf 87420906365067) (lf 139104127639757) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466531) (lf 3293509) (lf 1466531) (lf 1466531)) (node (lf 68723570745373) (lf 10604027934) (lf 68723570745373) (lf 68723570745373)) (node (lf 2040033) (lf 16913031292) (lf 2040033) (lf 2040033))) (node (node (lf 954862087250813074) (lf 202317723697256) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1417387) (lf 3359083) (lf 1417387) (lf 1417387)) (node (lf 1876169) (lf 15704809578) (lf 1876169) (lf 1876169)) (lf 53332555816989)) (node (node (lf 1253525) (lf 68727597867093) (lf 1253525) (lf 1253525)) (node (lf 131953073684624) (lf 3187075) (lf 131953073684624) (lf 131953073684624)) (node (lf 14027432139) (lf 131953073193006) (lf 14027432139) (lf 14027432139)) (lf 1859683))) (node (node (node (lf 873787397950750854) (lf 62129453998121) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 10671571086) (lf 16980541676) (lf 10671571086) (lf 10671571086)) (node (lf 1482905) (lf 102265050841116) (lf 1482905) (lf 1482905)) (node (lf 8929206032956583854226) (lf 126456320278586) (lf 8929206032956583854226) (lf 8929206032956583854226))) (node (node (lf 113810124955787) (lf 8855504637150434525356) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482925) (lf 3391835) (lf 1482925) (lf 1482925)) (node (lf 450607) (lf 131951999451166) (lf 450607) (lf 450607)) (node (lf 15101141145) (lf 131956428636256) (lf 15101141145) (lf 15101141145))) (node (node (lf 10671562903) (lf 1990771) (lf 10671562903) (lf 10671562903)) (node (lf 1433647) (lf 3375473) (lf 1433647) (lf 1433647)) (node (lf 1630279) (lf 16912769148) (lf 1630279) (lf 1630279)) (lf 68725718491165)) (node (node (lf 50031738724379) (lf 139104664576181) (lf 50031738724379) (lf 50031738724379)) (node (lf 133603213615283) (lf 3441021) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027432077) (lf 102266795671606) (lf 14027432077) (lf 14027432077)) (lf 8929260084949279064226))) (node (node (node (lf 13745036271623) (lf 1630362445917274154) (lf 13745036271623) (lf 13745036271623)) (node (lf 53328528793625) (lf 3350935) (lf 53328528793625) (lf 53328528793625)) (node (lf 1531963) (lf 95668115193886) (lf 1531963) (lf 1531963)) (node (lf 1810645) (lf 138550948364346) (lf 1810645) (lf 1810645))) (node (node (lf 7600842263877932630150) (lf 1925351) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1035923583015338118) (lf 3375457) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630403) (lf 11677319203) (lf 1630403) (lf 1630403)) (node (lf 1558296054712582170) (lf 15436914790) (lf 1558296054712582170) (lf 1558296054712582170))) (node (node (lf 12282159251) (lf 133605898215603) (lf 12282159251) (lf 12282159251)) (node (lf 11745419407) (lf 3506545) (lf 11745419407) (lf 11745419407)) (node (lf 1646791) (lf 13087653934) (lf 1646791) (lf 1646791)) (lf 123709890863261)) (node (node (lf 120407194837147) (lf 206716307144808) (lf 120407194837147) (lf 120407194837147)) (node (lf 6863008549520194945170) (lf 95667175669776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1504246261309063182) (lf 123157516910646) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 1941733))) (node (node (node (lf 11476885643) (lf 1062978719843958954) (lf 11476885643) (lf 11476885643)) (node (lf 53328528744465) (lf 3309861) (lf 53328528744465) (lf 53328528744465)) (node (lf 12550815898) (lf 13087522846) (lf 12550815898) (lf 12550815898)) (node (lf 14094483606) (lf 15705071722) (lf 14094483606) (lf 14094483606))) (node (node (lf 14161240211) (lf 1892527) (lf 14161240211) (lf 14161240211)) (node (lf 129205167038635) (lf 3514795) (lf 129205167038635) (lf 129205167038635)) (node (lf 11953940565911115726914) (lf 1597603) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 120960977617050) (lf 16644874360) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 12282159239) (lf 1099011914909499570) (lf 12282159239) (lf 12282159239)) (node (lf 1433745) (lf 3424633) (lf 1433745) (lf 1433745)) (node (lf 58829979639883) (lf 11677769774) (lf 58829979639883) (lf 58829979639883)) (lf 193520556802080)) (node (node (lf 120407194820747) (lf 2040053) (lf 120407194820747) (lf 120407194820747)) (node (lf 1482931) (lf 86871619387416) (lf 1482931) (lf 1482931)) (node (lf 62128917192721) (lf 131953610063926) (lf 62128917192721) (lf 62128917192721)) (lf 1612345848116297766)))) (node (node (node (node (lf 1335431) (lf 66528037642343) (lf 1335431) (lf 1335431)) (node (lf 120956816359564) (lf 1711436585662906428) (lf 120956816359564) (lf 120956816359564)) (node (lf 1499317) (lf 86871887822876) (lf 1499317) (lf 1499317)) (node (lf 16309199059) (lf 113262180548666) (lf 16309199059) (lf 16309199059))) (node (node (lf 87420906365063) (lf 139104127639725) (lf 87420906365063) (lf 87420906365063)) (node (lf 1859747) (lf 3359055) (lf 1859747) (lf 1859747)) (node (lf 483383) (lf 15369224222) (lf 483383) (lf 483383)) (node (lf 1843353) (lf 15369617486) (lf 1843353) (lf 1843353))) (node (node (lf 1237015) (lf 202317723697232) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 3391851) (lf 15906218155) (lf 15906218155)) (node (lf 1745101) (lf 16107462768) (lf 1745101) (lf 1745101)) (lf 68725718605853)) (node (node (lf 1269787) (lf 139104933028083) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 3375485) (lf 1466419) (lf 1466419)) (node (lf 14832738507) (lf 133052584837166) (lf 14832738507) (lf 14832738507)) (lf 63229100089443))) (node (node (node (lf 10134610055) (lf 1117024664621449416) (lf 10134610055) (lf 10134610055)) (node (lf 10671538318) (lf 16980541660) (lf 10671538318) (lf 10671538318)) (node (lf 2039989) (lf 138548935098396) (lf 2039989) (lf 2039989)) (node (lf 1745107) (lf 131953878499386) (lf 1745107) (lf 1745107))) (node (node (lf 96217938911367) (lf 1974507) (lf 96217938911367) (lf 96217938911367)) (node (lf 125356406571170) (lf 3473755) (lf 125356406571170) (lf 125356406571170)) (node (lf 450591) (lf 133051511095326) (lf 450591) (lf 450591)) (node (lf 1117015867118911640) (lf 133055940280416) (lf 1117015867118911640) (lf 1117015867118911640))) (node (node (lf 12282175639) (lf 1666395641519816754) (lf 12282175639) (lf 12282175639)) (node (lf 3154468903) (lf 3441009) (lf 3154468903) (lf 3154468903)) (node (lf 15503843527) (lf 100067235512366) (lf 15503843527) (lf 15503843527)) (lf 123709890977997)) (node (node (lf 87421711769747) (lf 9298276040563618513076) (lf 87421711769747) (lf 87421711769747)) (node (lf 133603213631667) (lf 3506557) (lf 133603213631667) (lf 133603213631667)) (node (lf 15906611405) (lf 13087719478) (lf 15906611405) (lf 15906611405)) (lf 827491))) (node (node (node (lf 40133852274697) (lf 15906726115) (lf 40133852274697) (lf 40133852274697)) (node (lf 18143888220177) (lf 3449251) (lf 18143888220177) (lf 18143888220177)) (node (lf 102816351084699) (lf 100066161770526) (lf 102816351084699) (lf 102816351084699)) (node (lf 2007253) (lf 14631329882) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 1925327) (lf 10403111059) (lf 10403111059)) (node (lf 1400875) (lf 3440993) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 11678277678) (lf 1663171) (lf 1663171)) (node (lf 121510733439131) (lf 15705350250) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 100615985488007) (lf 134156727894226) (lf 100615985488007) (lf 100615985488007)) (node (lf 1433743) (lf 3359091) (lf 1433743) (lf 1433743)) (node (lf 1712329) (lf 113261375242286) (lf 1712329) (lf 1712329)) (lf 9298167940976811344076)) (node (node (lf 120409073885339) (lf 206716307144808) (lf 120409073885339) (lf 120409073885339)) (node (lf 8929043885775664726162) (lf 100065222246416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 15369420854) (lf 1712209) (lf 1712209)) (lf 2007269))) (node (node (node (lf 112710479093899) (lf 1941613) (lf 112710479093899) (lf 112710479093899)) (node (lf 811043) (lf 3326245) (lf 811043) (lf 811043)) (node (lf 12550750362) (lf 113260301500446) (lf 12550750362) (lf 12550750362)) (node (lf 1843413) (lf 16107724912) (lf 1843413) (lf 1843413))) (node (node (lf 14161436819) (lf 1695919) (lf 14161436819) (lf 14161436819)) (node (lf 129205167022219) (lf 3309923) (lf 129205167022219) (lf 129205167022219)) (node (lf 1745091) (lf 14631067738) (lf 1745091) (lf 1745091)) (node (lf 120410617757850) (lf 16913309820) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1253401) (lf 133605831098546) (lf 1253401) (lf 1253401)) (node (lf 1974447) (lf 3449251) (lf 1974447) (lf 1974447)) (node (lf 129206375243915) (lf 15369355310) (lf 129206375243915) (lf 129206375243915)) (lf 1585320401323032608)) (node (node (lf 120409073901723) (lf 2040041) (lf 120409073901723) (lf 120409073901723)) (node (lf 16443154611) (lf 95667712540696) (lf 16443154611) (lf 16443154611)) (node (lf 123709085573325) (lf 133053121708086) (lf 123709085573325) (lf 123709085573325)) (lf 15504007367)))))
set_option maxRecDepth 65536 in
private def p978631 : Prog := (q (q (q (q (q (q (q (q (w 0x52a0b9c17902e5 0xbc416143c182ae 0xea410383b08787 0xf1e16f82dc878b) (w 0xf2616e82df059d 0xf2e16e82df056d 0x9e21e6c20704e9 0xb6214bc29705ba)) (q (w 0xf340fd83cf8786 0xacc14e43d1840e 0xa7609e80a9054a 0xf021e9c1890375) (w 0x2740f043c182ca 0x3cc00643d582fa 0x40413940f3814a 0x9ec1e4824487af))) (q (q (w 0x3d21e4c221040e 0x43405743d981fa 0xf76026808e87b7 0xdbc19c802b0019) (w 0xaf415d43df869e 0xf8e093831887c3 0xad4155c2f10555 0xe5c19f800c87cb)) (q (w 0xe5e15582e6867f 0xe961a683a50019 0xe161c2833b0019 0x7460e981d10295) (w 0x321a0c3410019 0xba219cc36f0672 0x36c05742e985d6 0xd361df834d06d6)))) (q (q (q (w 0xf6c09680db06a1 0xcee19d838b06da 0xf6e0fa81f70519 0x4bc079807b0629) (w 0x3ca1f3c34f06aa 0x4b418b836f00f6 0xa7a1f3c3e70262 0x22a054c0a9052a)) (q (w 0x412024c0790092 0xcfa14ac0a1014a 0xa7e03f807b00f2 0xcfe09a81390339) (w 0xfa603d80790019 0xd42156c2eb0559 0xc621f5c3150256 0xfae1f581310252))) (q (q (w 0xfb619b83550019 0xa5619f82950019 0xfbe0f881f704ad 0x46a05ac0a10169) (w 0xa6416843f181d2 0xb1617882c48533 0xb5a168c0ad0225 0x14c00642d785e2)) (q (w 0xb9414943f380b2 0xa7c01382fa8527 0x98c198429f80fe 0xa5c17642e58666) (w 0x29c0f881ec85db 0xbee018808e83db 0xb1a164c2d30591 0x66414842c785d6))))) (q (q (q (q (w 0xc401983ec8333 0xbae0cf814a85a7 0x52a1fac221048d 0x5a40ab83f7832a) (w 0x67c0d1814a82af 0xfe601e808a82d3 0x3921fdc0b50209 0xb3c12443fd815a)) (q (w 0x414982a287ff 0x10400b8015027a 0x25c03080630086 0x8f411c81ea8003) (w 0x80c06c80b4802b 0xf401d819d020a 0x23c0458019052a 0x106012808c802f))) (q (q (w 0x78a021c0ef0209 0x7c40f540618782 0x25e0be81e080c7 0x47206cc2bd05a9) (w 0x441f641eb81de 0x22c047803b0032 0x6fc0b381bc8527 0x60e0c181e2837b)) (q (w 0x6d20dfc2210421 0x3d2151c15d00d2 0x3d612b825f04d2 0x6d20a7c14f0339) (w 0xf940ee42d58386 0x36415d43c18366 0xf960c4835881b3 0x81c0fd83cf04f5)))) (q (q (q (w 0x95a1e7c36106ca 0x3ca200c197042e 0x3640ed40f3817e 0x46c1a844038486) (w 0x3fc05744058242 0xd7c19b825704be 0x67402d83ea880f 0x8a410b84068813)) (q (w 0xd7c1aa84010296 0xcdc07e80ae8803 0x3bc1a7440786be 0x2ba205c3eb025e) (w 0x10361af833704d2 0x103410b840704b1 0x61c0a542178452 0xd541af82170453))) (q (q (w 0x5e420142178802 0xdac0e1823706ae 0xda4103821f044a 0xd841b2835b042e) (w 0x10041aa835f0452 0x85c1118228842f 0xf94200835506be 0x1fc18a42178802)) (q (w 0x5bc0f1422386a2 0xd7c114821702d6 0xd3a10bc40106aa 0xc541f5812f03d6) (w 0x85e11a821683d7 0x34079815f0439 0x56c08b821c81e7 0x53400981730122)))))) (q (q (q (q (q (w 0xc540798059033a 0x42c1a780f5025e 0xcdc15a82f1054e 0xd5c12f821706aa) (w 0x672079c365046e 0x3cc002803902a6 0x8dc1ab817903b6 0x70c12f836506aa)) (q (w 0x3ce12b826706d6 0x47a000c00105e9 0xd3c093835107ce 0x3d4077840881eb) (w 0x1c400f808281eb 0x101408d830907d6 0x9841348287008a 0xaf417780f504b6))) (q (q (w 0x340e181db0576 0xa3200fc33706aa 0x54c00f836b04ce 0x52c079821b042e) (w 0x5e41aa81ab06be 0x7e11b836506ae 0xfcc0ce8013011d 0xcdc1a7812f062a)) (q (w 0x7c085800306aa 0xd3c0978314803f 0x67402a80530107 0x8dc00f800502a6) (w 0x4bc111401f86aa 0x42c1a74055824e 0x6f402ac05501e7 0xd540a5801f06b2)))) (q (q (q (w 0x6941ad401f86be 0xf5c12d401f803e 0x6ba07ac3eb01de 0x4f2027c19d009e) (w 0xb8c13d413d854a 0x76c15d815f857a 0xd3a0b9c179040e 0xd7c18a812f01ea)) (q (w 0x3fc13940f58502 0xda207fc25704be 0xa0407f81e5079e 0x2fc08f41bd86be) (w 0xd3c093835107d2 0x3d402c83f300b6 0xcdc0de814d033a 0xffa05fc01f06aa))) (q (q (w 0x9d407ac2dd05be 0x81c0f2825704c2 0x6f61b2817906c2 0xad40ed81c10515) (w 0xf44161826105e2 0x5e41b0820703f6 0x134041422386ca 0x88c0a6819d009e)) (q (w 0x8dc1ab81af037a 0x7c1b4821706b6 0xa4200fc0bf06d6 0xd5410b801f03a2) (w 0x8bc05f836b06be 0x7a026c1a1003f 0x70c0b9404f832e 0x8641b281bb06b2))))) (q (q (q (q (w 0xd6c11b8357045e 0xd840268369033e 0x654145836b04ae 0x7e10b804f003e) (w 0xd42026c40b0629 0x5dc124404f824e 0x536039811c817f 0x7a0b9c1d10515)) (q (w 0x57c158401f846a 0xd6403381b302bf 0x67c04581ea833f 0x67e1178365040e) (w 0x23a0dec11b07d5 0x6f40f5c08b0032 0xc240e3819e8433 0xd3c0938351029a))) (q (q (w 0xd640478011020a 0x6f419b8355001a 0xdac10d8255030a 0xd5410b825102e6) (w 0x7c0cd818b06be 0x66c10c417386c2 0x7c10d825502e6 0xda20b9c01f0312)) (q (w 0x1820b9c173034a 0x5cc10b821d02ce 0xd5400f81870296 0x45c040419f86be) (w 0x13408bc1eb0116 0x52c0ea818b0336 0x6f61af8355030e 0x6f412c81a507ad)))) (q (q (q (w 0x61c0a5817303a6 0x67c1af8355003e 0x1140b68086837b 0x60c1fe81e3022e) (w 0x62c0cd81a7009a 0xd7c1aa81870296 0x81c05f81e2822f 0xb3c1b0836506d2)) (q (w 0xda41e682dd05be 0x9841178365034a 0x6f408b825906c2 0x5cc117801f033e) (w 0x7b205fc01f0312 0x29c03141178276 0x3e605280f880c7 0x9c2059c0a10165))) (q (q (w 0x29407b417383ee 0x63609c818c81ef 0x582060c0a30181 0x4d40a94161826e) (w 0x54e0fb826e826b 0x9ca0cfc1f707ad 0x7d411641bd83ee 0x7ce0f9820e83db)) (q (w 0xb4a0fbc0a507b1 0x29c00a402d805a 0x27e04f81e8802b 0x1820f4c1090675) (w 0xcfc0ab4061826e 0x55e150829a826f 0x3209ec2b30279 0x29c00640a18142))))))) (q (q (q (q (q (q (w 0x28e051800c814f 0x32052c0a50019 0xc4c00640ab8156 0x85e1a1800c841f) (w 0x3210cc3490019 0xd2c0064223868e 0x361a2800c8453 0x2ba003c007015d)) (q (w 0x2c05740098012 0x2be19e80ae8017 0x27e0f78133013d 0x18a099c3990681) (w 0x7c400a41ef8276 0x29e09d80a6802b 0x83a057c399015d 0xe6c10b420f863a))) (q (q (w 0x8661d08218842f 0x8a2111c39f0445 0xe7400642298746 0x2fe11a80be801b) (w 0x3ca116c2ad0551 0x18c12b40f3824e 0x65c128c0bf06aa 0x61c1aa835f0296)) (q (w 0x96e1aa835f0296 0x44a134c03f04b1 0x75404080ed01de 0xb4120818103c6) (w 0x13404781eb0116 0x9a40cd81a704b2 0x96c128835500c6 0x1c052402d817e)))) (q (q (q (w 0x69401640638012 0x6040bf8240805b 0x5fe00e80c081db 0x6f408e811b015a) (w 0x7440cf418183a2 0x6940f1835f06aa 0x96c0a380bf01da 0x5940f1402d805a)) (q (w 0xb40c481cf0376 0x57c0da402d84b6 0x64c12f40ed80ce 0xd7c175415f84b2) (w 0xe5c0da419386aa 0x4840e3806d0512 0x1bc05880a080db 0x23c04581050032))) (q (q (w 0x82c104829c8143 0x9640f281be8243 0x69415781810592 0xd5418a804d0546) (w 0x2fc1b1815d06be 0x55c00041818382 0x6fc1f682cb0082 0x794007804700a6)) (q (w 0x1ac07f808d0116 0x6c40da818500ce 0xcd41a9835d06be 0x61408163028e) (w 0x4f4054820d01d9 0x99415f82c1023e 0x27c05b812501f6 0x6fc10a82890506))))) (q (q (q (q (w 0xabc15582c905ce 0x69c1b482ff0002 0xd440c08001834a 0x7040ea830900da) (w 0x93419a835306ba 0x64c0b1814703f2 0xd5c0ae83650442 0x2fc1b1802d0476)) (q (w 0x85405b811a8083 0x840ba82a9058e 0xfac0c182f502f6 0x5741108315009a) (w 0x1b40008350808f 0xcd41a9835d038e 0x8840b181f9049a 0xd5c020804702ba))) (q (q (w 0x64c1b2802d0476 0xd42000c0bf06c6 0x214039806b81e6 0x9540f9820480db) (w 0xd3c050819d0526 0xfb4093815100b2 0x1cc038806f06a2 0x78c0b6806d010a)) (q (w 0x10402380010612 0xd8c1aa823b06ae 0x2fc1b28193005a 0x10611d83568003) (w 0x600082310059 0x24005800707d9 0xd7c08680e3005b 0x74c0b58290808f)))) (q (q (q (w 0x1b60c9800106d6 0xdac03681d303c5 0xf4a000c1930002 0x41ac8165039e) (w 0x73c0f1406d8326 0x1b40c9800106b2 0x1b60a8819c8003 0x2161af810f0059)) (q (w 0xd3a00dc01b023d 0x67204fc12f0212 0xd7c01640a18026 0x2a60e08290805b) (w 0xd8205bc2210505 0xb205fc207046a 0x61c12b40ed821a 0x9b412c40f384d6))) (q (q (w 0x17602e806c81f7 0x2da036c22b0519 0x2f408f40b784c6 0x41407e80f8824b) (w 0x4f602b80b101f3 0x52e0d481a10295 0x64a0abc1170439 0x21a0a1c143028e)) (q (w 0x79410e41638192 0x36606c824682cb 0x7a0b5c3cb03b9 0x384076401f8352) (w 0x5b60c7818c81db 0xde01e8037029d 0xbfa0a3c14703d9 0x14404540ed81da)))))) (q (q (q (q (q (w 0x1360268366829f 0x55e11a815b02ad 0x25e0be80d9012d 0x3dc1e08185003d) (w 0x19c02a807906b2 0x43c05e811f0236 0x4bc18a806b010a 0xd6200fc10b069e)) (q (w 0x7c09281c300aa 0x27404b822106c6 0x44417f80e105ea 0xdac1b2806b010a) (w 0x38417a401f86b6 0xbfc08383d5005a 0x156097809f069e 0xd3c093814d06a1))) (q (q (w 0x21a04bc10701fa 0x76c17f81c100ca 0x32417a817d07aa 0xc5404b802d01c2) (w 0x2fc13d405580aa 0x19602a82b7078e 0xa6412381790081 0xf241b082210572)) (q (w 0x1941b180550083 0xbfc01483dc80ab 0x2641ab82f5062a 0x7740bc817d0126) (w 0xb8c14c83e10492 0xbd2014c27b05c2 0x77404d809901da 0xd8411a83630082)))) (q (q (q (w 0xc240e48029040e 0xd9400f836900aa 0xce200fc35b06d6 0xce2014c07100de) (w 0x1061bb800b0012 0x15600880d50165 0xce2020c0070081 0x102032c07b00f2)) (q (w 0xec08d404186ee 0x4340204093823e 0xe400780a4812f 0xe601c80a4813f) (w 0x674059c1550269 0x356029808a817f 0x2ca06cc0b501f1 0x3e2059c19d0026))) (q (q (w 0x2da06cc0d90022 0x89414640ed85da 0x4d409c814a826b 0xa3209ac26704ae) (w 0x4d6133813503ea 0xc5a0a5c17b0491 0x8720a6c131025a 0x4b400f4181817a)) (q (w 0x6860c482568327 0xc84045829f011d 0x69e18183d5012a 0x25419980730115) (w 0x70c0e28305061e 0x5e40ed81e1034e 0x3f40928062812b 0xad415581b300ce))))) (q (q (q (q (w 0xdd41c181c3012a 0xddc1b8837306fa 0x8dc11c819303ee 0x6840d281ab0336) (w 0xfc0c28139026a 0xfe117825904ae 0x13609880890099 0xeec00480070431)) (q (w 0x49606d80068113 0xe2c00480070709 0x5e60938384826b 0x616025802f011d) (w 0xdca0bcc1790671 0xc5a0c9c389024e 0x4b4027419b87c6 0x6d41168174809f))) (q (q (w 0x4bc095836c82eb 0x69600581348343 0x4a404b80db069d 0x4620d3c109024e) (w 0x234068802b014a 0xae02480af030a 0x1ec05180a50235 0x2bc024802b030a)) (q (w 0x2c107402b81b6 0xac19381250012 0x42406d8041025e 0xae0d381e9021a) (w 0x2041c14d0105 0xa5c15b40a5835a 0x26c14681df04c2 0xd6c00f80a902fa)))) (q (q (q (w 0xc2408d80f7014a 0xda4041811f00e6 0xbd4024804706ca 0xb406280cb01c2) (w 0x9540ce40478106 0x56c0ae837b043a 0x71c14883828137 0x4c04d40a58382)) (q (w 0x4b40118175011e 0x29417d837102f6 0xc2c025811b01ee 0x1fc039806506e6) (w 0xbdc024811f00ce 0x32c07180e106fa 0x11c0968097018a 0x69c0f4802b0106))) (q (q (w 0x8e088810d0212 0x632015c1a10335 0x83a023c1b70322 0x2c19380070012) (w 0x57c0cf4049864e 0x5ac13c404b84b2 0x8c40ac81f280e7 0x41401d814e812f)) (q (w 0x26e0cc81728077 0x54a054c0fd0235 0x174059409b8136 0x3de0c4808081a3) (w 0xc3207ec05b011d 0x962086c3010132 0x16c00b4111802a 0x95404b8204802f)))))))) (q (q (q (q (q (q (q (w 0x2c402e8151020a 0x25e002805b027a 0x5a406481d5010d 0x4094838b026a) (w 0x87412040018346 0x1c06280cb01c6 0x6bc0a0814502c2 0x61c04080450002)) (q (w 0xbc06882550312 0x3e417d808f0116 0xc19f8023020a 0x5c0838097000a) (w 0x44047400180b6 0x42c00b805b0002 0x4d409380408003 0x5e000810f01b6))) (q (q (w 0xf411e823f017d 0x24602980050122 0xcc11e83f90165 0x5e00b80530122) (w 0x13c035812906d9 0x29200bc001002e 0xb140da8211043e 0x5ec12482cd0556)) (q (w 0xdfc0ae81e7040e 0x4441bd837906e2 0xbdc11c823d047e 0x37c06e810106fa) (w 0xc2c03e81930226 0x19c01481f702f2 0x23c046805300b2 0x5c1c0802306de)))) (q (q (q (w 0x49c0008129069e 0xf411e80be8053 0xf7c01980530116 0x4a41a78029005e) (w 0x9ea014c1270002 0x8f41c6820701ea 0xe1c0bd80170726 0x13c119838f047e)) (q (w 0x5e014800106da 0x13c00b80dd05f1 0x6000802906da 0xa5200bc07901a9) (w 0xe408d402980b6 0xbc05480ae805f 0x23402c807b01b6 0x35c00080d3011e))) (q (q (w 0x940138294805f 0x5b4068402580b6 0x1ec03f82950062 0xce03f811e8063) (w 0x42c020812d0109 0x8141204039821e 0x63408d8255007e 0x6740c7827d04fe)) (q (w 0xbec04780550026 0xce019801700b2 0xcc032812d07d9 0x5c062811f00f6) (w 0xbc01c810b01c6 0x4b419c40338002 0x86c0f7403987da 0x10c08d804b0162))))) (q (q (q (q (w 0x92c146403f81de 0xb4408980e50202 0x6740c7818d0086 0x9c009801100fe) (w 0x5c02c808f0116 0xe60148038809f 0x6e03d801b0119 0x8c00d804f0071)) (q (w 0x400b8033005e 0x67401f816c809f 0xcc01180a90226 0x23c009804f002e) (w 0x402c808b00fe 0x39411780c08027 0xc0178013018a 0xe02c808f004e))) (q (q (w 0x4e117823103dd 0xbc001801b0071 0x472001c001002e 0x20a013c08d013e) (w 0x6c01340338006 0x9e06980a88037 0xbf201cc16f03d9 0x4bc020403f8046)) (q (w 0xbc01940418092 0x2641728072805f 0x13e1988307065e 0xcc06d80270081) (w 0xe41474027805e 0x704076402f851a 0x912019c26303c6 0x40154039840e)))) (q (q (q (w 0x122020c1150003 0xea029c10701b6 0x38c024403b80a2 0x5609d801480a3) (w 0x18a023c03d008d 0xfbc07f40558016 0x18e002813c80b3 0x69202ac0af00a9)) (q (w 0x6f412c40658716 0x3c050406b82be 0x1ee083802c801f 0xfaa037c06f029d) (w 0x14c08a807d8006 0x85a020c0410256 0x36c09280090016 0x8a2029c3b5020e))) (q (q (w 0xef400380090016 0x21606d81070216 0xcfa020c0030081 0x4c4016408d80b6) (w 0x5fc08e402d80a2 0x20a028c0ad07e2 0xb2048c233020e 0xb6048823301c6)) (q (w 0x12a048c04d0235 0x4c41b0404b81de 0x4c41b540978652 0x26c03640998666) (w 0x724039406d8456 0x574010817480e7 0x8d41ab836302f6 0x6041b140218476)))))) (q (q (q (q (q (w 0xba40da80b702b6 0x9dc16c82db0556 0x8408b8097040e 0xc5412681c700d2) (w 0x5dc1fa402187d6 0x6e403040698066 0xd7c0348363043a 0x7540b440618286)) (q (w 0xd640108309010e 0x11412781e500c2 0x46c04980e7009a 0xc540168365023e) (w 0x17c0a1835506be 0x32c06480c5020e 0x1ec1f580e105ea 0xa6416c82d70106))) (q (q (w 0x8604c827905c2 0x72c0e681230241 0x1361418285048a 0xda4011802105fd) (w 0x242010c0830216 0x1ec1b480c504c6 0x26418a80210216 0x12a010c3eb0106)) (q (w 0xefa00ac10b002a 0x17e1de83bb04c6 0x8a41d282630111 0x17c00380090016) (w 0x54085810701b6 0x36c010405f8042 0x2c051811a80c3 0x2bc00380550012)))) (q (q (q (w 0x2400580a68107 0x90a043c1f1000e 0xa640fd81bf02e2 0xb6417083c3058a) (w 0x8840f3820704ee 0xef41dd83bf076a 0x20c1db83a70772 0x18411e8239047e)) (q (w 0x41c085801500be 0x15200ac021005a 0x9c015402181d2 0xc840ab82d48057) (w 0x87c08f806700ee 0xa641fa82470656 0x77c15a82b90556 0xb4196817d013a))) (q (q (w 0x8202fc0410632 0x13c02f82f301c2 0xac14080ef0216 0xc8c19380410632) (w 0x46c18c403f807e 0x46a01fc03f0082 0x314024404f81de 0xae01f802b020e)) (q (w 0xc8a01fc09b0519 0xa6405b81c300d2 0xcb416d82e105d2 0x5541fb405f805a) (w 0xfa030c19d067e 0x31402780678196 0xc6408380490216 0x13418340698082))))) (q (q (q (q (w 0xba414c832100ee 0xc6c16d82e100be 0x10418c83250622 0x9e4016832d0442) (w 0xccc06183310656 0x13c19782e5023e 0x13608580410632 0x5a40c1814b05e5)) (q (w 0xcb41038327067e 0x1dc183405f805a 0x17c19181c9012a 0xcb401180410632) (w 0xf840e08333005a 0x9dc17082e30532 0x8dc194831f040e 0xb4196804d046a))) (q (q (w 0x46c081811f0662 0xc64027832f05ca 0x17a03bc10b0082 0x81c13b82e10532) (w 0x8dc0158329063e 0xb4196804d046a 0x46c08183330662 0xc64027832f05ca)) (q (w 0xae03b810b0082 0xcc12781650655 0x9e40d782d905ae 0x6540aa816f02ce) (w 0x11c0ce813700c2 0x39c08182e50056 0x13c08f811b065e 0xb41968023064e)))) (q (q (q (w 0x10418c810b0662 0x12403480c50666 0x51c0b94023820e 0x9a015c02f007e) (w 0x8e02083190046 0x32015c0670055 0xedc0058009000e 0x2c00380a2801b)) (q (w 0x42c043806a805b 0xce05e804e805f 0x162011c1310045 0x11e09d8139027e) (w 0x22a024c0bb009d 0x3ac07d401b8036 0x2bc004802c809b 0x1c0058222805b))) (q (q (w 0x46a004c3b90012 0x1661ed8021005a 0x67202fc0ad00d9 0x15401740618406) (w 0x65c12e4067820e 0xbe083802e80d3 0x2c414a406d8066 0x3a4028407781f2)) (q (w 0x15400383fa80a3 0x4c02680e300ab 0x20e1ed80138462 0x5540ff80f3035d) (w 0x5540d74087833a 0x1340164089833a 0xf6c12080330436 0x7bc025404d809e))))))) (q (q (q (q (q (w 0x31402740338066 0x24606580e48097 0x3f2049c05b0115 0x1bc0144095804a) (w 0x1c404940298046 0x75c0b1800680e3 0x6bc0228141028a 0x41c0ec800f030e)) (q (w 0x1d4037810b0212 0xa402b808f0116 0x1a2003c02300e2 0xa60ce80890402) (w 0x6401a80370529 0x1407b805c806b 0x22c0478019006a 0x1c01180cd00b6))) (q (q (w 0x1405a803a806f 0xa540c4800e800b 0x22c04780190102 0x1c01b800500b6) (w 0x19a003c023019a 0x4cc08580470156 0x62c014803a806f 0x76402d809501e2)) (q (w 0x8c003810b0212 0xa400280948053 0x1e01180cd000e 0xe4c186826300e5) (w 0xa602083950722 0x16c0458035011d 0x8c0668063008b 0x3640474047800e)))) (q (q (q (w 0x11c02bc05b000a 0x11e0038023019a 0xa6020810d0051 0x25202ec23100ad) (w 0x1c023802900de 0x1e01181090216 0x23a00ac0230029 0x1c00b808b0062)) (q (w 0xda014c02300b6 0xcc08e80b100f2 0x10c017810b0092 0x1c02d802901de) (w 0x31c01640078046 0xb61ed80548053 0x8c4016801300bd 0x4e11783db00a2))) (q (q (w 0x5c065802501c9 0x2a016c107007e 0x38408480890292 0x18c03b8035007a) (w 0x64083802d00ae 0x2e02d808b011e 0x41412980910519 0x9414a800f0022)) (q (w 0x16c045808f0032 0x62c0438004801f 0x42402d800b001e 0x4c041805c800b) (w 0x1c085805b000a 0x1606681d90046 0x79c10980cf03f9 0xe416683c3058a))))) (q (q (q (q (w 0x8408d40078442 0xfc01582270052 0x31402c400b87b6 0x1ea008c107009e) (w 0xf1400340138466 0xea41d883b30756 0x52003c3af075a 0x1400380198006)) (q (w 0xb3c1e38276800b 0x81c1108263048a 0xdac1b0836706c6 0x16002836506d2) (w 0x5b2001c0030045 0x6c04780b300fe 0x1e02d808d002e 0x5e00282370046))) (q (q (w 0x5c00f80070029 0x1aa002c005046e 0x1b407781ef00a2 0x22002c00501de) (w 0x2141a6800d0792 0x41c06680db00a6 0x160028239000a 0x1e06d804100c9)) (q (w 0x16083800500fa 0x260018019003d 0x25401d803d00c1 0x18c02d808b008a) (w 0x8f4004807c801b 0xc0094005800a 0x2a001c00501c6 0x302002c003020e)))) (q (q (q (w 0x7411b80098096 0x3bc027804d023a 0x162002c003000a 0x22005c05f020e) (w 0x3bc027811d003a 0xc002800b045e 0xac06983f0800b 0x2600180050472)) (q (w 0x7bc07d80b900b1 0x2411c80ef009e 0x1600180050466 0x41c003400980fa) (w 0xaa002c009000a 0x12003c1070022 0x8d400383eb001a 0xea004c003000a))) (q (w 0x16c007818b00c2 0x8d4003800907d6 0x1411e8003000a 0x2001c0050462) (w 0x42c0018001804e 0x2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok978631 : (runProg 5 (evenMask 217) (s978631,get4 s978631 0) p978631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  intro h31 h55 h59 h61 h80 h94 h95 h96 h107 h108 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s978631 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2636,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z669,Z3177,Z669,Z669⟩,⟨(R u92 (R u82 Z1329 82) 92),Z3924,(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩,⟨Z2051,Z4048,Z2051,Z2051⟩⟩,⟨⟨Z309,Z2755,Z309,Z309⟩,⟨(R u82 (R u65 Z859 65) 82),Z3620,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1510,Z3971,Z1510,Z1510⟩,⟨(R u108 (R u107 Z2252 107) 108),Z4098,(R u108 (R u107 Z2252 107) 108),(R u108 (R u107 Z2252 107) 108)⟩⟩,⟨⟨Z460,(R u119 Z2855 119),Z460,Z460⟩,⟨Z1072,Z3774,Z1072,Z1072⟩,⟨(R u98 Z1735 98),Z4004,(R u98 Z1735 98),(R u98 Z1735 98)⟩,Z2329⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z2965,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u96 (R u88 Z1222 88) 96),Z3862,(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z1900,Z4028,Z1900,Z1900⟩,(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2664,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z724,(R (R Z3201 u61 61) u64 64),Z724,Z724⟩,⟨(R u96 (R u92 Z1426 92) 96),Z3943,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨(R u107 Z2102 107),Z4055,(R u107 Z2102 107),(R u107 Z2102 107)⟩⟩,⟨⟨Z335,Z2789,Z335,Z335⟩,⟨(R u18 (R Z900 u2 2) 18),Z3682,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3975,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u108 (R u107 Z2257 107) 108),Z4135,(R u108 (R u107 Z2257 107) 108),(R u108 (R u107 Z2257 107) 108)⟩⟩,⟨⟨Z539,(R (R (R Z2884 u24 24) u55 55) u64 64),Z539,Z539⟩,⟨(R u88 (R u82 Z1114 82) 88),Z3806,(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u98 Z1742 98),Z4012,(R u98 Z1742 98),(R u98 Z1742 98)⟩,Z2345⟩,⟨⟨Z622,Z2995,Z622,Z622⟩,⟨Z1262,Z3874,Z1262,Z1262⟩,⟨(R u98 Z1942 98),Z4032,(R u98 Z1942 98),(R u98 Z1942 98)⟩,Z2512⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z2721 u55 55) u61 61),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z3227 u94 94) u125 125) u128 128),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z3961,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R u98 Z2148 98),Z4062,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨Z344,(R u127 (R u119 Z2837 119) 127),Z344,Z344⟩,⟨Z963,Z3739,Z963,Z963⟩,⟨(R u63 (R u31 Z1573 31) 63),Z3979,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩,⟨(R (R Z2297 u47 47) u61 61),Z4139,(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨Z550,Z2946,Z550,Z550⟩,⟨(R u88 Z1158 88),Z3829,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u107 Z1792 107),Z4018,(R u107 Z1792 107),(R u107 Z1792 107)⟩,Z2367⟩,⟨⟨Z646,Z3015,Z646,Z646⟩,⟨Z1277,Z3881,Z1277,Z1277⟩,⟨Z1959,Z4038,Z1959,Z1959⟩,(R u98 (R u82 Z2577 82) 98)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u119 Z2738 119),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z790,Z3335,Z790,Z790⟩,⟨(R (R Z1494 u94 94) u95 95),Z3965,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u98 Z2160 98),Z4090,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨(R u65 Z446 65),(R u127 (R u119 Z2847 119) 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1051,Z3761,Z1051,Z1051⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3984,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2311,Z4146,Z2311,Z2311⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z2960 u123 123) u125 125),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u119 Z1174 119),Z3858,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R u108 (R u98 Z1839 98) 108),Z4024,(R u108 (R u98 Z1839 98) 108),(R u108 (R u98 Z1839 98) 108)⟩,Z2435⟩,⟨⟨Z656,(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),Z656,Z656⟩,⟨Z1286,Z3902,Z1286,Z1286⟩,⟨Z2019,Z4044,Z2019,Z2019⟩,Z2594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u119 Z2639 119),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z718 u80 80) u94 94),(R (R Z3198 u61 61) u64 64),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u92 Z1370 92),Z3930,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2052,Z4049,Z2052,Z2052⟩⟩,⟨⟨Z310,Z2782,Z310,Z310⟩,⟨(R u82 (R u65 Z862 65) 82),Z3632,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1519,Z3972,Z1519,Z1519⟩,⟨(R u108 (R u107 Z2254 107) 108),Z4100,(R u108 (R u107 Z2254 107) 108),(R u108 (R u107 Z2254 107) 108)⟩⟩,⟨⟨Z472,(R (R Z2880 u55 55) u64 64),Z472,Z472⟩,⟨Z1076,Z3784,Z1076,Z1076⟩,⟨(R u98 Z1736 98),Z4006,(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2332⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z2966,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z3863,(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z1905,Z4029,Z1905,Z1905⟩,(R (R (R Z2485 u80 80) u111 111) u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z3224 u125 125) u128 128),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z3944,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u107 Z2106 107),Z4058,(R u107 Z2106 107),(R u107 Z2106 107)⟩⟩,⟨⟨Z340,Z2794,Z340,Z340⟩,⟨(R u82 Z902 82),Z3733,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3976,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u108 (R u107 Z2259 107) 108),Z4136,(R u108 (R u107 Z2259 107) 108),(R u108 (R u107 Z2259 107) 108)⟩⟩,⟨⟨Z543,(R u119 (R u88 Z2889 88) 119),Z543,Z543⟩,⟨(R u88 (R u82 Z1115 82) 88),Z3809,(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z4014,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩,Z2348⟩,⟨⟨Z627,Z2997,Z627,Z627⟩,⟨Z1265,Z3875,Z1265,Z1265⟩,⟨(R u98 Z1943 98),Z4033,(R u98 Z1943 98),(R u98 Z1943 98)⟩,Z2537⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2722 u55 55) u61 61),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z781,Z3317,Z781,Z781⟩,⟨(R u92 (R Z1444 u84 84) 92),Z3962,(R u92 (R Z1444 u84 84) 92),(R u92 (R Z1444 u84 84) 92)⟩,⟨(R u98 Z2151 98),Z4063,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨Z346,(R u127 (R u119 Z2841 119) 127),Z346,Z346⟩,⟨(R Z964 u84 84),Z3756,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3980,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R (R Z2299 u47 47) u61 61),Z4140,(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨(R u107 Z551 107),Z2948,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u119 (R u88 Z1159 88) 119),Z3830,(R u119 (R u88 Z1159 88) 119),(R u119 (R u88 Z1159 88) 119)⟩,⟨Z1795,Z4020,Z1795,Z1795⟩,Z2369⟩,⟨⟨Z647,Z3017,Z647,Z647⟩,⟨Z1280,Z3897,Z1280,Z1280⟩,⟨(R (R Z1979 u47 47) u55 55),Z4040,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩,(R u98 (R u82 Z2583 82) 98)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u119 Z2739 119),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z792,Z3439,Z792,Z792⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3967,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u108 (R u107 Z2200 107) 108),Z4092,(R u108 (R u107 Z2200 107) 108),(R u108 (R u107 Z2200 107) 108)⟩⟩,⟨⟨(R u65 Z449 65),(R u127 (R u119 Z2849 119) 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1057,Z3762,Z1057,Z1057⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3986,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R Z2323 u111 111) u125 125),Z4148,(R (R Z2323 u111 111) u125 125),(R (R Z2323 u111 111) u125 125)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z2961 u123 123) u125 125),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z3859,(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z1852,Z4025,Z1852,Z1852⟩,(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨⟨Z658,(R (R (R (R Z3096 u28 28) u44 44) u59 59) u64 64),Z658,Z658⟩,⟨(R u18 Z1306 18),Z3908,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2021,Z4045,Z2021,Z2021⟩,(R (R Z2615 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2644 u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z721 u80 80) u94 94),(R (R Z3199 u61 61) u64 64),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3939,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2064,Z4052,Z2064,Z2064⟩⟩,⟨⟨Z328,Z2787,Z328,Z328⟩,⟨(R u82 (R u65 Z864 65) 82),Z3639,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1520,Z3973,Z1520,Z1520⟩,⟨(R u108 (R u107 Z2255 107) 108),Z4102,(R u108 (R u107 Z2255 107) 108),(R u108 (R u107 Z2255 107) 108)⟩⟩,⟨⟨(R Z509 u66 66),(R (R (R Z2881 u24 24) u55 55) u64 64),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z3801,(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u98 Z1737 98),Z4008,(R u98 Z1737 98),(R u98 Z1737 98)⟩,Z2333⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z2977,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z3866,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u98 Z1932 98),Z4030,(R u98 Z1932 98),(R u98 Z1932 98)⟩,Z2488⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z2666,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z3225 u94 94) u125 125) u128 128),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z3945,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2115,Z4059,Z2115,Z2115⟩⟩,⟨⟨Z341,Z2802,Z341,Z341⟩,⟨(R u82 Z910 82),Z3735,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3977,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u108 Z2267 108),Z4137,(R u108 Z2267 108),(R u108 Z2267 108)⟩⟩,⟨⟨(R u107 Z545 107),Z2912,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1129,Z3826,Z1129,Z1129⟩,⟨Z1746,Z4016,Z1746,Z1746⟩,Z2349⟩,⟨⟨Z628,Z2998,Z628,Z628⟩,⟨Z1268,Z3876,Z1268,Z1268⟩,⟨(R u98 Z1944 98),Z4034,(R u98 Z1944 98),(R u98 Z1944 98)⟩,Z2538⟩⟩,⟨⟨⟨Z146,(R (R Z2724 u55 55) u61 61),Z146,Z146⟩,⟨Z784,Z3328,Z784,Z784⟩,⟨Z1447,Z3963,Z1447,Z1447⟩,⟨(R u108 (R u98 Z2154 98) 108),Z4064,(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩⟩,⟨⟨Z349,(R u127 (R u119 Z2843 119) 127),Z349,Z349⟩,⟨(R Z966 u84 84),Z3758,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3981,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2300 u47 47) u61 61),Z4142,(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨(R u107 Z554 107),Z2958,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u88 Z1161 88),Z3831,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u98 Z1827 98) 108),Z4021,(R u108 (R u98 Z1827 98) 108),(R u108 (R u98 Z1827 98) 108)⟩,Z2370⟩,⟨⟨Z648,(R (R (R Z3092 u44 44) u59 59) u64 64),Z648,Z648⟩,⟨Z1282,Z3900,Z1282,Z1282⟩,⟨(R (R Z1982 u47 47) u55 55),Z4041,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩,(R u98 (R u82 Z2586 82) 98)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z2751 u125 125),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z795,Z3495,Z795,Z795⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3968,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R (R u107 Z2222 107) u111 111) u123 123),Z4094,(R (R (R u107 Z2222 107) u111 111) u123 123),(R (R (R u107 Z2222 107) u111 111) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u127 (R u119 Z2850 119) 127),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1058,Z3763,Z1058,Z1058⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3992,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R (R Z2325 u111 111) u125 125),Z4150,(R (R Z2325 u111 111) u125 125),(R (R Z2325 u111 111) u125 125)⟩⟩,⟨⟨(R u107 Z558 107),(R Z2962 u123 123),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z3860,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z1866,Z4026,Z1866,Z1866⟩,(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨⟨Z659,(R u108 (R u92 Z3113 92) 108),Z659,Z659⟩,⟨(R u92 (R u82 Z1316 82) 92),Z3919,(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩,⟨Z2031,Z4046,Z2031,Z2031⟩,(R (R Z2616 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2652,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z723 u80 80) u94 94),(R (R Z3200 u61 61) u64 64),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z3940,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨(R u107 Z2093 107),Z4053,(R u107 Z2093 107),(R u107 Z2093 107)⟩⟩,⟨⟨Z331,Z2788,Z331,Z331⟩,⟨(R u82 (R u65 Z866 65) 82),Z3680,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3974,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u108 (R u107 Z2256 107) 108),Z4107,(R u108 (R u107 Z2256 107) 108),(R u108 (R u107 Z2256 107) 108)⟩⟩,⟨⟨Z512,(R (R (R Z2883 u24 24) u55 55) u64 64),Z512,Z512⟩,⟨(R u82 Z1109 82),Z3803,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u98 Z1739 98),Z4010,(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2339⟩,⟨⟨Z618,Z2992,Z618,Z618⟩,⟨Z1235,Z3873,Z1235,Z1235⟩,⟨(R u98 Z1936 98),Z4031,(R u98 Z1936 98),(R u98 Z1936 98)⟩,Z2499⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2699 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z3226 u94 94) u125 125) u128 128),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z3960,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨(R u108 (R u98 Z2145 98) 108),Z4061,(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩⟩,⟨⟨Z343,(R u127 (R u119 Z2834 119) 127),Z343,Z343⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z3738,(R (R u82 (R Z916 u66 66) 82) u84 84),(R (R u82 (R Z916 u66 66) 82) u84 84)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3978,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R u108 Z2275 108),Z4138,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z2934 u59 59) u61 61),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u31 Z1140 31),Z3828,(R u31 Z1140 31),(R u31 Z1140 31)⟩,⟨(R u107 Z1789 107),Z4017,(R u107 Z1789 107),(R u107 Z1789 107)⟩,Z2357⟩,⟨⟨Z645,Z3013,Z645,Z645⟩,⟨Z1274,Z3878,Z1274,Z1274⟩,⟨(R u98 Z1948 98),Z4037,(R u98 Z1948 98),(R u98 Z1948 98)⟩,(R u34 (R u18 Z2551 18) 34)⟩⟩,⟨⟨⟨Z159,(R u119 Z2727 119),Z159,Z159⟩,⟨Z788,Z3333,Z788,Z788⟩,⟨Z1490,Z3964,Z1490,Z1490⟩,⟨(R u108 (R u98 Z2157 98) 108),Z4084,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩⟩,⟨⟨(R u65 Z443 65),(R u127 (R u119 Z2846 119) 127),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1023,Z3760,Z1023,Z1023⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3982,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2309,Z4144,Z2309,Z2309⟩⟩,⟨⟨Z555,(R (R Z2959 u123 123) u125 125),Z555,Z555⟩,⟨(R u119 (R u88 Z1165 88) 119),Z3833,(R u119 (R u88 Z1165 88) 119),(R u119 (R u88 Z1165 88) 119)⟩,⟨(R u108 (R u98 Z1836 98) 108),Z4022,(R u108 (R u98 Z1836 98) 108),(R u108 (R u98 Z1836 98) 108)⟩,Z2376⟩,⟨⟨Z654,(R (R (R Z3093 u28 28) u59 59) u64 64),Z654,Z654⟩,⟨Z1285,Z3901,Z1285,Z1285⟩,⟨Z2011,Z4043,Z2011,Z2011⟩,(R u98 (R u82 Z2587 82) 98)⟩⟩,⟨⟨⟨Z282,Z2753,Z282,Z282⟩,⟨(R u18 (R u1 Z840 1) 18),Z3496,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3969,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u108 (R u107 Z2250 107) 108),Z4096,(R u108 (R u107 Z2250 107) 108),(R u108 (R u107 Z2250 107) 108)⟩⟩,⟨⟨(R u65 Z452 65),(R u127 (R u119 Z2852 119) 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1069,Z3773,Z1069,Z1069⟩,⟨(R u98 Z1732 98),Z3998,(R u98 Z1732 98),(R u98 Z1732 98)⟩,⟨(R (R Z2328 u111 111) u125 125),Z4152,(R (R Z2328 u111 111) u125 125),(R (R Z2328 u111 111) u125 125)⟩⟩,⟨⟨Z565,(R (R Z2964 u123 123) u125 125),Z565,Z565⟩,⟨(R u96 (R u88 Z1217 88) 96),Z3861,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z1888,Z4027,Z1888,Z1888⟩,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z660,(R u108 (R u92 Z3117 92) 108),Z660,Z660⟩,⟨(R u82 Z1323 82),Z3922,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2039,Z4047,Z2039,Z2039⟩,(R u119 Z2632 119)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p978631 ok978631)
