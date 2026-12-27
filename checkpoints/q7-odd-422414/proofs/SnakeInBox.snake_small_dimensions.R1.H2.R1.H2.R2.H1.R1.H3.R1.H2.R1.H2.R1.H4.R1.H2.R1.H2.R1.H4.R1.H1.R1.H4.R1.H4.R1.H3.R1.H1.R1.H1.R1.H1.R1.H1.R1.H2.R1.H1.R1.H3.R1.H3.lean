import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 5839151123) (lf 15435874334) (lf 9518817198302440800262)) (node (lf 101715631349909) (lf 15101305049) (lf 15705071722) (lf 101715631349909)) (node (lf 11745411214) (lf 134156727894194) (lf 11745411214) (lf 11745411214)) (node (lf 1745101) (lf 3342667) (lf 1745101) (lf 1745101))) (node (node (lf 110511187435657) (lf 531472590289027094) (lf 113261375242286) (lf 110511187435657)) (node (lf 17594266632206) (lf 128108608643271) (lf 133055269191766) (lf 17594266632206)) (node (lf 65424767508503) (lf 7986896951) (lf 65424767508503) (lf 65424767508503)) (node (lf 15638143177) (lf 123154966773776) (lf 15638143177) (lf 15638143177))) (node (node (lf 113811198697607) (lf 136904298930391) (lf 12214640694) (lf 113811198697607)) (node (lf 53330676293661) (lf 1925227) (lf 136355146301546) (lf 53330676293661)) (node (lf 66524279136281) (lf 8255332459) (lf 66524279136281) (lf 66524279136281)) (node (lf 61028331806795) (lf 123155503644696) (lf 61028331806795) (lf 61028331806795))) (node (node (lf 1237015) (lf 1810525) (lf 16643981370) (lf 1237015)) (node (lf 127005875298439) (lf 7449731119) (lf 127005875298439) (lf 127005875298439)) (node (lf 581699) (lf 8658034753) (lf 581699) (lf 581699)) (node (lf 62128917192721) (lf 15033171996) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 1204363) (lf 14564368595) (lf 16643981342) (lf 1204363)) (node (lf 7969822186296669536392) (lf 1859683) (lf 117661569302606) (lf 7969822186296669536392)) (node (lf 62125695688721) (lf 13724918087123332661300) (lf 62125695688721) (lf 62125695688721)) (node (lf 98531217821732469624815622) (lf 3277173) (lf 98531217821732469624815622) (lf 98531217821732469624815622))) (node (node (lf 2885804043) (lf 972895731106496662) (lf 126455514972206) (lf 2885804043)) (node (lf 18144022470681) (lf 127558852821158) (lf 131956428636256) (lf 18144022470681)) (node (lf 531454995955236886) (lf 2039929) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 7181295691) (lf 133050571571216) (lf 7181295691) (lf 7181295691))) (node (node (lf 88520417992841) (lf 123709622493337) (lf 133053121708086) (lf 88520417992841)) (node (lf 15033704600) (lf 1925346) (lf 15033704600) (lf 15033704600)) (node (lf 136901614297241) (lf 8255266875) (lf 136901614297241) (lf 136901614297241)) (node (lf 495439944778039310) (lf 131951596797976) (lf 495439944778039310) (lf 495439944778039310))) (node (node (lf 47830836387863) (lf 15101305045) (lf 15033172032) (lf 47830836387863)) (node (lf 32438747488267) (lf 16175136976) (lf 32438747488267) (lf 32438747488267)) (node (lf 1630403) (lf 3162371) (lf 1630403) (lf 1630403)) (node (lf 132505178595473) (lf 16107044892) (lf 132505178595473) (lf 132505178595473)))) (node (node (node (lf 9597689991) (lf 16443449557) (lf 15435874339) (lf 9597689991)) (node (lf 2080612379) (lf 133606435250403) (lf 131955220676686) (lf 2080612379)) (node (lf 32439284424723) (lf 16712114389) (lf 32439284424723) (lf 32439284424723)) (node (lf 8486430125394151096454) (lf 9663922192) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 43432789811215) (lf 53332287348761) (lf 136351119769646) (lf 43432789811215)) (node (lf 35736342749209) (lf 66528037642343) (lf 16107044965) (lf 35736342749209)) (node (lf 100617327796375) (lf 136905641238745) (lf 100617327796375) (lf 100617327796375)) (node (lf 129206509461643) (lf 10200834072) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 114359947894920) (lf 136903761928345) (lf 1597498) (lf 114359947894920)) (node (lf 827445) (lf 7584211047) (lf 827445) (lf 827445)) (node (lf 67074169126954) (lf 1056887) (lf 67074169126954) (lf 67074169126954)) (node (lf 14027448463) (lf 286748) (lf 14027448463) (lf 14027448463))) (node (node (lf 47832447049751) (lf 1843407) (lf 16107044928) (lf 47832447049751)) (node (lf 61026184060967) (lf 1990771) (lf 61026184060967) (lf 61026184060967)) (node (lf 827465) (lf 3178789) (lf 827465) (lf 827465)) (node (lf 132506252353737) (lf 12214255646) (lf 132506252353737) (lf 132506252353737)))) (node (node (node (lf 11208351879) (lf 48934106587159) (lf 11677417518) (lf 11208351879)) (node (lf 3959676955) (lf 827491) (lf 14362124374) (lf 3959676955)) (node (lf 16241811602) (lf 8121147479) (lf 16241811602) (lf 16241811602)) (node (lf 15638012103) (lf 9664200720) (lf 15638012103) (lf 15638012103))) (node (node (lf 43433863667727) (lf 53332287234073) (lf 13087719478) (lf 43433863667727)) (node (lf 53330676293663) (lf 136905372803273) (lf 133056342933606) (lf 53330676293663)) (node (lf 100617260679318) (lf 136905574121688) (lf 100617260679318) (lf 100617260679318)) (node (lf 14027432139) (lf 10201071640) (lf 14027432139) (lf 14027432139))) (node (node (lf 14161207443) (lf 67076383981642) (lf 15435874362) (lf 14161207443)) (node (lf 30239724199943) (lf 7449960527) (lf 30239724199943) (lf 30239724199943)) (node (lf 70373106712624) (lf 974959) (lf 70373106712624) (lf 70373106712624)) (node (lf 53331750412365) (lf 524316) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 118209782145171) (lf 576514084792107088) (lf 14362001475) (lf 118209782145171)) (node (lf 495422350444281870) (lf 134706483716307) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 1646787) (lf 3260741) (lf 1646787) (lf 1646787)) (node (lf 8265082710607389065360) (lf 1597470) (lf 8265082710607389065360) (lf 8265082710607389065360))))) (node (node (node (node (lf 1138823) (lf 133605092925651) (lf 15704342558) (lf 1138823)) (node (lf 101715094446217) (lf 15101305041) (lf 16107044931) (lf 101715094446217)) (node (lf 11745411214) (lf 134156727763122) (lf 11745411214) (lf 11745411214)) (node (lf 116561924391106) (lf 3318163) (lf 116561924391106) (lf 116561924391106))) (node (node (lf 109960827576454) (lf 119311441748167) (lf 117659421818926) (lf 109960827576454)) (node (lf 17594266599438) (lf 128108608643239) (lf 136353804124246) (lf 17594266599438)) (node (lf 65424633258023) (lf 7986798679) (lf 65424633258023) (lf 65424633258023)) (node (lf 15638012041) (lf 126453501706256) (lf 15638012041) (lf 15638012041))) (node (node (lf 927820697673220230) (lf 136903762043081) (lf 126456051843126) (lf 927820697673220230)) (node (lf 53330676293657) (lf 61030076604459) (lf 133057014022256) (lf 53330676293657)) (node (lf 66524816023605) (lf 1007731) (lf 66524816023605) (lf 66524816023605)) (node (lf 61028197556239) (lf 10201374744) (lf 61028197556239) (lf 61028197556239))) (node (node (lf 17044108140563) (lf 6510321749) (lf 1597504) (lf 17044108140563)) (node (lf 100067236438150) (lf 1974385) (lf 100067236438150) (lf 100067236438150)) (node (lf 614467) (lf 8657969249) (lf 614467) (lf 614467)) (node (lf 132505178595533) (lf 827420) (lf 132505178595533) (lf 132505178595533)))) (node (node (node (lf 1597579) (lf 14832804051) (lf 524323) (lf 1597579)) (node (lf 7969822190145161576584) (lf 63229100089443) (lf 123159127523406) (lf 7969822190145161576584)) (node (lf 62126769446929) (lf 16712114419) (lf 62126769446929) (lf 62126769446929)) (node (lf 127008023060679) (lf 3187075) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 13624270987) (lf 1777753) (lf 128654538260526) (lf 13624270987)) (node (lf 18144022470673) (lf 127558852591782) (lf 133055940280416) (lf 18144022470673)) (node (lf 101717107957927) (lf 4722911483303528562776) (lf 101717107957927) (lf 101717107957927)) (node (lf 5302214667) (lf 136349106503696) (lf 5302214667) (lf 5302214667))) (node (node (lf 87970662170760) (lf 136903762026649) (lf 136351656640566) (lf 87970662170760)) (node (lf 15033704592) (lf 1925322) (lf 15033704592) (lf 15033704592)) (node (lf 12416630936) (lf 1007675) (lf 12416630936) (lf 12416630936)) (node (lf 495439394686681102) (lf 133051108442136) (lf 495439394686681102) (lf 495439394686681102))) (node (node (lf 47832447000599) (lf 15101305037) (lf 827456) (lf 47832447000599)) (node (lf 58827831894059) (lf 1974504) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663171) (lf 3187075) (lf 1663171) (lf 1663171)) (node (lf 132506252353741) (lf 16241279004) (lf 132506252353741) (lf 132506252353741)))) (node (node (node (lf 10134560903) (lf 16443482325) (lf 16107044899) (lf 10134560903)) (node (lf 3959660571) (lf 128658297348290) (lf 133054732320846) (lf 3959660571)) (node (lf 63225878470707) (lf 136355885498580) (lf 63225878470707) (lf 63225878470707)) (node (lf 1646665) (lf 95667175669776) (lf 1646665) (lf 1646665))) (node (node (lf 43433863553039) (lf 66526426882121) (lf 12214288438) (lf 43433863553039)) (node (lf 53328528793625) (lf 136905372803303) (lf 16643981413) (lf 53328528793625)) (node (lf 101167352135846) (lf 136905641238713) (lf 101167352135846) (lf 101167352135846)) (node (lf 927853687049044106) (lf 95667712540696) (lf 927853687049044106) (lf 927853687049044106))) (node (node (lf 10134659219) (lf 8265118743802991411352) (lf 13825065018) (lf 10134659219)) (node (lf 1315106070263562274) (lf 7584211023) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 67074169126938) (lf 1056879) (lf 67074169126938) (lf 67074169126938)) (node (lf 13893197967) (lf 11677319196) (lf 13893197967) (lf 13893197967))) (node (node (lf 100615582834835) (lf 1761487) (lf 16241279040) (lf 100615582834835)) (node (lf 61026184060943) (lf 4501537042520553046098) (lf 61026184060943) (lf 61026184060943)) (node (lf 827469) (lf 3326245) (lf 827469) (lf 827469)) (node (lf 123709085524113) (lf 475166) (lf 123709085524113) (lf 123709085524113)))) (node (node (node (lf 13355835527) (lf 65426915254295) (lf 11677466670) (lf 13355835527)) (node (lf 1269906) (lf 958565) (lf 126458199326806) (lf 1269906)) (node (lf 7852171315) (lf 8121147447) (lf 7852171315) (lf 7852171315)) (node (lf 14564335817) (lf 13087408144) (lf 14564335817) (lf 14564335817))) (node (node (lf 96216999387275) (lf 66526963769369) (lf 113261912113206) (lf 96216999387275)) (node (lf 35736342732825) (lf 131957033582792) (lf 136354877866086) (lf 35736342732825)) (node (lf 1515577) (lf 136905574121656) (lf 1515577) (lf 1515577)) (node (lf 14832738507) (lf 13087473688) (lf 14832738507) (lf 14832738507))) (node (node (lf 14161436819) (lf 67076383981594) (lf 15704342586) (lf 14161436819)) (node (lf 56628540203047) (lf 7449960495) (lf 56628540203047) (lf 56628540203047)) (node (lf 70373106712608) (lf 70376932425838) (lf 70373106712608) (lf 70373106712608)) (node (lf 62128917192783) (lf 1597468) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 118209782145159) (lf 576514084792107040) (lf 14362894422) (lf 118209782145159)) (node (lf 495422350444249102) (lf 134706483716275) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 1745091) (lf 3293509) (lf 1745091) (lf 1745091)) (node (lf 1728595) (lf 13825064990) (lf 1728595) (lf 1728595))))) (node (node (node (node (lf 1204359) (lf 963886882651390098) (lf 16107044894) (lf 1204359)) (node (lf 7969714099905612644488) (lf 15101304993) (lf 16107724912) (lf 7969714099905612644488)) (node (lf 35737416622097) (lf 133605831098546) (lf 35737416622097) (lf 35737416622097)) (node (lf 1630279) (lf 3309923) (lf 1630279) (lf 1630279))) (node (node (lf 109961364447366) (lf 14564384967) (lf 123156980039726) (lf 109961364447366)) (node (lf 17044175241230) (lf 128108608413863) (lf 126458870415456) (lf 17044175241230)) (node (lf 531455546046693414) (lf 7986798647) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 1663051) (lf 128652524994576) (lf 1663051) (lf 1663051))) (node (node (lf 927837190414786698) (lf 136903762043033) (lf 128655075131446) (lf 927837190414786698)) (node (lf 53330676293649) (lf 4501501008774590709802) (lf 136355548954736) (lf 53330676293649)) (node (lf 66524816023593) (lf 8255332411) (lf 66524816023593) (lf 66524816023593)) (node (lf 495439944778072134) (lf 126454038577176) (lf 495439944778072134) (lf 495439944778072134))) (node (node (lf 17044108140551) (lf 6510321741) (lf 13825065024) (lf 17044108140551)) (node (lf 126455515504774) (lf 62129856716849) (lf 126455515504774) (lf 126455515504774)) (node (lf 680003) (lf 8657969217) (lf 680003) (lf 680003)) (node (lf 132505178595529) (lf 15435874332) (lf 132505178595529) (lf 132505178595529)))) (node (node (node (lf 1597587) (lf 16443416787) (lf 13825064995) (lf 1597587)) (node (lf 7969822190145161560200) (lf 106993846205060452603936802) (lf 126457662455886) (lf 7969822190145161560200)) (node (lf 1466419) (lf 136905641320661) (lf 1466419) (lf 1466419)) (node (lf 127007486173319) (lf 83572547584016) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 1171471) (lf 66526426882133) (lf 131953073193006) (lf 1171471)) (node (lf 35736342749213) (lf 127008761233574) (lf 136354475212896) (lf 35736342749213)) (node (lf 101717107957911) (lf 4722911483303528562744) (lf 101717107957911) (lf 101717107957911)) (node (lf 99740291179273090748661770) (lf 10200776728) (lf 99740291179273090748661770) (lf 99740291179273090748661770))) (node (node (lf 936836693155233928) (lf 136904298930377) (lf 524346) (lf 936836693155233928)) (node (lf 811043) (lf 15772434634) (lf 811043) (lf 811043)) (node (lf 16644513974) (lf 1999068) (lf 16644513974) (lf 16644513974)) (node (lf 14027448523) (lf 136349643374616) (lf 14027448523) (lf 14027448523))) (node (node (lf 47830836371475) (lf 123160135106764) (lf 15435874368) (lf 47830836371475)) (node (lf 1433647) (lf 1974480) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 3326211) (lf 1728707) (lf 1728707)) (node (lf 123709085556881) (lf 16643981340) (lf 123709085556881) (lf 123709085556881)))) (node (node (node (lf 11208302727) (lf 16443416725) (lf 16643981347) (lf 11208302727)) (node (lf 2080595987) (lf 133056343859394) (lf 136353267253326) (lf 2080595987)) (node (lf 133602945163411) (lf 8121147507) (lf 133602945163411) (lf 133602945163411)) (node (lf 14027399367) (lf 100065222246416) (lf 14027399367) (lf 14027399367))) (node (node (lf 43432789794827) (lf 66526426882073) (lf 12214337590) (lf 43432789794827)) (node (lf 35736342749201) (lf 132506789404873) (lf 128658296356966) (lf 35736342749201)) (node (lf 101167352135830) (lf 136905641107641) (lf 101167352135830) (lf 101167352135830)) (node (lf 1679437) (lf 100065759117336) (lf 1679437) (lf 1679437))) (node (node (lf 12013707411) (lf 6241738779) (lf 14362001466) (lf 12013707411)) (node (lf 1368103) (lf 7584210991) (lf 1368103) (lf 1368103)) (node (lf 67074169061402) (lf 1007735) (lf 67074169061402) (lf 67074169061402)) (node (lf 13893165199) (lf 12214255644) (lf 13893165199) (lf 13893165199))) (node (node (lf 100615582834823) (lf 15034138830) (lf 16643981376) (lf 100615582834823)) (node (lf 61026049810447) (lf 4501537042520553046066) (lf 61026049810447) (lf 61026049810447)) (node (lf 827477) (lf 3350935) (lf 827477) (lf 827477)) (node (lf 132505178546321) (lf 524318) (lf 132505178546321) (lf 132505178546321)))) (node (node (node (lf 11208417415) (lf 531473140380483654) (lf 11677491246) (lf 11208417415)) (node (lf 1269898) (lf 4353927054535982596166) (lf 128657222615126) (lf 1269898)) (node (lf 1499191) (lf 7986896999) (lf 1499191) (lf 1499191)) (node (lf 15638077641) (lf 113259361976336) (lf 15638077641) (lf 15638077641))) (node (node (lf 113811198713999) (lf 123709622509781) (lf 117659958689846) (lf 113811198713999)) (node (lf 53328528777241) (lf 136355080093896) (lf 131957099724906) (lf 53328528777241)) (node (lf 35737953558553) (lf 136905573990584) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832771277) (lf 113259898847256) (lf 14832771277) (lf 14832771277))) (node (node (lf 7748434236364146507923) (lf 67076383916058) (lf 16107044922) (lf 7748434236364146507923)) (node (lf 100617059360903) (lf 7449927759) (lf 100617059360903) (lf 100617059360903)) (node (lf 70373106647072) (lf 8658034801) (lf 70373106647072) (lf 70373106647072)) (node (lf 53331750412305) (lf 13825064988) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 963870385950048390) (lf 576514084792041504) (lf 15033983072) (lf 963870385950048390)) (node (lf 1433766) (lf 134706483585203) (lf 1433766) (lf 1433766)) (node (lf 1679561) (lf 3342661) (lf 1679561) (lf 1679561)) (node (lf 5839167571) (lf 14362001438) (lf 5839167571) (lf 5839167571))))) (node (node (node (node (lf 1597575) (lf 1089987672217763986) (lf 16241279006) (lf 1597575)) (node (lf 7969822190145161576596) (lf 1013430876934635680) (lf 16241942642) (lf 7969822190145161576596)) (node (lf 62126769446959) (lf 2007157) (lf 62126769446959) (lf 62126769446959)) (node (lf 56630687948871) (lf 3285391) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1138699) (lf 14430134423) (lf 11677769774) (lf 1138699)) (node (lf 1318945) (lf 127558852821190) (lf 128657893703776) (lf 1318945)) (node (lf 531455546046595094) (lf 7986667575) (lf 531455546046595094) (lf 531455546046595094)) (node (lf 5302231115) (lf 131951059927056) (lf 5302231115) (lf 5302231115))) (node (node (lf 927837190414786694) (lf 136904298930389) (lf 131953610063926) (lf 927837190414786694)) (node (lf 123705863905425) (lf 15772434634) (lf 136355683172466) (lf 123705863905425)) (node (lf 66524816023577) (lf 1007723) (lf 66524816023577) (lf 66524816023577)) (node (lf 495439944778072078) (lf 128653061865496) (lf 495439944778072078) (lf 495439944778072078))) (node (node (lf 30238650343447) (lf 6510321693) (lf 14362001472) (lf 30238650343447)) (node (lf 126456052375686) (lf 4722875450107657584688) (lf 126456052375686) (lf 126456052375686)) (node (lf 811075) (lf 8657838145) (lf 811075) (lf 811075)) (node (lf 132506252353743) (lf 15704342556) (lf 132506252353743) (lf 132506252353743)))) (node (node (node (lf 106662426919046) (lf 14832836821) (lf 14362001443) (lf 106662426919046)) (node (lf 32437673631771) (lf 106994141370980030466244642) (lf 128656685744206) (lf 32437673631771)) (node (lf 32439284441139) (lf 16443662549) (lf 32439284441139) (lf 32439284441139)) (node (lf 7896134315035445444742) (lf 9663905808) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 25840603766799) (lf 66526963769431) (lf 133052584837166) (lf 25840603766799)) (node (lf 53328528793629) (lf 1908841) (lf 15435874405) (lf 53328528793629)) (node (lf 101717107859607) (lf 4722911483302723125304) (lf 101717107859607) (lf 101717107859607)) (node (lf 129206509478091) (lf 10200793112) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 114359947894926) (lf 136904298930329) (lf 548922) (lf 114359947894926)) (node (lf 827433) (lf 7584211051) (lf 827433) (lf 827433)) (node (lf 16644513944) (lf 1056891) (lf 16644513944) (lf 16644513944)) (node (lf 114912858300559) (lf 245788) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 47830836371463) (lf 1843415) (lf 15704342592) (lf 47830836371463)) (node (lf 26941189349391) (lf 16175136976) (lf 26941189349391) (lf 26941189349391)) (node (lf 1859779) (lf 3350935) (lf 1859779) (lf 1859779)) (node (lf 132505178579089) (lf 11677319198) (lf 132505178579089) (lf 132505178579089)))) (node (node (node (lf 10134610055) (lf 1761367) (lf 100067235512366) (lf 10134610055)) (node (lf 2080595979) (lf 133056612294850) (lf 123159664394326) (lf 2080595979)) (node (lf 12215279762) (lf 8121147495) (lf 12215279762) (lf 12215279762)) (node (lf 14564270279) (lf 9664151568) (lf 14564270279) (lf 14564270279))) (node (node (lf 43432789794823) (lf 53332287332377) (lf 12214362166) (lf 43432789794823)) (node (lf 53328528793617) (lf 136904835915977) (lf 131956831289446) (lf 53328528793617)) (node (lf 101167352037526) (lf 136904835801273) (lf 101167352037526) (lf 101167352037526)) (node (lf 6241755211) (lf 10201022488) (lf 6241755211) (lf 6241755211))) (node (node (lf 12013723795) (lf 8255152155) (lf 15033172026) (lf 12013723795)) (node (lf 30239724216359) (lf 7449960551) (lf 30239724216359) (lf 30239724216359)) (node (lf 549471593488007194) (lf 1007727) (lf 549471593488007194) (lf 549471593488007194)) (node (lf 1712209) (lf 475164) (lf 1712209) (lf 1712209))) (node (node (lf 118209782161559) (lf 1843297) (lf 13826023502) (lf 118209782161559)) (node (lf 495422350444281894) (lf 4501537041969656250418) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 11953940565911115726914) (lf 3178821) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 132506252353681) (lf 548894) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 13356032135) (lf 531473140380483606) (lf 13087653934) (lf 13356032135)) (node (lf 17594266632214) (lf 4353927054535982596134) (lf 131955757547606) (lf 17594266632214)) (node (lf 65424767508519) (lf 7986896983) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027399305) (lf 117657408552976) (lf 14027399305) (lf 14027399305))) (node (node (lf 113811198697611) (lf 136903762043093) (lf 123157516910646) (lf 113811198697611)) (node (lf 35736342732817) (lf 136355549880520) (lf 133056611369066) (lf 35736342732817)) (node (lf 66524816023607) (lf 136904768684216) (lf 66524816023607) (lf 66524816023607)) (node (lf 1695823) (lf 117657945423896) (lf 1695823) (lf 1695823))) (node (node (lf 14228299922) (lf 67075712827418) (lf 16241279034) (lf 14228299922)) (node (lf 127005875364007) (lf 7449927727) (lf 127005875364007) (lf 127005875364007)) (node (lf 576496490189815840) (lf 8658034785) (lf 576496490189815840) (lf 576496490189815840)) (node (lf 62127843434513) (lf 14362001436) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 1253401) (lf 576514084523606048) (lf 15436636262) (lf 1253401)) (node (lf 1433742) (lf 134156727894226) (lf 1433742) (lf 1433742)) (node (lf 1745097) (lf 3162439) (lf 1745097) (lf 1745097)) (node (lf 7718232147) (lf 15033171998) (lf 7718232147) (lf 7718232147))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x426084810b0835 0x4241c981070731 0xb44169848c8213 0x132e0cd81828993) (w 0x10a2266c3170539 0x10b2267c4b705aa 0x133e26782d105be 0x57a268c02f01f1)) (q (w 0x26404f44d3820a 0x102423080b909ab 0x12a411d83c889af 0xa4415344d9898a) (w 0x42e08582e689b7 0x492173c34b06b5 0x5bc16344dd827e 0x4d2270c16b09bf))) (q (q (w 0x37409b44e38276 0x41c0af44e580ea 0x13a613383e889cf 0x2e4275c07109a9) (w 0xc5c18c849a89db 0xb3c16b84b689df 0x12ec19184a289e3 0x26405044ef89de)) (q (w 0x108a27ac0b909e7 0x112a27bc4310632 0x10f227cc319064e 0x13e627c84a30636) (w 0x13ee18b831b0885 0x13ec22583250975 0x2e405a83a089f7 0x3fc01582ca89fb)))) (q (q (q (w 0x1406122833e89ff 0x3a281c30b0605 0xd9c22b450588f6 0x118c0074507889a) (w 0x142e228800e8a13 0xdcc0bb836f06f9 0xdce134818286df 0x37c07e450d84d6)) (q (w 0x144613884888a1f 0x26e04e80090135 0x10ea04ec10d02a5 0x10d2289c4950636) (w 0xff228ac467064e 0x128a28bc3f1064e 0x1466233843d027e 0x112a28dc0df0271))) (q (q (w 0x147621f843d045e 0x147e24b83190959 0x1182290c37702ed 0x1022291c4550632) (w 0x1022292c3fd0632 0xfea293c3f10636 0xcf2294c40505a6 0xc54239452b8616)) (q (w 0xc6c23a452d88ea 0xc6c256452f886a 0xc7c2394531887e 0xc2c180453388ce) (w 0x14de14882c88a6b 0x14e61fa83610811 0x11d229dc30b0671 0x126a29ec35d06ca))))) (q (q (q (q (w 0x102229fc49f0566 0x12b22a0c3ff06be 0x11d22a1c35d06c6 0x12b22a2c46906be) (w 0x15162a2836706c2 0x151e21482b30859 0x15261a3834b08b5 0x152e20282cf0805)) (q (w 0xfea2a6c0df0205 0x100a2a7c40105ba 0x11ca2a8c3fb05b2 0xb84232455383fe) (w 0x5bc15645558836 0x67415e455782d2 0x12f22acc2ed05d6 0x12822adc2d705a2))) (q (q (w 0xf922aec323063a 0x13122afc401011e 0x150e2a184a906be 0x15860cd81a105dd) (w 0x158e25e82db0859 0x158c16a82cf0855 0x108c11784308ac7 0x159e08981528acb)) (q (w 0xda22b4c1130251 0x41b8856b8716 0xda4000456d81a6 0x4fc1e6436986d6) (w 0x7940c1436b827a 0x15be09f815e83cb 0xba2092c1130249 0x4141d34571856a)))) (q (q (q (w 0x11d2084c109085a 0xac419641418282 0x15d610781828ae7 0x60a15ec2bd05d1) (w 0x82c0c14577849a 0x15ee15d83388af3 0x3a2bec0e50271 0x15ac1bb43bb8776)) (q (w 0x15b21bbc1770002 0x60a087c10f0222 0xdbc069411183e2 0x15ae108834c86df) (w 0xbfa2b6c09307bd 0xbc1ca457f8426 0x1a404f4581882e 0x161618a835a8b07))) (q (q (w 0x71a2c3c36506b5 0xbba2c4c2d303b6 0x26412e458b8566 0x8040fe83768b1b) (w 0x806123857683fb 0x972088c1eb0221 0x91e1a381a90122 0x27a1bbc0310141)) (q (w 0x440124577811e 0xd6a008c051009e 0xdd41c0458f85c2 0x6b600081ad06da) (w 0x27a1c0c31706b5 0x99c13d45918122 0x1656038809e8b27 0xf4a2cbc23b04f5)))))) (q (q (q (q (q (w 0xb741ad4599815e 0x5da2cec4290b37 0x166413d437d86fa 0x133c15884cc8b3f) (w 0x9f22d0c429085a 0xa242d045a383ae 0x169e0c381c48b4b 0x10822d4c0c304f5)) (q (w 0xd6a2d0c5a1030e 0x7407245ab8646 0x96a2d6c133026a 0x5241d945af8132) (w 0x16ce0c3821c8b63 0x9622dac0af04f9 0x159413d45b7834a 0x16ee0ed82788b73))) (q (q (w 0x105a2dec0590269 0x16c619382310b62 0xa9c154801f031d 0x17060c682ac8b7f) (w 0xce22e1c2bf054d 0xc2c1a645c58566 0xf4c05e827a8b8f 0x172e2e382610b93)) (q (w 0xd8c212850d0b8d 0x6ec16545cd883e 0x107c0c185c70b9f 0xdee1bd81768ba3) (w 0xcaa266c1870999 0xcae158831706ba 0xd6c2e9c34b0831 0x133c18b835d0bab)))) (q (q (q (w 0x175e2188429085a 0x175a2ecc1af0595 0x26420c45d78ba2 0xc42eec0a10bb7) (w 0x17861f780b70bbf 0xe4a2f1c35f04f1 0x7bc21084250bc2 0x174415e81e30222)) (q (w 0x17462eb841f0306 0x16322ebc22b04f5 0x24c12e458d8696 0xb2c20c81a50696) (w 0x10662e3826107a6 0xc3c2f0c2690699 0x179e1af84250bcb 0x10a40c385a505fd))) (q (q (w 0x17a6130834c8b4b 0x169415e81d70bc6 0x10842f084250aca 0x167a2d2c4230862) (w 0x15942f3834d04c2 0x169413883ef084a 0xc3c2e884190862 0x16d41e9459f8ba2)) (q (w 0x76c1a682610b4b 0x10c42ac85e7085a 0x1094210830f07de 0x10642cf826f04e6) (w 0x14341a644198ba2 0x106629b84188b3f 0x10c22dac30b0861 0xa522e6c5cd06ba))))) (q (q (q (q (w 0x5b4102429582de 0x63e0b4818e840b 0x6ca103c16d040d 0x5a40c841b382d6) (w 0x5860b081888323 0xa320c4c29b0611 0x334147428d819a 0x6b60b181ac819b)) (q (w 0x7f2147c36704f5 0xc9c1ad41fd82ca 0x61b680008537 0x5da069c37101a5) (w 0xe2c1bf417786f2 0x5de1c381768613 0x21b6c38306f5 0x59c146400186ea))) (q (q (w 0x3360b380cc851b 0x3320b3c2990519 0x5bc14940cd8532 0xa660b7800e851b) (w 0x3a1b8c3f9001d 0x1214007437588fe 0xdee240800e86f3 0x13721bfc39b001d)) (q (w 0x2dc1bb43838636 0x60c106859e870f 0x167a1c5c41f0832 0x8b41b6439b883e) (w 0x9c42d0422d8466 0x8ce214826f0846 0x8b411983850199 0x1074213842d0656)))) (q (q (q (w 0x10c4214826f0846 0xb1c0dc830b057a 0xbc41cd830705f2 0x10641c581b50582) (w 0x105c0388220819b 0x33629b80cc836b 0x8b616b81a90b4d 0x45a119c2d706b5)) (q (w 0xd1c1ad412d825a 0xcae0d482588583 0x16600280590af9 0x97a1c5c09902a5) (w 0x1ac10f439b8352 0x7ac2e6842c883b 0x13760488594884f 0x15fa2d0c2bd0859))) (q (q (w 0x834182457f8416 0xc8c11945a78602 0xd1c214826f0846 0x97a119c0cd0856) (w 0xc3c17f81fb0bb6 0xfbc20f82930306 0xd1c13884210352 0x16822e6c0cd0856)) (q (w 0xbfc2da832906ba 0x109c066841f0526 0x6d2119c2330b9a 0x7ec102805b00b2) (w 0x61c2e681810466 0x108c21083ef0646 0x166214826f04e2 0xd6a0dac2d90581))))))) (q (q (q (q (q (q (w 0x13dc1ad423385b2 0x168618c835a89ef 0x7f22dac14702b5 0x8cc21545cd80de) (w 0x174618685c48467 0x178e20f85e50305 0x4da2f3c05b0409 0xd1c27b45eb81c2)) (q (w 0x4340fd83028bdb 0x17c604885828bdf 0x108416c826f0bd9 0x336066842b04e2) (w 0x3322f6c0b10b05 0x3362f1826b0b8e 0x28a271c10d09c5 0xd241ad45f380e2))) (q (q (w 0x17de1b0841a8beb 0xd9420d45f9819a 0x10b22fec0cd0bf7 0x17e421885fd0b16) (w 0x3342f1842700b2 0x109e0558376819b 0xdca2f1c26f0845 0x24c12d4373883e)) (q (w 0x17f61a1835a8bf3 0x16122ffc069043d 0x180616985858686 0x10b421882710842) (w 0xd6a301c0cd085e 0x17fc1f7460585a6 0xbca303c3150bff 0x2d42ee4609860e)))) (q (q (q (w 0xfbc1c980310836 0x9c4143842103ee 0x181a2eec60306e6 0x10bc21181ff0456) (w 0x8f412483b3019a 0x10c420f81830bba 0x92604880a0847b 0x177c1f745dd8062)) (q (w 0xecc1c9c0c70726 0xe4a2efc0a7046a 0x17fc1d94393814e 0xc540ff85df0726) (w 0x10bc2f182710842 0x8f6218823d019a 0x10b21c9c34506b5 0xc441a645df8c0a))) (q (q (w 0x177e1a185de8bff 0x17fa301c0690145 0x107c0c1823d06e6 0xdce030809e847b) (w 0x604189c3130699 0x181e11e826b019a 0xa3a1e9c26707a5 0x75c176460b8182)) (q (w 0xb1a307c2790c1b 0x16ec21645b78b6e 0x183e307842c8c23 0xfba309c60d04f9) (w 0x176c1f746158b32 0x1854309461784ba 0xf4c2c282d3085a 0x962309c4310842))))) (q (q (q (q (w 0x7ec2db425983f6 0x185a2dbc4190522 0x16de2db842b0352 0x10841ad83170852) (w 0x184c21784310ba6 0x10a429b842a8c2b 0x186621082dd05b2 0x10bc30c83d30c29)) (q (w 0x15aa309c4250c26 0x9b4189456b841e 0x9dc309817d02fe 0x62c15a82a68c27) (w 0xbc40df86128c2b 0x184c2db842e8c27 0x16962d283ee8b6f 0x1876216861b83b6))) (q (q (w 0x6560cc819505d1 0x10bc0df861906b5 0x67417546198c26 0x16dc214419d85da) (w 0x16de2188619062e 0x8a417c826d0699 0x5f40bf81950c2a 0x10a420b80770b6e)) (q (w 0x9dc30c83170636 0x184c21785650456 0x1874218823b0766 0x65430785bb032b) (w 0xc3c10182fe832b 0x6561e981948b6f 0xaa22ddc0b902b5 0x9fa307c2ad0332)))) (q (q (q (w 0x4ec0ad461383b6 0x6562e981948c2b 0xa52300c6010859 0x8cc17482c9056a) (w 0x181c218831503e2 0x10bc0ca84250686 0x8ce21784310c02 0x15c616e85710851)) (q (w 0x15c427bc26f09ed 0x109411980cd03e2 0x13342144601832a 0xb2429b82af0512) (w 0x18041a3842b05d2 0x33421881f10ae2 0x109413784230466 0x13dc2124233832a))) (q (q (w 0x8cc21682d3032a 0x234029805e832b 0x174c0ca40538116 0x6562d1858a811b) (w 0x166a119c1db04f9 0x38a266c429063a 0x7e15482a7003e 0x8fe121823f0305)) (q (w 0x90e15381970b7d 0x13de128824b0305 0x132e10781bd0995 0x2342b8c2b305d5) (w 0x16922dfc5df0b37 0x166c21681db07a6 0x10bc1a184cd084a 0x5fc0c0823c899b)))))) (q (q (q (q (q (w 0xb741698546847b 0x10bc18f85be8a8f 0x10bc1a1831f0b3a 0x4da266c4cd0bc6) (w 0xacc308459b8546 0xa3e115828e8b4b 0x10622cdc3370b35 0xa440cb82430446)) (q (w 0x185a111c41f09b6 0x694165424386aa 0x10941e982430b7f 0x16962d284288487) (w 0xeca12cc25905fd 0xcec0a4841b0b52 0x16961e985a48b53 0x9141d983d30b91))) (q (q (w 0x16922e4c08d0456 0xc2c11585a90646 0xc9c20b808d099a 0x17a421285c90846) (w 0x169604684cd0616 0x10b4159829304b1 0x6a41aa841f0c36 0x133418583390856)) (q (w 0x10942d283d3011a 0x1d42f542438486 0x6fc111859c84b3 0xeca111c243099a) (w 0x8ac21282450b96 0x16ca149c4cd011a 0x14dc20c842903f6 0x1676211822b0342)))) (q (q (q (w 0x90c2ce85d30445 0xb02111c293099a 0x88c21582d90486 0x151c12185d48447) (w 0x1334111830b0672 0x179c1804223811a 0xa74144824385fe 0x9bc21181870646)) (q (w 0x10a42a382af047a 0x9341858339056e 0x2342668223019a 0x158c1598428811b) (w 0xcea111c42b05ae 0x7fc10e423d860e 0xa4e265834c843b 0x15ea266c28b0539))) (q (q (w 0x3922a3c17f0622 0x46c0c4459d8566 0xe140b382f305ee 0x46e0bb836d0712) (w 0x7a0b3c2310839 0x60a00fc33f0292 0x26405241778bfe 0xdb60bf826c8313)) (q (w 0x10921c2c1bb0ae9 0x78c0f2438984f6 0x15842b5818283cb 0x15d60dd8578883b) (w 0x96a00fc2b3003d 0x108c0ff83430bb6 0x10841f78273085e 0x151c1364579811a))))) (q (q (q (q (w 0x171c1658537035e 0x9cc13d822b0aca 0x10942bc808d0842 0xcf42d8835a835f) (w 0x9ec11585650616 0x6bc2158563068e 0x23421082730846 0x10620d7c4250af2)) (q (w 0x15842b58115040a 0x1840a4833d026a 0x160c04f84170766 0x108c18585db0b2a) (w 0xfbc13983890aca 0x10942bc808d0842 0x88c1ad41af835e 0x8ac19e83390b62))) (q (q (w 0x10ac1a3830b04f6 0x10942bc81af0b72 0x23421082730846 0x6be21283ef0b32) (w 0xaaa111c0e10b81 0x81a0c6c0e1031a 0x6842e143898412 0xc7c08d4417854e)) (q (w 0x10941e981ae8237 0x87e0ff821e835f 0x87a1e9c4ef06b5 0x9c4210441980d2) (w 0x106a046c1af011a 0xce20d7c42506ce 0x10ba2b1c34d0996 0x93c06683b30832)))) (q (q (q (w 0x108c1158351049a 0x2340d783ef04de 0x6be2fb8430819b 0x232066c08d019a) (w 0x1334215424d8bf6 0xa540c3842f0592 0xacc15c842900b2 0x10841a98351055e)) (q (w 0x1094137842304e2 0x934216841b06ce 0x4441774059811a 0x16419c83110767) (w 0x10b420d8367084a 0x334046841f049a 0xafa02cc08d035e 0x51c225408d8342))) (q (q (w 0x6be133827c819b 0x282126c23104fd 0x41c0ae441f8072 0x10a605c8434884b) (w 0xe4a215c2670c15 0xba4223442d863a 0x66e0d0819b05a6 0x98c13283290235)) (q (w 0x9cc21e831303fe 0x10ec1ab8441086e 0x112416782d104c2 0xb3c221844509b6) (w 0x5fc2b0844705a2 0x66c0cb81a10326 0x65e214827a8237 0x46c1a9822b07e2)))))))) (q (q (q (q (q (q (q (w 0x46c138843e8237 0x3fa08dc19b0876 0xbb4223419b83a6 0x84410482fe8627) (w 0x10c613383d48653 0x9c41f8843f032e 0xb4c21d822b06a6 0x2820cbc2ed088e)) (q (w 0x2641c34437805a 0xe5421f843307e2 0x111c0cb81ef03d6 0xa4c0cb438785a6) (w 0x46c1c381830422 0x9c421d411b8872 0x10a413f411b8236 0x10fc0eb83530456))) (q (q (w 0x46e0cb83f10236 0xd6a0cbc1e305d9 0x68c008421186ce 0xc7c10f401180a2) (w 0xe1e0d4825c843f 0xce2162c2890589 0x6e40fc44298c12 0x133602b800e8873)) (q (w 0x4da2b0c1170609 0x2fc0ae456581be 0x12a40f483a08ad7 0xa7a2bcc107020a) (w 0x3ac0a845998516 0x6400d82ac8b4b 0x16a606a80f68037 0xbd2152c2a501c9)))) (q (q (q (w 0xae417442f58516 0xbfc02d81168b63 0x16e618585b38602 0xb4c1b281df0215) (w 0xe5c1bb83f28217 0xe41c841df88a6 0xbc1ce40338066 0x28a019c03307f6)) (q (w 0xd8c30945c18072 0xfd405b83988b93 0xc9c0b340b788d2 0xfec04783dc82cf) (w 0xfd22e9c4530b97 0x5322eac4650072 0x183c0c7414d8256 0x11b40c38466831f))) (q (q (w 0x7740f084908bb7 0x115c13383d683bb 0x4e606e81388bbf 0x7f22c9c59307b1) (w 0x60a0fec1ab034e 0x4020f9c1ed03e6 0x4cc2668017003a 0xa54164401d826e)) (q (w 0xaea2f1c115099b 0xaee19d833d0342 0x1494193814907e1 0xd9c0af45e787fa) (w 0x3041a881ae8bd3 0x10022f5c3f507fe 0xc7420485f78ae2 0x4442f545fb862a))))) (q (q (q (q (w 0x17fe1fc81d7061e 0x101c2ff859f0bd5 0xfe40eb83cf0bf6 0x100a2f5c19d05da) (w 0x10e407c80eb0596 0xcc1fd82e107e6 0x6741fa8391020a 0xc4429c856a81f3)) (q (w 0x3e42868111069a 0xfd41e78391020a 0x3f207cc3f9033a 0x15ae17582c90546) (w 0xd3408883110ab2 0xfbc0ce83f90a1a 0x15442c240f981f2 0x101c204853901f2))) (q (q (w 0x4441a6830f0622 0x3e61fc819d0a1a 0xb2c20185510be9 0x3e41ff843906ce) (w 0x6741fa83f30bd6 0xffc1b381ae81f3 0xe4405f80f903ce 0x3e61fa83cf03ae)) (q (w 0xffc1b380c1035d 0xf3c1fa80f903ee 0xd2c2fc40f983ae 0xf3c21583f48a73) (w 0x17d60fa81828bd7 0x23214ec31d0539 0xb541ad408d866e 0x17ee07c82ec8bf3)))) (q (q (q (w 0x8d611782350781 0x8d41e682310959 0x125c11d83be846b 0xbf402d81188bff) (w 0x8d42ff84a28c03 0x17fe1338538846b 0x181e1de82310911 0x18261e582310955)) (q (w 0x4dc09980570231 0x184606f85588c17 0x184e2008537080d 0xffa30bc317062a) (w 0x31627e8391018a 0xa5a27ec4f906b5 0x31405b429782de 0xe160b58384816f))) (q (q (w 0x4e22bac16d0ae9 0xc7c10e413980f6 0x17c605485f0843b 0x16d2119c3630465) (w 0xc023435f86be 0x30c1af4045808a 0xd7e1b284e6808f 0x6ca0cac3670329)) (q (w 0x1407244e78372 0xc2c15d40e58232 0xaa430782be8577 0xafe2bf82428553) (w 0xab22dac2b30675 0x1dc09a418f831e 0x186606f82a88c1f 0x9d230dc0650001)))))) (q (q (q (q (q (w 0x1e409a461d8452 0x188616884008c3f 0x8f2311c03109e5 0xc2c19d423d855e) (w 0x189e0d4848a8c4b 0x159a314c34902a9 0xae42cf4567868a 0x18ae0d4858c8b3f)) (q (w 0xbaa316c0d501f9 0x19c1df462f8666 0x2641e7463180e2 0x2441eb46338126) (w 0xfcc03484548c6b 0x1a421e4637876e 0x922318c631076a 0x3ac2684639805e))) (q (q (w 0x1c409344d185b6 0x4f4058815a824f 0xb8401c80fa8c77 0x18f616f835a81f7) (w 0x18fe19083270941 0x190617082db091d 0x190e1b283610989 0x972322c12b01f9)) (q (w 0xd9c0ae46478696 0x26401780a08c93 0x193601684f28c97 0xd7a327c2f10c15) (w 0xa4424d46518276 0x3fa329c3250c7e 0x6c0c7403f807e 0x10602081008037)))) (q (q (q (w 0xefa32ac24f0679 0x7dc176463b8c76 0xe2e1c583fc8caf 0x169e18285a70409) (w 0x60a090c12102b5 0x7bc0fa84f70ba2 0x75415645d18b16 0x193407f41d58202)) (q (w 0x19661b0835a855b 0xbb200cc01901cd 0xab422a40e7837a 0xd141c542ad87fa) (w 0xe2e21e84a10226 0xf7a1d9c2b90765 0x196e23383fd015a 0x6bc1ef465d855a))) (q (q (w 0x197e192863c835f 0x3de07b812302a1 0x48e21182e10a21 0x43a092c1250941) (w 0x35e07480d901ae 0xd2c16f83250421 0x115421e8467092e 0xbb206cc65d0846)) (q (w 0xa4416380e9839a 0x127c24e8489021f 0x108c16a82db05c2 0xd9c1ad81518cba) (w 0x10f422a8125092e 0xd6c0788158824b 0xd9c32e8423024a 0xff2078c49b092e))))) (q (q (q (q (w 0xd2c07841258172 0x119c28c80d909f2 0x15c424f40f188aa 0x127407580f7020e) (w 0x3de08685350ca6 0x144621e86530b71 0x3dc28885a50939 0x3de24d843d06b6)) (q (w 0x125c1b3849b02a2 0x54622a865d0846 0x158c288c31103c9 0x14fc24485638b16) (w 0x11ec16a82e1093e 0x54431f835b0936 0xd9c32e8423087a 0xa442dc4151892e))) (q (q (w 0xd1424e84a10a7f 0x126c07881510692 0x366233845501b2 0x5fc0c0857f02ed) (w 0x127c32b839e81e3 0xd840ac8107020a 0x36425184670a32 0xff20a8c65d0846)) (q (w 0xa7c07b43458c62 0xc2c1278339055e 0x14661fe843d0c76 0x11e428c80d702a9) (w 0x26421e840f0932 0x43429a828907fa 0x35c19280f681af 0x167c19c40d7887a)))) (q (q (q (w 0x3de185847b049e 0xefc31880b1013d 0x35c1b2849f01ee 0x2640a983fd0132) (w 0x48c1c583fd08ce 0x36432e842308aa 0x35e22a834b02a2 0x3f206cc1ef0be9)) (q (w 0x3de24f80d70c22 0x4d2091c3670c29 0xf7c2f1808f06e6 0x13fc00e80dd0a0a) (w 0x35c22a847b0a1e 0x15741ad401d8246 0xca408a820482a3 0xc04295820585fe))) (q (q (w 0x11541a481510616 0x143c24d82d7051a 0xd9c00e849d01ae 0x125c07b83fd0246) (w 0x143c24d401d88ce 0x115207bc0d705a2 0x125c1b384ef05ce 0xc5425040f781ee)) (q (w 0x35c28780f68247 0x3de211801d08ce 0x6ca0a8c34b0421 0x3fc0dd84ff03a6) (w 0xa52180c2cb0b8e 0x35c16483010a1e 0xca632285348603 0xca41a4c42d0941))))))) (q (q (q (q (q (q (w 0x11541b382cf01ae 0x143c24e849b051a 0xaec1a4432981ae 0x126c167845505c6) (w 0xc0424e83290a1e 0x35c211801d01ee 0x76233849706ce 0x3de0838649092d)) (q (w 0x7d615a81f505dd 0xd9c17681d7035d 0x3dc24f41af892e 0x7600e8467035e) (w 0x3c618580f10485 0x52415b8251067d 0x125c092801c81ef 0xe4279401d88ce))) (q (q (w 0xab420f8422824b 0x9c42b683fd0912 0x7632d801d08aa 0x6be278855b0969) (w 0x124a128c13f02b5 0x131a156c4bf05b2 0x15ba15ac319063e 0xbc2f942bb820a)) (q (w 0x101429b86208603 0x86c04f43298a96 0x14dc2a7434984f6 0x65420243738aa2) (w 0x65616f82d50802 0x12a21c5c0390be5 0xb3c248440f8b6a 0xacc223441f85b2)))) (q (q (q (w 0x76c1d344238886 0x12320eec1dd073a 0x94a1cec2e105be 0xcf419d820f0342) (w 0x10b610b82748677 0x3361b580cd0769 0x5061b581410771 0x85c318806b075d)) (q (w 0x10f6185824286d7 0x11e61a18347097d 0xe4224cc1e905d9 0x87215dc4090576) (w 0xd241ad421d830a 0xb5424c8404893b 0x7760ee827c897f 0x1242278c2610bad))) (q (q (w 0xd6a282c2e105aa 0xc7c2fe45198a66 0x156e01c82488a9f 0x17542b6c24907b1) (w 0x15fe04883e88adf 0x12322cfc1910451 0x169616f85050ae2 0x1272180c301072d)) (q (w 0xe5a2ebc0990696 0x1604017807109aa 0x17ce2f984328bc7 0xb9c1cb45f589e6) (w 0x1642c0802f064e 0x17dc20245818bea 0x162a2fac2d505be 0x117422c85f783d2))))) (q (q (q (q (w 0x110c2fb84468c43 0xb5416f862109d6 0x188626e83d68887 0xa6c1ea463b8866) (w 0x18ec2eb834b04ce 0xa6e02c83670886 0xa6c21f84eb08ad 0x6541ad429b803a)) (q (w 0xc9c1a5826706ce 0xffc1f883cf07e6 0x16405380cb0536 0xfca065c275003a) (w 0x65621984530716 0x1c42e0857707b9 0x110e2fd84048717 0xe2c0ae863b820e))) (q (q (w 0x23e04780a08717 0xc06219830107e5 0xe5215dc4eb0575 0x151415d83f10c96) (w 0x191621583d48577 0x282310c4eb0c41 0x1474322465381e6 0x188600e8621087e)) (q (w 0x1884204825107e1 0x32e05380cb0a8a 0x29c21a84eb07e9 0x32e065801d089a) (w 0xc440e684df03c9 0x94615985b505d2 0xb6c22e845908b6 0x13da26fc2d505be)))) (q (q (q (w 0x92c121816f0bb2 0x152422f852b0616 0xd2426f849d0bfa 0x7405385df0122) (w 0xfcc13a83d70292 0xe921a4c0cb00b2 0x192c1d383a304a2 0xb5416f82db04a3)) (q (w 0x17660a48059014e 0xe8c1d4830b0b69 0x4241ad8323063e 0x29c017834b02ba) (w 0x1764279814900b2 0xd24065801d014e 0x264329815c8213 0xf92322c0590bb3))) (q (q (w 0xfa40f4858b0b56 0x175c133815d020e 0x42432285ab8696 0xd2400e8059014e) (w 0x14ac203410984ea 0x10ac1ad822b063e 0x5241a585f5079e 0x7406583490212)) (q (w 0x14442c540cb80b2 0xbb425441098b6a 0x5742bc81070693 0x16d60658059014e) (w 0x122c01c808f07c1 0x16405385b50ca7 0x32c1ff80cb08ae 0x8bc2ef827a8197)))))) (q (q (q (q (q (w 0x7405385b588c2 0x29c2ec465b8196 0xd6a2ecc0590cb6 0x192c1d5465d8a92) (w 0xfb2330c34b0b42 0xd2c2eb82670b42 0x74053865b0bb2 0x192c1d045a18196)) (q (w 0x196e053815c8bb3 0x12a432d857905d9 0xd2c1ad805905aa 0x32c2d0851f08ae) (w 0x99c1e745a184ea 0x1024117827b0cb7 0x32c00e80a70cc7 0xb8417340cb8b42))) (q (q (w 0x168406583fe8ccb 0x29c24c85d88197 0xd94254850700b2 0xffc065827506ce) (w 0xe62065c0cb06ce 0x11b22d0c0a70c96 0xb5416f84710bee 0x16841ec82670bae)) (q (w 0x7402c8275014e 0x17de065844d08d2 0x11d411780a70b25 0x32c234801d0bee) (w 0x16822fbc0cb07ea 0x11c422680590932 0x17dc065846906c6 0x67421c45a184ea)))) (q (q (q (w 0xfd221cc2cb05da 0x13d2065c0cb0b42 0x168602c82730066 0xf5a2fbc65308ad) (w 0x16922adc4530ab6 0x194e13985a585c2 0x3be0ae80ef02a9 0x9cc01c85cb0696)) (q (w 0xfb22e5c4f306ce 0x156a333c3d50636 0x9cc02c80a70b96 0x16405385f70196) (w 0x110a2e5c0cb04e6 0xfec1e782670466 0x274307444384e6 0x19a60ad85f78276))) (q (q (w 0x29c2e5844307fd 0x175427944438196 0x9cc221844d07ea 0x32e05380590196) (w 0x414221c0b90c91 0x4c02f80868b97 0x14c0d18023000a 0x4e19f833d0622)) (q (w 0x8e05c836709a5 0x14e0b78169054d 0x5a613d8257013d 0xcf212bc5950875) (w 0xd9c2c046498622 0x13ac08d45818172 0x4e05c84df0026 0x4ec27580230729))))) (q (q (q (q (w 0x16042f180130be6 0x2e402c80cb0536 0x174c12b4013803a 0x23c1ea40238172) (w 0x8c01c81950716 0x2e41b380590026 0x94426f4013803a 0x16416a82df05b6)) (q (w 0x572011c1490172 0x2e41b38397020a 0xe3c13385d6811f 0x164011808f0b96) (w 0x137a011c0b906ce 0x2e41b380590c8a 0x117c147852a811f 0x177c048849d0686))) (q (q (w 0x16ac05c836707ae 0xd9c02c8023011e 0x4c13a81490172 0x126422e4013803a) (w 0x8bc0b4821105aa 0xc04219846100e2 0x111a011c0b906ce 0xaec16a84ed0932)) (q (w 0x16400e84f90046 0x16401181510172 0x8e13a84f9003a 0x4341ab80f502ad) (w 0x1354030813509ea 0x2e404c85e90276 0x4c01185b500b2 0x8e1b380b9003a)))) (q (q (q (w 0x16d401180f309e9 0x7405c836700b2 0x12641cb40238026 0x110c083810508ba) (w 0x1264262408f80b2 0xd9c3308443020e 0x542079c0b900b2 0x8c04780f30632)) (q (w 0x4e13a8013003a 0xd9c0af811f01f5 0x5bc2e840238172 0xc0c8408f803e) (w 0x842079c1b30452 0x194c24a40f58636 0x3ee139805905c2 0x180400a82a50451))) (q (q (w 0x183c19e81370116 0x3ba08fc1490a02 0x2641a580b906ce 0x9cc02c845309ea) (w 0x55e2d0839681df 0x116422f808f08b9 0x41c0828157024a 0x16401183250642)) (q (w 0x10ca011c2450172 0x2e41088023024a 0x16400980fb01de 0x8c09284608047) (w 0x16400980ef0172 0x23e1a5855a8047 0x47a077c2730172 0x125207dc077048a))))))))) (q (q (q (q (q (q (q (q (w 0x8c07d8461024a 0x2e402c80cb01de 0x10ca011c01304e6 0x3d609282e101ea) (w 0xd9c21d813f0b75 0x23c13980b901ea 0x23e13980b900b2 0x16413980b90ab5)) (q (w 0xd9c2fb85ba81eb 0x8c04780f50132 0x16400980ef0026 0x8e24c83a08027) (w 0x87a047c24907c1 0x126425440ef8456 0x1cc2d340f585aa 0x192c22b4105826a))) (q (q (w 0xf8405684dc823f 0x55e0098497087e 0x1642ec80f500b1 0x12a408f802281eb) (w 0x2b407a80590b0e 0x8e009845707c2 0x5741858107081d 0xc7c0a484a50956)) (q (w 0x8c1a8851f0646 0x1640ab83e1015a 0xd2c13a8013092e 0x1672011c01308ae) (w 0x560458137002a 0xe41f080ad0491 0x129207ac2730916 0x3d402c411f8702)))) (q (q (q (w 0x101a009c0130046 0xb6c16040238682 0xad409184a281eb 0xc9419086128247) (w 0x656117832e82af 0x94621d813f0929 0xfca12bc2670465 0xc7c25c428f8026)) (q (w 0xf7214dc55d0936 0x7fc17b42a58182 0x12c4241836e856b 0x12fc06242bb8826) (w 0xb842fa83fb0cc6 0xa3c00e815106ce 0xfea062c01307de 0xd9c06282730cca))) (q (q (w 0x316147801307de 0x14ac115842b079d 0xc7c20385250bce 0x5460628013003a) (w 0x6a418582c50b65 0xc84201840701d6 0xd641f8852702ae 0x55e13983fb06aa)) (q (w 0xb1603b85a9026d 0xb120acc13b02b1 0xd9c31d815901d6 0x102430b840306b2) (w 0x5440ab80fb02ae 0x32c1f7828f018a 0x4e00983ff0026 0xd0c062c53f08e5))))) (q (q (q (q (w 0x546122853a81d7 0x55e21a865f08d9 0x13720acc34b0899 0xb161ec828f815e) (w 0x4c20d815902ad 0x6a430681c682af 0x11b416f85d508ca 0x11bc234836308e2)) (q (w 0xbcc09d823c8603 0x7fc1458127053e 0xc9416f85b908e6 0x9cc233834f01b6) (w 0x11bc1468301086a 0x8f62a2846d07ea 0x15d404c809d0a05 0x171c22682b90596))) (q (q (w 0x9d4164829502a2 0x11c42a2834f07ea 0x55c11e846906c6 0x119a04ec0130836) (w 0x11a404e8273058a 0x27600983f5086a 0x7c0a8c58908e1 0x17140a8401f88ca)) (q (w 0x91400f82970616 0x27423481a904ea 0x106c2ea846508de 0x3d4237401f8026) (w 0x4c00f852f0836 0x9cc28a82c0803f 0x106c23782db003e 0x15541ad401f8026)))) (q (q (q (w 0x3d419080c481eb 0x7c04e80eb086a 0x14bc07a401f8026 0x7e009801f02b2) (w 0xd6c16a849908e1 0xbc1cc82730a2a 0x11c2017c41b07ea 0x1c410f40c58ae2)) (q (w 0x119c038818881d7 0x564017844d04e6 0x4c1fa8435003e 0x15141b180c4803f) (w 0x4c234809d003e 0xbe122852a803f 0x16b204ec2df0701 0xc742fe40c58292))) (q (q (w 0x11b4009841b05be 0x106a0a8c01308e6 0xbc23341578c7a 0x7c0098149085a) (w 0x106c04e846c805f 0x544017847502b2 0xc8c0ab402f8026 0xbc139846d08ce)) (q (w 0x2bc1ec402f8026 0x4c0ac802e813b 0xc2c1258242805f 0x5428041518a56) (w 0x560a4824500ee 0xd3c236828b0569 0x32c00a846706a2 0xd8c23880c5021a)))))) (q (q (q (q (q (w 0x7c017854508d2 0xc2c102410d8026 0xa3408684730a56 0x32c00a814908de) (w 0x11a41b18471018a 0x4c00f802f0a8a 0x31626582ec802b 0xb2414a85c70a56)) (q (w 0xd8c0a48471002a 0x118c234802f0a8a 0x9d200ac01f0026 0xbe00f80cb01f6) (w 0x872086c26707b1 0x14620abc2a70456 0xd1c20d82db01f6 0x2bc2c8418988de))) (q (q (w 0x166c03083d9040b 0x624295862501e2 0x11a423180fb0292 0xfd4065801f002a) (w 0x42423840f18026 0x524231846906c6 0x6262fc84708213 0x17f210ec2b30ac5)) (q (w 0xb5407d84730a66 0x106c231821d08e2 0x8741488150843b 0x42407880fb0292) (w 0x7c00980cb005e 0x1834238401f802a 0x99c123402f83b6 0x6a401781c68197)))) (q (q (q (w 0x11bc16d84690baa 0xbe00984650836 0x9cc23383190581 0x106c23782db005e) (w 0x4c00f84750a8a 0x15142aa85fc805f 0x4c00f852d08e6 0x3c601780150a6e)) (q (w 0x11c4074c0e90595 0xc6420d835b05aa 0xd0c139846708ea 0xbc078854508e6) (w 0x62207dc013003e 0x106c226810f0696 0x3ec13984670632 0x151423a802f01e2))) (q (q (w 0x4e0098015003e 0x101c00ac32107e1 0xbe1338646803f 0x116422e857308c1) (w 0x114c01c83f281e3 0x13cc12483d681f7 0x43e1a583f28213 0x115c256831b05cd)) (q (w 0xc6424a4151887e 0x8762ca83fe8313 0x8f61e480c308e1 0x90e1a1834b08bd) (w 0x92e05c80b30771 0xa7e05c80c3075d 0x131215ac34b076d 0x10ca15cc4470636))))) (q (q (q (q (w 0x8c40b442c18696 0xf620b4c06906b6 0x92c162c0690b22 0x4c1fa83b908ce) (w 0xb6e139827701da 0x92c1d780bd079d 0xcbe01c86028603 0x8ee1de823b0929)) (q (w 0xe1a011c0230805 0x92c2b64341868e 0x4c16d83f50baa 0x114a076c27701da) (w 0xb6e22a824b84e6 0x13621b7c06909a9 0x9ec13e823b03b6 0x624244438184ee))) (q (q (w 0x116418b84608313 0x1e403d8298870f 0xc5418b84b880f3 0x12ec18e84c680f7) (w 0xc74249407b80f6 0xd2c2294299891a 0x103e1a5845c8717 0x3962d680e50c15)) (q (w 0x127a216c31f07f9 0x1302221c3c90462 0x67c0124483862e 0xdaa012c04b009e) (w 0xc9c093404b823a 0x5e40bf83b2809f 0x2be0578248824f 0x5e61cf83190755)))) (q (q (q (w 0xbfa0cfc4d508ad 0xc7c203436b82da 0x8bc22b43b387fa 0xb74248445588aa) (w 0xd6c24ec4c9096e 0x129416e848a8963 0x116c16b84588977 0x136605483e0897f)) (q (w 0x137e0a985ef0a71 0x13b61eb8639072d 0x116227cc2d90919 0x115423045158696) (w 0x147e04983408a33 0xffa276c4ed07e5 0xb441ba4125824a 0xb9c22942d186f2))) (q (q (w 0x142e1a5850a86f3 0xc0a04ec09d07e9 0xb427a42038406 0x9fc172815e89eb) (w 0x2e41e7415f86b6 0xdc204ec09d0182 0xa9423242e58172 0x11bc1cd8464854b)) (q (w 0xb9617285088737 0x3fa296c34b08c1 0xb5c1bd452f8076 0x16c2de437b86ea) (w 0x14fe2ed84648a67 0x123a27cc4f90969 0x13e627c82d705ba 0x155620082d70805))))))) (q (q (q (q (q (q (w 0xfea0e7c1cf0365 0x54a2adc4030682 0x134a0a9c15b09c6 0x37402044e3828e) (w 0x80e18782028abb 0xa720ccc1990321 0x12c1a2428b8516 0x4f609e84d28097)) (q (w 0x60a14ec14b067d 0x342b0430f890a 0x2120b6c16f02da 0xc6c222405f80be) (w 0x5060a08434810b 0xd1620f82d30979 0xd022b1c0cd02b5 0xe3a2b9c4030c66))) (q (q (w 0x6d22c0c0b5015a 0xc5c24645898636 0xc940da4591892a 0x189c2c683fe836b) (w 0xa94245459b894e 0x129c05c846e8b3b 0xee405483f48b43 0x2c41d645a787b2)) (q (w 0x21604284c08b53 0x11ba033c06709a9 0xaf22d5c46505b2 0x15c2cf45ad837a) (w 0xd14247459f800a 0xddc1d54345883e 0x1234192843a8757 0x4b602b812c864b)))) (q (q (q (w 0xbfa008c1bd0021 0x16a2150c3390542 0x18cc12d441f815a 0x120e24184b4891b) (w 0x14f629e864308e1 0xd6c333851f0109 0x95c298451f8a92 0xffa15cc2b90cce)) (q (w 0x27423483e1015a 0x122c16c84a6813b 0x97416186288a63 0x123e24786330a92) (w 0x39c0c1821309bd 0xddc1f383a503ea 0x19741b9848f05b2 0x18cc2a2854904c2))) (q (q (w 0x11c33483bc83eb 0x151423284950a26 0x151428f43a584de 0x143c009448f86b2) (w 0x130402383c70a3f 0xf622d4c62b04de 0x123c2d4846f0196 0x7d42cd83a50ae6)) (q (w 0x18cc137854904c2 0x7d630a85648197 0x11c1de801300ee 0x151423284950a26) (w 0x9bc28f43a584de 0x166c1d282b90702 0x98406583450cba 0x1642065c26f0a8a))))) (q (q (q (q (w 0x13e432e84830682 0x151413086330196 0x32e137809d04de 0x12b429b84bb023d) (w 0x32c1a5826f0a8a 0xae60be836c823f 0xae413085a30579 0xd2c25882bd84ee)) (q (w 0xdb613b85450a6e 0xc5e18b8233096d 0xaf418b82330989 0x98429b836d0b22) (w 0x16ba13bc2770a8a 0x9dc08f42bd8696 0x9bc04e40cb8196 0xd9c23840cb8196))) (q (q (w 0x13541ff411f86c6 0xf8431984de84ef 0x89c0968502862f 0x52c07e8012825b) (w 0xd8e13785b30546 0x772150c2a10451 0xa84105826d0022 0x47c1b181490192)) (q (w 0xce413082b3062e 0x1524295812d0616 0x9b2008c26f013a 0xa342bd85b701ce) (w 0x9bc18582b90022 0x15d407940118196 0xae429b82cb0376 0x4b400880e784de)))) (q (q (q (w 0x1232008c0cb0a56 0xd7424840f38a92 0x167c08b412d892a 0x13ec2a182e683bb) (w 0xae429b85ac8543 0xd76120859a862f 0xa3417f81fb01e5 0x6f418582610b16)) (q (w 0x32c120820f04da 0x76c11e40f38022 0x47c13d8279054a 0xd74122822b01e6) (w 0x3ce13080110196 0x90410785cf04d9 0x32e07980110196 0x26416383410901))) (q (q (w 0x5bc0b5847707f2 0x32e13080cb01e7 0x107c1d780bb079d 0x91c1f9416b8b4e) (w 0xf5c22d845304c2 0x162421942478196 0x9e6230845308b6 0x1172152c4d30741)) (q (w 0x141c13c42338466 0x116c0da845884f3 0xf5c06084f0836b 0x1714119434188ae) (w 0x9841eb80c10682 0xc2c283844d08ae 0x114c2838279036a 0x6d6065826f0866)))))) (q (q (q (q (q (w 0x114c13083170465 0x32c22b83d70182 0x80c10781dc84f3 0x14dc13c826d0416) (w 0x11340da826f0572 0x3ec05741b58196 0x30430a852a81f7 0x113422b83d70682)) (q (w 0x32c13781b50a0e 0xf3c05f83908183 0x6ec16340bf8b02 0x3c20dac5b704da) (w 0xd1c19540f1870e 0x80e009814e83bb 0x8ca07dc0fb00b1 0x91c13085370ab2))) (q (q (w 0x115c1f980b908a6 0x8ce065844d04de 0x13fc265807901cd 0x9bc0da80c105da) (w 0x9bc22b83d701f6 0xb2a03cc0cb07e6 0x1e42bd80c1870a 0x91c13782b90a6e)) (q (w 0x32c22882330616 0xc6c19084c680f3 0x112418a844a8197 0xb6426040cb8196) (w 0x70413e40e7892a 0x9bc25540fb84ba 0x7060b7836a836b 0x12e318804b07e1)))) (q (q (q (w 0x7120e5c1870395 0x14320e2c353034a 0x49e18581c1024e 0x6607e801901fd) (w 0x8ce04f84d50c69 0xd441f581210aed 0x474239801f08be 0x7c05c81b48243)) (q (w 0x18fc08e84730242 0x8dc11c837c803f 0x6d61a8827e8243 0xe411bc0ff00b1) (w 0x7ac2c54247805a 0xc44088858a84f3 0x121c13c82010b8a 0x9e6137829a8403))) (q (q (w 0x143c02c42018402 0xcfc157810a8573 0xcbc1e58149049e 0x130c00f84490752) (w 0x101c13884930402 0x31c19783ca8217 0x9c424980a70216 0xa1a053c4a1080e)) (q (w 0x8540f9818304d6 0x19542e08061010e 0xf2c07b8149049e 0x7c2248487065e) (w 0x128420382710926 0x2b41f540a7814e 0x42a053c407014e 0x128405383a9016a))))) (q (q (q (q (w 0x1122053c26f080e 0x29c02c801f0a1e 0x81a053c27908e6 0xd7c21740b5841a) (w 0x29c13781228217 0x7ce04c845e814f 0x1124053854d0025 0x29c304829b003e)) (q (w 0x2e4239401f842e 0x28c05384ab0403 0x81c016801e840f 0x167a00fc21b080e) (w 0x13d4255420784e6 0x3fc22f8473014e 0x18c000420d880e 0x86e18080a2842b))) (q (q (w 0x12aa05cc0b9080d 0x6d630680a7036a 0x6d400f82730941 0x6d618885c4803f) (w 0x29c25580af07d5 0x101c00f84930072 0x109200fc20d085e 0x7c261847306a2)) (q (w 0x11cc05c820d085e 0x130a00fc0a70956 0x7c1ad40a78bf2 0x6e60dc81ce8173) (w 0x8820e7c2d50b0d 0x3b4234420d83fe 0x44c17a846e8443 0x3640f284730872)))) (q (q (q (w 0xd3c18383110616 0x47c231854506a2 0x64009426b88d2 0x132c19e814b04f3) (w 0x118c08e826b069a 0x47c2b8846d089a 0x1872135c54508d2 0x74406e812f0322)) (q (w 0x15ba0c8c0ff01fa 0xfd42f8846704e6 0xee405e819100b2 0x60c19e820b0292) (w 0x118c1a681bd0996 0x11a408f8571033a 0x9ac21a83d90a8a 0x3542cc846e8323))) (q (q (w 0x794239860b0872 0xc44185833301b2 0xabc13584350322 0xd442b882eb08da) (w 0x118c234811f06a6 0x11a408f82ed0a8a 0xd9c1b28348823f 0x15e42684191823e)) (q (w 0xe8407f84a700b2 0x7a40e883ff0596 0x71416541cd839a 0x75c24581870b36) (w 0x7341b384a5092e 0x151413681b50a0e 0x132c0de83650952 0x64408f836708fa)))))))) (q (q (q (q (q (q (q (w 0x129c116848a836b 0xa5418882c903ca 0x12940da85c7069a 0x12a424b81d70ae2) (w 0xd9c23e854506ca 0x129a0dac191023e 0x10e415781870516 0x122c2b882eb094a)) (q (w 0x12ac18880d903ca 0x6d413085c7069a 0x12a423e854506a6 0xd9c24b819106ca) (w 0xc40474187823e 0xe8424583ff016e 0x11f418880d903ca 0x15140c883650952))) (q (q (w 0x166a018c11f06ce 0x9cc00882950592 0x9842658507030e 0x644018834d0ae2) (w 0xd9c1b2847d0952 0x176a008c545023e 0xf62018c185054e 0x17c41dc408f8122)) (q (w 0x109c0288398823f 0xa0c1ec81a30122 0xfd4231850d050a 0x61e008827108ca) (w 0xe6c0c8c5bf04bd 0x171c047847303fe 0x9c41a7853d030e 0x44137846707ea)))) (q (q (q (w 0xf642138398830f 0xfd404782ed03ee 0x6d6008827108ca 0xd3c2144187830e) (w 0xcd41a641c586a2 0xc414481c50502 0x9bc138818708ca 0x136c1cd40318022)) (q (w 0x61c1a7803108e6 0x9bc138853f030a 0x93c0a540318022 0xc2c18183390256) (w 0xc40fd81ff08e6 0x9c40c2853f0556 0x61c008826f08ce 0x93c0b5809e8063))) (q (q (w 0x11ca095c01107ea 0x4ac19c830b041a 0x9bc23383510062 0x10d2018c1870022) (w 0x1a403883b90292 0x9bc23383f50062 0x6d429e40318022 0x93c08f40318062)) (q (w 0xc40da853d067e 0x9bc23383f507b2 0xfd404781870022 0xbb40fb83aa8063) (w 0x24413884950812 0xd841f68409015a 0x11dc2ee837e811f 0x1604003800b001a))))) (q (q (q (q (w 0xd34188818301f2 0xa0c0fb81eb03e2 0xc4047827105da 0x188c1c7408f8022) (w 0xbb40fb83d70b02 0x9c404783cf07ba 0x22a047c0110062 0xe9c06380210292)) (q (w 0xddc03083c9088e 0x47e04f85f109ba 0xc3c06381ed050d 0x47c1e483a70a1a) (w 0x31e24285f106ee 0x6a414482c70979 0xd3c12f82f3034a 0xc2c26181ff06a2))) (q (q (w 0xa04063411f860e 0x2b408f834d04d2 0xfa429e8491093e 0x9bc04784050afe) (w 0xc41b2801104e2 0xc615980528023 0x6ca029c0cd0281 0x1384240408f8012)) (q (w 0x33618084d8818f 0xd6a08fc01106b5 0x34005800706f6 0x13841a1847f0646) (w 0x9cc23d843d090e 0x4ae008816f02f6 0x2dc008827d08d1 0x75c05b801102b6)))) (q (q (q (w 0x50617681e903ce 0x50409d864903c9 0x5062b882ed0256 0x98409585110699) (w 0x4ae17685710282 0x56a0a0c479023d 0x5241de83dd0176 0x13e205dc33d0276)) (q (w 0xe4c229417b8592 0xa540bd84930532 0x15c423280bb0616 0xd6a05dc12b0022) (w 0x15c409580bb064a 0x16742d140bb8022 0x984093848b05da 0x15c400882950b8e))) (q (q (w 0x4ac05d817b0256 0x4ac1c540bb8ae2 0x94402740bb8176 0x49e06a80df0876) (w 0x4b40c4827106f1 0x40a096c27104de 0xbdc06a82890036 0x1c40ff81130252)) (q (w 0x9c41fd826f0912 0x122409384648037 0xaa413883fb04de 0x10ec00d84930522) (w 0xd141ab826f0312 0x4b42828421093a 0x64200dc27108a6 0x124c0ff83fb0132)))))) (q (q (q (q (q (w 0x9c413784890522 0x114c00d80df0552 0x14141a2849d0842 0x6e138812d06ae) (w 0x37c21d80710ad1 0xfec22980fd01aa 0x9bc2448493063e 0xe2c08f40d584e2)) (q (w 0x13241378489063e 0x124c06a82710922 0xc7c1bc40d584e2 0x141413784890926) (w 0x4413880d500b2 0x10ec0a483bc81ab 0x1082081c5950b06 0xb41ad850501fe))) (q (q (w 0x10ec0388327014a 0x40c05883bd0292 0x6c137848908ca 0xfec22980990716) (w 0x352058c01104e2 0xef206ac01b0616 0x122406a86550bda 0x114c04c801b04de)) (q (w 0x9c423280b107f6 0x2c614d835a8037 0xfec1ff82570809 0x4c12940d5879e) (w 0x49e27b852a8207 0x4a623c85530735 0x1132096c01104fd 0xf9a0bdc461027e)))) (q (q (q (w 0x16341eb41858122 0x14941ad4187879e 0x2b41f641898022 0x107405d419188ea) (w 0x6d618e801e8367 0x21a0e2c01f0b1d 0x6e2024c0890092 0x28c1b8402b8056)) (q (w 0x2260da835a810f 0x6d61ba82d7018d 0xd6a043c2e5010d 0x8c1ad41b98486) (w 0xffa011c0110536 0x33618083c1019a 0x6e20e6c31f003d 0x4405841b98022))) (q (q (w 0x7ae22184a88163 0x40c19d818102ed 0x2d419e41038662 0x22425240b58712) (w 0x1e613980788113 0x5de0f581db0c0d 0x2ba018c0310909 0x2ac1cc41ed805a)) (q (w 0x2ae05f83d907ea 0xafa05fc30b05fd 0x1c0da41f180f2 0x16e02d8206836b) (w 0x57a0b4c0b302d1 0xd4c07d415f86ce 0x8e27c802281f7 0x6d20aec01102b9))))) (q (q (q (q (w 0x24c1f0400b8016 0x100419183fc836b 0x22623c808883ef 0x14ac2e381c10189) (w 0x15c407281c18616 0x81e06c804281cb 0x2c2106c0a30aa9 0x502058c4f908f2)) (q (w 0x78c02141418382 0xa6c02d823f03de 0x67407f85710282 0x39407e80dd05da) (w 0x4d408c8009001a 0x74427c405b8382 0xbb407f857100b6 0xac165405b81ca))) (q (q (w 0x126405b820c8233 0x46401684f903ce 0x1cc180414185da 0x9fa0cec12d05ca) (w 0x2240ce852f016e 0x5040eb80dd0022 0x46402d806101fa 0x39407f81c105da)) (q (w 0x2c20cec22b0ae2 0x4640ce81e70482 0x39407f82ed0382 0x9bc058419d8ae2) (w 0x28c2fd40b183ce 0x16c03080b1016e 0x3fc01681c10232 0x2de2b880e505da)))) (q (q (q (w 0x187c039821b0045 0x22405b803b010e 0x50406e802d0162 0x16c03080fd0262) (w 0x70407f82ed0232 0x4ac008857101ca 0x3240124023833a 0x6040bf85e103f2)) (q (w 0xac175833305da 0xb2c17684e70006 0xcdc09580230292 0x352012c02305d6) (w 0x6a4017403b8212 0x100c1e783f30c66 0x9cc08483fb07fe 0x1022017c26f013a))) (q (q (w 0x171c1ff85410b2e 0xc041ff83cf04ce 0x1e413783af07fe 0x3ec16c818480b7) (w 0x1e41a6408786ae 0x9cc2ac849c8113 0x139c16540b18a6e 0x22205bc4ff05da)) (q (w 0xf9a044c0b10616 0xb642d0808704ce 0x9bc04480878a62 0x3fa044c27306e6) (w 0x190402c83dd03da 0x9cc044848b06e6 0x9cc05b808984de 0x32629b849c8163))))))) (q (q (q (q (q (q (w 0x2c604482730162 0x2c402c85370739 0xba044c2730112 0xbe02d80590072) (w 0xbf40c584170451 0x2c603c834d0306 0x4d2072c62704bd 0x39207dc51b0406)) (q (w 0xffc22b84a70132 0x466133866681cb 0x47c042851303ba 0x7ec139854901ca) (w 0xb24137822701f6 0x39604483050a6a 0xce276803309e5 0x122c24a80470779))) (q (q (w 0x1e4300834c808f 0x11c11040fb81ca 0x9cc0098059005e 0x14dc287802f84de) (w 0x11e07d82ff0616 0x27407e803300b1 0xaa417680f901b2 0x9bc139816d0616)) (q (w 0x3ec17f80470b6e 0xbb410380fe81b3 0x1242b140f981c6 0xb402180d50ada) (w 0x8940a680ff013a 0x38c058817d0b86 0xc2c06c80f90a86 0xbfc2db826f04e6)))) (q (q (q (w 0x154004800502da 0x3ec023856100ae 0xb4084404781ca 0x1400480428093) (w 0x1e42e385588013 0x8cc02d4047808e 0x35402480fe80ab 0x9bc139809d005e)) (q (w 0xbe02380790b8e 0x3c2023c17b0865 0x22413782a10a86 0xbe164802e8093) (w 0xea02bc2910031 0x3f401682a305d6 0x9cc14680ff013a 0x15c017826f0026))) (q (q (w 0xee017826f0026 0xd3418385590091 0xb9a024c0790b8e 0x102202bc4530a26) (w 0x43c1fa85270cb2 0x1184033844a80b7 0x10cc08c858c80cf 0x2140d480670636)) (q (w 0x47a033c549023e 0x19c1da83cd0636 0x14c02482910a92 0x9cc00880cd00ae) (w 0xec01785c700b6 0x54413780790112 0x22403c826f0b8e 0x33402a403b8022))))) (q (q (q (q (w 0xbec09a806104de 0x1e42e3814f069a 0x146c17d834c8093 0x1dc137801300f2) (w 0x20c040805080a7 0xac007804300ba 0x4d409c80ff09fe 0xb2c17d82f90136)) (q (w 0x1dc029828d069a 0x9cc01d80490026 0xbc0b7807904de 0x1522015c243001f) (w 0x13c087402f8596 0xb0400c805901b6 0x74093813b0292 0x11640dd8451001e))) (q (q (w 0xc2c0f885490522 0x77a01dc243005e 0x68c04880a900a2 0x1434087853b07ae) (w 0x9c414182850502 0xec15a824308a2 0x52c01285468087 0xc2c19d829104da)) (q (w 0x94107826c804b 0x6ec2a4803b0086 0x3c18581f1005e 0x90c2e3834b0486) (w 0x143201dc52d004b 0x73c02c404387f2 0x1174167845a8093 0x16340c981fc809f)))) (q (q (q (w 0xb402640518a72 0x156a026c2850506 0x43c049825d0b7e 0x14e13083cf07e6) (w 0x69c0c985cd0149 0x143415e86330356 0xf6c1ee83d7030e 0x98413883e307a2)) (q (w 0x143202ac26f003a 0x1194226806f00a2 0x294231846b0816 0x42402a8091015a) (w 0x9c400e804d00a6 0x124a026c26104de 0x97412481ff0386 0x14604880ad04b6))) (q (q (w 0xe5202ac2d907cd 0xc9c0bc83a301ee 0x14a02bc39f0646 0x184119405b84e2) (w 0x2ac14082850116 0xca02ec05b009a 0x13411b80ab04e2 0x4bc07e406780b6)) (q (w 0x17c00b807d00ba 0x13403380450012 0xa14134826f04e2 0x18cc1eb40098502) (w 0x118c28640178122 0x1361ed850c808b 0xe5a02ec4510a19 0x174048802106ee)))))) (q (q (q (q (w 0x9c41eb845307e6 0x70c1ad405d8012 0xddc02b84f30c8e 0xd2c008826104de) (w 0x15e00480210c66 0xa0c02b82ef0035 0x9c402980090346 0x3cc286405380ba)) (q (w 0x174029826104e2 0x114056804c80a7 0x14c05580210086 0x91c08440098012) (w 0x240b582ed0036 0xf72004c28300b6 0x160c00e402180aa 0x10e0b5801704de))) (q (q (w 0xb641e28537078d 0xf32022c3bd05ba 0x11408f83190b8e 0xf22022c2b5003a) (w 0xb4c02c83c7016e 0x73408f82e105b2 0x10c1de82b5008a 0x9bc00e800904e2)) (q (w 0x740e681b88087 0xb0c0d6404584de 0x6dc037806d0052 0x8cc084815504be) (w 0x2b4206824300a2 0xa624981ff07ba 0xa2026c4cd09f1 0x5c137801d04e2)))) (q (w 0x7d403a818e8053 0x159c056844501be 0x2dc14b82ad07ce 0x111a026c011009a) (w 0x1274261850f0ace 0xb641698059009a 0x9bc138802905c2 0xa60228043002e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(4,1843421),(5,126456924618863),(7,1990871),(8,129),(9,15033811097),(10,100063545024542),(11,253979),(12,15436529839),(13,16107970638),(14,1753174),(15,16241320050),(16,128656685785116),(17,136905372401847),(18,2039931),(20,1089994809244344351),(21,1761403),(23,1654907),(24,136904701403248),(25,927820691229900831),(29,1007736),(31,13892968587),(32,113811198886023),(34,16242188398),(35,136351656132665),(36,783693413291532353),(37,117659959230487),(39,131957099716666),(44,1425454),(61,136355684073591),(67,8634085146069748539423),(70,131957033476281),(71,113263389532307),(78,1835041),(83,73148867100368276086997039),(85,1179681),(87,53328394559502),(90,1121529362283692178),(91,132506923417775),(92,1089941486756053102),(93,136905372663886),(95,136905506963666),(96,129207449100488),(98,132505983983810),(99,1597546),(100,1094506666618634351),(101,136355683680375),(102,15033630753),(105,1747451634491129890),(107,14362787926),(115,1117021364273741935),(116,16175161551),(117,517962341498150943),(118,6510084143),(119,119304729845782),(122,7600842255080430157888),(129,41376947724905887105011521386450370712),(130,73450582433781526690152601),(133,73146432067095200283426848),(134,6510321728),(135,1007646),(136,1085491219483205826),(141,119309226336310),(143,8188248174),(144,123314123386405014953541657),(145,136355683942519),(146,8264573734020775796768),(148,8929278087243764334618),(149,136905372664015),(150,53332220182560),(158,38688024552121536008626193),(169,453131393819600686969402949658),(171,8560329705974532038743),(172,1007680),(174,4362469408),(175,302093037066712476841127903264),(176,12027736550504451858438),(179,436896998114123801),(180,38689980154718820208205849),(181,1245217),(182,16309051574),(187,594278926599015239825683587153),(196,1117010363520237598),(198,1044962121035997319),(200,136347495178271),(202,38690090871215908446724152),(203,16174932173),(204,1049465170840576134),(205,13893197999),(207,1008859095236861974),(215,131957100691567),(217,1121528812058198094),(218,123151745245211),(226,8928800659505586757679),(229,4058747614811778531342),(230,16241320023),(234,1040455772629491878),(242,1085484072456282306),(245,8855446079355061403737),(248,134156727894237),(249,133048557625371),(250,69822218379288219287560224),(251,126458199466014),(256,1089933788496273439),(258,53328394559510),(264,549504033108009025),(266,1012654900665982928595003195398),(270,8264573738418553749530),(271,63227824889878),(272,15032909871),(273,1040455772629557383),(282,1117015867252736089),(285,9150512885652569923662),(286,1080947480969617441),(287,1121515618656944322),(289,1982587),(291,5301854223),(293,14429044794),(294,4722803379867624931353),(299,508960089508675613),(300,1040432681274515591),(315,1008859097048809494),(316,126458871070873),(326,15705358563),(327,436896996301987869),(329,134154982924482),(330,16242229475),(331,16242262243),(332,1089997567486255182),(333,133056343752823),(334,1121523865061081240),(335,83569393803297),(338,554640663652155353976856240160),(342,1089999766509469807),(346,10201554968),(348,15503646766),(349,72539681625894416395173928),(350,50583038287903),(352,12214820918),(354,391848354101059609),(360,8855473063568490938479),(365,5772001338),(388,3187015),(393,114361424019510),(404,133606769811486),(418,131957100494959),(431,508942495779250208),(436,14351864145614343323654),(439,391845605321990169),(445,8634112134683976319087),(449,544971292731129894),(473,133055269232670),(477,684627416971264024),(489,9150621006130567921774),(519,16107135088),(524,4353949563736952135705),(529,9187527987483609186358),(533,53332220059677),(534,117655731068958),(536,100062068449334),(539,78617229123610),(542,1121529913046384852),(554,1008923972396064826),(572,16242262139),(588,16174932113),(590,131956832059503),(607,128658296397882),(613,121510599205058),(615,131956831797359),(617,4722659247634904252433),(618,32437740757014),(619,1116958684795641878),(625,38690090632493787752112145),(626,828762948495417479),(628,131948912320605),(629,391845606865502239),(631,136354878636151),(633,32437740757006),(634,644068077390487583),(635,1121515617918664857),(636,128658297176175),(638,9150548930944343949422),(640,1121523864993988761),(642,131955220668463),(644,80273610948672),(645,80273610948731),(647,15503646895),(650,15436046438),(651,117659958960158),(652,1117015867252219962),(654,9150593984536427307062),(655,127008626892953),(656,14315123807345938333762),(657,136353804116026),(658,136353804115998),(660,131955220668446),(661,136905506881720),(664,1053965471932342368),(665,116010826260627),(667,16309379303),(676,1917051),(677,131957099716638),(679,70376462598231),(680,128656685785118),(682,128658296397854),(683,15503745190),(684,16644972774),(686,113811735830663),(687,126450682781723),(691,63225878470682),(693,132506923622575),(696,16712081639),(702,8486326530506415587462),(703,131948911779867),(706,70376865292398),(709,136905372786896),(713,576514084523474976),(714,391843406298734618),(722,136903022993455),(725,128656685785152),(728,136905372598473),(729,134156727894198),(739,16712098012),(740,508960090113040416),(745,13825064987),(747,316945899096179481974566813727),(751,15033147450),(754,16309297365),(757,6510280734),(758,391848903789723673),(765,1974302),(766,70376663965806),(767,53331817357341),(770,576527830432489551),(774,1974353),(776,1117025211021385895),(780,9150666051479267631279),(781,1012654900665982928595003260938),(784,74961665921322410888658975),(786,136905507012792),(790,1433639),(791,136905641304249),(793,483355),(795,117657945194519),(798,576527830432407599),(806,78619041071135),(807,101167352037491),(808,833228057832972320),(811,16175079569),(813,6510321694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x16422d80b708b9 0x114c17082d905a6 0xa613880450052 0x10e00880b701e9) (w 0x4a4021860508e1 0x90c0e6802908ca 0x44137801d04e2 0x72c28a4029802e)) (q (w 0x91c1658537034a 0x171c29b83d28087 0x9bc00e80090086 0x32400d80290022) (w 0x13ca021c02904e2 0x7429183190322 0x1524008803906b6 0x3f406f84fc808b))) (q (q (w 0x9bc2e3804500b2 0x152400d80110012 0x9c402183450052 0xa3421e83d28037) (w 0x15242f283450036 0x4413782710086 0x2ac019401b8052 0xcc30880588067)) (q (w 0x1564088855702da 0x171c2f282ed0cae 0x2413880290036 0xa62e385248037) (w 0x9c429480b70aa1 0xa41d940338036 0xa4087811e8053 0x2613780090036)))) (q (q (q (w 0x24170803307dd 0x26138801b07f6 0x13ba00dc1cd0039 0x16c2014c07b001e) (w 0x10fa019c18303ca 0x2413a4043843a 0x1363088100808b 0x882028c09904bd)) (q (w 0x1574284405384e2 0x154029805880ab 0x1562ae801280a7 0x10142bf85ed0791) (w 0x16e012811e80af 0x7202ec2b30319 0x15402b405f86de 0x74001800500a6))) (q (q (w 0x40a033c27100ba 0x23413882590082 0x9cc0c682b7000e 0xcf2020c0e100ba) (w 0x88c070813305f6 0x1402986510082 0x3342ae80590006 0x9c4139806700aa)) (q (w 0x7342ae80488083 0x14c0128041003a 0x15c1398003000a 0xc002805300aa) (w 0x9c402e8273003a 0x4ac19b82e88083 0x134c1c640498046 0x44152827f0462))))) (q (q (q (q (w 0x14c02481e903ae 0x16400e8003000a 0x9cc02a80cd0aba 0x18f41e2400384e2) (w 0x1292002c01d0462 0xc3414d80050c7a 0x94008822b067a 0x1294191863c800b)) (q (w 0x4ec002827f004a 0x16406681e50006 0x9cc00e855d00aa 0x44003804903ae) (w 0x1002001c2710082 0xc8c1e2845900be 0x9cc02a805b003a 0xc26782710082))) (q (q (w 0x332001c55d0082 0xe138800300aa 0x51c15a84e50025 0x1522002c03b0276) (w 0xd2c22b400781d2 0xac40c685148083 0xec003840f055e 0x1040ca801c800f)) (q (w 0x1c138800f000a 0x44121803b02b2 0x66c2be400586aa 0x4542a48291000a) (w 0xb24002850b005e 0xad2003c2430a92 0xd5c009802f82d2 0x9c4020810f06aa)))) (q (q (q (w 0xfc121800f003a 0xba003c011000e 0xd5c008850b00e6 0xbe00e804106aa) (w 0x1401781b10595 0x43c121800f000e 0x35a002c54904e2 0x7c08e8327001e)) (q (w 0xb5405c40078642 0x90c0e2402f885e 0x12613884928083 0x47a029c1c5085d) (w 0x30c0854055803e 0xba02bc473028e 0x44029402f8022 0x7c24c80a680a7))) (q (q (w 0x7e1218011085e 0x7c24982e100a9 0x131a00fc243085e 0xf2c0178057004a) (w 0x15e06184e2805f 0x131c2c581e30365 0x121c16f84b900ae 0x11cc1e58011085e)) (q (w 0xbc261801f0752 0x4f4224402f8926 0x124c0178055000a 0xea41e580c30022) (w 0x7e2178473003e 0x7c0088041085d 0x90c0298048803f 0x7e00f84ab005f)))))) (q (q (q (q (q (w 0x7e00f802f0025 0xbe01680a1080d 0x12e2020c24300a9 0xb4c16e84c30ad6) (w 0x12600f8493055a 0x14e07f81d30599 0x7cc00f802f01fd 0x12413884ab0402)) (q (w 0x48200fc4070082 0x143c20d402f842a 0x126007801e8083 0x156109820b0605) (w 0x15e13182650a41 0x27202dc29f0781 0xa3c21a405d8012 0x11a4008859280bf))) (q (q (w 0x524295406780ba 0x8bc11884750772 0x11a423380670456 0x11a402f8009001e) (w 0x119c1ec83f50012 0x16c1dc400f801e 0x19e326810080bf 0xa5a03ac291003d)) (q (w 0x4413d407985e2 0x1f6185801e80f7 0x9f2040c0110659 0x45400f40838022) (w 0x226008815a810b 0x1612045c2f10529 0x189400f408d8022 0x24e295801e8123)))) (q (q (q (w 0x175a04dc329003d 0xbc409140a58022 0x2a6178829a814f 0x7a055c105003d) (w 0xbc414c40ad8b66 0x2e600881528163 0x32a061c01103e9 0x5b400f40c985e2)) (q (w 0x356008854e8197 0x93205fc0bf003d 0x442fe40d98022 0x36e0f8801e8023) (w 0x2d2071c2f10485 0xbc423c40b585e2 0x6e178801a81cb 0x7a074c5c7003d))) (q (q (w 0x3c00f405580aa 0x7e18e811e801f 0x47a078c2670959 0xc8408f40f389f2) (w 0x3de0eb808281eb 0x3e622982d908b5 0x111a07dc007023d 0x1ea081c445059e)) (q (w 0x177c03d410584c2 0x99c03d410988ae 0x10fc05e822b0217 0xf5412283b50482) (w 0x32408d8010817b 0x46c06a4011817a 0x20a008c01101ae 0xb7408f40bd84c2))))) (q (q (q (q (w 0x8613380208223 0xbac0df83310175 0x2c08f411589f2 0x2e265800d0062) (w 0xf5c22b828f07e5 0x422006c11d01ae 0x159a018c46108aa 0x38c07d41098c66)) (q (w 0x3ec16484be81f7 0xa4c05d41198116 0x1564164811505da 0x31e16b82dd018e) (w 0x22c063855f0acd 0x1132063c0fb0232 0x17408480470112 0x31e08e80c70ae2))) (q (q (w 0x2ea040c13f0101 0x9406580c50222 0x3c4041402581d2 0x20a062c1d707da) (w 0x1c0628081021a 0x75c17582af00ba 0x20423440c585da 0xbac15780c5095a)) (q (w 0xabc04040c5800e 0x1c01d815905d6 0xb2c04781168077 0x9b40df828d00aa) (w 0x2c0de80bb015a 0x15c4074807d05da 0x474171803b018a 0x1162005c0c7000e)))) (q (q (q (w 0x222012c571004a 0x962268025008e 0xbb40eb805d0179 0x2e0058307069a) (w 0x35c00581b50085 0x17406380250092 0x1e004811d000e 0xa3410480ef017d)) (q (w 0x8fc24d80690066 0xf14200847f032e 0x13e423f819709ee 0x6bc25a82d90176) (w 0x960eb812c8017 0xfa2019c2d308b9 0x884020403b85a6 0x10e26b84748083))) (q (q (w 0xd2c0b2816300a1 0xb22023c44f07ee 0x25c05040518116 0x18c30d4055806a) (w 0x12413a4063808e 0x14e03a80528103 0x1d603081370095 0x24c14681a10181)) (q (w 0x1f407480db0122 0x23e0cd82ca8113 0x26422c4091816e 0x6bc08f40938802) (w 0x13a411e807a815b 0x60238000817b 0x48205fc04706d1 0x11c02b40c1808e))))))) (q (q (q (q (q (q (w 0xbe023802e80af 0x21a023c0490155 0x2a408f4049837e 0x2ae2ca8102810f) (w 0x101200fc0e3003d 0x1014059809f0afe 0x31616f80588167 0x1002063c15d07e9)) (q (w 0x47c18e80150a1e 0x1014294810700b2 0xac06383f50102 0x562fd827304de) (w 0x13e2019c03305b5 0x3dc2c540c780a2 0x9cc1378081018e 0xb42798032818f))) (q (q (w 0x31c282805901fe 0x31e00a8273042e 0x169402c80b70041 0x99c01d83dc8043) (w 0x8613980c70042 0xb8425480b700b1 0xee298848b05a6 0x8613782730042)) (q (w 0xee13782730075 0x3b4170842b07b9 0x16400982e10476 0x32e287849c818f) (w 0x119406584f50099 0x54010803b018e 0x402026c27304de 0x12402880df086e)))) (q (q (q (w 0xec0638081009a 0x9cc13780150042 0x16aa024c0150132 0xe0a026c471016e) (w 0x44c02680cb8c5a 0x20401080c705a6 0x13601d827304de 0x36e22380b70889)) (q (w 0x13407380b70989 0x12416982d901b6 0x9bc010803b018e 0x32c232404d84e6) (w 0x13421d8113092a 0x9cc04080c70092 0x8601d802104de 0x2dc07c403b8496))) (q (q (w 0xec17080590066 0x860108273042e 0x10ea019c02b023d 0x20405883210a1e) (w 0xac08f826f04e6 0x18405c403b8042 0xc8421d80ed0093 0x8422985d3023e)) (q (w 0x9cc24580810056 0x27c01d805904de 0xee13980150ba6 0xca026c095017d) (w 0x162c1f240338042 0x20418a831d07da 0x99c05e826f04e6 0x75c019807f00f6))))) (q (q (q (q (w 0x2c601d85c9025a 0x71c04182550141 0xbc04f40a183b6 0x24c0418265005f) (w 0x16408080df0822 0xb401c8035006e 0xb618e81db0142 0x7241328035005d)) (q (w 0xbc04b804c805f 0x8e402b830902c2 0xdc03280a2805f 0xec019831d005e) (w 0x9cc04080150042 0xf44058821704de 0x27a017c08304ce 0x764060805500c6))) (q (q (w 0x5401d80b1005e 0x401b80a2806b 0xd404b809500c6 0xbc0ec80c1002a) (w 0x1052000c0b10076 0x420984110b16 0x2c4016802f03ae 0xc7401d8021002a)) (q (w 0x9cc0408033062a 0x108c14e400184de 0xb412b83d4805b 0x32418e807f0076) (w 0xcc19080010022 0x613782730102 0x204016c0df0c9d 0xf8a017c26f04e6)))) (q (q (q (w 0xbc02c8039015e 0xc74257803b002a 0x401983210882 0xd613782730102) (w 0x5cc1af85710575 0x5d40b880d1019e 0x12bc18a84b30082 0xcc1908441063a)) (q (w 0x9bc13980810002 0x12bc15c80350276 0xcc1908441063a 0x9bc13980810002) (w 0x4c0a4802e8003 0x95c1d6402f84de 0x401d85710792 0x7c1e2402f805e))) (q (q (w 0x8a429980b4803f 0x139428082450332 0x7c00980770292 0x9bc1398081005e) (w 0x47a00fc0010042 0x7c010802b0052 0x1dc06180408053 0xa6014826f0026)) (q (w 0x7c014808d0799 0x8413782730102 0xc8421840018002 0x20c13782730102) (w 0xc4a00fc0010066 0x7c0ed81d70002 0x9cc04080f50076 0x6010802b04de)))))) (q (q (q (q (q (w 0xc7425280df00cd 0x5401080f5087e 0x413980810056 0xac010811f04de) (w 0x56137800108ae 0x115c00a812500b1 0x27413780010076 0xf407f400184de)) (q (w 0xe3406a82d500b2 0x41df81e102ee 0xf0200ac2e30782 0x99c1d6401f8106) (w 0x541e0801f0043 0x17c000823500fa 0xed43178022802b 0x8d400a81eb000e))) (q (q (w 0xaf41d740078002 0x26410c809e802b 0x9841df83af002a 0x1c1a6805f076e) (w 0x8c400e40078002 0x7200ac001000e 0xdbc22b401f8002 0x4003849707fe)) (q (w 0x125a003c0cd002a 0xffc22b800106de 0x1e0048006802b 0x362011c10b07bd) (w 0x1c10f40298c1a 0x7fc2ff83ce8057 0x401580690c6e 0x10641ff402f803e)))) (q (q (q (w 0x7c00080a7005e 0xc64021402f800e 0x1408f801f00d2 0x62200fc02f0102) (w 0x204002801f0002 0x94176401f805e 0x1a410283ec804b 0xbe00084a30812)) (q (w 0x400e82c507e9 0x101403480b28067 0x57c000801d0052 0x1c1ab814706b2) (w 0x5400f802f0066 0x342194015819a 0x3426a865a801b 0x1c025807b0002))) (q (q (w 0x115a006c001002a 0x35c21f806b04ee 0x33400a800d0002 0x8141d6400d8012) (w 0x17fc1d64015801a 0x341df81ff076e 0xf0c069401f8002 0x3141e240298762)) (q (w 0x9c1dd80e101ba 0x21408f8029017e 0x5140a18075026a 0xf3418c83b10276) (w 0x1bc036804b00c2 0x400683bf075e 0x57c01283c8804f 0xc64003801f004e))))) (q (q (q (q (w 0x341dc83bf079a 0x54000804b000a 0x41e0805b04ea 0x2400683af0772) (w 0x560008274801b 0x2424b80070045 0x1ec0cf401f8002 0x3400380e904c2)) (q (w 0xaa00fc01f00d2 0x8e000801d00d2 0x7e0118009003d 0xfc2011c0010089) (w 0x65c0d9402582ce 0x3402c82d5080a 0x6fc1a1811f07f2 0x152a013c001085a))) (q (q (w 0x74c0e8858b0596 0x3401380df0202 0x42168343023e 0x9c41ff81ff004a) (w 0x7c00083fd0046 0x9e0008086804b 0xd0c01382c90aa9 0x9600f80250116)) (q (w 0x34003810501d1 0x8c012827107fe 0x1ea006c16b003e 0x17c1e080070042) (w 0x47a003c009001a 0x3607180010036 0x1464327813b02bd 0x11741ac83570002)))) (q (q (q (w 0x4c06f80410122 0x1e40ea401b800e 0x4c06f801b003f 0x3ac219401b800e) (w 0x6c00080d70a32 0x7a00dc00d002a 0xb2a010c0df0122 0x8e06f810103a6)) (q (w 0x8401180790c31 0x1472010c0070026 0x72012c01d09d6 0x17fc1ea402981d6) (w 0x74012802903fe 0x5400d80210002 0x8600080248037 0x7c00380230025))) (q (q (w 0x7e003801301be 0x1c422b8021043d 0x7c0008497087e 0xb200dc0150036) (w 0x5200fc0070292 0x860038013011e 0x4600880bb0205 0x6c010812b009d)) (q (w 0x1c4077800d002a 0x35c0df80210022 0x3400a801b003e 0x4600080070026) (w 0x406b84eb0205 0xacc0ab812a8047 0x1e40088023004b 0x6c00f80d70042)))))))) (q (q (q (q (w 0x3400380130002 0x196c03d4011802a 0xffc00083fd045e 0x6e00884090022) (w 0x8403c80250a95 0x5400883fd0036 0x3604e800d0002 0x2a4079401180a2)) (q (w 0x440728001001a 0x440728026802b 0x2c2ac401b801a 0x39400680a9023e) (w 0x13da005c0010022 0x12042ac812b032e 0x1c005801b05ae 0x2b400a8011001a))) (q (q (w 0x34054801101ca 0x292005c0090002 0x10fc21983d504ce 0x143c00e832706b2) (w 0x3600380130002 0x1882008c51f000d 0x44005800f0002 0x162c0e880fe802b)) (q (w 0x5402980ab0037 0x4c0068011023e 0x204000801d000e 0xc2006c0170016) (w 0x12404f40118002 0x222008c011002e 0x4400381490016 0x5613c80068023)))) (q (q (q (w 0x4c00680110031 0x36005800f000e 0x3400285950581 0x204000801d002e) (w 0xfc16840058016 0x3740038073001b 0x214006400f81fa 0x3f406e800b026a)) (q (w 0x2141bd400d801e 0x244146803f008e 0x360058007001a 0x17aa002c05d0009) (w 0x741ff8409045e 0x842007c0050002 0x6c04d850f0a2e 0x20400380130002))) (q (w 0x1408783ff07ea 0x47a008c00b001e 0x7dc0a48003001a 0x1c00980810002) (w 0x43c00880150016 0x4800f000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h45 h79 h84 h86 h94 h95 h109 h119 h123 h125 h126 h128 h136
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u88 := (R u94 (R u86 (R u82 Z1113 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u118 := (R u94 (R u86 (R u82 Z1120 82) 86) 94)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u94 (R u86 Z1535 86) 94) 126)
  have u96 := (R u126 (R u94 (R u86 Z1541 86) 94) 126)
  have u78 := (R u126 (R u94 (R u86 Z1546 86) 94) 126)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u45 Z2077 45),(R Z3975 u79 79),(R (R u1 Z18 1) u2 2)⟩,⟨Z603,(R u111 Z2462 111),Z4094,Z603⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z2960 u123 123) u125 125),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R u98 Z1739 98),Z3670,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z185,(R (R Z2196 u47 47) u171 171),Z4022,Z185⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z2623,Z4121,(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨Z1351,(R u63 Z3031 63),Z1351,Z1351⟩,⟨(R u98 Z1839 98),Z3909,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z345,Z2255,Z4042,Z345⟩,⟨Z793,Z2700,Z4160,Z793⟩,⟨Z1404,(R u63 Z3135 63),Z1404,Z1404⟩,⟨Z1961,Z3931,Z1961,Z1961⟩⟩,⟨⟨Z512,Z2329,(R Z4063 u93 93),Z512⟩,⟨Z963,(R u63 Z2826 63),Z963,Z963⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u63 Z3271 63),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨Z2031,(R Z3952 u78 78),Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z2145 98),(R Z3979 u79 79),(R u65 Z28 65)⟩,⟨Z615,Z2488,Z4103,Z615⟩,⟨Z1192,(R Z2991 u62 62),Z1192,Z1192⟩,⟨Z1770,Z3847,Z1770,Z1770⟩⟩,⟨⟨(R u1 Z206 1),(R Z2220 u123 123),Z4028,(R u1 Z206 1)⟩,⟨Z778,(R (R Z2642 u119 119) u123 123),Z4137,Z778⟩,⟨(R (R Z1367 u31 31) u155 155),Z3071,(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩,⟨(R u45 Z1866 45),Z3915,(R u45 Z1866 45),(R u45 Z1866 45)⟩⟩,⟨⟨Z384,Z2262,Z4047,Z384⟩,⟨(R (R (R Z826 u78 78) u79 79) u96 96),(R (R (R (R Z2748 u85 85) u118 118) u119 119) u125 125),(R (R (R Z826 u78 78) u79 79) u96 96),(R (R (R Z826 u78 78) u79 79) u96 96)⟩,⟨Z1430,(R u63 Z3139 63),Z1430,Z1430⟩,⟨(R (R Z1983 u47 47) u167 167),Z3936,(R (R Z1983 u47 47) u167 167),(R (R Z1983 u47 47) u167 167)⟩⟩,⟨⟨Z519,(R u126 Z2367 126),(R Z4070 u96 96),Z519⟩,⟨Z1037,(R (R (R Z2906 u118 118) u119 119) u128 128),Z1037,Z1037⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3317,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2047,(R Z3957 u78 78),Z2047,Z2047⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z2157 98),Z4005,(R u65 Z115 65)⟩,⟨(R u45 Z622 45),Z2525,Z4110,(R u45 Z622 45)⟩,⟨Z1247,(R u126 Z3003 126),Z1247,Z1247⟩,⟨Z1795,(R Z3897 u79 79),Z1795,Z1795⟩⟩,⟨⟨Z309,Z2230,Z4032,Z309⟩,⟨Z783,Z2652,Z4145,Z783⟩,⟨Z1381,Z3111,Z1381,Z1381⟩,⟨Z1894,Z3920,Z1894,Z1894⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z2269,(R Z4052 u93 93),(R (R Z405 u70 70) u88 88)⟩,⟨(R u18 Z898 18),(R u63 Z2811 63),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u157 157),(R u63 Z3233 63),(R (R (R Z1469 u30 30) u31 31) u157 157),(R (R (R Z1469 u30 30) u31 31) u157 157)⟩,⟨(R u111 Z1993 111),(R Z3941 u78 78),(R u111 Z1993 111),(R u111 Z1993 111)⟩⟩,⟨⟨Z531,(R u127 (R u111 Z2416 111) 127),(R Z4075 u96 96),Z531⟩,⟨Z1136,Z2912,Z1136,Z1136⟩,⟨(R u34 Z1721 34),Z3488,(R u34 Z1721 34),(R u34 Z1721 34)⟩,⟨Z2054,(R Z3964 u79 79),Z2054,Z2054⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2174,(R Z4018 u93 93),(R u65 Z126 65)⟩,⟨(R u45 Z634 45),(R u34 (R u18 Z2551 18) 34),Z4116,(R u45 Z634 45)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u93 93),(R u63 Z3024 63),(R (R (R Z1286 u81 81) u90 90) u93 93),(R (R (R Z1286 u81 81) u90 90) u93 93)⟩,⟨(R u98 Z1828 98),(R Z3903 u96 96),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z320,Z2241,Z4037,Z320⟩,⟨Z787,Z2690,Z4155,Z787⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3118 u123 123) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1932 98),(R Z3925 u96 96),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R u45 Z2297 45) u47 47) u173 173),(R Z4059 u93 93),(R u65 Z447 65)⟩,⟨Z934,(R u63 Z2820 63),Z934,Z934⟩,⟨(R (R (R Z1628 u30 30) u31 31) u160 160),(R u63 Z3241 63),(R (R (R Z1628 u30 30) u31 31) u160 160),(R (R (R Z1628 u30 30) u31 31) u160 160)⟩,⟨Z2013,(R (R Z3946 u78 78) u96 96),Z2013,Z2013⟩⟩,⟨⟨Z554,(R (R Z2456 u47 47) u176 176),Z4081,Z554⟩,⟨(R (R Z1153 u31 31) u151 151),Z2946,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R u98 Z1730 98),Z3637,(R u98 Z1730 98),(R u98 Z1730 98)⟩,⟨Z2059,(R Z3968 u79 79),Z2059,Z2059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2093,(R Z3976 u79 79),(R u65 Z24 65)⟩,⟨Z605,(R u111 Z2463 111),Z4095,Z605⟩,⟨(R (R (R Z1181 u85 85) u95 95) u119 119),(R (R Z2961 u123 123) u125 125),(R (R (R Z1181 u85 85) u95 95) u119 119),(R (R (R Z1181 u85 85) u95 95) u119 119)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3756,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z2198,Z4023,(R (R Z190 u66 66) u84 84)⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),Z2624,Z4122,(R (R (R Z749 u31 31) u47 47) u143 143)⟩,⟨Z1356,(R u63 Z3035 63),Z1356,Z1356⟩,⟨(R u98 Z1841 98),Z3912,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R Z348 u79 79),Z2257,Z4044,(R Z348 u79 79)⟩,⟨Z796,Z2716,Z4162,Z796⟩,⟨Z1407,(R u63 (R u45 Z3136 45) 63),Z1407,Z1407⟩,⟨Z1974,Z3932,Z1974,Z1974⟩⟩,⟨⟨Z513,(R u45 Z2330 45),(R Z4066 u96 96),Z513⟩,⟨(R (R Z964 u81 81) u84 84),Z2859,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u63 Z3272 63),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z2040,(R Z3953 u78 78),Z2040,Z2040⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z2148 98),(R Z3987 u96 96),(R u65 Z30 65)⟩,⟨Z616,Z2499,Z4105,Z616⟩,⟨Z1202,(R u126 Z2992 126),Z1202,Z1202⟩,⟨Z1780,Z3866,Z1780,Z1780⟩⟩,⟨⟨(R u65 Z233 65),Z2223,Z4029,(R u65 Z233 65)⟩,⟨Z779,(R (R Z2645 u119 119) u123 123),Z4138,Z779⟩,⟨Z1369,(R Z3092 u188 188),Z1369,Z1369⟩,⟨(R u45 Z1867 45),Z3916,(R u45 Z1867 45),(R u45 Z1867 45)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z2265,Z4048,(R (R Z400 u70 70) u88 88)⟩,⟨(R (R (R Z827 u78 78) u79 79) u96 96),(R (R (R (R Z2750 u85 85) u118 118) u119 119) u125 125),(R (R (R Z827 u78 78) u79 79) u96 96),(R (R (R Z827 u78 78) u79 79) u96 96)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R u63 (R u45 Z3140 45) 63),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z1984 u47 47) u167 167),Z3937,(R (R Z1984 u47 47) u167 167),(R (R Z1984 u47 47) u167 167)⟩⟩,⟨⟨Z522,(R u126 Z2369 126),(R Z4071 u96 96),Z522⟩,⟨Z1038,(R (R (R (R Z2907 u88 88) u118 118) u119 119) u128 128),Z1038,Z1038⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3318,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2051,(R Z3958 u78 78),Z2051,Z2051⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z2160 98),Z4009,(R u65 Z116 65)⟩,⟨(R u45 Z628 45),(R (R Z2537 u81 81) u114 114),Z4111,(R u45 Z628 45)⟩,⟨Z1248,(R (R Z3015 u90 90) u114 114),Z1248,Z1248⟩,⟨Z1799,Z3900,Z1799,Z1799⟩⟩,⟨⟨Z310,Z2231,(R Z4034 u93 93),Z310⟩,⟨Z784,Z2678,Z4149,Z784⟩,⟨(R (R Z1389 u95 95) u123 123),Z3112,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z1900 u109 109),Z3922,(R Z1900 u109 109),(R Z1900 u109 109)⟩⟩,⟨⟨(R u65 Z434 65),Z2271,(R Z4053 u93 93),(R u65 Z434 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u63 Z2814 63),(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u157 157),(R u63 Z3234 63),(R (R (R Z1470 u30 30) u31 31) u157 157),(R (R (R Z1470 u30 30) u31 31) u157 157)⟩,⟨(R u111 Z1999 111),(R Z3943 u78 78),(R u111 Z1999 111),(R u111 Z1999 111)⟩⟩,⟨⟨Z541,(R u127 (R u111 Z2425 111) 127),(R Z4076 u96 96),Z541⟩,⟨Z1139,(R Z2933 u185 185),Z1139,Z1139⟩,⟨(R u34 Z1724 34),Z3496,(R u34 Z1724 34),(R u34 Z1724 34)⟩,⟨Z2055,(R (R Z3965 u79 79) u93 93),Z2055,Z2055⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2180,(R Z4019 u96 96),(R u65 Z127 65)⟩,⟨(R (R (R (R Z667 u78 78) u79 79) u93 93) u109 109),(R u34 (R u18 Z2561 18) 34),Z4118,(R (R (R (R Z667 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u18 Z1297 18),(R u63 Z3025 63),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u98 Z1836 98),Z3905,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z329,Z2242,Z4038,Z329⟩,⟨Z789,(R (R Z2696 u84 84) u114 114),Z4156,Z789⟩,⟨Z1394,(R (R Z3119 u123 123) u128 128),Z1394,Z1394⟩,⟨(R u98 Z1936 98),Z3927,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R u45 Z2299 45) u47 47) u173 173),(R Z4060 u93 93),(R u65 Z452 65)⟩,⟨Z935,(R u63 Z2821 63),Z935,Z935⟩,⟨(R (R (R Z1629 u30 30) u31 31) u160 160),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R (R (R Z1629 u30 30) u31 31) u160 160),(R (R (R Z1629 u30 30) u31 31) u160 160)⟩,⟨Z2019,(R Z3948 u78 78),Z2019,Z2019⟩⟩,⟨⟨Z558,(R (R Z2458 u47 47) u176 176),Z4082,Z558⟩,⟨(R (R Z1154 u31 31) u151 151),Z2947,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨(R u98 Z1732 98),Z3639,(R u98 Z1732 98),(R u98 Z1732 98)⟩,⟨Z2064,(R Z3969 u79 79),Z2064,Z2064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2112 u109 109),(R Z3977 u79 79),(R u65 Z25 65)⟩,⟨Z613,(R u111 Z2465 111),Z4096,Z613⟩,⟨Z1190,(R (R Z2964 u123 123) u125 125),Z1190,Z1190⟩,⟨Z1746,Z3773,Z1746,Z1746⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u111 Z2201 111),Z4025,(R (R Z191 u66 66) u84 84)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z2630,Z4135,(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨(R (R Z1363 u31 31) u155 155),(R u63 Z3036 63),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨Z1852,Z3913,Z1852,Z1852⟩⟩,⟨⟨(R Z350 u79 79),Z2259,Z4045,(R Z350 u79 79)⟩,⟨Z797,(R Z2726 u181 181),Z4163,Z797⟩,⟨Z1412,(R u63 Z3137 63),Z1412,Z1412⟩,⟨(R (R Z1979 u47 47) u167 167),Z3934,(R (R Z1979 u47 47) u167 167),(R (R Z1979 u47 47) u167 167)⟩⟩,⟨⟨Z517,(R u45 Z2331 45),(R Z4067 u96 96),Z517⟩,⟨(R (R Z966 u81 81) u84 84),Z2869,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u63 Z3273 63),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨Z2043,(R Z3955 u78 78),Z2043,Z2043⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z2151 98),Z3993,(R u65 Z32 65)⟩,⟨Z617,Z2511,Z4108,Z617⟩,⟨Z1235,Z2994,Z1235,Z1235⟩,⟨Z1791,Z3895,Z1791,Z1791⟩⟩,⟨⟨Z300,Z2226,Z4030,Z300⟩,⟨Z780,(R (R Z2646 u119 119) u123 123),Z4139,Z780⟩,⟨Z1370,(R Z3093 u188 188),Z1370,Z1370⟩,⟨Z1875,(R Z3918 u78 78),Z1875,Z1875⟩⟩,⟨⟨(R Z401 u70 70),Z2266,(R (R Z4050 u93 93) u96 96),(R Z401 u70 70)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2752 u85 85) u119 119) u125 125),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R u126 (R (R Z3224 u118 118) u125 125) 126) u128 128),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u111 Z1986 111),Z3938,(R u111 Z1986 111),(R u111 Z1986 111)⟩⟩,⟨⟨Z525,(R (R Z2377 u78 78) u109 109),(R Z4073 u96 96),Z525⟩,⟨Z1129,(R (R (R (R Z2909 u88 88) u118 118) u119 119) u128 128),Z1129,Z1129⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3327,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2052,(R Z3959 u78 78),Z2052,Z2052⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z2163 98),Z4013,(R u65 Z117 65)⟩,⟨(R u45 Z631 45),(R (R Z2538 u81 81) u114 114),Z4112,(R u45 Z631 45)⟩,⟨Z1277,(R u63 Z3019 63),Z1277,Z1277⟩,⟨(R u98 Z1826 98),Z3901,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z315,Z2233,(R Z4035 u96 96),Z315⟩,⟨Z785,Z2679,Z4153,Z785⟩,⟨(R (R Z1390 u95 95) u123 123),Z3113,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1905,Z3923,Z1905,Z1905⟩⟩,⟨⟨(R u65 Z440 65),(R u45 Z2285 45),(R Z4054 u93 93),(R u65 Z440 65)⟩,⟨Z917,(R u63 Z2815 63),Z917,Z917⟩,⟨(R (R (R Z1471 u30 30) u31 31) u157 157),(R u63 Z3237 63),(R (R (R Z1471 u30 30) u31 31) u157 157),(R (R (R Z1471 u30 30) u31 31) u157 157)⟩,⟨(R u111 Z2002 111),(R Z3944 u78 78),(R u111 Z2002 111),(R u111 Z2002 111)⟩⟩,⟨⟨Z546,(R u111 (R (R Z2430 u79 79) u109 109) 111),(R Z4077 u96 96),Z546⟩,⟨Z1145,(R Z2934 u185 185),Z1145,Z1145⟩,⟨(R u34 Z1726 34),Z3613,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2056,(R (R Z3966 u79 79) u96 96),Z2056,Z2056⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2191 u47 47) u171 171),Z4020,(R u65 Z128 65)⟩,⟨(R (R (R (R Z668 u78 78) u79 79) u93 93) u109 109),(R Z2615 u179 179),Z4119,(R (R (R (R Z668 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1341,(R u63 Z3029 63),Z1341,Z1341⟩,⟨(R u98 Z1837 98),Z3906,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z336,Z2250,Z4039,Z336⟩,⟨Z790,(R (R Z2697 u84 84) u114 114),Z4158,Z790⟩,⟨Z1400,(R (R Z3120 u123 123) u128 128),Z1400,Z1400⟩,⟨(R u98 Z1942 98),Z3928,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z455,(R (R (R u45 Z2300 45) u47 47) u173 173),(R Z4061 u93 93),Z455⟩,⟨Z960,(R u63 Z2823 63),Z960,Z960⟩,⟨(R (R (R Z1630 u30 30) u31 31) u160 160),(R u63 Z3269 63),(R (R (R Z1630 u30 30) u31 31) u160 160),(R (R (R Z1630 u30 30) u31 31) u160 160)⟩,⟨Z2020,(R Z3949 u78 78),Z2020,Z2020⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z2459 u47 47) u176 176),Z4086,(R Z564 u79 79)⟩,⟨(R (R (R (R Z1177 u85 85) u88 88) u95 95) u119 119),Z2948,(R (R (R (R Z1177 u85 85) u88 88) u95 95) u119 119),(R (R (R (R Z1177 u85 85) u88 88) u95 95) u119 119)⟩,⟨(R u98 Z1735 98),Z3641,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u45 Z2065 45),(R Z3970 u79 79),(R u45 Z2065 45),(R u45 Z2065 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2115 u109 109),(R Z3978 u79 79),(R u65 Z27 65)⟩,⟨Z614,(R Z2487 u128 128),Z4098,Z614⟩,⟨Z1191,Z2965,Z1191,Z1191⟩,⟨Z1763,Z3823,Z1763,Z1763⟩⟩,⟨⟨Z194,(R u111 Z2209 111),Z4026,Z194⟩,⟨Z777,(R (R Z2641 u119 119) u123 123),Z4136,Z777⟩,⟨(R (R Z1366 u31 31) u155 155),(R u63 Z3037 63),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩,⟨(R u45 Z1854 45),Z3914,(R u45 Z1854 45),(R u45 Z1854 45)⟩⟩,⟨⟨(R Z351 u79 79),Z2261,Z4046,(R Z351 u79 79)⟩,⟨Z821,(R (R (R Z2747 u118 118) u119 119) u125 125),Z4165,Z821⟩,⟨Z1413,(R u63 (R u45 Z3138 45) 63),Z1413,Z1413⟩,⟨(R (R Z1982 u47 47) u167 167),Z3935,(R (R Z1982 u47 47) u167 167),(R (R Z1982 u47 47) u167 167)⟩⟩,⟨⟨Z518,(R u45 Z2333 45),(R Z4068 u96 96),Z518⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2884 u184 184),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u63 Z3274 63),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨Z2045,(R Z3956 u78 78),Z2045,Z2045⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u98 Z2154 98),Z3995,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z621,Z2513,Z4109,Z621⟩,⟨Z1236,(R u126 Z2997 126),Z1236,Z1236⟩,⟨Z1794,(R Z3896 u78 78),Z1794,Z1794⟩⟩,⟨⟨Z308,Z2229,Z4031,Z308⟩,⟨Z781,Z2647,Z4141,Z781⟩,⟨Z1375,(R Z3096 u188 188),Z1375,Z1375⟩,⟨Z1881,(R Z3919 u79 79),Z1881,Z1881⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z2268,(R Z4051 u93 93),(R (R Z403 u70 70) u88 88)⟩,⟨(R u18 Z893 18),(R u63 Z2808 63),(R u18 Z893 18),(R u18 Z893 18)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R u63 Z3232 63),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z1988,(R (R Z3940 u78 78) u79 79),Z1988,Z1988⟩⟩,⟨⟨Z530,(R u127 (R u111 Z2414 111) 127),(R Z4074 u96 96),Z530⟩,⟨Z1132,(R (R (R Z2910 u88 88) u119 119) u128 128),Z1132,Z1132⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3328,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2053,(R Z3963 u79 79),Z2053,Z2053⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2170,Z4017,(R u65 Z125 65)⟩,⟨(R u45 Z633 45),(R (R Z2539 u81 81) u114 114),Z4115,(R u45 Z633 45)⟩,⟨(R (R (R Z1282 u81 81) u90 90) u93 93),(R u63 Z3023 63),(R (R (R Z1282 u81 81) u90 90) u93 93),(R (R (R Z1282 u81 81) u90 90) u93 93)⟩,⟨(R u98 Z1827 98),(R Z3902 u93 93),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z318,Z2236,Z4036,Z318⟩,⟨Z786,Z2681,Z4154,Z786⟩,⟨(R (R Z1392 u95 95) u123 123),Z3117,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u34 Z1910 34),(R Z3924 u93 93),(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u65 Z446 65),(R u45 Z2286 45),(R Z4056 u93 93),(R u65 Z446 65)⟩,⟨Z922,(R u63 Z2817 63),Z922,Z922⟩,⟨(R (R Z1473 u31 31) u157 157),(R u63 Z3238 63),(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩,⟨Z2011,(R (R Z3945 u78 78) u93 93),Z2011,Z2011⟩⟩,⟨⟨Z548,Z2435,Z4080,Z548⟩,⟨(R (R Z1151 u31 31) u151 151),(R Z2938 u185 185),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3632,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨Z2057,(R Z3967 u79 79),Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2193 u47 47) u171 171),Z4021,(R u65 Z130 65)⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R Z2616 u179 179),Z4120,(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨Z1350,(R u63 Z3030 63),Z1350,Z1350⟩,⟨(R u98 Z1838 98),Z3907,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z342,Z2252,Z4041,Z342⟩,⟨Z791,(R (R Z2699 u84 84) u114 114),Z4159,Z791⟩,⟨Z1401,(R (R Z3122 u123 123) u128 128),Z1401,Z1401⟩,⟨Z1958,Z3929,Z1958,Z1958⟩⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R (R (R u45 Z2302 45) u47 47) u173 173),(R Z4062 u93 93),(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨Z961,(R u63 Z2824 63),Z961,Z961⟩,⟨(R (R Z1631 u31 31) u160 160),(R u63 Z3270 63),(R (R Z1631 u31 31) u160 160),(R (R Z1631 u31 31) u160 160)⟩,⟨Z2021,(R Z3950 u78 78),Z2021,Z2021⟩⟩,⟨⟨Z565,(R (R Z2460 u47 47) u176 176),Z4092,Z565⟩,⟨(R (R (R (R Z1179 u85 85) u88 88) u95 95) u119 119),(R (R Z2959 u123 123) u125 125),(R (R (R (R Z1179 u85 85) u88 88) u95 95) u119 119),(R (R (R (R Z1179 u85 85) u88 88) u95 95) u119 119)⟩,⟨(R u98 Z1736 98),Z3642,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u45 Z2076 45),(R Z3972 u79 79),(R u45 Z2076 45),(R u45 Z2076 45)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
