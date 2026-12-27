import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573632 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106114751766673) (lf 120960373571738) (lf 10469851164)) (node (lf 97317584773263) (lf 106115288719513) (lf 1908841) (lf 868419)) (node (lf 2287540397372235497486) (lf 15503777927) (lf 134706483585203) (lf 2287540397372235497486)) (node (lf 127005875364007) (lf 132506252353741) (lf 8658067577) (lf 127005875364007))) (node (node (lf 13355835527) (lf 12282388627) (lf 16980353181) (lf 16241279006)) (node (lf 14161240211) (lf 1581213) (lf 139104396091597) (lf 16241279077)) (node (lf 18143888220177) (lf 13893197963) (lf 8121147507) (lf 18143888220177)) (node (lf 15637881001) (lf 133604958691475) (lf 3326245) (lf 15637881001))) (node (node (lf 10403045515) (lf 65424767508519) (lf 123709890961617) (lf 1335416)) (node (lf 12282159251) (lf 4228309039) (lf 16175194343) (lf 12282159251)) (node (lf 106113677861009) (lf 114912858300615) (lf 4722911483303528431672) (lf 106113677861009)) (node (lf 4058562945784431820814) (lf 16577667283) (lf 113259361976336) (lf 4058562945784431820814))) (node (node (lf 43433863553039) (lf 1107986675685179542) (lf 4353927054535982596166) (lf 12214640694)) (node (lf 17044376608787) (lf 1679561) (lf 132507057856689) (lf 17044376608787)) (node (lf 1482915) (lf 62127843434569) (lf 1056879) (lf 1482915)) (node (lf 35737416622121) (lf 15101272277) (lf 113259898847256) (lf 35737416622121)))) (node (node (node (lf 1204363) (lf 132504104607913) (lf 68725987057741) (lf 138548935098396)) (node (lf 7674638247921714299016) (lf 864792845495992488) (lf 132506789159081) (lf 13825294414)) (node (lf 3468267126628559273998) (lf 14564270279) (lf 1108019665061036210) (lf 3468267126628559273998)) (node (lf 8486285992611741450374) (lf 123709085524113) (lf 8658034801) (lf 8486285992611741450374))) (node (node (lf 7305658333200028598407) (lf 8929043885775664726162) (lf 123709890863261) (lf 12214255651)) (node (lf 117108257235091) (lf 1417373) (lf 138554371571884) (lf 15436021862)) (node (lf 53328528777233) (lf 15906480331) (lf 7986896951) (lf 53328528777233)) (node (lf 58827026571307) (lf 16309182611) (lf 3211591) (lf 58827026571307))) (node (node (lf 13624369291) (lf 4353710855362368028694) (lf 123709823844560) (lf 113261375242286)) (node (lf 88520954929301) (lf 576496490592534576) (lf 16040911023) (lf 88520954929301)) (node (lf 864779649611399312) (lf 114912858267791) (lf 8255332459) (lf 864779649611399312)) (node (lf 131403519221931) (lf 16577667223) (lf 131951059927056) (lf 131403519221931))) (node (node (lf 96216999387271) (lf 35737953558553) (lf 128108608643239) (lf 133053121708086)) (node (lf 10537361547) (lf 1630279) (lf 1085498367919587504) (lf 10537361547)) (node (lf 98967590600866) (lf 62127843434513) (lf 1007727) (lf 98967590600866)) (node (lf 62125695688721) (lf 14564270233) (lf 131951596797976) (lf 62125695688721)))) (node (node (node (lf 1105927) (lf 8855301943827363070096) (lf 15101305045) (lf 12885426206)) (node (lf 1812127763) (lf 864792845361676440) (lf 4501501009324950700074) (lf 138552290541646)) (node (lf 35736342749213) (lf 14027399305) (lf 2007157) (lf 35736342749213)) (node (lf 11879653543) (lf 8265082710607389065360) (lf 8657969217) (lf 11879653543))) (node (node (lf 92919001391241) (lf 12148170901) (lf 6375989279) (lf 15033172003)) (node (lf 954862087519248530) (lf 16980123829) (lf 7584211023) (lf 983146)) (node (lf 53330676293657) (lf 14027432077) (lf 16577880247) (lf 53330676293657)) (node (lf 11745452171) (lf 16443416787) (lf 3219847) (lf 11745452171))) (node (node (lf 112709673787531) (lf 135802102669491) (lf 123709555343520) (lf 131953073193006)) (node (lf 119309428072601) (lf 576496490189815840) (lf 4722875450107926216784) (lf 119309428072601)) (node (lf 417827) (lf 1071971074416656582) (lf 576529479968391260) (lf 417827)) (node (lf 131403384971407) (lf 16577519767) (lf 85772107743256) (lf 131403384971407))) (node (node (lf 113811198697607) (lf 35737953542169) (lf 131407143526567) (lf 123158187999296)) (node (lf 1269899) (lf 12027736542807803314182) (lf 1085497268139327664) (lf 1269899)) (node (lf 56628003266567) (lf 132505178595533) (lf 974943) (lf 56628003266567)) (node (lf 97318524526737) (lf 14832787659) (lf 10469228572) (lf 97318524526737)))) (node (node (node (lf 11208302727) (lf 63225610002451) (lf 16980353237) (lf 827422)) (node (lf 10403111059) (lf 12013887643) (lf 68727060930667) (lf 131956428636256)) (node (lf 53328528793625) (lf 1663051) (lf 138554908754100) (lf 53328528793625)) (node (lf 12416589993) (lf 1745107) (lf 3326211) (lf 12416589993))) (node (node (lf 2885902347) (lf 16443187381) (lf 4722803383716721393696) (lf 1335402)) (node (lf 10268893331) (lf 1135012671294636188) (lf 7449960495) (lf 138554572243056)) (node (lf 123705863938201) (lf 1695823) (lf 66528440295513) (lf 123705863938201)) (node (lf 15906250925) (lf 16443482325) (lf 10939924496) (lf 15906250925))) (node (node (lf 918828892453732493) (lf 828762948696850582) (lf 16242204834) (lf 105565330604086)) (node (lf 7969822186296669536392) (lf 106115288670369) (lf 132507192107241) (lf 7969822186296669536392)) (node (lf 1859747) (lf 1071970524325265550) (lf 16980484317) (lf 1859747)) (node (lf 1071953480082833550) (lf 135254427353238) (lf 95667712540696) (lf 1071953480082833550))) (node (node (lf 927837190414786694) (lf 66524816023577) (lf 8781695141208057757862) (lf 133053792796736)) (node (lf 10537312397) (lf 13490512007) (lf 4501537042520552914994) (lf 10537312397)) (node (lf 100616656707719) (lf 114912858284177) (lf 778303) (lf 100616656707719)) (node (lf 132503030849705) (lf 14765670602) (lf 105563585773596) (lf 132503030849705))))) (node (node (node (node (lf 1138823) (lf 132504104607917) (lf 14094516378) (lf 131951865233436)) (node (lf 114909770817679) (lf 101717107875993) (lf 66528037642343) (lf 16241279043)) (node (lf 3468132018089646800910) (lf 1035941177416278150) (lf 135805995212979) (lf 3468132018089646800910)) (node (lf 127005338427527) (lf 123709085556881) (lf 8658067569) (lf 127005338427527))) (node (node (lf 11208417415) (lf 16308953267) (lf 139103322218709) (lf 983070)) (node (lf 14161436819) (lf 2072769) (lf 139104396091565) (lf 15435907174)) (node (lf 35736342732825) (lf 113263389532298) (lf 8121147495) (lf 35736342732825)) (node (lf 15637749897) (lf 1990867) (lf 3350935) (lf 15637749897))) (node (node (lf 11476787339) (lf 65424767508503) (lf 123709890961569) (lf 16912769148)) (node (lf 12282159239) (lf 4228309023) (lf 16175194319) (lf 12282159239)) (node (lf 123705863905425) (lf 131405666967755) (lf 4722911483302723125304) (lf 123705863905425)) (node (lf 4058562945234340462606) (lf 14564352151) (lf 123154966773776) (lf 4058562945234340462606))) (node (node (lf 43433863667727) (lf 1107986125593821334) (lf 4353927054535982596134) (lf 126456051843126)) (node (lf 17044376608779) (lf 1745097) (lf 132507057660081) (lf 17044376608779)) (node (lf 1417385) (lf 44535523123217) (lf 1056863) (lf 1417385)) (node (lf 26941189333009) (lf 14564368537) (lf 123155503644696) (lf 26941189333009)))) (node (node (node (lf 1335435) (lf 132503030800529) (lf 68725987057693) (lf 1335326)) (node (lf 7674638256168252850316) (lf 864792845495992472) (lf 128108541313192) (lf 131955220676686)) (node (lf 1318945) (lf 15638012103) (lf 1108019665060905138) (lf 1318945)) (node (lf 8486322021408760414342) (lf 132505178546321) (lf 8658034785) (lf 8486322021408760414342))) (node (node (lf 84122371432583) (lf 1482805) (lf 9298167940976408625308) (lf 12215148598)) (node (lf 99516339658901) (lf 2072749) (lf 1957999) (lf 138553901154406)) (node (lf 53330676293661) (lf 13758980237) (lf 7986798647) (lf 53330676293661)) (node (lf 58827026554891) (lf 1744981) (lf 3342663) (lf 58827026554891))) (node (node (lf 13624500363) (lf 4353710854812276670486) (lf 1013430876934635680) (lf 123156980039726)) (node (lf 84122774184073) (lf 576496490592534560) (lf 16040714415) (lf 84122774184073)) (node (lf 1008894837687255184) (lf 131405666967695) (lf 2072701) (lf 1008894837687255184)) (node (lf 131403519221903) (lf 16577618119) (lf 133050571571216) (lf 131403519221903))) (node (node (lf 113809185431687) (lf 66524816023607) (lf 135805324288167) (lf 12214796342)) (node (lf 10537361547) (lf 56630151028807) (lf 8892402629997261095088) (lf 10537361547)) (node (lf 1368103) (lf 62128917192777) (lf 1007711) (lf 1368103)) (node (lf 62125695639569) (lf 123709622493337) (lf 133051108442136) (lf 62125695639569)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 15101305037) (lf 548894)) (node (lf 10134659219) (lf 1466539) (lf 4501501009324950503466) (lf 15033213024)) (node (lf 53328528793629) (lf 15638143177) (lf 68727597867123) (lf 53328528793629)) (node (lf 12416524455) (lf 8855378520966094717072) (lf 8657838145) (lf 12416524455))) (node (node (lf 110511187435657) (lf 16443154611) (lf 1843297) (lf 15033720928)) (node (lf 1237015) (lf 12953428125) (lf 7584210991) (lf 16912449642)) (node (lf 53330676293649) (lf 15906611405) (lf 2023655) (lf 53330676293649)) (node (lf 783720904639398026) (lf 14295916693) (lf 83572547584016) (lf 783720904639398026))) (node (node (lf 95118293082253) (lf 101717107859607) (lf 1859683) (lf 133052584837166)) (node (lf 119309428007049) (lf 12953526449) (lf 4722875450107926216752) (lf 119309428007049)) (node (lf 1368227) (lf 936862535504150670) (lf 576529479968325724) (lf 1368227)) (node (lf 792729753094504590) (lf 135254427451590) (lf 10200793112) (lf 792729753094504590))) (node (node (lf 783705509597364358) (lf 66524816023605) (lf 127008828350631) (lf 126456722931776)) (node (lf 10805813403) (lf 13893181639) (lf 1990771) (lf 10805813403)) (node (lf 100617059377319) (lf 114912858316945) (lf 974911) (lf 100617059377319)) (node (lf 132503030849709) (lf 14832787611) (lf 10940022812) (lf 132503030849709)))) (node (node (node (lf 13355786375) (lf 12282405043) (lf 14832803997) (lf 15435874334)) (node (lf 12013723795) (lf 11946770586) (lf 62129722712109) (lf 133055940280416)) (node (lf 35736342749201) (lf 13893214411) (lf 134706416484532) (lf 35736342749201)) (node (lf 11879653513) (lf 16309199059) (lf 3350935) (lf 11879653513))) (node (node (lf 9597722763) (lf 1482901) (lf 4722803383716721328160) (lf 16107462768)) (node (lf 100615582834823) (lf 4362592311) (lf 7449927759) (lf 16241328242)) (node (lf 106113677893777) (lf 4058707078566841499662) (lf 66528440164409) (lf 106113677893777)) (node (lf 1941677) (lf 14832803989) (lf 95667175669776) (lf 1941677))) (node (node (lf 1171471) (lf 1107986675685277862) (lf 893029) (lf 12214362166)) (node (lf 7969822190145161576584) (lf 106115221553312) (lf 132507192107217) (lf 7969822190145161576584)) (node (lf 10773348927599370633250) (lf 1712209) (lf 139104597410012) (lf 10773348927599370633250)) (node (lf 1071952929991475342) (lf 135254024700054) (lf 100065759117336) (lf 1071952929991475342))) (node (node (lf 927837190347636870) (lf 106115288719541) (lf 9076843046387410583718) (lf 12885884992)) (node (lf 14832345237) (lf 15503843527) (lf 4501537041969656250418) (lf 14832345237)) (node (lf 127005875314855) (lf 132506252353743) (lf 4722915986902753198142) (lf 127005875314855)) (node (lf 106114751783057) (lf 120960373571738) (lf 113260167282716) (lf 106114751783057))))) (node (node (node (node (lf 1204359) (lf 132503030833297) (lf 1810525) (lf 133051376877596)) (node (lf 6493974569610265067656) (lf 106115288703129) (lf 132506789404873) (lf 123159127523406)) (node (lf 3468267126628559306774) (lf 1646665) (lf 133605898215603) (lf 3468267126628559306774)) (node (lf 127005875298439) (lf 132505178579089) (lf 8658067553) (lf 127005875298439))) (node (node (lf 13355901063) (lf 133602945163411) (lf 123709890928797) (lf 16912449566)) (node (lf 7748434236364146507923) (lf 1482909) (lf 132507057627309) (lf 131956831289446)) (node (lf 53328528777241) (lf 14027432139) (lf 8121147447) (lf 53328528777241)) (node (lf 8560118009301034123400) (lf 1728659) (lf 3293509) (lf 8560118009301034123400))) (node (node (lf 13624270987) (lf 4353710855362368127014) (lf 123709890896033) (lf 100067235512366)) (node (lf 819738705199775878) (lf 4228243487) (lf 16175194287) (lf 819738705199775878)) (node (lf 123708011454617) (lf 114912858300559) (lf 8389615731) (lf 123708011454617)) (node (lf 97318524510375) (lf 16577667271) (lf 126453501706256) (lf 97318524510375))) (node (node (lf 96216999387275) (lf 1515577) (lf 4353927053985891008550) (lf 12214681654)) (node (lf 10537361555) (lf 1745101) (lf 132506789224625) (lf 10537361555)) (node (lf 1482921) (lf 62128917192783) (lf 1056831) (lf 1482921)) (node (lf 35737416622097) (lf 15101272265) (lf 126454038577176) (lf 35737416622097)))) (node (node (node (lf 1335443) (lf 8855301943827497320616) (lf 68725718556701) (lf 11677319198)) (node (lf 7674638256168252850312) (lf 833265998702641304) (lf 131957033337000) (lf 133054732320846)) (node (lf 18144022470681) (lf 14564335817) (lf 1099011914909499570) (lf 18144022470681)) (node (lf 8486322024707295297670) (lf 132506252353681) (lf 8658034753) (lf 8486322024707295297670))) (node (node (lf 110510650499207) (lf 12416622771) (lf 6510338127) (lf 12886237248)) (node (lf 117108525703317) (lf 2072733) (lf 7584211051) (lf 16107044970)) (node (lf 35736342700049) (lf 14832771277) (lf 16577880295) (lf 35736342700049)) (node (lf 11745468587) (lf 14564368595) (lf 3318163) (lf 11745468587))) (node (node (lf 7453250302387237781643) (lf 101717107957927) (lf 123709823844512) (lf 126455514972206)) (node (lf 88520954929289) (lf 576496490592469024) (lf 1080995317645164718) (lf 88520954929289)) (node (lf 1008911880453062808) (lf 131405532717255) (lf 4722929499901061333084) (lf 1008911880453062808)) (node (lf 96218744414351) (lf 14161600663) (lf 9664659472) (lf 96218744414351))) (node (node (lf 113811198713999) (lf 66524279136297) (lf 128108608413863) (lf 138550679928886)) (node (lf 1286299) (lf 56630151012359) (lf 1085498367919390896) (lf 1286299)) (node (lf 56628003282983) (lf 62128917192721) (lf 1007679) (lf 56628003282983)) (node (lf 62126769446929) (lf 123709622395033) (lf 10201530392) (lf 62126769446929)))) (node (node (node (lf 9597689991) (lf 63225610018867) (lf 16980386013) (lf 13825064990)) (node (lf 10403094675) (lf 1466523) (lf 4501501008774590709802) (lf 126458870415456)) (node (lf 18144022437905) (lf 14564270217) (lf 139104664576213) (lf 18144022437905)) (node (lf 11342766217) (lf 8855446076609772716176) (lf 3162371) (lf 11342766217))) (node (node (lf 110512261177481) (lf 1515701) (lf 53332690018385) (lf 15436374118)) (node (lf 30238650343447) (lf 16980123821) (lf 7449960551) (lf 133057014022256)) (node (lf 88521223381137) (lf 14832738445) (lf 16577781943) (lf 88521223381137)) (node (lf 1417387) (lf 14832836821) (lf 85771570872336) (lf 1417387))) (node (node (lf 112710479126669) (lf 135802102669479) (lf 63229100089443) (lf 11677925422)) (node (lf 6789122479188201341064) (lf 12953526433) (lf 4722875450107926020144) (lf 6789122479188201341064)) (node (lf 1400995) (lf 1071971074416656526) (lf 16980549869) (lf 1400995)) (node (lf 1071953480082866342) (lf 118761350283414) (lf 10200834072) (lf 1071953480082866342))) (node (node (lf 927820697673220230) (lf 66524279119897) (lf 9076870068535266394310) (lf 12885770304)) (node (lf 10537361557) (lf 113812943986823) (lf 4501537042520553046098) (lf 10537361557)) (node (lf 96218610196615) (lf 123709085573321) (lf 909407) (lf 96218610196615)) (node (lf 106114751783081) (lf 14832722075) (lf 95667980976156) (lf 106114751783081)))) (node (node (node (lf 10134610055) (lf 12148170899) (lf 16980353229) (lf 868382)) (node (lf 14161207443) (lf 1581237) (lf 68727060930637) (lf 15033368672)) (node (lf 53328528793617) (lf 113813212455051) (lf 138554908508340) (lf 53328528793617)) (node (lf 15637815465) (lf 14295916691) (lf 3178789) (lf 15637815465))) (node (node (lf 11476770955) (lf 2007221) (lf 4722803383716452892704) (lf 16241279011)) (node (lf 10268893319) (lf 4362592303) (lf 7449927727) (lf 138554706460786)) (node (lf 123705863938193) (lf 4058707078566841466894) (lf 4722911483303528562776) (lf 123705863938193)) (node (lf 1433647) (lf 9003002018649834406036) (lf 100065222246416) (lf 1433647))) (node (node (lf 25840603766799) (lf 1107986675685277846) (lf 1892455) (lf 113261912113206)) (node (lf 7969822190145161560200) (lf 581699) (lf 132507192107185) (lf 7969822190145161560200)) (node (lf 1384611) (lf 53331750412365) (lf 1056891) (lf 1384611)) (node (lf 1450033) (lf 1777753) (lf 105563317338136) (lf 1450033))) (node (node (lf 1187857) (lf 101717107974297) (lf 9076870068535266164902) (lf 138551351017536)) (node (lf 14832345229) (lf 13893165191) (lf 135806129692883) (lf 14832345229)) (node (lf 127004935774343) (lf 123709085573265) (lf 2023663) (lf 127004935774343)) (node (lf 132504104607919) (lf 14765670554) (lf 123155772080156) (lf 132504104607919))))) (node (node (node (node (lf 1335431) (lf 106114751733905) (lf 68725987057749) (lf 10469965852)) (node (lf 7674566190327676371080) (lf 106115288604825) (lf 132506789404841) (lf 126457662455886)) (node (lf 3468267126628559306766) (lf 14027399367) (lf 1108019665061036242) (lf 3468267126628559306766)) (node (lf 6715398561535624495238) (lf 132506252353737) (lf 8658067521) (lf 6715398561535624495238))) (node (node (lf 13356032135) (lf 16308920467) (lf 139103322218701) (lf 11678277678)) (node (lf 86321931657363) (lf 2072757) (lf 131957301805228) (lf 133056342933606)) (node (lf 35736342732817) (lf 14832738507) (lf 7986896999) (lf 35736342732817)) (node (lf 1400875) (lf 16309182611) (lf 3342661) (lf 1400875))) (node (node (lf 11476885643) (lf 4353710855362368126998) (lf 123709622460577) (lf 105564793733166)) (node (lf 1253401) (lf 1581121) (lf 16040911055) (lf 1253401)) (node (lf 123708011454609) (lf 131405666967751) (lf 8389615723) (lf 123708011454609)) (node (lf 97318524510351) (lf 14564253847) (lf 9664544784) (lf 97318524510351))) (node (node (lf 113809185431691) (lf 66524279136309) (lf 128108608643271) (lf 131953610063926)) (node (lf 10537361555) (lf 14228750536) (lf 1085498367919587536) (lf 10537361555)) (node (lf 1482925) (lf 53331750412305) (lf 1007735) (lf 1482925)) (node (lf 62126769446959) (lf 15101272217) (lf 10201415704) (lf 62126769446959)))) (node (node (node (lf 89070240874630) (lf 8855234388183685070992) (lf 68725718491165) (lf 12214255646)) (node (lf 7674638256168252833928) (lf 864792845495894168) (lf 4501501009324950700106) (lf 13825409102)) (node (lf 18144022470673) (lf 15638077641) (lf 1108019114164240562) (lf 18144022470673)) (node (lf 1384489) (lf 8855446076609906966728) (lf 8657969249) (lf 1384489))) (node (node (lf 110511187370119) (lf 1482931) (lf 6510338079) (lf 13825761358)) (node (lf 810733705035423890) (lf 12953493661) (lf 7584211047) (lf 16241279082)) (node (lf 53328528744465) (lf 15906513101) (lf 2023667) (lf 53328528744465)) (node (lf 11611234443) (lf 14832804051) (lf 3187075) (lf 11611234443))) (node (node (lf 86321394720907) (lf 101717107957911) (lf 123709823778976) (lf 11677810734)) (node (lf 119309428007061) (lf 4722659250934043246624) (lf 1974385) (lf 119309428007061)) (node (lf 1008911880453062800) (lf 113813078204559) (lf 576529479968391276) (lf 1008911880453062800)) (node (lf 131403384971431) (lf 16577618071) (lf 138548129792016) (lf 131403384971431))) (node (node (lf 113811198697611) (lf 66524279136281) (lf 131407143526599) (lf 113262583201856)) (node (lf 1269907) (lf 12027628456416746422278) (lf 1085498367650955440) (lf 1269907)) (node (lf 56628540203047) (lf 123709085573325) (lf 974959) (lf 56628540203047)) (node (lf 106114751783085) (lf 1008925627771322520) (lf 138548666662936) (lf 106114751783085)))) (node (node (node (lf 10134560903) (lf 63225475784723) (lf 15101304989) (lf 15033171998)) (node (lf 12013707411) (lf 1400987) (lf 1941613) (lf 15033253984)) (node (lf 35736342749209) (lf 8560262142083443769480) (lf 139104664576181) (lf 35736342749209)) (node (lf 15637749927) (lf 1728595) (lf 3195139) (lf 15637749927))) (node (node (lf 110512261243017) (lf 12416622741) (lf 4722803383716721393744) (lf 868387)) (node (lf 100615582834835) (lf 16980123805) (lf 7449960527) (lf 16107110512)) (node (lf 106113677893785) (lf 15906480269) (lf 2023607) (lf 106113677893785)) (node (lf 1450157) (lf 16443449557) (lf 9663922192) (lf 1450157))) (node (node (lf 918828892453707914) (lf 100617327796375) (lf 15436898466) (lf 138550143057966)) (node (lf 7969714099905612644488) (lf 12953460897) (lf 4722875450107657584688) (lf 7969714099905612644488)) (node (lf 1466531) (lf 1071971074416623758) (lf 16980549853) (lf 1466531)) (node (lf 1071953480082866318) (lf 135254427451542) (lf 10939990040) (lf 1071953480082866318))) (node (node (lf 927837190414786698) (lf 35737953443865) (lf 9076870068535266394278) (lf 131954281152576)) (node (lf 14832378013) (lf 15503794375) (lf 4501537042520553046066) (lf 14832378013)) (node (lf 127005338443943) (lf 132505178595529) (lf 909375) (lf 127005338443943)) (node (lf 97318524493969) (lf 14161633435) (lf 100066027552796) (lf 97318524493969)))) (node (node (node (lf 11208351879) (lf 16308936883) (lf 14832738461) (lf 16107044894)) (node (lf 12013756563) (lf 1581229) (lf 68727060930605) (lf 138553498501216)) (node (lf 53330676293663) (lf 13758980235) (lf 2023543) (lf 53330676293663)) (node (lf 12416524425) (lf 16309199059) (lf 3309861) (lf 12416524425))) (node (node (lf 13624254603) (lf 1499191) (lf 4722803382616941264928) (lf 16241680498)) (node (lf 12282175639) (lf 4362592287) (lf 7449731119) (lf 16912449656)) (node (lf 123708011454621) (lf 4058707078016750108686) (lf 4722911483303528562744) (lf 123708011454621)) (node (lf 4058562945784431853582) (lf 14564352199) (lf 105562780467216) (lf 4058562945784431853582))) (node (node (lf 43432789811215) (lf 9076626847213796245654) (lf 65427989127267) (lf 123157516910646)) (node (lf 1269787) (lf 11953940565911115726914) (lf 132507057856721) (lf 1269787)) (node (lf 1417379) (lf 53331750412361) (lf 1056887) (lf 1417379)) (node (lf 35737416622125) (lf 66526963769369) (lf 10201096216) (lf 35737416622125))) (node (node (lf 97316511015049) (lf 106115288719529) (lf 9076870067985174806694) (lf 15033172035)) (node (lf 8117288054694580748428) (lf 127007486173319) (lf 134706483716307) (lf 8117288054694580748428)) (node (lf 100617059360903) (lf 132505178595473) (lf 2015470) (lf 100617059360903)) (node (lf 132503030849681) (lf 14765605018) (lf 126454307012636) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192a360c3a307a5 0x191a361c5c303d2 0x16fa362c1e903da 0x1b1636285bb03ce) (w 0x1b1e25784b10d0d 0x1182364c30d05cd 0x12cc32646cb8a46 0x12f432846cd8d4a)) (q (w 0xb3a366c6cd095e 0x120c34e46cf83ca 0x7b416746d18d2a 0x1b561f482e68da7) (w 0x15ea36bc2bf0211 0x1b6e29186d9895e 0xd5a36ec1970919 0xc9436446df803a))) (q (q (w 0x3a371c3570dc3 0xbcc17e82e7063a 0xdcc1bc82e68dcb 0x1ba618e82e68dcf) (w 0xb3a375c22304b9 0xb0c30846ed83ce 0x2f41ec46ef8cb2 0x12b425a86a48de3)) (q (w 0x1b8e37183588de7 0x1bd629185250cc5 0x1bd4335852b0d51 0x1bde02083fe8deb) (w 0x1be608f811b0b85 0x1bee0ab8227001d 0xf6237ec2390a39 0x150a37fc307061a)))) (q (q (q (w 0x148c2c087018906 0x1c161b882e68e07 0x1c1e33884150cf9 0x113c384c3ad0dc1) (w 0x1c2e1ff83fd089a 0xb32386c5370afd 0xa140b4470f857e 0x1c4e1f684508e23)) (q (w 0x114238ac5330afd 0x3ac0074717870e 0x190c007471981ce 0x1c76316800e8e37) (w 0x169a38fc633001d 0x1c862d082df0b36 0x108c391c37505cd 0x1c962268451084e))) (q (q (w 0x1c8a393c2fb06a1 0xdbc22747238826 0xfb41f582e7084e 0x108c17347258e4a) (w 0xa1c3884729884e 0x1cae190866e8e23 0x1cb620e831b07fd 0x75236ac3e30da9)) (q (w 0x14bc1e9472f8302 0x132c32347318746 0xdbc17347338cde 0x1a7239bc66f0e6b) (w 0x14dc12e47398a82 0x1a3c292865c8e77 0x1cfe315800e8e7b 0x1a723a0c41d05cd))))) (q (q (q (q (w 0x1d0e32f867104d6 0x1d1614e81f502d1 0x19123a3c41105cd 0x18ae0db862b0e8a) (w 0xa7c15186430e21 0x195c0f781688e8b 0x15142a847498c86 0x1d240fa86568e97)) (q (w 0x190e32181688e93 0x183c3a6c5250c45 0x56c2cd85a08e9f 0x6c403781da8b37) (w 0x1d46298857e8b43 0xf5a3a9c2bb0c1d 0x55c1314755874a 0xb44338475782a6))) (q (q (w 0x19ec29086788eb3 0x1964292867a8eb7 0x197c292869c8ebb 0x1d86265857e8ebf) (w 0x3a3b1c4ab0afd 0x160433d47658642 0x163431147678b0e 0xbec1ab47698c22)) (q (w 0x16242c8867a8ed7 0x16142c0869c8edb 0x19c42c5867a8edf 0x164c2c6869c8ee3) (w 0x3ec05847718ee2 0x183207dc23b0776 0x114039423b8212 0xb9a3b9c35706a2)))) (q (q (q (w 0x1dd62278351064e 0x1832049c09301f5 0xfe23bbc6490862 0x132423e47798642) (w 0x6040ed477b8302 0x185425b861c8efb 0x151411186208eff 0x15142bd47818c4a)) (q (w 0x132c2d0800e8f07 0x184415e860c8b43 0xafc16286468f0b 0x10c434747858f0a) (w 0x189c00747878c46 0x14dc3ab800e8c4f 0x18be317800e8eaf 0x1e2634a842f0c35))) (q (q (w 0x1e2e31084550c39 0x10bc34d84550d2d 0x8c4058478d8f16 0x18cc217860a8463) (w 0x1e460d881d68f1f 0xb140e0479380de 0xdc425284ea8f2b 0x1e661ce83d68f2f)) (q (w 0x122a0c4c1530311 0x1e6e27684e9061e 0x1e7625a84af0d59 0x1e7e0b981f503b1) (w 0x1e8605b822104b9 0x1e8e186831309dd 0x1e9635684b90ca1 0x1e9425984ad0c9d)))))) (q (q (q (q (q (w 0x192c25c86968f4b 0x1ea628985408f4f 0xa2a3d5c2ff06ad 0xa32145c28f02ca) (w 0x1b3a147c16302ce 0x13da3d6c5790ac6 0x1a5422a856b0a3e 0x1a7434f85130d2e)) (q (w 0xf402180848f5f 0x1ece24c84908f63 0x125c24c84e90d31 0xcb425447b58afa) (w 0x153a3dbc4ef09d2 0x8d414681a10f6a 0x1a5c2b5856305a6 0x1a6c34e869f0a26))) (q (q (w 0x1c423dcc5370a5e 0x1c4631987b9053e 0x1ee62ba856b0f65 0x14dc0cc82350511) (w 0x1ed40d0879a8f77 0x1ee42488699092e 0x1ed62ba856b0afa 0xa240b180ed0571)) (q (w 0x1ed23dec29b046a 0x1ebc10987bd034e 0x1a6c22a87110f76 0x14dc299852f0d2a) (w 0x12a2388c69f0d2e 0x1ebe27784e9065e 0x13ba3dac57d0342 0xb8419787bb8916)))) (q (q (q (w 0x13423dec79b0952 0x187c3dfc4990906 0x158c30e87890f83 0xe641ea47c38aea) (w 0x58c0b382888f8b 0x100c1e583588f8f 0x10bc216857d0c2a 0x1f2e17e80288f93)) (q (w 0x1eb23e6c40b0e95 0x1b541ea47cf8266 0x2e4201831b069e 0x1eb42db47d1874a) (w 0x1c403587d38c1a 0x19c03787d28fab 0x1f4e3e887d5001e 0xf543ebc39709e9))) (q (q (w 0x15ac28f82fd017a 0x1b5429786210a26 0x29411682b88fb3 0xbcc17380a90836) (w 0xe9405c83fd07aa 0xc6c36a87d9001e 0x18943c787c90642 0x1f6e217842d0c2a)) (q (w 0x16dc0358067001d 0x1f6c3e887d30266 0x10b430a878f04ca 0x16da3e9c42f0c22) (w 0x185403587d50266 0x1f323eac42f085a 0xc6c3ec47cd8ac6 0x1c6417e87d506b2))))) (q (q (q (q (w 0x144c3e987cd0be2 0x1f1c3c4878b0c42 0x14dc299852f0516 0x1e3c31286150c22) (w 0x10b4132857d0c46 0x1502145c711085e 0x1f4e2e987c787be 0xbf41ac831b0fb2)) (q (w 0x18542b1857d0a3e 0x14bc3108513085a 0x12642a647db885e 0xd5c1bb861f0a9b) (w 0x101420d82e705e6 0xc6c00783a507fa 0x1f6c38c87c90642 0x1e3c2b585630afa))) (q (q (w 0x1884289842d0c2a 0x1f4a3e4c42f0a5e 0x147c190800f0fa2 0x10bc21686150ac6) (w 0xb9c1bb87c08fa7 0x15d42b1832d06b6 0x1f4c3eb84028f83 0x144c2b5851f0e32)) (q (w 0x1f6e217852f0c42 0xffc1a883990f81 0x187a3e0c57d0806 0x7740f4849709da) (w 0x15ac2be81c1091e 0xb9a3eec5790aea 0xd143ee47df8732 0x1f023eec05b0632)))) (q (q (q (w 0x16dc0b787dd01da 0xbf4038806b0c1a 0x18543c787c90fb6 0x1e2429b860f085a) (w 0x10aa3e4c42f0a66 0xf541fc83b5065a 0x741a884f5072e 0x147c020807305fa)) (q (w 0x100a3edc56b0afa 0x1f6a3e0c7c10796 0x104007807100d6 0x14bc31080ef0f1e) (w 0x3c17e83588fb7 0x1f0407787db01e2 0x14cc3c4878f0afa 0x189429786210a26))) (q (q (w 0xf7c092843e8fb7 0x1f641ab85d306b6 0x18542b1857d05fa 0x10fe205842f085a) (w 0xb4c3e187b502d1 0xd6c05c828f046a 0xa2c2be835707aa 0xe941fe842b076a)) (q (w 0xc6c21f800f01de 0x10b430a87db0642 0x18743e485f10f1e 0x14bc3c5862304ca) (w 0x189429b85330f12 0x13da145c711085e 0xf44052828f8426 0xff421583bb0516))))))) (q (q (q (q (q (q (w 0x10fc00783a501de 0x1884289878f0ad6 0x1f6c18d83210a3e 0x1e2c31287c90be2) (w 0x187429987890a5e 0x10b430a82650c46 0x1f4a145c711085e 0x1f7221fc00501de)) (q (w 0x1ac30685b702de 0xa2c21f800f00e2 0x144c3e487db0642 0x183c3c4878b0c42) (w 0x185429b85330a5e 0x188c3c786250c3a 0x1c44217842d04ca 0x1c460d083168517))) (q (q (w 0xd5a3dac1e909a9 0x14bc35347c386b6 0x158c3df47d38a66 0x69c0e147bf8aea) (w 0x1f760da81b28fb3 0x10c3ee47e18536 0x16bc2ca47e38536 0x6ac0ad80010b3a)) (q (w 0x120429f45958352 0x16be2ca81c28b3b 0xa7c14e8169031e 0x170c08787ad0ce2) (w 0x17f438f801100d6 0x10c407680ef0d0a 0x8543f180410c2e 0x1a4c319869b0432)))) (q (q (q (w 0x16c2bc85750cfe 0x1f961098151037a 0x16dc077806b001d 0xa6c020878f0c2a) (w 0x16523f3c42f085a 0x6f430980730022 0x84c0a8829b0082 0x1f40f18619034e)) (q (w 0x70c0e081a70fce 0x15e42ba8219042a 0x1884217821300b6 0x187203ec7e5085e) (w 0x1f40a8c697085e 0x144c311407d8a5e 0x147c03e824483c7 0x10fc3ed407d8af2))) (q (q (w 0x1bc3e48513001e 0x1834311862100e2 0x10bc30a86250c3a 0x916297878f085a) (w 0x1f442f180b50491 0x1a142bc851f01de 0x1c4037871f0862 0x192c30b84310d0a)) (q (w 0x1f4297878d048a 0x10fe2b584f680fb 0x1ee425484ed0d31 0xa6c0d381c7036a) (w 0xc6c1a2843f0426 0x1a5c2be851f0806 0x1a6c34f869d0a26 0x1bc038871f074a))))) (q (q (q (q (w 0x192c30b84310d0a 0x5bc297878d048a 0x1bc38f80ef00fa 0x185c218868500e2) (w 0x14bc3c682450c96 0x1e2203ec07d02de 0x1f603e82458a66 0x1f421fc5370c1d)) (q (w 0x14dc32f4613885e 0x16ba03ec07d0c26 0x864077800f0022 0x18c402d85790aea) (w 0x10431986930cfe 0x1c7a2d7c56b09ee 0x5bc2d7461381de 0x10430980710c96))) (q (q (w 0x16be218868508aa 0x147c27b82130fc5 0x1a5c22a86330ad6 0x1c4037871e8c27) (w 0x1a142d787d10c26 0x9bc2f186170862 0x1a6c289826d04ce 0x14bc32f869d0d2a)) (q (w 0x1a7c34b85370a66 0x3a133c07d0a3e 0x1bc3c785d30fa2 0x9b4077800e84db) (w 0x1854038806f0f1e 0x352136c42f085a 0x2e404a82db00fe 0x174c039800f0282)))) (q (q (q (w 0x1fe020878f0c22 0x25609b80f501a9 0x174c04a87cd0be1 0x1fc00a801d0c22) (w 0x9b4135842f0516 0x1fe133807d04de 0x174c3e087d10ec9 0x1f8a04ac78f0c2a)) (q (w 0x3641cc81370462 0xc6c36a83d501b6 0x185430885d30f82 0x74136842f085a) (w 0x140038021002a 0x10b4145807f012a 0x9bc1358267085e 0x99c217862500fa))) (q (q (w 0x14cc354407d848a 0x99c217862280ff 0x9ac33a407d80fa 0x78c31240958d62) (w 0x10bc30e807d01eb 0x14bc35d407d84ce 0x1f4297862083c7 0x19a203ec267085e)) (q (w 0x10fa122c5370a5e 0x1f6133842f00fa 0x154a133c26f0f8d 0x941ab426d8932) (w 0x10fe28984f88517 0x17b22d7c26f0491 0x191a309c26904d6 0x154230cc64504d6)))))) (q (q (q (q (q (w 0xff4202856b0ac6 0x15ac28f87d68c67 0x14bc34d869d0a26 0x76c02e864a8ecb) (w 0x15f405980230202 0x178c13787388f73 0x1ee41ea83dd0daa 0x197c2bc85630a3e)) (q (w 0x1a1417e869d0a6e 0xdfc2e1810f0862 0x123c0d384990d32 0x144c2ba856b092a) (w 0xd5c297869b0d3a 0x1a1417e83590632 0xd6418d857d0862 0x3c42fe871f05fa))) (q (q (w 0x18cc06f80ef01da 0x1a6c34e85130afa 0x10c434287650a5e 0x1f434f86970c2e) (w 0x14cc3c4852f0f1a 0x1ce6137854080fb 0x17c43b2c40b0aa1 0x15ac2b1863301da)) (q (w 0x18843118513085e 0x144c3eb852f085e 0x10bc31286230c42 0x14bc3c4878d00fa) (w 0x1f62b5851f0a66 0x3a3dcc37705cd 0x70a3e0c01d0132 0x125c2a941c382de)))) (q (q (q (w 0xdb40f484d68f8f 0x1f3a3e4c5750ac6 0x10bc30a47cd84d6 0x10c430b47cf885a) (w 0x156a3e7c7cf0d0a 0x10bc2f147db8a22 0x9ac30847e58ba6 0x8fc3a1842f0c46)) (q (w 0x197c217860e8fcf 0x1fae36181be8fd3 0xfe43a0c4190e81 0x15d43f5864a8fdb) (w 0xe9420147eb8af2 0x15d40e147ef81de 0x1f5430841c38af2 0x1e3c00747d5885e))) (q (q (w 0x1fce18683d48fe3 0x1fd617382f306a2 0x18723fbc0ef0805 0x15d42b5842f092a) (w 0x14bc29987890f1a 0x1fe424a86968ff3 0x1e243c685750ad6 0xc643fcc52f0a66)) (q (w 0x1fde1d281a70fee 0x185c2fe810d0eb1 0x7023acc5630e86 0x183c30687fb82de) (w 0x23c0ee8759085e 0x14dc2bc857500e6 0xd1402d85330f12 0xa6c04d83d5062a))))) (q (q (q (q (w 0x15c20c82e7069e 0xa8c0a6831b0556 0x1f443f2807d0842 0x3bc1fe87f70f9e) (w 0x1c023fec7f1074a 0x183c311861f0fce 0x14dc2b1851f085e 0xb2a3ffc5330f12)) (q (w 0x1d0c30b87070df2 0x139c3fe806d0ffe 0xb9c1ea83dd0626 0x106404d82a30ab2) (w 0x15f407783fd0536 0x1f42a585790ac6 0x1fc43fb83a50a6e 0x1f3c1a783450636))) (q (q (w 0x1ff605a82468fef 0x1ffe36a80b907a9 0x26420c841d0fe9 0xe943fb840307f2) (w 0x1f3c03e857d0fe2 0x106420e86c88feb 0x1fde2be83f906a2 0xfd43f0822f0451)) (q (w 0x200629785370f1e 0x183c311826f0fa9 0x79433847d58c2e 0x10bc32585c30eb2) (w 0x1c403582a30faa 0xff429b80ed0f9e 0xc6c36a87e51002 0x1c403e82fd0fee)))) (q (q (q (w 0xf043fa80050f9e 0x1f562b584fa8eb3 0x63c15382ab02d1 0x125c3ed418f8b2a) (w 0x63c0e1459589ea 0x192c3ea82150432 0x1a4c34b865f0d36 0x1f421786310cfe)) (q (w 0xe5c008878d0f1e 0x7417e875907aa 0x16c3e787f500e2 0x14dc29785330f12) (w 0xa8c308418f8a3e 0x188c2db860d0f9a 0x1c40c786170c1e 0x1f3c03e87f500d6))) (q (q (w 0xa9c114418f8a6e 0x10403787e30387 0x1e3c03e818f0012 0x63e29785370f9e) (w 0xc841fb81c30fc1 0x15f41e583a506b2 0xd5a0e1c52f0a6e 0x26c17382f30fe6)) (q (w 0xa6c1fe82290832 0x14bc29b857d0e5a 0x156c1bb84a6842b 0x2ba10cc51b05ce) (w 0x1d661ea83bd017a 0x188c2db87cd0c21 0x4543d647cd885e 0x1f3430b85c30ce2)))))))) (q (q (q (q (q (q (q (w 0x192c217860c8f5b 0x1f943f387ac8f9b 0x129c1bf87590daa 0xd6418d82190ab6) (w 0x15f40c782fd06ae 0x1fa403e87cf0a5e 0x2cc12447598a6e 0x1f9c3ac83b707aa)) (q (w 0xd5c18d83f50432 0x3bc3f882fd06b2 0xa9c15581b3042a 0x15f428f82ad0546) (w 0x1fa40b7852f0af2 0x14cc3c487cd0a6e 0x1e3c3e7818f0386 0x3bc1fe421580fa))) (q (q (w 0xb9c3f884190eb3 0xd5c18d82f305fa 0x1f3c03e857d06aa 0xc8420147ad831e) (w 0x1f40e1821501e2 0x70e0c787cf0f1e 0xf2c17987410ef1 0x8562be832106b2)) (q (w 0xfe43eac2f30e81 0x156a3edc57d06b2 0x86425387e3847a 0x156a10cc2e706ee) (w 0x6d428d81d70372 0x8661ab821902ce 0x15f41e5839907e2 0x8623f3c31b0a5e)))) (q (q (q (w 0x14bc2be82e705e6 0x6d40db81d68433 0x76a3fac57d0fe7 0x2643f88023052e) (w 0x15f42ad83b707aa 0x1f43e7818f042a 0x75a3fbc3fd0386 0x1fdc25384e3052e)) (q (w 0x1f9c1fe857d0682 0x1fd43e7831b0432 0x86603e818f0386 0x62c271c19103ad) (w 0x85410c87ac8feb 0x1f3c0c781c30fce 0x8c0c5421580fa 0x15f40eb81db0322))) (q (q (w 0x8640d387f88433 0xbcc1ab86e107aa 0x1f9c10a841905ce 0x1e3c2be83190636) (w 0x1f3c0c785330a6e 0x1f6a0e1c1c300fa 0x63c0e183590796 0x1f603e857d0f9e)) (q (w 0x63e2ad823d0a35 0x13ea0e1c497091d 0xddc1ab4215872e 0x1fc22a81e28433) (w 0x1e3e24284e680ff 0x1c8a3d6c1c309cd 0x113422887238822 0x1f9e1bd84488fb7))))) (q (q (q (q (w 0x1f823fbc4810a85 0x1b4a3f0c29b02aa 0x1722369c5790ac6 0x79c3fcc65103ca) (w 0x1b143fc4801837a 0x15c42b187008ff3 0x200e288853e8e03 0x632402c26f0cf5)) (q (w 0xb9a403c4cb098e 0x202e1f288098636 0xf84173480d87c2 0x203e1ed83d705e6) (w 0xc6c0078811874a 0x1c72409c62d0642 0x204a40ac0c10642 0x1842409c8150a6e))) (q (q (w 0x205e33788158862 0x10bc30848139026 0xf9417983d89033 0x206440986709037) (w 0xf6c1d6880a9027 0x8c29b802707b2 0x2064338480b9026 0x2054337880b1027)) (q (w 0x1bfc39b88129017 0x7c405833906a6 0x9c1ec83db075a 0x207640b80230a6e) (w 0x135240fc3a30805 0xbec1ac48218932 0x131c3934823898e 0x19bc1ba87368e4f)))) (q (q (q (w 0xb9c2098448904b 0x209e1cc82f3077e 0x65417383e5062d 0xffc0c48413032e) (w 0xd4c1a8806f098e 0x1122413c399104e 0xfcc0208353077e 0xe6438e8825104e)) (q (w 0xb9a413c66f074a 0x104209835305e6 0xb9a414c4030ef2 0x1044224482b8826) (w 0x104c1fc482d87c2 0x3c060880f105f 0x20a629b882d1052 0xfec38c81490899))) (q (q (w 0x203c1f08411017e 0x20a41b7837d104a 0x18442178671104e 0x202c40e88150cde) (w 0xfe238cc62d0a6e 0x120c29f480b8822 0xce44058824903b 0x8c01383da9017)) (q (w 0x20c61da82e69053 0x20ce19686ff07ae 0xb9a405c80b1025 0xd44179882d105e) (w 0x1c64316818d0996 0x20be40587271026 0x20d600f802706a5 0x202e40b880b105e)))))) (q (q (q (q (q (w 0xd42417c81b0cdd 0x19bc412883785e6 0x20ee1cc880a9073 0x19bc4128835104d) (w 0x204c40a883b1016 0xc6c41682e69017 0x18442178671104f 0x20b6405834105e6)) (q (w 0x205a0c6c7f50319 0xf8440447f5905a 0x10bc21886710cde 0x202c1d283d30c22) (w 0x202c022800f0fea 0x204a404c5330c5a 0xe94416c3d307ca 0x3c3fa85331012))) (q (q (w 0x2026316880b008a 0x1d2416c7f51059 0xf9418b83450712 0x1143fa882d00fa) (w 0x62c0ca81971016 0xe9431687191012 0x18b44058045001e 0x19bc1a288269013)) (q (w 0x202c21784310ce2 0xff2404c8090c22 0xf8420883d50132 0xe944038357104a) (w 0x10bc21886710cde 0x20243fa87190c22 0xd5a413c62d001e 0x19c43378825100e)))) (q (q (q (w 0x1c64316842f0862 0x632403c8090fea 0x18420c6c57d0a66 0x1caa403c2e3100e) (w 0xf841e9472b885a 0x63418f82e70732 0x20243fa87190c5a 0x1cac33888070096)) (q (w 0x1f120c6c80b104e 0x8c3fa882507c2 0xf62395c339031a 0x1f441487098e12) (w 0x8c3fa880b0e56 0x9bc380472b831a 0x19c41f385dd0cf6 0x19cc33b83dd1032))) (q (q (w 0x15f426384c307b2 0x1c6432c872b06ae 0x634011801f0fea 0x1d1c224418d902e) (w 0xc6c1e2834105e6 0xd5c1f088248e33 0x10c4337871907aa 0x1c6603e857d0c22)) (q (w 0x19bc1ab83991049 0x1c641e5807d0afa 0x6742454719902a 0x15fa395c4e709da) (w 0xf9417347c58686 0x1962403c3e10feb 0x2026132826f04c2 0x19da405c2fd07b5))))) (q (q (q (q (w 0xc1c17348278e02 0x20b622483d9064a 0x1c741ec83150f95 0xe641d286e505ce) (w 0xc5618d83210c5a 0x63418a880f1025 0x2054337831b0e32 0x15e42b885ae862b)) (q (w 0x1b961bd84ec8b5f 0xfc438cc80707a9 0xc6c18a834f0f97 0xd3c4038448869f) (w 0x204c18a83450636 0xd3e0b18290862b 0x1f2a41dc32707f9 0xc5440b47cb864e))) (q (q (w 0x20f640a8824862b 0xe641e0883f8892 0x130c40488269083 0x19bc39383510ce6) (w 0xf740c686110862 0xf641f3867b0bba 0xe6441e83151082 0x209e409831507f2)) (q (w 0xcb441283af0e31 0x1bfc1d782e6907b 0xcb441e807d07b6 0x2024381483d904e) (w 0x109c2ee867b0cfa 0x2064338880707ce 0x130c1ec867707ba 0x1c9c1a886730afa)))) (q (q (q (w 0xc540c6866f107a 0x115433a418d904e 0x19ec339851309ea 0xe5c1d185330cf2) (w 0x104c403871907b2 0x63421686710e0e 0x63641385710ad6 0xb9c3088431105d)) (q (w 0xfe2381c4110826 0x1c0c2248819877e 0x20aa381c18d062a 0x19bc17988278822) (w 0x112240ac18d102a 0x6343818815078a 0xc541e583f88e07 0xe644074315831a))) (q (q (w 0x10c4337882506de 0xc5638183150c22 0xc1c18a832d0e8d 0x636409818d0e06) (w 0x120418ac16f08c5 0x33405f83170cb2 0x115400780670292 0x19cc00e84510cea)) (q (w 0x1c9c1a986790e66 0x2741f883a31072 0xce41ba82f307a6 0x63431685750ae2) (w 0x201c20882e7082e 0xa6a066c8130826 0x33440b43cb8426 0x1c0e18d8352819b))))))) (q (q (q (q (q (q (w 0xf941f088070e6e 0x26438e802507a6 0x1cce337862d0f82 0x112439bc34107a5) (w 0xfec40ac31b100e 0x1844218866f0e66 0x1cce0668813031a 0xfe2412c0cd07f9)) (q (w 0x33439988250092 0x16562ca848e8e67 0x1ccc1e18399107d 0x3360c68813019a) (w 0x16ba399c48309a5 0x144c31945af82de 0x6341e7870707ea 0x19e433d807d0866))) (q (q (w 0x1772319c0cd0a5e 0x26438e85af017a 0x2cc190863307fa 0x14dc32c818d079e) (w 0x33429986730cf6 0xfe422283508e0f 0x1f42be87db0e0e 0x3341e483cf07a2)) (q (w 0x1f02383c817031a 0x1f061ac840300de 0x1c7407680bd0291 0x11241fe837d0132) (w 0x1f6c3e083210c66 0x191c30884310cde 0xf441e783c90e0e 0x18b4066857d00fa)))) (q (q (q (w 0x158c2a940cd831a 0x1264268418d8ad6 0xf461ba87348793 0x18b6261837b06a1) (w 0x974319c1930311 0x3a39ac2630e0f 0x14442a045d78bae 0xb6a409c50b0f83)) (q (w 0x132422b4817846a 0x20be2418314904b 0x155c41cc23d0a39 0x15d42b8882e907b) (w 0x5760ae800e905f 0x98a41fc38705cd 0xcb422648418446 0x88c14d484388a2))) (q (q (w 0x1c86390815a908b 0x156a423c1b705b5 0x7943244849876e 0x212e3fc84c30b82) (w 0x10f201ac03505cd 0x14bc1eb484d86da 0x1b54378484f8746 0x21461dc85068de3)) (q (w 0x193a429c39f07fa 0x157416548558a92 0x15ac08248578ada 0x207c06f810490b3) (w 0x20ee41d840290b7 0x143a133c52504cd 0xe0c227485d8446 0x14842bd485f828e))))) (q (q (q (q (w 0xc3c183847c90c3 0xfe4024832290c7 0x161c165486587fa 0x8cc280851a90cf) (w 0x146e2c682ca8a03 0x1124226813d0725 0x12a2434c2e505c6 0x824274486b8666)) (q (w 0x12b424c848e90db 0xfac173486f8a8e 0xe0441f487187da 0x139c0dc886a907f) (w 0x17c083487389de 0x21de1ef854290eb 0x43c2e848798906 0xbec1ed487b8b66))) (q (q (w 0x132c27181da90fb 0x124020835489c7 0x2206291857a90ff 0xcea441c2230a11) (w 0x11da442c05f06ce 0xf7c21c4887890e 0x222e20284389113 0x982446c40b0871)) (q (w 0x22460bc888f8506 0x19122d3c5a705bd 0x120c36548938586 0x225605f85d88d97) (w 0x1c923fec2c30ff9 0x120c2304725828a 0x22660888856912f 0x961e9802507ad)))) (q (q (q (w 0x226e1aa802106a1 0x226a44ec35b09a1 0xc0c1e9489b86f6 0x8c0c4489f804a) (w 0x228e12d825d1143 0x96c12e81651141 0xccc19483f89143 0x229e08e860c914b)) (q (w 0xcbc22448a98b76 0xb0c30648ab8666 0x22be1b484d0915b 0x982458c2a30f09) (w 0x9fc12d48b38332 0x10de1b28436916b 0x11fa45bc17b08ed 0x1b7423f48b985fe))) (q (q (w 0x5142ec46dd88ea 0x22ee322861904de 0x41245ec1050c19 0x169416f48bf816a) (w 0x143c119851c85bf 0x48c16545a58a0e 0x14f2461c2791183 0x231624185230b12)) (q (w 0xcea463c11f0c19 0x3c420148c980be 0x224e449860c9197 0x191c30c82791129) (w 0x2256211855a8c33 0xf4a466c52d0afd 0x51c3c248cf85f6 0x234e2c1857a91a3)))))) (q (q (q (q (q (w 0xcf246ac2790a35 0x9a416748d785d2 0x236e255857a91b3 0x115a118c0970461) (w 0x54c0c3445782b2 0x11660ac8458830f 0x6ca114c1570451 0x54c0c541b382aa)) (q (w 0x1dee29a877a8317 0x20923fcc2c70ff1 0x14c442e482582b2 0x20f61dc883c90bb) (w 0x210243ec53310f9 0xb0445648418a62 0x23761638784915b 0xbba178c2dd05e1))) (q (q (w 0x132c3c942dd85ba 0x1e4e261879685df 0x212a133c58b04cd 0x2ec4484797858e) (w 0x212e2c7884c8177 0x21a2404c2791011 0x182c2d0484d884a 0x91e16182468b43)) (q (w 0x10f2434c5930871 0x10c443a4891885a 0x237e217810490eb 0x1f72470c4af09a1) (w 0x162c43c47dd82aa 0x16662cc800090f3 0x56a000c5970001 0x16c4000415b8b3e)))) (q (q (q (w 0xb7e2d682de8003 0x3a2cbc5a30b31 0x584007415382a6 0x5660ac800e82c3) (w 0x3a0aac155001d 0x57c007415782ae 0x1666305800e82bf 0x3a2cfc635001d)) (q (w 0x18ec00745a38c7e 0x16c62f9800e8b5b 0x3a2f9c641001d 0x16e4007460b8c72) (w 0x1e0038168801f 0x5a2005c00b02d1 0xec4280400d801a 0x1406261889a82d3))) (q (q (w 0x21e22dcc11d10e9 0x12d42bd46358a46 0x6e40b187ba8c73 0x18fe395863b8952) (w 0x21941db87c50891 0xe7c208850707f2 0x55a320c45705ce 0xd523ddc00b000e)) (q (w 0x27439a47c58986 0x2843f04875800a 0xa5428748798012 0xe8c22b883b1137) (w 0xa8c32346418c82 0x16042c6865711c7 0x239e250872a91cb 0x2142320c52f0c81))))) (q (q (q (q (w 0xec42874851875e 0x1e942bd48e98a12 0x23b6260857e91d7 0x1832477c4b70af5) (w 0xce443248f1820e 0x12a2479c2e70822 0x6e627384ef0372 0x15fa47ac2790595)) (q (w 0x23e632488f7898e 0x23ce320852d11e6 0x225447dc1bb094d 0xb9c1cf88f2912b) (w 0x23f6477864e91e7 0x2322476c8ed0ca1 0x4f422748c986d2 0x6ca47fc4290706))) (q (q (w 0x14942bd49018086 0x241626088cc9207 0x2c00680070c4d 0x12dc46488ec920f) (w 0x2cc08148c98c92 0x43c02f81851082 0x3b430686270bea 0x16ec44980df01e2)) (q (w 0x15fc263864910be 0xfe41d483ff0a5a 0xc6419d48ed8826 0x17c1b4857711da) (w 0x16ec26386490c1a 0x15fc260865110be 0x14b420988dd0c8e 0xe8c1fc48ed8c82)))) (q (q (q (w 0x23cc20983251213 0xc6418d88c89217 0x16ec30683a307f2 0x1904296864f10be) (w 0x151c2bd46418826 0x30406186269193 0xf9c46a85d8921b 0x112408586410c8e)) (q (w 0x23cc4768413089e 0x96a320c90b0caa 0xc941fc48ed8322 0x243e18083da9217) (w 0xe8c1fc831b0eed 0x190647986410826 0x1762479c45509e9 0x9bc29f49118502))) (q (q (w 0x2456261857e9227 0x245e2a9849709d9 0xf6248cc4b109a1 0x7c0a9491b8166) (w 0x236e46d857e923b 0x247e26085350afd 0xf4a490c0450c4d 0x14dc1fc857f069a)) (q (w 0x23ec2ad49238732 0x11244918392924b 0xb9c226889311a2 0x144c46248d18e8e) (w 0x14d417f86dc9247 0x1164491864d098e 0x194432a865310ca 0x195a456c8ad0c8a))))))))) (q (q (q (q (q (q (q (q (w 0x3bc31388ad0546 0xff446e80490c8e 0x23441ee83ad07f2 0x22b63a382e70c82) (w 0x23461cc8537113d 0xf84449891f0fce 0x22b63a382e7115a 0x2376327854911d5)) (q (w 0x23ae32086530a42 0xf5c01280990c4d 0x24a62a4857a924f 0x124313492b8c9e) (w 0x941fc83fd0132 0x24be1cc892d87ae 0x23ae45688eb0ca9 0x1484327854911dd))) (q (q (w 0x1f9c32486410ca6 0x22b432a88eb0e8e 0x2ba456c2e707c2 0x200c1de40af853a) (w 0x193445d8483015e 0x1c6429985370132 0x14840a2813f125e 0x1f9c32883f90682)) (q (w 0x11341fe87770892 0x1ffc05e8626815f 0x9e436947198e32 0x2bc32387190bb2) (w 0xdf41a086510b76 0xff402487770fce 0x1134085865307f2 0x153a057c3990892)))) (q (q (q (w 0xf8405746d38932 0x1d1c1738641115a 0x127439040af8caa 0x6dc107449d893e) (w 0x1864433420f85b6 0x1866293857a893f 0x193238cc0a310e9 0x841ed4721918a)) (q (w 0x10de21b86508e8f 0x63c401c3b51091 0x14cc24284749093 0x61a43ac2f70982) (w 0xadc2fa48ad817e 0x22ee09881250c8e 0x23ae1438285120d 0x23be276830f09d1))) (q (q (w 0x14bc28a839b0a0d 0x24c605f83d8925f 0x241a28bc5170a11 0xf6a158c2b1040e) (w 0x21a499c301017a 0x30c48749358656 0x3440698086921f 0x21941f7825f0656)) (q (w 0xc2423985bb0dc2 0x143c1ed85b9076e 0x304306807b0a16 0x249c4878627013e) (w 0xfe41fe80df0092 0x193432286530746 0x147c29185250a42 0x10cc32a833911fa))))) (q (q (q (q (w 0x14bc496407b880a 0x247c32640d18746 0x10dc29286450a46 0x1ee32a88fd00f6) (w 0x1532069c3f3031d 0xe8c1eb425f8a26 0x14843228653017e 0x176447e851f0a4a)) (q (w 0x195403d83dd07be 0x10de01881a480f7 0x194a493c23101b1 0x11da42ac07b10aa) (w 0x10f2496c47f0616 0xaac0d9493786ca 0x1fdc23e49398536 0x24ee22b885c8fef))) (q (q (w 0x228628e86fd1141 0x24f632b85470c9d 0x24fe299830107b1 0x250614d822f0451) (w 0x18324a1c2f905cd 0x115c44d494591be 0xfbc05e83db0602 0x189c43282e105ca)) (q (w 0xff41fc804901de 0x21541d1852f01a2 0x10e244dc4330672 0xf4c1f485d91176) (w 0x141a45dc52f080a 0x14bc17b84570aae 0xf7445d49478746 0x24f43a0894707a6)))) (q (q (q (w 0x226c42a852f0746 0x2e4313407b80f6 0x20fc2274855817a 0x21e605188789137) (w 0x1b1426a84990c9d 0x22ee320835b0712 0x24e06d809301b9 0x24f644d83e10899)) (q (w 0x11241c38381015d 0x151429088fc928f 0x23f632a86570ca6 0x194425888bb08a1) (w 0x19041f286570e2e 0x22ee03d864b11fa 0x19541d1849f07ad 0xf9429786470cae))) (q (q (w 0x22ec08588fd0c82 0x6e224fc07b0c96 0x22ee17084c1090a 0x14bc22883070d81) (w 0x192c47e864107ca 0x2cc084494980f6 0x16ec02f83a307ae 0x252408581470c1a)) (q (w 0x23f4320852f07ca 0x127e03d864b093e 0x127c0c784a111b9 0xb9432a86530a42) (w 0x237603d864b015e 0x195432985211255 0xf944a386510962 0x105403d864b11ba)))))) (q (q (q (q (q (w 0x237603d864b093e 0x23f6298822304b5 0x19041f280d111b9 0x237603d864b11ba) (w 0xb3a320c3e50c81 0x105446e47f98ff2 0x1ee03d864b093e 0xb9a24fc40b0875)) (q (w 0x10ea20fc41f0836 0xbe41ec48dd86ca 0xe5c18c85949257 0x24fa2cac3fd07fe) (w 0xcb436449478186 0x39c1fe46c9876a 0x252e02b80889293 0x36a4a6c22104c5))) (q (q (w 0xb94057494f8062 0x2cc45e495185c6 0x254e1d4850e917b 0x24624aac4cd0afd) (w 0x2cc46f49198932 0x256619682e692af 0x228a4adc8c90c9d 0xc062495d8446)) (q (w 0x258620a844892bf 0x11d24b1c1190c19 0x23c24b2c4c705f6 0x1b7c1ec48f180b6) (w 0x19c31346df85fa 0x1ec47c496780d6 0x25a62a4863891f3 0x25b6326896b8c9e)))) (q (q (q (w 0x24841ab48f991f2 0x248617d87270dbe 0xffa478c0df11e1 0x2741ec496f883e) (w 0x248646782fb1242 0xf7c1ec88550bb1 0xc456485587ba 0xf7c42a83d90bb2)) (q (w 0x30443e485587ba 0xb9c31381870732 0xc4c18d8321003e 0x131c490872706ae) (w 0x292456c19705f6 0x144c3a549218152 0x25c61a083f88e97 0x23e24b9c6390c99))) (q (q (w 0x23e632986550a42 0x50416d82010561 0x1484299896c8563 0x23e647c86530caa) (w 0x61a158c8eb0561 0xc9c41848eb803e 0x18344b1885a864f 0x2fc48685d90642)) (q (w 0x216e059807b0c92 0x151c42d89030c89 0xe8c43e864f0f4a 0x195c32a88f90c96) (w 0x256a42dc07b0c92 0x216c32686cd0a46 0xff242dc6550cae 0x238a4b6c50b013e))))) (q (q (q (q (w 0x192c42d8439118e 0x191417d893090b7 0x231e29185250c9a 0x19241ee82fb0d81) (w 0x256c32b48e380f6 0xf741ef85d9118e 0x238c366807b0c92 0x195432588f910b6)) (q (w 0x1b043ea80d0918f 0x192442d83dd118e 0x139a360c8f900f6 0xdc43dc47d58652) (w 0x20de1bb88368f73 0x1c9a401c80305cd 0x2454324485b8636 0x18ea360c6c100f6))) (q (q (w 0x1f540dc463b8652 0x18ee31d872a8fab 0xa6a395c48710d9 0x14bc360486d844e) (w 0x227445646c191f2 0xbec4b2847f0902 0x1e942a28618913b 0x231e29086548c33)) (q (w 0x259423f848710a9 0x14cc44e485585f6 0x186424c864d098e 0x192432784590f4a) (w 0x195c328865300f6 0x1954289853c8c33 0x231c29989650902 0x193c32b854512e6)))) (q (q (q (w 0x14f603d8649118e 0x130c29988550ca9 0x192c463853d12e6 0x195c2a2807b0c92) (w 0x194c30c84590c9e 0xef628c83bc8a7b 0x183431389571015 0x1de41fe80df01ce)) (q (w 0x17d4202852f0746 0x14f403d86490816 0x146632586c10cae 0x233a30cc3a91291) (w 0xbec29983d9013a 0x28404c887c90ab 0x11d418986dc913b 0xb94250818e918f))) (q (q (w 0x21f406f88bc91c7 0x23c41ac493187fa 0xe64173831b0e5a 0xc3c17d84c71262) (w 0x11644b2847f115a 0x1b04202853305f6 0x1ec32484c70a32 0x1934293896a915b)) (q (w 0x2512456c653115a 0x24c606f887d0166 0xfbc17988bd07b5 0x1b544988457125e) (w 0xfe41fe831b01be 0x192c29780d10746 0x146445686c1080a 0x23da068c07b0c92))))))) (q (q (q (q (q (q (w 0x212c2dd45198a5a 0x22f6466853c915b 0x189a498c9671151 0xd541ab832105fa) (w 0x17d429e86191262 0x1b0420286570816 0x1ec324864b01a2 0x15ec28f86f09263)) (q (w 0xfe43bc83410c4e 0x193c1738547073e 0x17642dd837306f2 0x14f430c80d112c6) (w 0x1ec324840b0bea 0x1b04202864b0cae 0x229c32784b51262 0x22f4326864b01a2))) (q (q (w 0x193429186548a7b 0x186625584c70af6 0x195c32785470a7a 0xac229ec07b0c92) (w 0x183408f8647056a 0x34429e89630bb2 0x34432588a90c96 0xac620b844e81a3)) (q (w 0x42c1df88f107f5 0xc6c227835106aa 0x25441e888070826 0xad603d864901a2) (w 0x1f2c02d80b30475 0xf44179835706a2 0x42c03d864912a2 0x11440688413015e)))) (q (q (q (w 0x25441e882b50892 0x8ee068807b0c92 0x8ec32785470c31 0x8ee32b807b0c92) (w 0xad61d182f307a5 0x1054224864111f1 0x3444a883d10476 0x195203dc07b0c92)) (q (w 0x219203dc07b11ca 0x10543f340d18732 0x14f644685f48477 0x22b230cc36509ad) (w 0x159429e810b0276 0x154209dc10b00f6 0x191229ec56d0aca 0x189e16181191222))) (q (q (w 0x190620582a10be9 0x16ee2dd836d0875 0x241c2fa82070226 0x1594306829d0542) (w 0x1ec32082db036e 0x159421c46498ca2 0x192c324810b00f6 0x5042dd46c18cae)) (q (w 0x1b0432a83df0bb2 0x42c328807b0aca 0x16ee32b864b0c92 0x176432a83df0275) (w 0x16ec20585f5026e 0x192c32b86510c92 0x159431384388277 0x16ee320860d00f6))))) (q (q (q (q (w 0xf7c2ec82811125 0x4ec03d85bb0caa 0x54a09dc6570c96 0xf622ddc023013a) (w 0xbec37a45f585fa 0x189e20588688c1b 0xf62320c2790cd5 0xeb4371464991ae)) (q (w 0x192e40582fd07b2 0x2082360c3df0cd5 0x151c13647cb895a 0x20860f382cc84db) (w 0xb9a139c2730595 0x56a453c429084a 0xa6a0efc1df03c2 0x2c39f41e1845e))) (q (q (w 0xeb44b648a9801a 0x21f2456c3b5076e 0x22b41f780b9074e 0x198c2998762917b) (w 0x22a246bc665096a 0xeb428348a9800e 0x1a40ec43b7876e 0x23c60ff81d691cb)) (q (w 0x11ae23584e503b1 0x199247cc06f06b1 0x76a488c667095a 0x20aa498c4e30316) (w 0x2841fc482b876a 0xc8c201494587fe 0x254604e89499076 0xb6a4abc11f0c1d)))) (q (q (q (w 0x183a4adc207050e 0x46430749638226 0x25b603681d892d7 0x25ce15982af1151) (w 0x1cfa4bac1970315 0x254a4bbc06b00ce 0x7524a9c73f0df6 0xa74454497982ee)) (q (w 0x6dc276497b853e 0xa1414388a892fb 0x260602087f092ff 0x260e31180f504cd) (w 0x11544c181c31091 0xc642b5857509e6 0x1b543f2815107ea 0x70e21787cf0636))) (q (q (w 0x1884283851104cd 0x1f422e84570386 0x1b543f2862307ee 0x70e21787cf0636) (w 0xbec3f888290fed 0x70c30d84c7113a 0x1b5431187e504de 0x158c18d832107ee)) (q (w 0x10bc3e7807d0ae2 0x1f42bf41c387ba 0x4a609485f084cf 0x1fde1ed883312e1) (w 0x94419c0f10fe1 0xfe420183b50132 0x1f3c17383990fee 0x30c3f4497180fa)))))) (q (q (q (q (q (w 0x70e04c81c30fe2 0xd041e986c907fa 0x1f43fb89710642 0xb9c1cc86170f9e) (w 0x1fde3e7837306f2 0x3d4462843511c1 0x10d631184830ac6 0xbf4405801d06a5)) (q (w 0x100c077883291c3 0x1f3c3fb88e112e3 0x1ecc312498380fa 0x3c4026872d034e) (w 0xb9c0a8878d00a2 0x15d4033835305e6 0x1f3c39387890ad6 0xe8c1cc861f0fee))) (q (q (w 0x1ac1a940519306 0xe944c147b385fa 0x19c3e280509307 0x1f3c3d989830fe2) (w 0x1ac1ab40518fee 0x24543e747c585fa 0x1d041fe498380fa 0x142c0b2851c930b)) (q (w 0x11d423e8459030e 0x26260b581c0930f 0x1f3c26387010f11 0x187c13782671317) (w 0xf4c31183dd1306 0x30c3f8498d80fa 0x26343f4498f8182 0xf6c1f487e5131e)))) (q (q (q (w 0x144190807d07a6 0x16524c6c7cf05e6 0x1e342b585710aea 0x18843e284c70f12) (w 0xfdc1d183f10fe2 0xc843fb898d074a 0x165602881510f9e 0x1f41e981c307b5)) (q (w 0x225a0e1c7cf0642 0x117422b892f0f1a 0x186a44bc5710aea 0xba4311889705f6) (w 0x1d041cc83fd0386 0xc6c30b859505ce 0x260c30f87cf00a2 0x143c21a86208b2b))) (q (q (w 0xe943128499013e 0x214c3c6886e886b 0x115c3f882e7086a 0xbec17e82f30f12) (w 0xc6c18c861700fa 0x165431287cf0642 0x1440a889830c3e 0x248c2878620886b)) (q (w 0xf6c1ee809b0c46 0x169244bc3a507a6 0x248c31083a310a6 0x1f94312862307be) (w 0x115c44b87f10de2 0xc6c30b807d08ba 0x187c02887cf0642 0x10d42ca86251306))))) (q (q (q (q (w 0x22f4189898690a7 0x26c4638459115a 0xe9442a83db131e 0x1f141ab87f100da) (w 0x225e3e7807d098e 0x1e2442983f70385 0x260c2ca8435112e 0x1f3c3fb80510642)) (q (w 0x1041fd40518c2e 0xc841a883590d92 0x1bc03887f08387 0x10d6241862287f7) (w 0xf2c27d45958f92 0x187c2ca87cc8797 0x1f3c13384c30996 0x14602885b70c2e))) (q (q (w 0x76c2cac1a70929 0x186c26382668f93 0xf62028c7cf00a2 0x1e6a3fbc3d30b76) (w 0x25c2429c16303e6 0x1f41ed880b069a 0x9244bc7cf04ce 0x3c43f888e10d92)) (q (w 0x1f3c03e83f50132 0x9bc4c548ad912e 0x1b543f2c69d0fca 0x263c1e987e907ba) (w 0x20ec2018321069a 0x99c261869900fa 0x225c028842f0f9e 0x22f603387f0869b)))) (q (q (q (w 0x1f92456c8ad0699 0x1fa401280bd07ba 0x22b43bc898f0fe2 0x1a6444b834d0132) (w 0x1f3c03e82670986 0x1a7a1a6c051085e 0x1f9624b84991092 0xcbc3d986c309a5)) (q (w 0x1a7c0c781bb094e 0x1b443f288c50a26 0xe642ba85630d3a 0xf74028842f0d36) (w 0x54426583f7099e 0x131c3c4834d0746 0xd341d288330f9e 0x131c463426784ce))) (q (q (w 0xd341df87cf00fa 0x1f2c34f44cf899e 0xc643f2848e912f 0x133c3c4878d07fe) (w 0x15d4133815108b2 0xe8c028842f0ad6 0x15d43d64267869a 0xc4c3c4878d0ad6)) (q (w 0x54422c82e710ea 0xe8c18c831b0dc2 0xe6413386990986 0xd34028842f0f9e) (w 0xd4441b8704899f 0x1a6426184cf0e0b 0x10bc3e783bf04ce 0x99e1a6839900a2)))))))) (q (q (q (q (q (q (q (w 0x1cb4361889702a1 0x743f8804100de 0x1f42b183d906b2 0xd6c133834d074a) (w 0x1f3c1b8869906e6 0xffa267c051085e 0xbf43f887ad81e2 0xb9c1d287cf099e)) (q (w 0x1fc2267c34d0732 0x1b7c1aa86f78dee 0xe943e7807d099e 0x1bda267c267069a) (w 0xbcc1ec8359003a 0xe943e7807d099e 0x1a72267c267069a 0x3c44c787e9105e))) (q (q (w 0xf643e68051085e 0x1bde03e87cf05e6 0xf341a9801d1301 0x1f961a683a50f9e) (w 0x1f941ec82fd1065 0x1f3c1ff83a500fa 0x4023f2c34d04ce 0x17407685fd021e)) (q (w 0xdcc1ec85c30166 0x1bdc17387e5068e 0x1e243e680df0f1a 0x131c26583ff0d32) (w 0x1f42bc84cf0986 0xe8c028842f0f9e 0xd1e133834d0732 0xe5c2b5857109f5)))) (q (q (q (w 0x218c3c4878d0d36 0xb9c17987f70686 0x1f3c19083990636 0x1f4028842f04ce) (w 0x133e1a3834d0746 0x84c2cac5950535 0x218c3c4878d099e 0xe8c2b585750686)) (q (w 0x1fdc0a883f70632 0xe6418d82e705e6 0xc8403e8267069a 0xc521fbc7cf068e) (w 0x12043c487cd0f1a 0x1b7c18b84c70996 0x263c00b87e907ee 0xb9c3f882f307b2))) (q (q (w 0x99c1a3831b0642 0x1f3c03e85710aea 0xd341d18399074a 0x10bc3688698802f) (w 0x15d4231426780a2 0xd341d1878d0ae2 0x85c27d43158f12 0x6a40d5859b0002)) (q (w 0x1a4c33f856b0ae2 0x54434d83970c62 0x10bc1a683a30f1a 0x1e240b8816d00a2) (w 0x1f3c03588bc8003 0x1fac0b6c34d074a 0xb742d485ab0002 0x99c18a817108c2))))) (q (q (q (q (w 0x132c02d86990f9a 0xbcc1a883530986 0x15c42ba8741060a 0x144217878d0672) (w 0x1f3c39387890746 0x61a6801707e2 0x15c43f581a70795 0xfcc34d83970ad6)) (q (w 0x144217878d002e 0x16c3c4834d0746 0xfc43e7872702da 0x1a620b6c34d002e) (w 0x1f42bf816d0986 0x5b6028842f0f9e 0x130c34c825f0d39 0x15ac2b1816d06aa))) (q (q (w 0xe8c0a884050d36 0xd3400b83f10f9e 0x14421780010d3e 0x63e7807d0ec2) (w 0x135a0a8c98910c5 0xd2c0a8816d8da2 0xd6c2ba85790ac6 0xddc34c86c300fa)) (q (w 0xde42e187cd00ba 0xe6400b832d05ce 0x10bc3e78001069a 0x158c0b6407d80a2) (w 0x1a64361835b0aea 0xd64263837906ee 0xb9c17983f100fa 0xe6400b8001065a)))) (q (q (q (w 0x1f3c028842f069a 0x132c1fd835880a3 0xcb417382f300a2 0xe6400b83f10002) (w 0x63e7834d074a 0x6dc00bc22f0571 0x1f604d815680a3 0x100c1ff83af12b1)) (q (w 0xd5a0b6c30702a3 0xc2418141718e12 0x85e1ed83d70357 0xe8c2874267874a) (w 0x141c119850e85bb 0x6c44a042338746 0xc160c082608607 0xc560aa815303b5))) (q (q (w 0xd1e16c82cf0199 0x11d423f8197030d 0x202c1d683d8830f 0xdfc2e1434b85fa) (w 0xd360f381e50d32 0xf2e2b885790491 0x11fa1fbc4c70f55 0x5b41aa43fb85f6)) (q (w 0xbdc173416d86b2 0x61e17d8186885f 0x21f2267c1e711b1 0x5c617d882302e2) (w 0x1f42cdc1550535 0x11be23784568b53 0xf6c1eb80210355 0x7c010847e8357)))))) (q (q (q (q (q (w 0x19fe05183d68c63 0x124a349c40507fd 0xbd410c44938632 0xc2c1ab42198986) (w 0xdde26183770372 0x1142361c42507a1 0x79416646f787a2 0x15ac2b888f28e13)) (q (w 0x1e3622a84f68f13 0x16da3d5c56b0ae2 0x17023e6c06100c6 0x1f363e6861500ba) (w 0x183a3e7c36909ad 0x4223f2c2c50582 0x4742df47e980c6 0x17ea3f5c6710c22))) (q (q (w 0x13423f8c691111a 0xe8c28344d18b06 0x19bc03186108a0f 0x2c00385a2905f) (w 0x7d40f780069067 0x7d40f787ba90c7 0x2c003859890eb 0x22a41618897801a)) (q (w 0xa1c14282811153 0x74c264818a915b 0x54c0ea48bd83ae 0x2316005800702aa) (w 0x2192456c29f1159 0x10448e48e18996 0x224a48ec1d703aa 0x3446247e58fca)))) (q (q (q (w 0x1bbc15f87529127 0xb4609382d08ddf 0x225a3a9c3690f95 0xb442f848c5836e) (w 0x7b444b85650552 0x2566077829a85a3 0xb442db80650b32 0x6b40ea817f03ae)) (q (w 0x6ec3cd42d1912e 0x60412682d10c3e 0x6b413288c503aa 0x3d429f42d1912e) (w 0x15cc2b282230c42 0x159429f479b8c46 0x142431048c58ae6 0x1e6c462851101ea))) (q (q (w 0xaac3cdc6230906 0x1314412861b0c3e 0x225c168857d0992 0x9f43c282650c22) (w 0xb4645686ef0506 0x1c4b8c00d0e39 0x20724c0c1ad0362 0x25c24c1c5730aca)) (q (w 0xaac4b8c0070016 0x9f414182d1057e 0x1d4a4c3c8ad0dde 0x131442947538aca) (w 0x144c4c1867710a7 0x262615f86730cf6 0x1bf628488e90df9 0x99422b89890cf2))))) (q (q (q (q (w 0x24724c4c2bf0cfa 0x9544c4498b81de 0x19e212ac181049a 0x260c28885131106) (w 0x131441286730cee 0x9540ea857d0992 0x261c33e81b70376 0xafc33d898112e2)) (q (w 0x1bbc13e828305a2 0x95645682650f0a 0x1eba168c4c503a9 0xd9c21d48ad898a) (w 0x6640c981d4930f 0x263628989829313 0x263e0cc819303a5 0x26461b3836d0d15))) (q (q (w 0xcf24c9c8250a11 0x13242bf499586d2 0x127e1b3849e932f 0x24f24ccc1cf0afd) (w 0x15fa3dbc1fd0f6e 0xe9c10b499b8a5e 0x14dc0bf8262933b 0x26861948806933f)) (q (w 0x22224d1c0451195 0x15942a049a58816 0x130422b45418ae6 0x15dc1b1833c934f) (w 0x11440f43638af2 0x18ae31582da9353 0x1bba4d5c5db04aa 0x225a4d6c25505b6)))) (q (q (q (w 0x26b40fa81ef053a 0x26b637787e50ba6 0x1bbc4d682c31355 0x324d5c7e5037a) (w 0x26b60f781f5053a 0x26be39f82c30b31 0x26c630b82c30cbd 0x26ce33382c30c3d)) (q (w 0x18841ef80f50a81 0x159444449b58c46 0x102c4d5810d0af2 0xb0c2fb82a30cda) (w 0x26ca444c6ef0542 0x1bbc33187b71306 0x144c299857d0cd6 0x19ac336852f0cd2))) (q (q (w 0x99415187e50586 0x222432f82db0342 0xa7445482c30cd6 0x1d623dbc6ef053e) (w 0x1bec37e4889880a 0x19a24dbc009000a 0x26cc33189b7131a 0x15fc26284c9104a)) (q (w 0x19ac16d82650f6e 0xa8c3f282c30cda 0x260c30d47b78dde 0x263626284c91366) (w 0x18743d786d31365 0x159431080f5131a 0x188c13786250ada 0x153a4c6c1a10c1e))))))) (q (q (q (q (q (w 0x26e624c856d0aca 0x26ee29683a90a15 0x26ec22b852f136d 0x1ebc4d989b90a22) (w 0x1bec0d086250c3a 0xa7445487b7131a 0x26ac377829f0546 0x26ee00480050fca)) (q (w 0x26ec2be8825136d 0xa8c4d587e5131a 0x1bbc14f829d1152 0x1ede37782db0f6e) (w 0x7bc0fa829d1151 0x1f9437787b7136f 0x26ee14e86ee8f6f 0x26962bc85651349))) (q (q (w 0x26f613684050e15 0x15944c482970cca 0x25ec0d088ad1366 0x1f942a586ef053e) (w 0x264c14a89bc937f 0x260c28885130cd2 0x15f426486630cca 0x19ac1328565137e)) (q (w 0x25ec0d088ad1366 0x1f942a586ef053e 0x43433589a50cbe 0x1bbc4d582a10bee) (w 0x1f940de862b0586 0x19b2315c2c30dde 0x1bbc31589bf8546 0x7d4454462b8586)))) (q (q (q (w 0x1f944dd862b03de 0x94062462b8dde 0x26dc3f249bb87ae 0x60c0ec49b78dde) (w 0x120c23149c18c62 0x23960ba88e488c7 0x6b40d88155112e 0x1a403281529387)) (q (w 0x270e4e181d703aa 0x2716205826d0c39 0x159414b89bd0c39 0x126445749bd8c4a) (w 0x186c30e86150906 0x26f40ea84c90996 0x15dc2b289c50c2e 0x22be31181930c4a))) (q (q (w 0x26f603480650b31 0x209437e8293131e 0x22bc2db89c30afa 0x6844c688ad1366) (w 0xa8c14e88970be2 0x26dc16d829f0542 0x26ac37787b70c56 0x1a40e947b78fca)) (q (w 0xb9a457c1f702ea 0x7624c6c3830712 0x225a4d5c01d0046 0x135a4e2c1f903e6) (w 0x1dfc46444d78966 0x148c31148c98c3a 0x272601980d6938f 0x22ee171883f1175))))) (q (q (q (w 0x186a3c7c4c10f1d 0x148431149c7938e 0x13c4260848a9397 0x20fc22449cd89da) (w 0x27463c584f6939f 0x18724e9c4c50afd 0x143431046398c72 0x275e1c582e693ab)) (q (w 0x11824ecc0ed07f9 0x160c48c44618a4e 0x276e2c183c89233 0x27760d083130919) (w 0x1afa4efc4c309dd 0x1dbe3b7869f0b16 0x12324f0c5370bb5 0x9fc16d49e3861e))) (q (w 0x279e24b854e93cb 0x74a3bec4c90ef9 0x16624f4c17303ea 0xc2c44f49eb8182) (w 0x10c0ea49ed87a6 0x21c438b49ef83b2 0x80c44b49f185c2 0x9f38412)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1835103),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,1135012671227527324),(18,135254427451527),(26,954875282531164297),(40,1135012671227568284),(61,95663820357678),(62,98416425255046),(63,135797739970659),(73,8154433759264942268552),(74,105560230273079),(87,8301953677456122576942),(93,1107986124989735047),(102,12885680192),(104,120960574931148),(105,9335142502163457663131),(122,138546317778974),(125,14832279698),(148,702614870398582801),(157,76171182081789449672048686),(168,114912522731674),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,14905419600110310195234),(174,92918531571846),(175,95117554827398),(176,99515601338502),(180,16443400371),(182,1071970524324905102),(184,9076870067983899345038),(195,609138438938087855067531427974),(196,1035923583082487942),(197,1035927981128999046),(198,68726725271644),(199,1139543762471190740),(213,9076834027641941180559),(217,95669055742090),(220,9298244511517264969932),(225,8781627575667500040331),(239,122105197422654854925770786),(240,12148097178),(241,16576872562),(263,72542670448848202592682128),(266,7785075503138874343474),(267,9076834027641941180550),(268,1085481323139809415),(276,1089971177462849682),(280,116560246309013),(281,135256239521973),(285,1139543211977146575),(290,16576823350),(291,4353683833214512390166),(298,12416393279),(303,316950433490470860305430569052),(307,9076834025439159804038),(310,576529479364337756),(313,4722911454162846130208),(325,8781587041617827709063),(327,6604483882421530288226),(344,123709018079389),(346,1108019113493127369),(360,1085464278964977830),(366,135256239521970),(367,14942313105852063088706),(375,113811266068619),(376,1468229558448218118),(385,8929043883025207804043),(386,9076838516946374090902),(394,8781438389294415822982),(403,121510599155912),(419,3752684056113453086895302924173344),(421,1108002620214263943),(422,67707557569739948162424879),(423,864792845361717400),(433,2914914364906042171406),(443,9298244494472955633806),(475,1108019114164297941),(478,623994927929458630678025765012),(484,38690238422653799192395856),(485,427872754617073686),(488,123709286916303),(507,1040445877024571527),(509,9076870067985174880422),(527,14832697501),(535,127007821758663),(538,62129454243870),(539,70124486732194071539032209),(543,37783433413511580656222258),(555,1884387),(556,1982691),(560,4243246590093725286470),(561,36574359983911165934452774),(565,611615225969309282014487502990),(567,16040878279),(585,7489927593561005318186),(590,20771479616325677961960456857401491490),(591,316950432568012039633368227857),(615,316946804609817446647224074265),(616,4612194985665668907088),(619,4722875446807511826479),(625,932341341543014542),(640,1085491219147604103),(643,135256306770146),(651,9335160520411197120690),(652,16309346511),(653,544971293200941088),(670,68727262117951),(672,544999332492337208),(678,38690238463189494776291420),(714,53802881119525335676502090),(715,15089733908562725388294),(716,80273610948638),(717,801725405866311814),(718,8596759265629327753272),(719,1035908187906162790),(720,7637740267719808303134),(721,1089951383434608754),(722,9298267032263778271442),(723,15052993570294320398402),(724,693637365541978246),(726,1080944184179867760),(727,36573806500493921026777110),(728,702641815480746012),(732,3579024168757156331537),(733,116009685147786),(747,684627416971264024),(761,80273610948728),(762,1108004269481705607),(773,80273610948714),(774,113812809629815),(777,83567246254135),(780,38689795687281932074868784),(787,37782510954694209209368605),(789,100066296061983),(790,1085491219147604166),(791,927821796849270862),(792,9076870067985174356103),(793,1035929630799093894),(794,4464621029226963206169),(796,38690127764703505908482078),(797,76171219038348335122047176),(799,76171219038348335122055368),(800,819690870134980633),(801,1135006073687965820),(804,609131786857184954980095352846),(805,9076870054785934540935),(831,1108004267602657427),(841,13557252189),(864,819708464468508697),(865,1013431426220679325),(866,864786795631353905),(867,126457662546031),(868,14832836817),(869,4464621033075656900678),(870,131956831797359),(871,38688024583651682209234961),(872,1035951067181686880),(873,4722929499901061374059),(874,14564294809),(875,3468280637427441385486),(876,38690127764709004070862910),(877,38690127778219802952974398),(878,74357793415438794904633542),(879,9076870059737629712519),(880,119311240405195),(881,8781627576767011668110),(882,8892402629996791324848),(883,116562259992721),(884,954876934080757899),(885,1108019111345447062),(886,38689795484596856347287584),(887,12886392895),(888,1107997671807983751),(889,131956831281259),(890,15436529783),(891,1013428677642936480),(892,1008885485730537503),(893,133602676392070),(894,9298267032263778050226),(895,135253957615766),(896,4464621029226829250616),(897,936862535705477262),(898,8892402616801443791046),(899,609136019315345003808002588806),(900,4722659250933439135761),(901,123709823385754),(902,1949879),(903,576496489652813855),(904,65289669010057027776749704),(905,1013424278857842841),(906,1949927),(907,1085491219751575712),(908,9076834028190153687187),(909,1134987379708313724),(910,864771402066083904),(911,1008886590141939808),(912,69519654639778162639831086),(913,123709890896079),(914,1139534414675976345),(915,127007553347786),(916,139103322218696),(917,8892402629997193863337),(918,139102114128026),(919,8781690611216795689130),(920,16309223622),(921,38690090848701209583083568),(922,74357424232830200660017286),(923,9076770977247359787211),(924,38690090871222504912248857),(925,101167352135830),(926,113261912449102),(927,819735405792378934),(928,16980353224),(929,1008911881861857337),(930,106115288473724),(931,1108000967121559687),(932,9298028306845622304814),(933,576529479901274204),(934,7986405406),(935,12214788126),(936,16309403831),(937,37783101309046415134425105),(938,135254426960019),(939,824241204979908742),(940,14765670547),(941,133053792837696),(942,105565331054656),(943,123157517099104),(944,16510476463),(945,2015343),(946,4722929499901061242909),(947,12885958781),(948,12885958686),(949,1071983718867525774),(950,12885958769),(951,16913268865),(952,15033958529),(953,71938761044959085263454342),(954,589327468599550683531280171168),(955,113261375381550),(956,120960373612683),(957,1044962120432017583),(958,1040432130981970062),(959,13825335326),(960,1135007723424800798),(961,38690238445174546309562430),(962,12886327359),(963,13825409119),(964,4280162597888548659282),(965,133047819984926),(966,36876591452328371157786674),(967,1085497268072218825),(968,1071953480082636939),(969,8892375592454766067885),(970,4058499894839288782862),(971,8818327372738400362545),(972,1108004269884358803),(973,5111776354930610179450870729998366),(974,16107036775),(975,8781519474430888452238),(976,1107986675685073043),(977,1085498366644265136),(978,16107552879),(979,123156980162656),(980,38690238458686994794610744),(981,4280162597888548659250),(982,14765605003),(983,9298244511517264707756),(984,6494024117452704669832),(985,936862535503716487),(986,38689795687284129957011473),(987,12215124031),(988,132505379938511),(989,810746350761476242),(990,76171219038348332974309544),(991,37783396483988588099002448),(992,9039481123398356762680),(993,1071970524056371281),(994,1071971074416189575),(995,1067423488820592732),(996,4827646814858508382819339622694986),(997,4722929494952654798896),(998,113259361722383),(999,38689795687281930866655249),(1000,932329795529891983),(1001,16576823398),(1002,9298244511517264969931),(1003,7785075503138941591650),(1004,6309281903255692296206),(1005,123709555335328),(1006,11678343306),(1007,14161641672),(1008,97868213076106),(1009,139104060407989),(1010,12215238719),(1011,1085491220020134095),(1012,28412671625756449282711574),(1013,1008911879311458337),(1014,139102315430088),(1015,1654931),(1016,5111677298569236291862220029673504),(1017,130853629173902),(1018,123709622485196),(1019,1108004268877865098),(1020,594263812443374558039622746144),(1021,33249260347934903160397838),(1022,4353683833214512390169),(1023,945868085222645907),(1024,1080943079768596527),(1025,1139540462661107912),(1026,864726316652879897),(1027,15101272268),(1028,74356022203704008348475417),(1029,1108000970946822279),(1030,123709622444235),(1031,9076811509643871879318),(1032,9076811507994402668691),(1033,4990074464832576766290177739653176),(1034,9076811515141631369419),(1035,106115020226720),(1036,120960843333831),(1037,1108009217284448406),(1038,38690090871222506590363704),(1039,16309108890),(1040,4722875425365827117088),(1041,127007486197902),(1042,16040878255),(1043,15101305032),(1044,135254024446087),(1045,123709890961608),(1046,74357239932043543048708246),(1047,927847080649941007),(1048,121510599164104),(1049,8929034874177625145458),(1050,936862535503896711),(1051,1085498365973184713),(1052,16913440980),(1053,14094540954),(1054,2007261),(1055,132506252378321),(1056,133602945056918),(1057,123709555318944),(1058,133602945089690),(1059,106115221528736),(1060,1139543762471190745),(1061,4169401061505165950993),(1062,8855450584058294812829),(1063,16309223574),(1064,1108019114164330709),(1065,1085497268004839597),(1066,127008090218643),(1067,67624327643168),(1068,4538178282903713300502),(1069,127007553347789),(1070,133605831098551),(1071,1013430876196315281),(1072,38690127778220902934364222),(1073,869293696008708231),(1074,120960373604556),(1075,562985691710423072),(1076,3579091739248066830368),(1077,138554371711148),(1078,133602072543379),(1079,563012083009732682),(1080,123709622419609),(1081,9298244511517265076432),(1082,7121253958802984001682),(1083,38690090871215908446470169),(1084,14161395859),(1085,5756068777307792465944),(1086,127007687565462),(1087,1071971074416271499),(1088,38690127778218153685532734),(1089,1108019665061036215),(1090,33249039131134402605867025),(1091,74357830308926942323482790),(1092,14094065757),(1093,8154037394664548139040),(1094,38690238350587407785787421),(1095,9076622335916782067862),(1096,4722803380417381130272),(1097,8781460923787441963176),(1098,9335151511562608091340),(1099,98967590600734),(1100,553978492052824093),(1101,1085491220020101280),(1102,127007485812883),(1103,9076834030940744958152),(1104,623996137777678498835893469358),(1105,74357424237336549335089320),(1106,15906521293),(1107,123709890822301),(1108,819754099772031039),(1109,130307229155533),(1110,9298244508214971719852),(1111,788223404620783751),(1112,16979968063),(1113,9076622340315030012054),(1114,9076667379610442604710),(1115,74357719601440902302064809),(1116,74357719596934552620417159),(1117,1135039612752502985),(1118,55012618834602977764950150),(1119,28412044404924499362005017),(1120,4722659250934043090969),(1121,4722911454162845933593),(1122,544999333566079032),(1123,74357793415438794904772806),(1124,62264402639651103058673694),(1125,14094516363),(1126,16309403879),(1127,1108012516423385295),(1128,8486475168537720193207),(1129,37783433399998032659595326),(1130,544971293200744473),(1131,12214722614),(1132,38688024583651132520529945),(1133,9076374612095531728958),(1134,38689795628729639025369120),(1135,3578947591070816616470),(1136,1076481271315136687),(1137,1139543762806735053),(1138,8781442908838773792903),(1139,76473450493251992415740104),(1140,1108019114164265138),(1141,819750800968704143),(1142,9076626847213796335785),(1143,1085498367919333552),(1144,8892402596457995182222),(1145,36876591452328371157786706),(1146,4722911454162845958169),(1147,16510673103),(1148,8781582535272575656075),(1149,16108069068),(1150,133603012305062),(1151,123708816728209),(1152,95669055742095),(1153,38690127778218153081290807),(1154,16309428455),(1155,810743601982406702),(1156,16309256394),(1157,120960373629133),(1158,824254399454986286),(1159,1108012516020510855),(1160,131953610055734),(1161,38690090871222505985990681),(1162,16510755023),(1163,596759037696458601511997358172),(1164,4612194984016132833359),(1165,135254427353111),(1166,8781442908838840983698),(1167,16175128759),(1168,64383048328715367900954771),(1169,4612231017211802476632),(1170,1139544862251253964),(1171,534854176828931903333271257224),(1172,38689980177243966513332286),(1173,1108004269079052423),(1174,9076870067985174831270),(1175,139104530219221),(1176,589328979572240649896141635718),(1177,1108012516020265095),(1178,62871706699349633019265160),(1179,38689795628729638756933664),(1180,1139508573937811594),(1181,133606099534007),(1182,132506252443808),(1183,127008089751687),(1184,1089971176791556242),(1185,116561924382855),(1186,14765605011),(1187,127008090022023),(1188,115462546604170),(1189,4219246330294658328979492876402824),(1190,1107986124788383891),(1191,65288783422205408773849233),(1192,927826195768303754),(1193,74357904041833097692495926),(1194,1108017465165201582),(1195,819708462857895969),(1196,11946770579),(1197,869287647553724561),(1198,74357904059848598733832360),(1199,819738705199775883),(1200,139103322177744),(1201,819708462119526429),(1202,1108013067185963215),(1203,7637735753124997619758),(1204,38689980177242316977455166),(1205,819708462119526425),(1206,8781582520977380917393),(1207,111064097464474),(1208,864790096045736000),(1209,869294794916208694),(1210,1049465169229701254),(1211,7637771781922016583734),(1212,8781690607368437842089),(1213,106115087269942),(1214,1085498367919390893),(1215,7121276478450052571190),(1216,7084360468456138932288),(1217,4464634545523806167096),(1218,139102315413658),(1219,38689205319407381053177873),(1220,1071958427885191337),(1221,1071953480082866331),(1222,123709286916241),(1223,833262149740863630),(1224,1080977166776803345),(1225,9076897096180881047727),(1226,34156213111191290666688526),(1227,16510673071),(1228,135251675668647),(1229,1990894),(1230,74357904059860691146924166),(1231,824256600088952967),(1232,130307229163723),(1233,14094033035),(1234,37783396411906800039993369),(1235,16175194339),(1236,133600998711435),(1237,1071953480082710663),(1238,106114751783059),(1239,819735405792378943),(1240,123157516910655),(1241,131953610063935),(1242,76171255296737115659026457),(1243,12215263295),(1244,563013732679901247),(1245,9076770977245547397266),(1246,788210208870621214),(1247,106115086909494),(1248,74357719596934550540116103),(1249,71937727887666722817318942),(1250,1085466478122491934),(1251,15436013598),(1252,65289410570967669760229521),(1253,7986896926),(1254,8892393607402695819432),(1255,1085491220020134100),(1256,599199855605576381422065041438),(1257,16510754991),(1258,9003029036946714148894),(1259,1085484072456257681),(1260,14765670557),(1261,4612194985665601798224),(1262,131957033476281),(1263,1085495067505451184),(1264,135799887020056),(1265,131957033410728),(1266,869295345208991904),(1267,1067423488820592756),(1268,7121267467402373046414),(1269,824241754198818846),(1270,9076847549436611150030),(1271,1071953480082833547),(1272,1085491218744606873),(1273,1085473625149415454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573632,get4 s2573632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27d60ce819703b1 0xb721bbc2e106ed 0x7b426a42dd8a5e 0xb0c30e49f78b22) (w 0x22fe08688be93f3 0x185a466c4c91199 0x1be637c85b70266 0x27ee33383650cb9)) (q (w 0xf42385c4170e15 0x11424fec44f07c2 0xf9441549ff900e 0x259e03689669057) (w 0x25fa4b2c53312c9 0x1be43f5497f8502 0x1fae0a0895a8df3 0x243a395c4c10e55))) (q (q (w 0x160c3e5490f8a6a 0x8ce29782328f97 0x1d2a3ddc00d0f75 0x160c136495b8b02) (w 0x25e6264897884db 0xfea4c9c57d1325 0x30c4cf43fb898e 0x2576298895c933f)) (q (w 0x9ca09dc0010275 0x131423542738b02 0x23762c788dc88d7 0x21623e7c4b10f9d) (w 0x152412f48598ada 0x24c6265893084bf 0x133a39ac5370e69 0x131c0c344cf8576)))) (q (q (q (w 0x189e0958626830f 0x1542500c58110c1 0x116c24e45878b0e 0x12762c588f488b7) (w 0x6fa501c5850ec9 0xaec46c4a05857a 0x276e25689da91b3 0x1bb21b1c2eb06c5)) (q (w 0x16042bd46ed857a 0x1dc0018078940f 0x1e629988ce80ef 0xfea41bc4c3106d) (w 0x14bc15a43fb8a66 0x10b621688dc856b 0x5c212fc58904bd 0x241814171898e))) (q (q (w 0x133e2c884ce8607 0x28020c3c533030d 0x4c424e48cf8a8a 0x23762938968893b) (w 0x1422376c5910dd9 0x1d1a4b4c8e90a3a 0x9944334747803a 0x1b2e25786ca90cf)) (q (w 0x11b6013846d12e9 0x22362bc85651119 0x280613f827b1125 0x282613f827b120d) (w 0x6ec0da872f10a5 0x15943b2472f898a 0x24b424647658ada 0x51c2db447788ee))))) (q (q (q (q (w 0x12361b283690c2e 0x1d82429c5131405 0x7743e5492d8a6e 0x282e23885089407) (w 0x28362e183690d09 0x283e038806f0b31 0x1aea182c5350609 0xc52508c6a70906)) (q (w 0x342cf4a13801a 0x7d40f788630016 0x2c00685f283df 0xcd402c4863800e) (w 0xb44149825880b3 0xa7c14e889302e6 0x285626281fd05aa 0x18ec45583c506a1))) (q (q (w 0xdec48a84ed0c7e 0x13140fe814700ea 0x159448b4a17800a 0x189420584c50ada) (w 0xa842f881fd0546 0x2941d680d8922f 0x52c48b87b90152 0xa4c14b82a100da)) (q (w 0x121c50b89b10346 0xa7c44988ad0912 0x7644f782d1053a 0x28540fe82a3098a) (w 0x5044d285d28153 0x285c4d880a900ea 0x189450a810b000a 0x27bc0ec82a10be2)))) (q (q (q (w 0x22b431184870912 0xa7414f88930546 0x127a054c4c503fa 0x25a20d1c5790aca) (w 0x3d431089178a5e 0x5142e9826f118a 0x16dc30a81a31362 0x188c05489c3141e)) (q (w 0xa4c240848708ae 0x42c16881d9115a 0xa8c3128a150c1e 0xa7c44982a10be2) (w 0x2a626281fd053a 0x2a4462c1970f5d 0xa7c151829d1126 0x1502054c4c503fa))) (q (q (w 0xb54054454187be 0xb6c14f8a008153 0x285626281fd0f6e 0x245c4da4a1985aa) (w 0x115c50b826f1362 0x27d424384890c46 0x1314004809b0f5e 0xa7c14e88970546)) (q (w 0x2a42e9860f03fa 0x127c30a4917942a 0x51417785b71362 0x159406289af1386) (w 0xa8c312810b0af2 0x26ac15085f1053a 0x7f42628a150152 0x144407a89d4893f)))))) (q (q (q (q (q (w 0x1ebc24384570eca 0x27448b81451362 0x2a4262849f0136 0x225c1518625142a) (w 0x17c40fe829f053a 0x3d43b2449f8542 0x14c43b2c6170c42 0x121c244825b142e)) (q (w 0x27bc45682930b32 0x127c3cf817305a2 0x189444b85f11356 0xa7c151829d0542) (w 0x7f450a80a91432 0x1b44a440a9898a 0x121c2448a170296 0xa84006879f115a))) (q (q (w 0x7f414f82a3053a 0x26405b8009098a 0x121c50b449f813a 0xa8c4bd848913ea) (w 0x13bc48bc009098a 0x2a416184c503fa 0x26d42228758936b 0x22324dac49f013a)) (q (w 0x1b06151866d0d82 0x26d432f80b90bb6 0x42c05482c30bee 0x280224fc2a1093e) (w 0x7f416d862b0e5e 0x7f4397462b898a 0x5cc4f7815c8e5f 0x26ac397829d1126)))) (q (q (q (w 0x18ac24f81fd098a 0x207c114472f8152 0x2474022829d0536 0x1cbc39f81b103ae) (w 0x13140fe89ab093e 0x127e054862b0586 0x159417789870cb9 0xe84286472f8af2)) (q (w 0xa4c3dc866908ae 0x19ac168807512b6 0x13b4395819713ea 0x154c288849709d2) (w 0x13142b685650aa2 0x17dc205872f135e 0x25ec151866d026e 0x5042de81450cbe))) (q (q (w 0x2a4161862b0216 0x68c32e43a183fa 0xe840ba81d900e2 0x197c2fb897b0cda) (w 0x51409b82a30b7a 0x42c26281fd0282 0x4de05482c30c56 0x19b42b685650f8d)) (q (w 0xc8c0a841a38586 0x68e0d184ed0702 0xffc19183250c75 0x122424381a3080a) (w 0xa8414b81a50296 0x4dc31582d50546 0x2a40fe84c505a2 0x764038801500d2))))) (q (q (q (q (w 0xc26281fd02ea 0x5605482c312f6 0x68e1bf837b0295 0x13bc36089171361) (w 0x7f415085f70346 0x176c315810b098a 0x26bc05482c3026e 0x25ea0d1c0150362)) (q (w 0x13140a3807513ea 0x2a416180150c56 0x54360865e802b 0x4dc2ed862b0216) (w 0x5605482c30bee 0x7f400a82a30f5d 0x68c0d881ad098a 0xa7c46240158542))) (q (q (w 0x2a416182a312f6 0x7f4262801505a2 0x2a60208074802b 0x4de14f829d1125) (w 0x13140fe82d102e6 0x5cc12c41a3802a 0x6b45008293026e 0x127c26281fd0346)) (q (w 0xb144834015802a 0x2fc39d41a393e6 0x80c10481a2834b 0x17c20d1c29d002a) (w 0x225a1d0c6250eca 0x9fc504849f858a 0x543f282db053e 0x1bf2288c1a3053a)))) (q (q (q (w 0x127c48345538446 0x25a40bd8456893f 0x88c29888fd0c57 0xdec1c088648d83) (w 0xe5c12d857d09da 0x15b427b84f50426 0x101420586170ae6 0x1e2c2a78551092e)) (q (w 0x17c4310861b01ea 0x1f942b685650c4a 0x540d182a10546 0x15b4147825a8aa3) (w 0x115429b86530ae6 0x195c329864d0a26 0x154416286550c9e 0xa3e00a82a30fca))) (q (q (w 0xa3c29a84c1110d 0xa3e22c80150fca 0x15462b6856513cd 0xf4c07886c907f9) (w 0x84c1cb825d121a 0x119427b84f505d2 0x13c42bb85730ada 0x193428984550aa2)) (q (w 0x195432786570ca6 0xe82395c7af0afa 0xba41cb83d3088e 0x1544278846509ea) (w 0x188430d80f50f16 0x15f439582c50c4a 0x5ac0cb817b0f5e 0x15dc2b9856d051e))))))) (q (q (q (q (q (q (w 0xa8414f82a30fca 0x68e00a85110346 0xa3e30d82c50c99 0x119631282c50cad) (w 0xa743f286c10345 0xa7c24f80150546 0x144416a829d002a 0x68e2148806802b)) (q (w 0xf4a24fc29f1411 0x120c3e744f587e2 0x114c231828e8a23 0x23f44b4816b02f6) (w 0x15dc2b982230a62 0x193a147c6550fca 0x5423286511372 0x15461b487ca88c7))) (q (q (w 0x19364ae819111f9 0x81c100829d120d 0x127e24f82da8403 0x194a100c1470402) (w 0x23f4395c6550a26 0x127c169820f0322 0x1cac1478650893f 0x118c14f829d120e)) (q (w 0x127c16a801508ca 0x1f9423284630402 0xb4c09b4201802a 0x9fc2988553104a) (w 0x1c6c2898832851f 0x1c005800d0be6 0x9fc13d829f05a7 0x16b2147c201051e)))) (q (q (q (w 0x342f9859f1306 0x54231c0070016 0xa3c13f827b04ca 0x340ac4465853e) (w 0x11da24fc0070016 0x5423285350302 0x9fc14f849f0402 0x1324231446584f6)) (q (w 0x9fc147829f08ca 0x80400a826504f6 0x118e10d87ba851f 0x2c232c00d02a5) (w 0x97412d8023053a 0x1cae14f857d08c6 0x1adc35f826d0d61 0x13ee22a84fa8e5f))) (q (q (w 0x15b429e87658d7a 0x13e435747c78ae6 0x1aaa27cc5730ada 0x13e627c853d0f8e) (w 0x14f635c85130d69 0x144c3e3c26d0d5d 0x1aac27d86b2910f 0x13e429e88870d7a)) (q (w 0x101439785730ada 0x114201839707fe 0x84c4f4801d00ea 0x9840a382950526) (w 0x5cc16d88fd04b6 0x1324265872b03ea 0xa3c10080150afa 0x13e64fc86648403))))) (q (q (q (q (w 0x1cae2b9856d0f19 0x1cbe2f882c30bed 0x221e33485130cd5 0x152c446c0f50c41) (w 0x23141618886918b 0x19741618614910f 0xda416185bc918b 0x544d987b7091a)) (q (w 0x126427c448d8dde 0x186c1618662921b 0x5448689b2922f 0x51c4d8490d8dde) (w 0x26cc3db8365091a 0x9b2246c6ef002a 0x3bc14d80a31112 0x26bc27c80151366))) (q (q (w 0xbbc26581d700e2 0x22264db87e50dde 0x24624bdc2a10ddd 0x22a44bc8917086a) (w 0x1f9414f829d05ae 0x1bbc00a89b30f6e 0x2224462848d09f2 0x141e2978506886b)) (q (w 0x22a629783a30049 0x1c52443c8870a9d 0x3842cb47158992 0x248c33540e181c6) (w 0xf641d183dd0cd2 0x38408180b307b6 0xba417582ed0b4e 0x544d9810b0af2)))) (q (q (q (w 0x16f402f86610c52 0x222446287b7028e 0x1c5448b840d081e 0x196c377897b0e5e) (w 0xcf43f284350586 0x17c24685790aee 0x23143db81470b7a 0x10d416186ef1112)) (q (w 0x384297888681c3 0x9b4486856d0aca 0x13e437780151366 0x26c4205842c81c3) (w 0x23144bd872f01c2 0x26cc3db810b1112 0xa5c070c6ef002a 0x101424983fe81c7))) (q (q (w 0x69c48685770ada 0x9b407180e109f2 0x1bbc27c80151366 0x38e07683fe81c3) (w 0x142a081c0f10535 0x14c444642eb8a62 0x103e4dc861c85db 0x23c221ac2a908c5)) (q (w 0x9b430e448d898a 0x10d621a829a8927 0x88c47e802304b9 0x5e4231825c89f3) (w 0xa7c44b45a78046 0x16da32dc29d0c53 0x1042cc46618f9e 0xa6c00e80990e5f)))))) (q (q (q (q (q (w 0x14dc37747cf84c6 0x1bbc16a87b6910f 0x15fc3dbc53705ab 0xf6c18488309113) (w 0x9ec314483187ae 0x1f3e3e781d28c53 0x132430f879b0c35 0x1edc13284c5104a)) (q (w 0x22242a586290f0a 0x8d415588968c53 0x6aa314c6290c4a 0x93c310878b042a) (w 0x1f3c0e982130446 0x64c3db85730ada 0x132430d84cb0332 0x18a413f87851112))) (q (q (w 0x98c4cf89ea8357 0x1e140d581b10526 0x1edc314819304fe 0x18a641285068357) (w 0x18920d5c1ab05a9 0xb5637780e10546 0x9823cdc9d10c35 0x76a3dbc01f003a)) (q (w 0x271416847cf82fe 0x223607885989113 0xa6a3a9c7530c39 0x8844ac48c58132) (w 0x196c3c248f185aa 0x3c42cc817f02f2 0x2436478829b05aa 0x7dc507801d0151)))) (q (q (q (w 0xaac48e81db112e 0x2a647888b1054e 0x187a397c01d0e5d 0x76c3c28015081e) (w 0x2a431282ed0e5e 0x6ac2be890d04b2 0x2a614d88f105aa 0x2232176c95b0c49)) (q (w 0x2a412d825d0046 0xa6c47881ab05aa 0x74c03285b68153 0x1982207c1dd03da) (w 0x1982397c56500ca 0x159439781d303ee 0x23c400185a10c2a 0x168616a8173081e))) (q (q (w 0x1842397c0bf0ba5 0x186c24182a30b42 0x30c2cc45a18c46 0x6ac13088f10b42) (w 0x26522d0c2d502e6 0x18543bd85b705d2 0x16c507819d03ee 0x15dc2d0877d12f2)) (q (w 0x168616a88f10af2 0x7dc24186610c29 0x75430d8a0f03ba 0x16842be853503b6) (w 0x118c0b988890c3e 0x23c431185650556 0x168605482d50436 0x21d40ea82010741))))) (q (q (q (q (w 0x86c11188f10572 0x16da100c1bd05aa 0x185420780650ea6 0x1d4a1d0c8f1141e) (w 0x166445785b703da 0x80415086110742 0x187c2d0862502c6 0xb54054821b1112)) (q (w 0x8064788a0f0c2a 0xe842be87b70b31 0xa7c0db861103aa 0x23c40d5820108c6) (w 0x222430f85a10c4a 0x80616a80a90436 0x1df430d872b0c39 0x168407a82130402))) (q (q (w 0xb5405482230c42 0x8040c0879a8403 0x15cc2b685a101ea 0x2a411186210426) (w 0x1b4c30e420185aa 0x189407a83a18c3e 0x8043c288b1002a 0x159405482230c42)) (q (w 0x187a054c2d50ada 0x80628980151372 0x16da207c5131371 0x80431145a183d2) (w 0x187436086250c42 0x1e1414e88971162 0x96c05481b5039e 0xa4c0d582d50afa)))) (q (q (q (w 0x30439d40a98152 0xb54054870c8357 0x9840bd84628153 0x232a100c53504ba) (w 0x18843c580f50fae 0x12c30e86c10a8e 0x186c31185230c4a 0x225c0b981b302f6)) (q (w 0xa7444b827f0546 0x2644464661853e 0x9fc12e86610536 0xa7c14e889702f2) (w 0x82437246618a6e 0x198429b825a8dcb 0xa7c14e889704fe 0x1cae054857a8cc3))) (q (q (w 0x1cee31285810c45 0x18844e584ab0e55 0x1d4e3d5861c8e57 0x1dee0bc80c304c1) (w 0x1d4e31087530c35 0x18943a984c10741 0x1c3439d872b01ea 0x188415187810426)) (q (w 0x25e207ac6610446 0x12d430e43a183ea 0x266c31046618c36 0x1894205862312b6) (w 0x185c15085f10546 0x186c29588c88e57 0x2a439584c10986 0x161400080f50c1e)))))))) (q (q (q (q (q (q (q (w 0x3d615186250c2e 0x3d430f840b0925 0x189415085f10c2e 0x66c04940f58546) (w 0x124e0a282db089a 0x12642c185130a9d 0xa1c0a282da8a9f 0x1cae11e88828b0b)) (q (w 0x1d4e023804b103d 0x1e061e983f106a1 0x17bc202895b0bd9 0x201c39885eb082a) (w 0x104c20882e705e6 0x10c42e9478b8002 0x1e2e3c5879b8bc2 0x1c005800d0bad))) (q (q (w 0x2c003860a8faf 0x1c0aa4889801a 0x127c4b4488d801a 0x1c31748b184fe) (w 0x1a8a464c00d0016 0x1a6a478c4bd0972 0x42ae85490872 0x245e1c282e6921b)) (q (w 0x1c7a48cc58b0af5 0x25ee005800d000e 0x260e08a81190b85 0x1aa2419c00d1065) (w 0x277a4c3c66b02de 0x20c41fe499586fe 0x1cc24d5c3a31076 0x1cc2185c30b0626)))) (q (q (q (w 0x27b24d7c307061a 0x119c04d81570642 0x214445487310a16 0xc2c17383270772) (w 0x20ec29789ab103e 0xcfa185c3a307fa 0x14c445a433f8862 0x119e10f85168773)) (q (w 0xb2a28bc1110595 0x169c13048b5822e 0x2e405e81548b4f 0x12fc03187949363) (w 0x26ce25e857a8f2b 0x2a24dac05d0dad 0xb1405449b7857e 0x200436286769373))) (q (q (w 0x12fc25c86888d8b 0x16442c686b69003 0xbae11182ea9397 0x6ca4e8c09b07ad) (w 0x59c1a749d5904a 0x279e0ba81d8869f 0x134a203c40705bd 0x1024203445f88be)) (q (w 0x10260c188b8880f 0xb22269c0b31081 0x1d62164c8fd04ca 0x1943c848b98752) (w 0x27a603781d68f23 0xd524f5c3210b75 0x26324f9c0670642 0x21c4228844d084a))))) (q (q (q (q (w 0x21c43ed442591fe 0xdbc43847db828a 0x23be477874093f3 0x21c24bac01f12e9) (w 0x16441674a01865e 0x28561e884489413 0x113422783eb1319 0x286625884d4942f)) (q (w 0x13b43d1833305cd 0x1e8e208883e8667 0x2122199c3b50665 0x1054227844d1402) (w 0x286e1bd84ee9403 0x11ea50ec7290899 0x1bf412e4a1f88b2 0x101c0ef46fd8a62))) (q (q (w 0x275e1c289d69443 0x22de29a81a1116d 0x1216242838b09dd 0x96a511c48309ad) (w 0x285a117c22f046a 0x1845024a178286 0x1bcc3ce86a2944b 0x1e7613582ca8de7)) (q (w 0x289e35784b70d19 0x2652514c0ed0869 0x6d415c4a2b890e 0x7943874a2d8536) (w 0x12b424c89f6945f 0x28c603784e293ef 0x28ce2a385450d5d 0x42251ac03101b1)))) (q (q (q (w 0x20be308807b105e 0x1a2a51bc07103b5 0x172251cc4b7095a 0x26464c885c106ca) (w 0x38416a82c30cd9 0xb562a3869681c3 0x75a51dc5470cd9 0x176a51ec1ad03e2)) (q (w 0x1772320c6130c82 0x1762309c613100a 0x56a402c5dd057a 0x2c446415b84ee) (w 0x2236478857a84ef 0x1eea51fc4bd0ff5 0x1a32102c2050416 0x2892520c6890a92))) (q (q (w 0x12cc3454a2583ca 0x152435a4a43897e 0x291e0a9825a948b 0x292633780610b7d) (w 0x292e35d85490d61 0x2936307879d0c45 0xb3a48cc5491231 0x69c502453b8a76)) (q (w 0x6be0d78434940b 0xb2a21ac2a70015 0x293e08f8593057e 0x106e20d80ad01fd) (w 0x982523c157148d 0x9043ca4a51832a 0x1e56290868c8483 0x28aa4a7c283129d)))))) (q (q (q (q (q (w 0x8ac0ef4a2b8416 0x8ae027808683bf 0x1882481c9030d39 0xcd40434a538a92) (w 0x115c0c28158866b 0x1ae42a386ac94ab 0xaa4152889694af 0x1974135868e94b3)) (q (w 0x1c00685b094b7 0xaf41664a5d8016 0x1c00685ac94bf 0x6ec3d74a618016) (w 0x294406d44e989d2 0x148c2a489b294a3 0x299608985f894c7 0x299e29485270cc5))) (q (q (w 0x16d2534c5490d65 0x187a535c113023a 0x8f428445a18b42 0x18742a3862494db) (w 0x2fc49381a494df 0x29ac09485b6924f 0x29ae08785fc8253 0x29c608f81190bb9)) (q (w 0x29ce08f81310ba5 0x29d633385250d6d 0x29de2ed852b0bc9 0x29e608c81130ba1) (w 0x29e42e981250be1 0x17841ef868e824b 0x294e529861c94f3 0x29ee2f783df0d7d)))) (q (q (q (w 0x29f635f840b0c0d 0x4be08e812f0ba5 0x4bc2db81190b65 0x29fe4678832825f) (w 0x20ca540c51f1229 0x26e42bd4a83855e 0x2a1e00e8840950b 0xa744b4829f093d)) (q (w 0x1af224fc5310446 0x15ec519ca3314d2 0x2a2629a88f694d3 0x1f2a545c3b70b49) (w 0x29b44b44a8d83d2 0x2a3e298825b08e2 0xf62239c47307b5 0xb941f74a91918e))) (q (q (w 0x14c431583b89527 0x9ec458462b82ca 0x11c422b48b18a62 0x2a5e1d1885c952b) (w 0xee40bd8a9988ae 0x218a1dcc223093e 0x1a9a53fc64314fe 0x1aea54dc5210a46)) (q (w 0x14842e64a9d8a4e 0xd9c2e54a9f8b96 0x233c35a4aa18d1a 0x233c3484aa38d72) (w 0xbec5484aa58d1a 0x2a9e54d857a9523 0x1c9a554c5451365 0x231c4f1807913d6))))) (q (q (q (q (w 0x11de23b82fb12ca 0x118a463c32907fd 0x29f24f5c8a3053e 0x26e455384390566) (w 0x26e44f5827b14fe 0x28cc0de891f0232 0x2a7435449eb8772 0x1d8c4f54a9b9536)) (q (w 0x2a764ee847a93d7 0x1ada552caa50d1d 0x290c55289371546 0x4641dc89eb1372) (w 0x2a6c2bd4aa39512 0x6f43668a33154b 0x26e44f58aa3154f 0x2a6c46d49eb8772))) (q (q (w 0x236e4dc8a33123e 0x2a8e35a85210d6d 0x1fc23cac7950d1d 0x2a244dc82a10fd2) (w 0x9fc0b182010166 0x1ad429386a48fe3 0x26e43f88aa69557 0x4641dc89eb11b6)) (q (w 0x26cc35447f18a6e 0x26e4519891f1536 0x236e3f883df0772 0xd943f480b30c91) (w 0x290c35b8a7900c6 0xf7408c80c71372 0x236c3f883df0a6e 0x27ae17d83d88c93)))) (q (q (q (w 0x1e0a324ca890c91 0x1b3453d86bb1536 0x26e40de88db0c92 0x1fc41ef83b9018e) (w 0x1eec0038734818f 0x2c00384648c93 0x31e15180c688cb 0xf5c1ed830907dd)) (q (w 0xbec26386e28613 0x82424387ae87df 0x10cc07a47f182c6 0x218435e40c7818e) (w 0xdb40f484d681eb 0x14f43c6436d8906 0x1b4a3c6c6b50d5a 0x26e455246d38a26))) (q (q (w 0x29e606385ec91b7 0xa0405f829f0401 0x2572553ca7914f7 0x25760de82230c56) (w 0x29e653c8281154e 0x2a6c35d8aa90d51 0x2a9c4dc8a790d7e 0x88c547875094f3)) (q (w 0x2a3c43085ea951f 0x17bc2f385470972 0xa7c31587d6951f 0x2a3a553c223053a) (w 0x2a3e0638a791372 0x26e455387830bd5 0x179429184bd0bde 0x1e0e53c80c7151e))))))) (q (q (q (q (q (q (w 0x26e424f88cf0bd5 0x12e43c1827f14f2 0x31e06385ef0bce 0xa044ae849f94f6) (w 0x214c2ff40c7818e 0x26e44d986ab0d4e 0x127c0638a9b0542 0xa8c0638a3314f2)) (q (w 0x127e1908a46818f 0x1862e680610d1d 0x5c2362c1bd0d89 0x130424241718a66) (w 0x1e0e2658a36890b 0x124a429c2c3117d 0x14bc4d54493850e 0x1b9626186e4917f))) (q (q (w 0x1b3a399c5890e65 0x16241b6495d857a 0xa3e4dc828e86db 0x28fa212c1350849) (w 0x12fc51249ab8582 0x289608d8a2e9367 0x1fa24dac11b1369 0xb0412547e98862)) (q (w 0x28de2918542945f 0x1e32360c1650d81 0x2a4526478d8a46 0x29362c88820947f) (w 0x13e2469c54511a5 0x14c444144f98a62 0x1cae298872a9107 0x1cca53cc535132d)))) (q (q (q (w 0x145444a4733895e 0x154e2988552912b 0x2a4253dc2c50fd1 0x151c2a74a8f8a66) (w 0x1e3652b878c8a9f 0x11da526c2bd1499 0x1e3435244778a66 0x127c1ff478d8d6e)) (q (w 0x279610389e49523 0x179a16ac2d50d3d 0x1542553c5ef0a8e 0x12643994aa983d2) (w 0x2abe08a85b4955b 0x182243dc87b0ba5 0x180a558c625021a 0x218a559c61f021a))) (q (q (w 0x20ca55ac29f053a 0x114255bc29f053a 0x4345574ab990e2 0xfac44d4aaf90f6) (w 0xa7c4584abb889a 0x2af620a844e9163 0x1954327840f0cad 0x2afe329865100f6)) (q (w 0x1f1e35e87c70d69 0x1f5a560c22102ad 0x1a2a169c2d30a82 0x150636386a50976) (w 0x1b1e14e829f120d 0x1a9a483c8cf0d35 0x1aaa561c6af096a 0x25ea562c6b3096a))))) (q (q (q (q (w 0x29ac30b42d385a6 0x2222094c1290b86 0x29840ee81ef155a 0x7be0db829d03ea) (w 0x228a535c29d12d1 0x88c2a984c50c56 0x18ae29884570ea2 0x17fe2ff84b50c01)) (q (w 0x171a556c4c50ea1 0x28cc46d4ac780ba 0x2ace55985e891b7 0x1a5a46dc7a511b5) (w 0x1a6c34c869f0da6 0x236c55f4ac99466 0x1ad42a286b891b7 0x2afe08685fc8a8b))) (q (q (w 0x256a565c1150b99 0x116c268440d881a 0x88c22b8a6a88b7 0x1a940f485c489a3) (w 0x14dc26888da959b 0x1c6c4d285d689a3 0x74c45780650b62 0x884231829302e6)) (q (w 0x1f5c4d28a5c91b7 0x236c12d81730c86 0x1f5e150829d1592 0x1adc3588a7d04d9) (w 0x52c3eb869d0d7e 0xa7c29b82d70542 0x171a3ebc10b09a2 0x144635186890a22)))) (q (q (q (w 0x1444349c69304d9 0x74c3db8075008a 0xa54231829302e6 0x222420788328a23) (w 0x14dc12d88db82e6 0x116c13a853e934b 0xd8c206836903d6 0x18042e385130906)) (q (w 0x1a0435185e70d12 0x11434986af0c6e 0x74c061805b00ea 0x144446d853704c2) (w 0x24b44d282950526 0x7ae3798a9b0a6e 0x11410ac2151195 0xa4c061807d03a6))) (q (q (w 0x5cc12d82610426 0x1aac321827588aa 0x14dc0f586bd0d66 0x1e320f5ca331536) (w 0x29840b9825b0426 0x1ac20f5c53703d6 0x1aec3548ab504ea 0x4fc16b829d03d6)) (q (w 0x2a6c29b87d7028e 0x7ae268829f1466 0x7d43a481ef1569 0x6f40f582db053a) (w 0xa7c16941eb89a2 0xa3c13f827b04ca 0x7ae0f5827f156a 0x15ea0f7c2e91235)))))) (q (q (q (q (q (w 0x2a6c51986f303d6 0x7ac1118a6a83d7 0x118a0f5c53708ae 0x984268829f02e6) (w 0xa040d28537017e 0xe4c22841eb83d6 0x28cc430869a84eb 0x65c23b4281818e)) (q (w 0x131c4b283fb151e 0x16dc2a8861485a7 0x1f34084861d0b42 0x1036430883286c7) (w 0x9840bd829d053e 0x51c1b180b30a6e 0x28cc08589b90502 0x1e940f5845905a6))) (q (q (w 0x193c36986528503 0x2a12140ca330502 0x1af432b83638a42 0xa063d28a330502) (w 0x2a7c3ca8aa90d5d 0x241c0a38a690a42 0x116416980c71372 0x1ec147813a88b7)) (q (w 0x26e422d80f4851f 0x7ac5198281051e 0x2a1432840f58f4a 0x28cc3d280f51546) (w 0x3d61dc81eb14f2 0xa0606383630d35 0xbdc1e3884304e9 0x5ec0ce820108f6)))) (q (q (q (w 0xb6c0db8537041e 0x83c4f2840c841f 0xb6c0db89b90502 0x28cc07a829d0f4a) (w 0x9d60f5845905a6 0x4ec3638207041d 0x1164169827505b6 0x181207ac0f503d6)) (q (w 0x29fa09dc5eb021a 0x1e9413f827b053e 0xee407a828f1372 0x10ba07ac1eb0e2a) (w 0x1732107c3d91086 0x1a3c0a382759552 0x1adc13a86b084f7 0x2ad213ac68f0caa))) (q (q (w 0xb4c13d827513ca 0x195435b84590d62 0x1afc32a80c70d3a 0x1c541dc80f503d6) (w 0x14dc48a40f583d6 0x9d6446807a83d7 0x3d454d801514d1 0x3d448f85370ec6)) (q (w 0x3d448f80f50c56 0x3d631c861a802b 0x5213dc4b70d0d 0x23b445140158546) (w 0x17c409085b68503 0xb6a090caaf10f6 0x99431a41f583ea 0x6ae11081aa851f))))) (q (q (q (q (w 0x195432985130e41 0x6b413b43638ca2 0x75c48e89a88773 0x3043aa43c78ea6) (w 0x116e13c86ec881b 0x11de38e85ad0bae 0x13465388a730c21 0x19e2288c84b0b7d)) (q (w 0x19cc33b867d1246 0x14fe00a80a9057e 0x1e122d0c6f314d1 0x8f44b4462b802a) (w 0x14c411188251326 0x115c39589688c6f 0x210231cc2230a62 0x193e11185310e0e))) (q (q (w 0x19f433c83df1245 0xafc2ee86730cee 0x1682340c0150152 0x168631c86811536) (w 0x1a062d684af0b3d 0x1182363c9b70ced 0xf64241845505d2 0x19cc33c8675017e)) (q (w 0x14dc2bb80a9057e 0x5429f83dd0d8e 0x18cc4a644618b42 0x187a29fc0b70f42) (w 0x118455245a1823e 0x118631c86f31466 0x19ba319c40510d1 0x155c1ff46d3926e)))) (q (q (q (w 0x115c02588830e0f 0x28c436947218536 0x6c414d82ab08c6 0xa3c12d474981e2) (w 0xa9c14d898102e6 0x1d2438e807d0132 0x5cc4048634851f 0x10d615584348e93)) (q (w 0x99451b47498e92 0x1d2438e822104ba 0x13442ee8483051e 0xa9c4c0428f802a) (w 0x1d5607787498536 0x543398537051d 0x1d8e0b98434851f 0x15f40ed80650a21))) (q (q (w 0x14460d8876304c2 0x88412c81730ea9 0x95405f85110e3a 0x55a12cc015051e) (w 0x97413087a10ec6 0x14dc2ee80bf04aa 0x44c054428f87be 0xab42fc828f04b2)) (q (w 0x6c40814259802a 0x962288c223051f 0x1b1c230862b136e 0x88c3904259802a) (w 0x1d041bc83528c57 0xc8420183ff079a 0x2cc417837980ce 0x1c74078884b0b7e))))))))) (q (q (q (q (q (q (q (q (w 0x24e2363c5dd07be 0x1b1c00482210132 0x1b6e36d86728d8f 0x19e436d85490ce9) (w 0x24e2363c6c70c9e 0x1b6e004822101de 0x16fa363c4d10d8d 0x3ec06c436d86da)) (q (w 0xc8439683ff0daa 0x10d414180310da6 0x212c2df80bf0e3a 0x2411089388da7) (w 0x3bc38e46d38da6 0x1ea369c6d301e2 0xa0c51a436d86da 0x253c09a89268e43))) (q (q (w 0xe6421a82830062 0x2fc1eb871d06da 0x1b4c1ee85370a7e 0xab42fc436d8ce6) (w 0x1b1c1b686110226 0xdb612c8461002a 0x14fe12c807b1042 0x249a363ca050535)) (q (w 0x53a01bc283006e 0x1b4e1418a510e42 0x4ac23082ad0be1 0xdb61b6853f023e) (w 0x17a413c8a4f0c3d 0x14fe1b680150cee 0x1c8635a8a630d59 0x1c823aac5490d59)))) (q (q (q (w 0x1ec29f80bf0c9e 0xdb61b686a504b2 0x14fe07880ef0b59 0x79c2bd853909ad) (w 0x29c09a80d48a73 0x1d8e53286108e43 0x19d23cac57d04c1 0x19cc33c84af1232)) (q (w 0x1e860d8829b0446 0x1943ca80bf0b65 0x7740f681d313de 0x127416582cd04ca) (w 0x1e8421a81730362 0x6c414d82231536 0xdb412c8461002a 0x1e862658358893b))) (q (q (w 0x12723ebc39b0a15 0x3044a6449d81e2 0x166e0ab859a9013 0x2534417c17304ed) (w 0x212e298885d013a 0x218633a85490cf1 0xa6c15382ab105d 0x30429b8221129a)) (q (w 0x12741b684610b36 0x167c3408880905f 0x20bc12c849d01de 0x54c26988588d03) (w 0x168c2a4860a89a7 0x3bc06f859909a6 0x127624e882f0d02 0x1d8c095811f0be1))))) (q (q (q (q (w 0x1a0608f859889a7 0x18523b1c2ad09a5 0x2202417c66f023e 0x47c30d48598de6) (w 0x1a0438e48698ce6 0x39e07580e70d03 0x118400a87630939 0x1d8e0198086893b)) (q (w 0x96424e88590d49 0x88c3aa86b484b3 0x29123aac1b10536 0xa6c22b86ad1096) (w 0x16b411082a70556 0xdb423082590eaa 0x96624e853f093a 0x19541b6c1e714bd))) (q (q (w 0x96400a867b0d6e 0xafe15f862288c3 0x12bc00a867b0af6 0x127612c86b70d52) (w 0x12743aac8451535 0x3224ec4610362 0x210411a81ad02e6 0x2a6c06081ab10da)) (q (w 0x12742f982bf0af6 0x1aa425780150cf6 0xafe23082590d6e 0x1186525862b0c71) (w 0x212a24ec8210ca9 0x152435f86bb054e 0x127422b86b10a8e 0x15b4110829b036a)))) (q (q (q (w 0x19ec15f84610be6 0xafe12c86b7002a 0x96407780f10be5 0x47c31142bf857e) (w 0x96433d82bf08c3 0x12d433a4259802a 0x19424642bf8ce6 0x167c25a860a891b)) (q (w 0x20862618358893b 0x143a425c8e705cd 0x89629882250e32 0xdc617283711095) (w 0x13140fc817303a9 0x543c282748e33 0x14dc20642759536 0x21662ac88ee881b))) (q (q (w 0x9d443dc4c50e19 0x9cc510427584b2 0x220615f857a84e7 0x1a8a446c63904e9) (w 0x18ac49c427b84f6 0x223413a88db8446 0x96413a853113a6 0x166a446ca3304eb)) (q (w 0x17aa2cdc9390442 0x2fc476c5e70a92 0xf741ef853707ae 0x541fe88610c66) (w 0x1524351463384ea 0x28942e348ef8d4e 0x28942e549078c3a 0xd448385490c42)))))) (q (q (q (q (q (w 0x24661e683c3062e 0x1b4e29b86d50da5 0x241c2a48aa10879 0x2464369814d0116) (w 0x8c426d84d909ba 0x14dc1cc857f05ce 0x23b2483c8610866 0x136c26c89190da6)) (q (w 0xe642bf82e70462 0x156c48383df0a6e 0x10d4156829b02d2 0x114025803f0642) (w 0x10cc00a88610b36 0xffc319856d00f6 0x9d4446825911c6 0xf7c01b88ec89b3))) (q (q (w 0x1d0421a888b07ba 0x106421082750b36 0x96443d84d9111a 0x122401a8316806f) (w 0xdc46d8638806b 0xde01b8259155a 0x182c24e89b71251 0x3bc07885a30e3a)) (q (w 0xde54d8037002a 0x9ec25a84bb0d11 0x27c050850e84eb 0xde54c80368143) (w 0x29611088790149 0xfa436a831f12dd 0x253c0d7864884f7 0x2fc39a821b04f6)))) (q (q (q (w 0x134421986f90d02 0x5401b84d30216 0x29c05b80a4835f 0xdc0d784d309a2) (w 0x5426980e7002a 0x9540d540a5806e 0x28cc2918880835f 0x9ec08f80f484f7)) (q (w 0x148c1568a33035e 0x134c268868110d2 0x22c019891681eb 0x13c03287b10836) (w 0x3d20d7c1ff091a 0x1be426981af155a 0x29400a84d10866 0x29612c80370216))) (q (q (w 0x29207ac37f06ad 0x5401b84d301ce 0x130c1bf89f2806f 0x39e18c833e814b) (w 0x13e213dc27912b9 0xa9c003433f8aa6 0x106e40380008833 0x941ec83991285)) (q (w 0x1a1a246c001100e 0x52225dc61b0862 0x136e3d984d98546 0x136c2668295133d) (w 0xf9c22783ff01da 0x63c455832f0652 0x10542bf848d05ca 0x2a5c06185370002))))) (q (q (q (q (w 0xd8c32b44db88ae 0x1a9c3d486aa86c7 0x15c42b1878d0e02 0x1ac427d86ba8b37) (w 0x994109859b0d52 0xd4c41a87b704c6 0x15c420d836f0636 0x136c22b8a970ad6)) (q (w 0xf7440583970002 0x14dc06182fd07b2 0x994380878c89f7 0x5fc4cf82610426) (w 0x30c29b83dd12aa 0x1a2a2cdc4bb0f0e 0x35a319c61f0862 0x54407681210462))) (q (q (w 0x42c2258325131a 0x420982e505c2 0x76c0cc83b882a3 0x7741a3423183b2) (w 0x20b41ff829903a6 0x9940a889551086 0x8400d826304c2 0x104c2cd83d9004e)) (q (w 0x136c27d848d05ca 0x14dc00085790ac6 0x54622b8a970186 0x9fc4e684a50c91) (w 0x169a16cc2e105b2 0x14dc14e82d9053e 0x15e428d42d98186 0x1e1c3cd80cd04f2)))) (q (q (q (w 0x273c1f3838105b2 0xb94209889b0216 0x7ac29b80c3091a 0x5444e981510002) (w 0x27743ca41518a6e 0x116423f847b0982 0x243c4a383010746 0x30c29b8151030a)) (q (w 0x1c6c2a6860a82a3 0xb662b585630b5a 0xd1e20a84110b49 0xee62cc84310c5d) (w 0x112e31284310d21 0xd5a246c5150fad 0x115443744db808a 0x2fc1488a4689f7))) (q (q (w 0x5440ae81610a6e 0x14560a882a30eae 0x251410b831b101d 0x105428a80c1074a) (w 0x1456000853702a2 0xfe41cc83c31429 0xc6427d454d8002 0xb6420287570a9a)) (q (w 0x182c2d6871b0a26 0x1cdc1fc42d982a2 0xee416c85f28a9b 0x2a640a885a30b3e) (w 0xc6c40842d98a2a 0x2514209841a8a2b 0xe9420682170a2a 0x54400082d90182))))))) (q (q (q (q (q (q (w 0xc843d642d98a6e 0x166e00084150a2b 0xe642d3c8fb031d 0x18e6000841510ca) (w 0x18e4324c31f0f59 0xb642cd8001082a 0x145416c459b9532 0x15c43b286aa8a2b)) (q (w 0x1aca32bc26d0ad6 0x15c435786b1087e 0x195c3c6443f8ad6 0x10c14d8213087e) (w 0xf4c1a9839707e6 0xf44173880705e6 0xb6429b8a990002 0xb64190859b080a))) (q (q (w 0x428a84110826 0x10fe18f83f887e7 0x145600083c3100e 0x1a2232bc4310d19) (w 0x1882369c61d0862 0x1efc36946578cae 0x1cde1cc889e8e6b 0x11241ad87350f0d)) (q (w 0x112c31984bb0002 0x166c16c85150eaf 0x144c3c442d987e6 0xb6410b83970f0e) (w 0x166c225853702a2 0x12ec3698a990cae 0x97c3c3421787e6 0x2a6432b8217080a)))) (q (q (q (w 0x18cc2cd844b0da6 0x834044421787e6 0x15ac2ba848e841b 0x10540dd884885b3) (w 0x123e156814887e7 0x1ef228ac915042d 0xf94425459b8376 0x2064316476587c2)) (q (w 0xbcc27a462d8002 0x1d9227ac2e7106e 0x14523b2c4c306f6 0x30413345158a6e) (w 0x192440342678a6e 0x99c1dc80010892 0x1eaa3c6c51502a2 0x1e223d5c29b0426))) (q (q (w 0x12c2018789872e 0x1e1c28980f10f56 0x195c3c684150896 0x85c4d386d3152e) (w 0x99c1dc84bb0002 0x14dc2bf81510a2a 0x20fc40387368f1b 0xe041c385370a2a)) (q (w 0x85e00082170f1a 0x21fc1ff45159512 0x5641fd47378642 0x1e3617d88550fee) (w 0xbec1ab8045101a 0x54400084c70e4e 0x1d623d5c2170a6a 0x19241dc87ad874a))))) (q (q (q (q (w 0x11243dfc8070f63 0x1f5e0a887ab0002 0xe8c1df84590db9 0x10fe21f8864901f) (w 0x18cc408c25f0da5 0xbdc39886570f0e 0x1044225880705ce 0x1f5c20284150826)) (q (w 0x1eae3d582170002 0x1eac3ebc91f042d 0x170421885b68f57 0xe644c687b51033) (w 0x1ddc369843f0932 0x111c20687150772 0x85c00085750ac6 0x18cc0a887ab06b6))) (q (q (w 0x11323dac44b0fae 0x1ed40a880010f7e 0x135424b818e8f6b 0x7a41ad85750ac6) (w 0x10fc1cc898d1032 0x1eac223840d0772 0x1ddc3eb863302a2 0x85c3da80010e2a)) (q (w 0x201c1978848842f 0x1ed410b844d065f 0x103210bc7ab0002 0x12419283b9100e) (w 0x85c1d183fd07f2 0x5460a887ab0002 0x26bc32b88110f0d 0x104c208844b05ce)))) (q (q (q (w 0x18cc0a88405082a 0x5463eb87ab0002 0x54210bc39907a1 0xe6c03c41518a2a) (w 0x183c218865c8773 0x1ce43cd440d82a2 0xf741f387870a26 0x125e3d4844a8863)) (q (w 0x195c2b8856311c6 0x1e6c137880707ba 0x43c3844907ce 0x158c24b44d5881a) (w 0x1e6c13783dd0ae2 0x10343c3800107ce 0x7c00c820c892f 0x150c240847b02fa))) (q (q (w 0x1ec407682a30292 0xffc1df880f0992 0x63c19488a5066e 0x116426a849707e6) (w 0x113c32b85710ac6 0x201c1f283e107ba 0x11241f3879b04de 0x6620680010f0e)) (q (w 0xf7426a87010c65 0x11241f3879b04de 0x12ec20680010f0e 0xc0436e40198032) (w 0x12ea0bec2e10f62 0x242c432420d903a 0x63c4558638866f 0x158c21843f38002)))))) (q (q (q (q (q (w 0x10c620680010ae2 0xb9c17b830f08e9 0x5f6000883f02fa 0x5f42648a8d0eed) (w 0x18cc4c6881906b6 0x10c43ab8001107e 0x116436986570a96 0x6419b8399107e)) (q (w 0xcbc1f9417d8002 0xe6441f817d0896 0x660008019066e 0x9ac3cd81450199) (w 0x5f6206800104de 0x13541ee89230c65 0x1e1c32b80010892 0xc3e00c85330976))) (q (q (w 0x1cd41cc883f0c65 0x4187835b066e 0x6429984bb0f0e 0x21241e088a4861f) (w 0xfca1e0c001100e 0x112419b8399107e 0x4187844b0782 0x2d408040198032)) (q (w 0x4406862c861f 0xfce18d841a8783 0x23ca218c0b50b5d 0x1a9435686b50a7a) (w 0x1cca23dc56b0ae2 0x25dc2de849903d2 0x179224bc6650cc6 0x13562bc861b061e)))) (q (q (q (w 0x10c431045159246 0x125c26a85150bd6 0x1164169815108f6 0xc3c2f6447b80b6) (w 0x5442bc866b0c46 0x1aac21885ee861f 0xc3c23d86250cda 0x16c227810b06c6)) (q (w 0x37c1a883530996 0xfe41ff8397077e 0xf740a883f3128a 0x422c82d307ce) (w 0x13621b1c0190782 0x1ecc23b439781da 0xc3c151839712ce 0x37c1a9805b0082))) (q (q (w 0x25141fc83ff077e 0xd8c227880d0216 0x641e0800107ce 0x198a187c0010892) (w 0x1994336866909f6 0x4021b1c1510cce 0x1942080c57900ba 0x172422a81010f92)) (q (w 0x15d435286ad0c3e 0x2b343e541018ad6 0x2bc50181d8872f 0x42b186a3072e) (w 0x126422a82d8872f 0xb6448985e685b3 0x15c42b183970906 0xdec1ad81010a26))))) (q (q (q (q (w 0x41b7837506fa 0x16bc3e480ae8203 0x1acc35585ef08aa 0x15ac2ba85630202) (w 0x2be000836f06ea 0x284435783c90d79 0x8c1b180af0d6a 0x5442ba8563018a)) (q (w 0x2cc000837b06b6 0x5841de82e6815f 0x21ba064c0bd0192 0x1adc35f86b100fe) (w 0xf5404c80c9015e 0xd141a1834107a6 0xff41fc80df0632 0xdbc20d83750ef2))) (q (q (w 0xdec22c82d30216 0x85c00c8001061e 0x113400c8001061e 0x64187836f0836) (w 0x9ac3fc407f8002 0x26c4066873f1262 0x276426c8725017a 0xdf40a885790ac6)) (q (w 0x1de403c844d0216 0xf5404c834506f6 0xff419783f90682 0xc3c03f83d10732) (w 0x1362057c0190002 0x2bc2f980bd13b2 0xfe41a083d50132 0xf441cc877907fa)))) (q (q (q (w 0xdf403f832f089a 0x660008019061e 0xc6443789050c65 0x115c00c83a307f2) (w 0x219417285a508a6 0xe8c29786d30896 0x2034224407f8032 0xe8c1fc800100fe)) (q (w 0x20342a6407f8032 0xe8c1fc807f066e 0x1fe00c80010a5e 0x156c1ee817d0f81) (w 0xcdc4528449089e 0x15c42b1878710ca 0x641d1800100fe 0x14bc1d183f9102a))) (q (q (w 0xf4200cc0010032 0x1fe1bd836f112a 0x4228817d0f0d 0x32612f8632815f) (w 0x6420280011176 0x1dda080c44b0da6 0x6e41e584c502de 0x105441889ed0166)) (q (w 0x642098807081a 0x18cc3c484bb0002 0x112c289840504be 0x12ec00c8001082a) (w 0x1674439417d8da6 0x32400c85710ac6 0x144c080817d0afa 0xb9c20a844b080a)))))))) (q (q (q (q (q (q (q (w 0x6420986d30822 0x2bc32b87870002 0x640008413100e 0x104c41584f4815f) (w 0x1992064c0010822 0x199c336866904be 0x3140a280cd04d6 0xe941f88353003a)) (q (w 0xb9c179881b07a6 0x544064841b08a2 0x10442098415080a 0x32605780010032) (w 0x110c1f283c50ee9 0x4da0bec57d0002 0x6e60a3807303fa 0x9e439f80b90f15))) (q (q (w 0x740dc80cd04d6 0xc843ea83d50912 0xbcc41b835707e2 0x114400c841502a2) (w 0x104c20a863f0002 0x33212fc0010032 0x9bc135878b0fb6 0xbcc1a8831906c6)) (q (w 0x14cc2be841105ce 0x97c0008413082a 0x3242be853302fa 0x2bc00080190822) (w 0x158c52f86548193 0x50c0a280cd0f2e 0x132c1a9801d018a 0xf4c3c083a507e2)))) (q (q (q (w 0x54417382f31036 0x114408580af0672 0x6420984110fea 0x12240dc417d8002) (w 0x6320dcc41510e6 0x6e435b818d8932 0x742f980b90c26 0x1ac41f8832107aa)) (q (w 0xb9c179835106ae 0x5f42be866b0d7e 0x54406487f508a2 0x10442098415080a) (w 0x32605780010032 0x5f6000882b0031 0x5140668797059d 0xd4c00e80c50286))) (q (q (w 0x1e041d283f10996 0xb9c179881b07a6 0x104c0a885790ac6 0x42c06483390822) (w 0x64057817d08a2 0x6e400040c98002 0x166c27640cd8032 0x105406681490102)) (q (w 0x104420982e7082e 0x3362be80010032 0x114406687ff0b51 0x1f5424483f50a66) (w 0xf541ab801d082a 0xc840be82f307e2 0x104420982e7106e 0x3242be80010032))))) (q (q (q (q (w 0x1d2c3e340cd815e 0x11542ca41518ac6 0x54435e86b30d56 0x1054202856b0aea) (w 0xfd418c80010032 0xd5c00e807d0032 0xf542be83510642 0xb9c179835107e2)) (q (w 0x14cc2be80cd0822 0x104c0be80af0192 0x1ac2057c0190002 0x2bc35f86b7031a) (w 0x420a8405019a 0xe8c1a340af8032 0x32600080190a5e 0x2bc06489a71335))) (q (q (w 0x18cc3658786819b 0xba40648453019a 0x201c39882f70976 0x64208841305ce) (w 0xb9a064c0af0002 0x2bc0648807056a 0x400c84110826 0x9bc049878a815f)) (q (w 0xc44220844504ca 0x4208841305ce 0x83408086568127 0x158c3c385130126) (w 0x112c20686570ae2 0xb9c41f8633082a 0x400c84110826 0x1c8c0004093815e)))) (q (q (q (w 0x24e05780190126 0x2bc04989af05cd 0x400c84110826 0x66202826c8003) (w 0x24e172839f10c9 0x1cc2057c3f10891 0x6c449840c9885e 0x40618383d2819b)) (q (w 0x19620a8c0010af5 0x160435c417d8c26 0x12c4356418d8b12 0x741ec41b99472) (w 0x160c35b40218042 0x4442da420d8b02 0x240c32f425f8236 0x178c4c1861685b3))) (q (q (w 0x20bc342412f825e 0x1a5c08f8674861f 0x184219bc61d065f 0xd062fc85dd021a) (w 0x10e21a1c1170ba1 0x84c3fe43478002 0x28e40dc868886a3 0xdbe1c4845086c7)) (q (w 0xe5e343852b0cb9 0x1afa1dec52b0b79 0x4441a1418d831a 0xefe29186a48687) (w 0x7d21e0c52b02a1 0x50c22841f5850e 0x1a3a1e4c389078b 0x19da1e5c66f0b1a)))))) (q (q (q (q (q (w 0x1bc21f8c76d1396 0x44430b43f385f2 0xfd626986710bfa 0x1ada082c0010209) (w 0x2e406b43bf877e 0x30c495440d814e 0x163c2c986768837 0x10c6295865e885f)) (q (w 0xdba101c20309e1 0xf94394436f828e 0x1afc2c6867c8873 0x48c2f844438ece) (w 0x48e1a083430ba6 0x26ea0c6c20d0319 0x2f449f420d93a2 0xd0e00088848683))) (q (q (w 0x41a16cc00105b1 0x7e44f341078002 0x10c621886948897 0x1324180818308fd) (w 0x10ee000843a88a7 0x55223bc0df020d 0xed444f447b8362 0x442943b5875e)) (q (w 0x17c409385b688ff 0x1186230869c892f 0xa225dc9570cbd 0x97c24b44d380d2) (w 0x149429486ba84bf 0x19a4290866a892f 0x12dc35844d5892e 0x3040aa44d98d1e)))) (q (q (q (w 0x13d629b8263133e 0x10f2084c0010211 0x419d443d8002 0xcf6000833c8677) (w 0x233a27dc0010dad 0x450345158002 0x1ee000807a8a7b 0x23722a5c0010c4d)) (q (w 0x4469454d8002 0x15ae00089b48ac7 0x1b62063c001018d 0x400a45718002) (w 0xde0008036802b 0x14e212cc00104b1 0x740ed40018002 0x14e6110825702ae))) (q (q (w 0x5422bac01d0f9d 0x6ec2764579896a 0x163e0b78a2e8af7 0x16fa101c4a50405) (w 0x2cc0844593822a 0x166e18c833a8b2b 0x7c0c5459d87f2 0xb444ba81d68317)) (q (w 0x16be02e81088b53 0xcf22dac4250c09 0x90437645d185d2 0x7bc19e424183ce) (w 0x83e1d7820e83df 0x13ea19ec04f01fd 0x157c21e45f180c6 0x15cc2af82ce8bfb))))) (q (q (q (q (w 0x18b6413844c8c4f 0x1a6a319c71500f5 0x105c226442d885a 0x18fe02d81088c73) (w 0x1df4328c05b09f5 0x195e20b86048cab 0x168c27a80c10cfd 0x19a428f89ef03aa)) (q (w 0x46c367467f892e 0x1a9622c88b68d0f 0xc14131834f08c6 0x1952359c1810992) (w 0x30c06085a30362 0x1a1c03d86b30166 0x15cc28f85eb04f2 0x19e408d8a9b0d76))) (q (q (w 0x125c334855f002a 0x6dc41946558c42 0xc1433f827d0506 0xf9c49f84c90302) (w 0x2a6c24b8669017e 0x19fc38486528cff 0x2a7c08d85730caa 0x19a42af80150cf2)) (q (w 0xf5a32ac621092e 0x2fc1f3844d041e 0x19a454d851f0286 0xd5a0a1c655092e) (w 0x247c334420f80ce 0x18ca32aca9b092e 0x45c54d85730dda 0x5433c82790c42)))) (q (q (q (w 0x1aec24b86690abe 0xbc61b082f08c67 0x1ad40a186330bd5 0x7bc08441438caa) (w 0x7be2b785730a3e 0x1a32199c33308a1 0xd8602d80630ed6 0x19e2319c0c10f31)) (q (w 0x19a42af80c703ce 0x19560a1869b092e 0xd541fb83210b45 0x30c2fa43f7898e) (w 0x19fe0a680848beb 0x1aea1bcc3790d79 0x19e408f85730a76 0x125c334855f018e))) (q (q (w 0x31e0a1869b0c42 0x19a42af80150cf1 0x3042d1453b892e 0x134427d46878186) (w 0x1b2e05980bf0c42 0xb1c0a1869b060a 0x2a6c3be805b0a76 0x19a2367c4970cd2)) (q (w 0x50c34d84970d96 0xb3a365c53b058e 0x20cc0f885cb0266 0x1b2c1318199045a) (w 0x16c0ee86cf04ca 0x157c28f877d03aa 0x14ec0a1869b0ae6 0x19a454d81810992))))))) (q (q (q (q (q (w 0x132435246cb892e 0x2a6c0c0851f04c2 0x20ca352c4970cd2 0x8b436586a5035a) (w 0x60428f826104c6 0x8b624b86691536 0x1a1a352c11f0c41 0x19a4365822d0362)) (q (w 0x31c21e422d892e 0x1a6a365c6b50caa 0x1b3e29d81430d4a 0x157c1ad837f0d95) (w 0x1a3436781430d36 0x1884116865300c6 0x8b406386528d97 0x126c22f8490818f))) (q (q (w 0x159c2b7855f0352 0x1a8420383788353 0x56a1bcc0df0d06 0x1a841bc86ed04e2) (w 0x1a34343853b0c7a 0x31c2af834700c6 0x17ac11686530caa 0x188424b8669017e)) (q (w 0x41436781430d36 0x31c2fe836b0352 0x50c34d85730caa 0x194c35786cf0166) (w 0x1ad20adc621045a 0x1a1c353815b014a 0x18c34684970cd2 0x296310822d0ca6)))) (q (q (q (w 0x1b2c05284c706c1 0x8b432980630d1a 0x2cc2b981090c42 0x172a052c6210d9e) (w 0x1b3c31080a50b5e 0x8b432985730166 0x50c2fe869a814b 0x20cc16f81de82b7)) (q (w 0x128417384870756 0x13b424284ef0946 0x1aec26082730d7a 0x1a0c35083471536) (w 0x14ec2b9855f0c7a 0x2a841ad822d0ca6 0x56c346835d06be 0x6a60ee81430d36))) (q (q (w 0x14ec2b9855f0599 0x4c01c859683bf 0x41c0e081bf0122 0x77a009c0630fd2) (w 0x25f201cca810352 0xbec54d40918946 0xf74052851f07b2 0x12943ef41a98072)) (q (w 0x6fe28f80a507ae 0x19a4419827d0401 0x13b20efc0a5092e 0xf6417b84c1037e) (w 0xf7405280c703ba 0x6fe01c8a9b0a3e 0x5ec2438283086d 0x1aec1ef85eb03be))))) (w 0x7942e581430d36 0x77429d822d0ca6 0x19a454d8039018e 0x63c1bf092e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,21270122686145945190403334896680943663),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,67959012545174701456679958732821757983),(10,12953510016),(11,1135012671227527324),(12,121504424403051),(16,135254426902663),(18,135254427451527),(26,4888595568657767060404891605606545),(27,8486326506314072531041),(28,8929309564614212255776),(40,1135012671227568284),(44,995390086119030925),(48,927820696128970767),(59,113261375783055),(60,127008090243279),(61,11677450286),(62,98416425255046),(63,1139544311488717007),(72,1139543212849496237),(73,133605428469966),(74,105560230273079),(80,1108019114163789971),(82,133051041374322),(84,516126),(87,1013428677575835851),(93,1107986124989735047),(99,8929309613542815449120),(100,1094501717541290188),(102,69520872399639042279432326),(104,120960574931148),(105,9335142502163457663131),(112,16912924735),(113,14765605021),(115,7489873533320495882254),(122,8892402614052060274830),(125,14832279698),(128,1108004269683515593),(129,11946770571),(130,279240771163602966),(131,279240771163602958),(132,279240771163570190),(144,85772108693537),(145,105563586494497),(146,85772108308513),(148,123155772473377),(151,123155504037921),(155,1071962825998852264),(157,8928926776787827171359),(161,133056007430258),(168,576527830432464958),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,8928760122709149089824),(174,92918531571846),(175,95117554827398),(176,99515601338502),(180,16443400371),(182,1071970524324905102),(184,127007485771918),(190,864791194214334521),(195,8523413689381267292294),(196,1035923583082487942),(197,1035927981128999055),(198,16913399937),(199,1139543762471190740),(209,123709890961565),(210,101167352135833),(212,8929309612993059635232),(213,12349530259),(215,596739995343826685928989139083),(217,95669055742090),(220,131955220668495),(225,8781627575667500040331),(240,12148097178),(241,16576872562),(245,16174932151),(247,65286384944610921354092558),(250,869290946692645017),(257,8892375593004522021037),(258,1085466478256726161),(262,9076770977245547618456),(263,8781587041620981850251),(266,61055882634895298021572658),(267,123709219807439),(268,1085481323139809415),(274,8966153571994233585811),(276,1089971177462849682),(277,62870046285209169762017416),(278,133052651987058),(279,135252212621478),(280,8781483443984602022030),(281,16309305525),(285,1139543211977146575),(288,294663884419202946561789394975),(290,16576823350),(291,4353683833214512390166),(298,12416393279),(300,8855473083909187567713),(303,85771571175457),(307,1035941176275001478),(310,68727060914268),(314,15436726383),(315,98967590625448),(317,38690090632493787752112145),(320,74357424237336549335113902),(325,8781587041617827709063),(327,11946811531),(344,123709018079389),(346,133605159985353),(351,126456723005504),(356,73448995797587611309555760),(360,1085464278964977830),(361,131956899332303),(362,138553498493024),(364,67706561089789893955813438),(366,16309305522),(373,134156727763127),(374,1134973634269118494),(375,113811266068619),(376,98531623722164633612115974),(385,1089971177127100555),(386,1040432681274695830),(388,9076807007143957037206),(389,16309362842),(391,1008919579114192929),(394,8781438389294415822982),(403,121510599155912),(407,1008911876761067551),(409,72846562295391919675932832),(410,66800826302568819349110920),(411,123158188081185),(413,495439944778072078),(414,66496823744058005491163275),(415,1135040711928242311),(416,127008089776263),(417,4058720588815631900689),(419,576514084792107040),(421,1108002620214263943),(422,67707557569739948162424879),(423,105565532823704),(424,6604465833934066016281),(433,16107815023),(438,576522879072854048),(439,1013428676904624273),(440,76473450493251992348631240),(443,1135039611141693582),(459,1035941176207663182),(464,1040437628540108969),(474,9076834033689725354184),(475,1108019114164297941),(476,1094501717541298383),(478,819734305005428752),(479,131956831346800),(480,4722915982504236662839),(482,1013428677374058641),(483,8966189573302924755083),(484,1013428676904296593),(485,113262583619662),(488,123709286916303),(503,1040450825162973326),(504,16107700353),(505,1107997672009310343),(506,123158188490785),(507,73148535419309650628165746),(509,127008761307302),(516,74357719596934552620490887),(518,7969714102104837218440),(519,4612231017211802509375),(524,139099765014663),(525,1108004269079322759),(527,14832697501),(530,123705595469969),(534,73148276741502573050716192),(535,131954281291873),(536,1035951071812313184),(538,16979918987),(540,139103322218713),(541,576514084792041504),(542,576514084523606048),(543,120960373604491),(545,16913006721),(549,8892402596457928048775),(553,1108012517094187143),(555,1884387),(556,1982691),(557,4464621008332886638617),(560,123153355907105),(561,100617327837352),(562,98967590600871),(563,1139545961964257461),(565,74660061741312600339505294),(566,128106460790951),(567,16040878279),(569,9076838540587685961878),(571,698092029250625550),(573,96218744242310),(575,247715023881977881),(582,1139545961964150962),(583,1139516269646774416),(585,1013428676367556761),(587,16241319991),(590,1035908187906162799),(591,74356575772678101706883206),(605,1008906376451637281),(615,4169256924873861890073),(616,105563317608481),(617,59848285179029953738506375),(618,16241836151),(619,4722875446807511826479),(620,13825409135),(621,8781587041621317828747),(625,932341341543014542),(628,1135039613222322352),(634,6752310067930112245898),(636,133603012305031),(637,292751570045681678),(640,1085491219147604103),(643,16376553698),(648,133602945130635),(650,563016481593212990),(651,4722659250934043107357),(652,16309346511),(653,544971293200941088),(668,71937838581641965567402122),(669,133048893849664),(670,4612235524110300332094),(671,131951798304880),(672,131956832059503),(674,1135040163111460976),(677,563003285641371677),(678,576523981403512894),(679,563016481593237611),(680,4612194984014454849553),(681,1135040711928258743),(689,4612217506412920422462),(693,292759816382890001),(696,4722915986902954598462),(698,8781474434036232544391),(700,4722915986902551945278),(701,1085498366040080557),(706,1013416030842986649),(707,563017031415988289),(711,4353895502396998934550),(713,7084198277837396107289),(714,680077630741143566),(716,80273610948638),(717,914291202865094670),(718,8117513208832459399182),(719,1035908187906162790),(720,1080925489730166817),(721,1089951383434608754),(722,9298267032263778271442),(723,9335142504363017797836),(724,596759038619039029267589882026),(726,1080944184179867760),(727,2287607951916737413137),(728,702641815480746012),(730,8929237525713952587804),(732,3579024168757156331537),(733,116009685147786),(744,896276804355612686),(747,684627416971264024),(760,2914878323462559227926),(761,80273610948728),(762,1108004269481975943),(767,126454307086364),(773,80273610948714),(774,113812809629815),(777,105563317280823),(780,38689795687281932074868784),(787,535964093543481376),(788,134156728000687),(789,9335147002462603526283),(790,123709555277984),(791,927821796849270862),(792,9076870067985174356103),(793,1108004269884629139),(794,4464621029226963206169),(795,1135040712800657583),(796,123709554950301),(797,76171219038348335122047176),(799,644048833722179606),(800,100065759207481),(801,1135006073687965820),(804,14765629579),(805,9076870054785934540935),(806,8966153548904489427118),(807,8966153548354129412230),(808,644050482989621270),(810,8928760122710826557487),(811,1089994819713777692),(813,12953387038),(816,15435948062),(831,4543735173391551892811294102880392),(832,7084207325725359611937),(841,909811795513712747),(850,1089933788496535585),(857,609139647863754334114766061718),(864,1135040709109670057),(865,1013431426220679325),(866,1080969473349263407),(867,53802881065457397176590350),(868,14832836817),(870,131956831797359),(872,1035951067181686880),(874,14564294809),(877,139100503261331),(879,9076870059737629712519),(880,119311240405195),(881,8781627576767011668110),(882,8892393616749014556841),(883,116562259992721),(884,954876934080757899),(885,1108019111345447062),(886,508942495779250208),(887,12886392895),(888,1107997671807983751),(889,16108011631),(890,15436529783),(891,1013428677642936480),(892,123158188392481),(893,133602676392070),(894,9298253512116161364118),(895,135253957615766),(897,936862535705477262),(898,8892402616801443791046),(899,139104664240282),(901,123705796829338),(902,1949879),(903,576496489652813855),(904,65289669010057027776749704),(905,1013424278857842841),(906,1892527),(907,1085491219751575712),(908,1085468127255675049),(909,1134987379708313724),(910,864771402066083904),(911,1008886590141939808),(912,55616380669045303061651592),(913,123709890896079),(915,127007553347786),(916,139103322218696),(917,133605830877365),(918,139102114128026),(919,100615447625752),(920,16309223622),(923,1071977671553573003),(925,16912490526),(926,113261912449102),(927,819735405792378934),(928,16980353224),(929,1008911881861857337),(930,106115288473724),(931,135254024249479),(932,76471642442086551982915648),(934,7986405406),(935,12214788126),(936,16309403831),(937,16308854923),(938,1035928531018924151),(940,14765670547),(941,133053792837696),(942,105565331054656),(943,123157517099104),(944,16510476463),(945,62871558931738411075223692),(946,9335137995266167873743),(948,12885958686),(951,16913268865),(952,15033958529),(953,71938761044959085263454342),(956,120960373612683),(957,1107986675685204103),(958,1040432130981970062),(959,13825335326),(961,932341341542989959),(962,12886327359),(966,9076838534540170444934),(967,1085497268072218825),(968,1071953480082661515),(969,8892375592454766067885),(970,1076461478293586070),(974,4722911454162846146592),(975,8781519474430888452238),(976,932356186829086862),(977,132506252452049),(978,16107552879),(979,123156980162656),(982,1802387),(983,9298244511517264707756),(987,1107986675684991111),(988,132505379938511),(989,98968060395688),(990,76171219038348332974309544),(993,1071970524056371281),(994,1071971074416189575),(997,563012083009585200),(998,113259361722383),(1000,932329795529891983),(1001,16576823398),(1004,6309281903255692296206),(1006,11678343306),(1007,14161641672),(1008,97868213076106),(1009,139104060407989),(1010,12215238719),(1011,1085491220020134095),(1013,106114214731921),(1014,139102315430088),(1015,1654931),(1016,9298244511517197738153),(1017,130853629173902),(1019,1108004268877865098),(1021,33249260347934903160397838),(1023,945868085222645907),(1024,13825335343),(1025,1139540462661107912),(1026,864786796167815192),(1027,15101272268),(1028,135252212498579),(1029,1108000970946822279),(1030,123709622444235),(1033,4990074464832576766290177739653176),(1035,106115020226720),(1039,16309108890),(1040,1085481323207377038),(1041,127007486197902),(1042,16040878255),(1043,15101305032),(1044,135254024446087),(1045,15101305049),(1048,1108007018462544022),(1049,1089970077414260850),(1051,132505044336841),(1052,16913440980),(1053,14094540954),(1054,2007261),(1055,132506252378321),(1056,133602945056918),(1058,133602945089690),(1059,106115221528736),(1060,1139543762471190745),(1062,8855450584058294812829),(1063,16309223574),(1064,1108019114164330709),(1067,67624327643168),(1068,1139543212849602736),(1069,127007553347789),(1070,133605831098551),(1071,1013430876196315281),(1072,133053792870464),(1073,98967590600824),(1074,120960373604556),(1075,833234654902861856),(1076,1035933474257379361),(1077,138554371711148),(1078,133602072543379),(1080,123709622419609),(1082,7121253958802984001682),(1083,38690090871215908446470169),(1084,14161395859),(1086,127007687565462),(1089,134156727894199),(1091,16577462335),(1092,98967590600810),(1095,9076622335916782067862),(1096,4722803380417381130272),(1097,8781460923787441963176),(1099,98967590600734),(1100,553978492052824093),(1101,1085491220020101280),(1102,127007485812883),(1103,9076834030940744958152),(1104,623996137777678498835893469358),(1105,74357424237336549335089320),(1107,123709890822301),(1108,16309223559),(1110,9298244508214971719852),(1111,788223404620783751),(1112,9298253493974353764530),(1113,9076622340315030012054),(1114,4722659250934043107353),(1116,16309256339),(1117,1135039612752502985),(1118,55012618834602977764950150),(1119,16308715670),(1120,4722659250934043090969),(1121,4722911454162845933593),(1122,97867944616083),(1123,130306893521050),(1124,927840490828922958),(1125,14094516363),(1126,16309346479),(1128,8486475168537720193207),(1130,544971293200744473),(1131,12214722614),(1132,4722659247085215547417),(1135,3578947591070816616470),(1136,1076481271315136687),(1137,1139543762806735053),(1138,8781442908838773792903),(1139,76473450493251992415740104),(1140,1108019114164265138),(1141,819750800968704143),(1142,133051108515864),(1143,133056343007334),(1144,15435948079),(1146,4722911454162845958169),(1147,16510673103),(1148,8781582535272575656075),(1150,133603012305062),(1151,123708816728209),(1152,95669055742095),(1154,16309428455),(1156,16309256394),(1158,73148276782031671162241056),(1160,131953610055734),(1166,8781442908838840983698),(1167,16175128759),(1168,64383048328715367900954771),(1170,1139544862251253964),(1175,139104530219221),(1176,69520872399639044158505094),(1177,1108012516020265095),(1178,62871706699349633019265160),(1181,133606099534007),(1182,132506252443808),(1183,127008089751687),(1184,1089971176791556242),(1186,14765605011),(1187,127008090022023),(1188,115462546604170),(1189,4219246330294658328979492876402824),(1191,65288746528717261354746001),(1192,927826195768303754),(1193,74357904041833097692495926),(1196,11946770579),(1197,68727597850716),(1199,819738705199775883),(1200,139103322177744),(1201,819708462119526429),(1202,127558852821199),(1204,9298267032263778009266),(1205,819708462119526425),(1206,8781582520977380917393),(1208,864790096045736000),(1209,869294794916208694),(1212,1040428282691272873),(1213,1008905284121591904),(1215,869296444452053046),(1216,7084360468456138932288),(1218,139102315413658),(1219,1035927977906790439),(1220,1071958427885191337),(1221,1071953480082866331),(1222,123709286916241),(1223,833262149740863630),(1224,1080977169931051089),(1225,1099011915781652655),(1226,1085495067438088337),(1227,16510673071),(1228,135251675668647),(1229,1990894),(1230,74357904059860691146924166),(1231,100617260753031),(1232,130307229163723),(1233,14094033035),(1235,16175194339),(1237,463901001410535438),(1238,106114751783059),(1239,16309166281),(1241,355820107844632593),(1243,532543),(1246,788210208870621214),(1247,106115086909494),(1248,74357719596934550540116103),(1249,71937727887666722817318942),(1250,1085466478122491934),(1251,15436013598),(1252,65289410570967669760229521),(1254,8892393607402695819432),(1255,1085491220020134100),(1257,16510754991),(1258,1076485117055426698),(1259,132505379938449),(1260,14765670557),(1261,563012083009781840),(1263,1085495067505451184),(1264,135799887020056),(1265,131957033410728),(1267,8781442908838773768327),(1268,8781582520977380950155),(1269,1108012516423360662),(1272,1085491218744606873),(1274,1071984816164249742),(1275,4612194984014522097681),(1276,1013429227197423769),(1277,8855364996965891448886),(1278,1013430877001736352),(1279,123709018439840),(1280,1139543761732501657),(1284,4169256928722756698144),(1285,74357941011913781099774119),(1286,8265069165717538734161),(1287,932341339932188702),(1288,1089997561312190569),(1289,589313866818858806467603021958),(1290,1013430876934668495),(1291,123709823328401),(1292,4722875449006535335984),(1293,8892402627797768069296),(1294,1139534415280013472),(1295,9076888082933775646886),(1297,38690090848697359412887599),(1298,576496489585696785),(1299,133054732320879),(1300,100616723824797),(1301,1085494517682217105),(1302,9298023803246062305434),(1304,932341341543014539),(1305,16913416315),(1309,1135007169910759478),(1310,1071952930192629902),(1311,819725505287946270),(1312,133054732394574),(1313,131955220668463),(1315,9076626847211648532614),(1316,7600923328665922953231),(1318,62126769430560),(1321,16241352734),(1322,1022417731935420554),(1323,138554572234864),(1324,11275575326),(1325,927841584031473721),(1326,810742502202245148),(1328,1080962878159519856),(1331,126456051982451),(1334,1108019114164002994),(1335,16912441374),(1338,131953610121328),(1339,1035927980054863896),(1340,15503646895),(1341,355810211233259542),(1345,8929093420972781052018),(1347,1094475325906215047),(1348,15503843511),(1349,9298267032263778312402),(1352,609132997886266709317818400902),(1353,1008925627301560472),(1354,16040878247),(1357,16242229367),(1358,609139043400997667880750751910),(1361,133057014063216),(1363,138548666654744),(1364,4612194984014454841361),(1365,1090003066655006832),(1368,1134992876326101017),(1369,1080949682677350433),(1370,12953387128),(1371,133053860348018),(1372,1013424279059169433),(1373,1085491220019675289),(1374,139103322112160),(1375,8264843959342521901081),(1376,100617327558790),(1377,133056342933615),(1378,138553901154415),(1379,648576623611994127),(1381,648584319253864473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194c03183dd03dd 0xd6c0dfc621045a 0x31c01c81a90d1a 0x31e20585868073) (w 0x15cc2af80010879 0xfda000c5670ade 0x5ac11081c100b6 0x147c132826104ba)) (q (w 0x1954052856f0ae6 0x1a341ad822d0ca6 0x50c34d815b06ca 0x125c33480390d6a) (w 0x8b4329853b0dda 0x6fa0adc0390d6a 0x1ad40a1869b06ca 0x1a3201cc15b0072))) (q (q (w 0x56c1ee803913d6 0x1a9454d80a50a3e 0xe60a1869b0a76 0x542052c4b302a1) (w 0x12fc0a841438072 0xa1c142883282b7 0x2a0a0dfc2db0353 0x181415981bf040e)) (q (w 0x47408985eb0b96 0x19e408586210232 0xa8430241bf8d4a 0x35c364808e83bf) (w 0x8062c4815083df 0x8b6226836f114d 0x263436483ad13b1 0x6fc34d810b045a)))) (q (q (q (w 0x6fc34d810b0562 0x172c08a8620845b 0x1882116c5eb045a 0x113a09dc22d0276) (w 0x43c0ef422d904e 0xb6c31082070b96 0x6a20efcab70216 0x4ee09d81df053e)) (q (w 0x6fc34d81270cad 0x49e2e5813b0cf2 0x19e431081110b69 0x6fc34d81270276) (w 0x6fc50b869a824f 0x46c3104127824e 0x4ec33c81270b96 0x17ac08b8620824f))) (q (q (w 0x49e09d8679024e 0x19e2073c0e707f1 0x1054216413b8546 0x6fe15388328353) (w 0x55a0efc5371011 0x2312138c78300de 0x260451442738442 0xac60778950850b)) (q (w 0xffc02680fd00b1 0xda419d831901e2 0x72c0fb85bf00be 0x19bc0b186110aee) (w 0x6c438c86771462 0x852026c7850dde 0x19cc22a85730ada 0x1340e980450992))))) (q (q (q (q (w 0x1c7433a857f0362 0x19e412d82130356 0x14dc13080c311fa 0x136377878502e6) (w 0x74c33b80450d25 0x95c33e805105a2 0x3c4514829b086a 0x1e140d8804d0dde)) (q (w 0x144c33d40598cea 0x19f433a845509ee 0x19cc2b9856d086a 0x1640818213060a) (w 0x1bbc3c281b10cf2 0x88c0814059809a 0x1e140d8805901fb 0x16ec49d40598dde))) (q (q (w 0x1c72081c8fd0302 0x9820e5c1ab0186 0xb7e37782158a6e 0x19ec3de840f0ced) (w 0x19f40d681c50cea 0x9743a4829b0afa 0x5fc38e822101de 0x164026867905be)) (q (w 0x1363778785060a 0x1bbc02685310dd5 0x13637780590396 0x54c4ac89990f09) (w 0x1e14443826302fe 0x274c33b40598dde 0x15cc2b285430906 0x19ec02682650f0a)))) (q (q (q (w 0xa44149898e838b 0x1e1402682550436 0x7120e5c6ef00b2 0x19cc0e5802107ba) (w 0x8841288157132e 0x134377878500b2 0x105420b82b880b3 0xdc33883ff046a)) (q (w 0xc37785650d66 0x1643c280450082 0x13412a834f0cf6 0x714128829a838b) (w 0x1e1402c81b10082 0x6c442286ef009a 0x16402086ef0f0a 0x93402881d2838b))) (q (q (w 0x3c414284350536 0x8d40e2898f0dde 0x1343c280590362 0x30c147871c80b3) (w 0x164127825303be 0x1363c2804d0dde 0x18ac15c80f707fd 0x1440b188bc80b3)) (q (w 0x1c50940f7802e 0x164433841c58016 0xfc20e5c42f0d32 0x8ee22187710476) (w 0x10541868149089d 0x93611d83ed0886 0x25c2128c2ad0885 0x93212ac8630b1a)))))) (q (q (q (q (q (w 0x522126c77104a2 0xdec227887101e6 0xeb44c287410ee2 0x93411d831b05ce) (w 0x952079c3f10886 0x25140af815d02c2 0xdec20a85010e6e 0x3cc1f884c30ee2)) (q (w 0x2041f740f38886 0xb8417284a1139a 0x1e3c40140819456 0x128c15382548293) (w 0xfc451580810292 0x3cc22784490886 0x110c3b283f08103 0x2063b880810892))) (q (q (w 0x3cc1bf837d0395 0x20420a877081e7 0x2194040c0f30886 0x3ce3b883810882) (w 0x1dc422084471135 0x5241d680f28293 0x526320817c81e7 0x238a0bec8070ee1)) (q (w 0x163432c41cb884e 0x72c0be423b8cd6 0xc2a0bec7710886 0x117422b82dd052a) (w 0x1634339424d82fa 0x24412a42518d52 0x93412884c1090e 0x24622187e301e6)))) (q (q (q (w 0x9442b087fb0475 0x95410580811492 0x1ec22187e3036e 0x13c40ee8565098a) (w 0x3cc04884e70982 0x2cc08487688477 0x113c085823b04c2 0x29240cc81910afa)) (q (w 0x6dc12a820b0102 0x13c422187e30ee2 0x24427384c500f6 0x70211dc56501e6) (w 0x1634030864d130e 0x95410581990476 0x13140ee81b700f6 0x24427384f10982))) (q (q (w 0x2042b285610fc6 0x1860be80f30886 0x110c03084a1100d 0x1dc422184150ee2) (w 0x1c5c50e406187e2 0x3ce19288648123 0x16fa0bec415139d 0x11da0e0c5cd0b1a)) (q (w 0x2442b287690216 0xfc422180610ee2 0x8ec2cd83fe8477 0x244222835b0ac2) (w 0x1dc41f8844300c2 0x110c030877112c2 0x7041c689608123 0x1dc43b4809100be))))) (q (q (q (q (w 0x1861f880610886 0x24626881170ce1 0x18603080810795 0x15240a8408182a2) (w 0x8ee4db804c8383 0x542126c4b50d2d 0x45c46c42518576 0xa1652d866e84ab)) (q (w 0x54215cc58302a1 0xb7e03082bb8476 0xc161bf84c309d9 0xc2e4f888a71575) (w 0xcee02a8385011d 0x189a058c3bb0161 0x151c0a842438486 0xae62a382b8869f))) (q (q (w 0x67402d85d108f9 0x5dc264897903b6 0x75c0c581d4833b 0x9560f382548317) (w 0xf221aec0a30451 0x285c394835f87da 0xdae0c1878286c3 0x38215cc4ad0571)) (q (w 0x132c4b640e18546 0xe1614a88c686f3 0x7644ef834908f1 0xeae15180608693) (w 0xc2a1ddc4b702a1 0x9ac28d41398272 0xf2625c81508617 0x269c53643cb8a8e)))) (q (q (q (w 0x26fa1ecc21f0afa 0x10e442443df8b02 0xe941d1822887db 0xfde40387e687e3) (w 0x202203c57d0895 0x211c030440b858e 0x109e07885ac881f 0x5cc15382ab14c1)) (q (w 0x10be3798150885b 0x147c29885450476 0x8d414e825d00c2 0x10b40b9846314c2) (w 0x15f44c544378302 0x972220c1b5036e 0x8ec088844110ce 0x10b435c82950c3e))) (q (q (w 0xaa4301829f0cee 0x2aac2174441886e 0x1104422823b0a8a 0x10dc14f81b500c2) (w 0x854216c42d0302 0x10de0e086ac842b 0x1ad425584c91556 0x26240db8a608883)) (q (w 0x1104221c23503aa 0x1116151818c8883 0x2104220844b80c2 0x117e10a81b1085a) (w 0x118e2b280150475 0x111400a445f88be 0x1ab41b181c0888b 0x118c35a823100e2))))))) (q (q (q (q (q (q (w 0x117c11085ad0436 0x2a8c10a844500c2 0x10da0e0c42d1082 0x1ad455181c10956) (w 0x184231842d1082 0x14dc13141c1888a 0x29820e0c1c1085a 0xb7a10ac27d0506)) (q (w 0x10414d427d84fe 0x1ad216fc1b1131e 0xefc13e854905ba 0x93c35684c9104a) (w 0x18fc118427d8382 0x45c11d80b304fa 0x9fc33b85e90c3e 0x2622118c1c104a6))) (q (q (w 0xb7c11884ab09ea 0x704127825314c2 0x45c0844215842a 0x852127c23b0463) (w 0x18dc2204215846a 0xa7c22182ab0476 0x94c10a81ad0896 0x1042d642158382)) (q (w 0x96c2be81db0aea 0x109a129c2150382 0x9cc14d825302fe 0x2a8c15d42538382) (w 0x1ad435685490956 0x94c111844500c2 0x187c08d870e84fb 0x21d42e480610cee)))) (q (q (q (w 0x75429c806503ba 0x86c12b827d03b6 0x94e0e0827304a6 0x1842bf8535085d) (w 0x6c408142578476 0xa743cf81c48207 0x152455181ad04ae 0x70410a81030d6a)) (q (w 0x19da12bc2530d5a 0x2dc22285e9049e 0x95c02d801d0b5a 0x7040d8861f0166) (w 0x30c03e40b784a6 0x2dc2be81cf04b6 0x8540e082530362 0x30406185ac816f))) (q (q (w 0x73e08881048383 0x13f410ac83d07f9 0x6ec2ac886a849f 0x94e0fc89788377) (w 0x1aea12bc5270071 0xb0c054427d8b02 0xb7e19289348577 0x159415d80150cd1)) (q (w 0x3bc43c8948877f 0x108407144278012 0x10b609a89c881c7 0x27aa217c84d071d) (w 0x11dc36344378a66 0x11060f385690ada 0x79c2b4855d0c31 0x112e2b681088887))))) (q (q (q (q (w 0x1eea22fc2c50211 0x1c64168847d83e6 0x1b340a844858436 0x178c04886168923) (w 0xaf4026409189a2 0xcf215ec06102a2 0x42c1fa86f901d2 0x2644506869881d3)) (q (w 0xc0788a90867b 0x128629081508937 0x9da252c5230ae1 0xb6a259c193046a) (w 0xc52268c14703f6 0x38411d44e78642 0x159411d801501c3 0xd5a27bc15109db))) (q (q (w 0x190a1acc359064a 0x1af227ec8630b02 0x1dbc00a427d84fa 0x14d62c0868e8a03) (w 0xa8c2804539802a 0x11140f585388a03 0x14e40f586908a73 0x25a20f5c2a3088a)) (q (w 0x14c411185398556 0x25a42aa84f08a77 0x14c428481990342 0x13c42aa86c08a87) (w 0x150c47e8281032e 0x247c1ec853b1192 0x23a441f850913a6 0x130c1118531134e)))) (q (q (q (w 0x269c29c453b8ea2 0x1d44298822307b2 0x4c446a868e8a73 0x19bc29d868509da) (w 0x14ee3a884c303d6 0x12c2e080590109 0x21145128901007a 0x291c0ca80f10c2a)) (q (w 0xa0c05d88fd0502 0x14e4464853b0bc2 0x1ec1ec82250cde 0x274c48f84c3134e) (w 0x7ac03084ed0ea2 0x2a1a01ec2230a62 0x6d4139401f803e 0x17ec0e7861480b3))) (q (q (w 0x21140da84b2839f 0x1644ea885c844b 0xa060048273013a 0x14c412e822504c5) (w 0x11c432742258446 0x98c11280a1104a 0x88c29880050502 0x98c54a87508503)) (q (w 0xcfa1ecc5310446 0x142411c80070556 0x88c131825d0326 0x3c40a942398a62) (w 0x8943a882810472 0x88c29883d904c6 0x13b40e7866e8473 0x88c1548a2d01be)))))) (q (q (q (q (q (w 0x73e0f581670556 0x131c22b85531145 0x2cc29881cf0996 0x73e155822302c6) (w 0x8bc4c98a0b0311 0x6262988165047a 0x16c40f381110e1d 0x18bc26580ed00f6)) (q (w 0x13b438e85ad0b32 0x3c414081eb00c2 0x16fa19fc751007a 0xb3430883d98b5e) (w 0x1b9c1e886c5025e 0x2cc03083cd06a6 0xa0c41e849a8a73 0x142447482770a72))) (q (q (w 0x115c03d84cd10ba 0x554021804b0362 0x7ac276833f108a 0x8e40e782810a62) (w 0x88c3a88189007a 0x79c0bd82c8867f 0x1ec345866f1192 0x62419f84c9098e)) (q (w 0x88c0f5806109da 0xf43a88239039e 0x187201ec2390186 0x7e441941cf8222) (w 0xb2614b898a8473 0x101a19fc3dd1219 0xffc2d1832300e2 0x7e416487ad0606)))) (q (q (q (w 0x274c29b89d3098a 0x28cc155883311c6 0x2162164ca33054e 0x131415382ab0472) (w 0x15fa11cca330592 0x1e7443042c9848a 0x15b4519855d0546 0x1aec093870d0cd2)) (q (w 0x14e611f8244880f 0x273a164c23f0591 0x3c42d1453b900e 0x15163ef88648a87) (w 0x23a2a9c74111c6 0x15c0148077029a 0x5e43ca82ad033e 0xc2be81630176))) (q (q (w 0x13c425181be8053 0xcfa014c4c30052 0xa426e818f080a 0x106c37f88070626) (w 0x15f435780c305f2 0xb8c1708239024e 0x5451984c30aa6 0x14ea014c55d080e)) (q (w 0xa401b4077882a 0x1a6c35d84c10aba 0x154c17082e300ee 0xa651984070986) (w 0x15b407887d91281 0x112a0bcc0630ad2 0xbe437888ed016a 0x19a40b781790b46))))) (q (q (q (q (w 0x18c2a982e10052 0x23bc520842714a6 0x15f426084c3024e 0x15b411c807b080e) (w 0x129c06940299466 0xf543ee82ab1282 0x2d42f582f90daa 0xb8400280030166)) (q (w 0x112a069c23f05c6 0xa40de80d3024e 0x95409d40d39466 0xd5c2be83f311da) (w 0x29042e582f50dce 0x34c02d806300ba 0xa435a8a330aba 0x252a069c2e305c2))) (q (q (w 0x6fa0bcc1ad0392 0x19fa0cfc8af0556 0xb840bc80570712 0xa8c07181c9035a) (w 0x17c2e5802d033e 0x15fc2658a410646 0x1ec17080031466 0x42402d856d01a6)) (q (w 0x49c1f988ed016a 0x1ad2016c56d05c2 0x169a02bc0290c6a 0x15a071c2e305c2) (w 0x134c0a7405784de 0x3ec41980d702ea 0x2f415182a70556 0x15c2f5802f0daa)))) (q (q (q (w 0x38c20a84210d36 0x1ec002802d03c6 0xa4170856d01a6 0x114a016c2f91466) (w 0x116401688ef0fa6 0xb62b680d300f6 0x1164229863511dd 0xbe29b80290d6a)) (q (w 0x9e4017845b00f5 0x1aec00a869b10c2 0xfcc20d88ed100e 0x157401686690a6e) (w 0x49c01486b50ada 0x215a016c62105c2 0xa8c430826b024e 0xbe33486bb1466))) (q (q (w 0x172c37382fd0e05 0x16c031805d1482 0xc6c3d0405785ca 0xd2a069c07105fa) (w 0xb9c071c5370186 0x34e017802d01a6 0xb943a08385031d 0xbc519802d133e)) (q (w 0xb43a0854481f7 0x34e07d80d31466 0x3ee01780290889 0x6141808a9d04c1) (w 0x30c2bf84cd128e 0x18c220414f8a6e 0xa422c814e82f3 0x11020a7c0d3005e)))))))) (q (q (q (q (q (q (q (w 0x1cb45298057052a 0x49c01486b5029e 0x15b4069807b1466 0x53a02bc0fb10c2) (w 0xbc02b82e701c6 0x5a414d402d805a 0xffc324804b124a 0xbe078841507fa)) (q (w 0x1ad4093855d06d9 0x3bc2a140578052 0x261432487de81a7 0x4ea071c2f70e82) (w 0x6a202bca3300ae 0x3ee09386b5080a 0x10fc32481691249 0xa6c5188a4101f6))) (q (q (w 0xa451981b1086a 0x15c03d802d01a6 0x1eb42d140fb8ada 0x21da09dc02d01f6) (w 0x91447686131422 0xbcc2bf87ff03c6 0xe9438a89490996 0x10743a084150d36)) (q (w 0x28cc2b3855d0276 0x1ec06980290d6a 0x3ec2d1856d00ae 0xa651982a3005a) (w 0x1ab450f84810885 0xdc48f80e302f6 0xa9c15588890aba 0xa42a480030d62)))) (q (q (q (w 0x28cc151886101e2 0x15e1cc8076805b 0x105401783fd0396 0x28cc520802d0d2e) (w 0x15b403d80290a92 0x2a2412c402d81e2 0x1d0420a88370d2e 0xc016849f0936)) (q (w 0x1b6c01485490aba 0x230c476402d9466 0x1574016815d0176 0x222415188610ada) (w 0xab430082a70556 0x1b6c01485490d62 0x73c430402d9466 0x28cc15686010546))) (q (q (w 0xb203bc0290a92 0xe644c2402d8a6e 0x230447640bb85c6 0x157401682650506) (w 0x222415188610ada 0xab430082a70556 0xb601485491466 0x21842b6855d11e9)) (q (w 0x28cc03b86b10546 0x223a03bc0290a92 0x14dc03b85e7017e 0xaac444802d02e6) (w 0x28cc15380290a92 0x4ac5008696805b 0x1ac4135851b0216 0x180415188610ada))))) (q (q (q (q (w 0xb43328a33055a 0xa42a480770bce 0x224015814c8053 0x1ac10c402d8116) (w 0x22e261870480ef 0x79c35689d709d5 0x26cc16685c703ba 0x15741ff81cf10d6)) (q (w 0x12c0b686890ada 0x1ec42281a71202 0x6240c0846901e2 0xe7c22b83a902b2) (w 0x220c17584f90c02 0x8d411782a50cea 0x59c14e82a7047a 0x34e01485310ada))) (q (q (w 0x1002071c3a30051 0xa407182eb107a 0x3ee14b87e10096 0x226433a82a31161) (w 0x182c30e84f904ca 0x3b407880ef0c02 0x3ee01480fb108a 0x97413980f10c15)) (q (w 0xa5c014853109f2 0x74c0db88888257 0x182c00f817f131e 0xa5c09580f101de) (w 0x7e07d80d30052 0x187433a88b50bcd 0x2224132827f0506 0x89442281ad0206)))) (q (q (q (w 0x15b42ae80fb003e 0x6ca00fc0d30052 0x5640c0827300b2 0xa42dd885d08ae) (w 0x14c4238857e80b3 0x1cac13b40d38052 0x6d447e817b01a6 0x23a445040d38052)) (q (w 0x6c406984570a12 0x97427c88fd00b2 0x142438380290a62 0xa5c02580d308ae) (w 0x23f4298825d00b2 0x16407e802909f2 0x14c427c88fd04ba 0x145c38e40598052))) (q (q (w 0x1c6c2cc85b10546 0x15b42ae80ed01e2 0xa442282730186 0x164132801f0a8e) (w 0x5541408750803f 0x7c01480c30362 0x34c3a987e081a7 0x7e014801f052e)) (q (w 0x54c0c284570df9 0x89442080f101de 0x1a069c029003e 0x295423381530556) (w 0x89429880f101de 0xa400f88410326 0x115a00fc0d300b2 0x16616e83a308e6)))))) (q (q (q (q (q (w 0xfd2069c20f0ee5 0x43c2df40fb8546 0x3f612f85f90c22 0x3ec20a8123142e) (w 0x29ba07dc2ad0546 0x222414385e7021a 0x2ac42f741038c02 0x40a095c2a10e8a)) (q (w 0xa7407d812b0a8e 0x29ba081c2a1053e 0x222410385c7021e 0x1892095c0fb0c02) (w 0x190c10385cf021e 0xb6c09585470c12 0xa7414f82a10206 0x1892081c0fb0216))) (q (q (w 0x10942e7412b8222 0x45c08d869f0bde 0x4ac3048a6f023e 0x4ae08180fb0cfa) (w 0x3b4537870b065d 0x4ac2a380fb0216 0x444537413b8206 0x151c33a813b0c02)) (q (w 0x3ee08180fb0256 0x40e30585470e35 0x114a095c3390371 0x14dc2fa413b8a66) (w 0x53e26087f0829b 0x23e20b3c52d1415 0x1413341698996 0x5fe29b841a82f7)))) (q (q (q (w 0x18ca0c2c4c31435 0x162c01b41898a6e 0x63e3bc843e806f 0xac20cfc2e107e5) (w 0xb0c08241a98012 0x6d617183b48367 0x34a0dcc4c50b51 0x162451140d38006)) (q (w 0x7262618370837f 0x10ba01ac2e30069 0x4d40d741cf85c6 0x4e25f8012826b) (w 0xb320d7c7410b39 0x12320e9c2c700c2 0x162425241e38a5e 0x83e299878c840f))) (q (q (w 0xd211cc009078d 0xb940e740358716 0x3ae0758134839f 0x22a2009c2c50025) (w 0xc0422b413587ce 0xe8c16e83db047b 0x15b408280b30a5e 0x37c11fc0fb0052)) (q (w 0x91607880ef0206 0x143212aca3b0cc9 0x279a127c50f049e 0x115a12ec4cb00e2) (w 0x97e01482dd0e2a 0x207c14d804b0fc1 0x12e122825f0052 0x91635885470d7d))))) (q (q (q (q (w 0xa8c025c04b14dd 0x15741d1881284bf 0x986014852f0ace 0x1fb418f809902b1) (w 0x115c17b80c9130a 0xb74454873107ae 0x14bc02581e30746 0x9841ee80998052)) (q (w 0x1eb4499815883c7 0xfa436a87410c92 0xe8c16e809908ae 0x7c297804b0292) (w 0x7e0f182c70052 0x1c7204cc4cb1335 0x63c3d68611047e 0xe8c285804b0aae))) (q (q (w 0x7c12f80290a5e 0x1a3c0bc86b6803f 0x23dc482807b0c46 0x115c12f867b119a) (w 0x14bc07d856d05ba 0x1fda00fc01f0052 0x18c417d800307de 0x142a025c18707f6)) (q (w 0x7c06f83a3042a 0xffa00fc0290a5e 0x3ee20a83ed1342 0x13c20bcc13f0899) (w 0x190c0f1c2090912 0x1e8c14e81bb053e 0x104c208858105ce 0x140400a8415031a)))) (q (q (q (w 0x2ad40dd81e28413 0x104c20882e70f46 0x5420a818d0412 0x1dec52341bb8a02) (w 0x6320f1c27f0c92 0x2342104c015123e 0x7ac19c89cf05c6 0xa7410184fc842b)) (q (w 0x201c1f281e30916 0x24f4223853702f6 0xce40c68209042a 0x6ec280801503d6) (w 0x16042e640158546 0x3040af417b8b9e 0x132c4f441bb8186 0x49455f85e283c7))) (q (q (w 0x80e0d0828883d7 0x143a104c3bd0b89 0x85629783a7044e 0x29ea11fc1911165) (w 0x118433d425f816a 0x19dc13586b684c3 0x1bb434c42678cce 0x187c0f685b684e7)) (q (w 0x2e4390427f8c22 0xa1e36a840c8503 0xac632e84cf0bc1 0xb0e30f80630d15) (w 0x1e2162c1f908f9 0x76a163c4570a0a 0x9e4311427184e2 0x9940d282f58ba6))))))) (q (q (q (q (q (q (w 0x1ee426d8836834b 0x225a191c4c305e6 0x48a197c1f103ee 0xfd219fc2a3055a) (w 0x3b4385434b855a 0xcfc1b0834a86db 0xae430e434b8546 0x22b430f83718152)) (q (w 0x58c14181a10e9e 0xc414083858c4a 0xe2e08581f507ea 0x186c30f82070c45) (w 0xd2c1c589c2873f 0xc3406e43a7865e 0x214198838f01f2 0x132c1c589bd011a))) (q (q (w 0xd2c1c283a7098a 0xcbc0fa83f50062 0xd7c41340f98216 0x3e607c830d942e) (w 0x2441a5c2a10249 0xdc431243858c2e 0x22b430f80150e9e 0x7ec26888970342)) (q (w 0x5421c5c29d053e 0x19841e0438f8152 0x5cc0bb860f0c36 0x18452c8a6f0152) (w 0x271c1b840a98716 0xdc626284c90c3e 0x186c22b821504ad 0x1b43bf838f0e2a)))) (q (q (q (w 0x2a41b889c303b2 0x48c152832f14de 0x18941c2838b00c2 0xa40a840a9867e) (w 0xdc60fa865a865f 0x2a41b8830d07e9 0x59407c43718216 0xd7c11640a98152)) (q (w 0x8b601484a081f3 0x2a60548a5906e1 0xdf44c6838d039d 0x73e47f89ff100e) (w 0x8de06d823701ad 0xdc632c811b0b79 0xe1630f81110c05 0x1c9c1ab8045041d))) (q (q (w 0x2a6a1c5c5330dbe 0xeea1c7c51f133a 0x87c00f43a78a8e 0x2f438e43b58052) (w 0x14bc3a343bb8172 0x18419743bd8746 0x12f4297851f009a 0x187a1e0c5330ce6)) (q (w 0xf1e33b85c90236 0x1bea1b8c3710c1d 0xa41da846511ca 0x1e4451e81d9003e) (w 0xfbe256867487db 0x135c0df88690da1 0x6fe230806103ce 0x6fc30f811f0d31))))) (q (q (q (q (w 0xa2e00e828a837f 0x192a1f9c3390079 0x88c00f44018186 0xfcc01444078052) (w 0xc03780cc87e7 0xd7e1af862c819b 0x92206c5210ac5 0x12b430040259516)) (q (w 0x1132206c607081a 0x141a20dc44f13f2 0x10861d183fd107a 0x61c47580230c95) (w 0x40444f418787f6 0x12e263804a8203 0x4da217c1b10ef9 0x68444942d785ae))) (q (q (w 0x131416d8817053e 0x4f609e81ce887f 0xd420e7c11b1411 0xefc11d426f84de) (w 0x1aba0a1c14306a3 0x110632983bf8972 0x11040a1c0290285 0x16041df81428883)) (q (w 0xa8c35e86530d76 0x27c44138aba877f 0x4c6098827a8887 0x100a13dc333089d) (w 0x111623b83338b36 0xefe1df80610881 0x121c0bb81f90691 0x184151827c82ef)))) (q (q (q (w 0xe4513815104fb 0x50a01cc3510052 0x1e7433c414384fa 0x5dc3348ab70d76) (w 0x2b0c25686b5123e 0x9f401c84cb0286 0x116409383bf06a2 0x51420d40398d5e)) (q (w 0x7642368356824f 0x5de26284ef0287 0x239a13ec1451571 0x24c4c6434985c2) (w 0x24e136840506fa 0x6604980190891 0x24e00a8a790c8d 0x1342df81150b5d))) (q (q (w 0x1ca44068908809b 0x14f21a8c5e107ca 0x13b41a885ef0a8e 0x179429185e7096a) (w 0x13b410043518bda 0x17ba100c5ed0a46 0x17b425a81c90a2a 0x8042f441c98bca)) (q (w 0xd4401c80290392 0x201c1f285e5096a 0x216c2f385e109da 0xf842f083d1100e) (w 0xb0400a85da8393 0x80638a85d9100a 0x162425b8525069d 0xd4600a85db0583)))))) (q (q (q (q (q (w 0xd441dfc2a30bdd 0xd462f685e90bce 0x4e0f380130b55 0x39a116c22d0071) (w 0x8b41d181af05e2 0x174c09180630026 0x179c25b85df0baa 0x4415685dd0b12)) (q (w 0x1ca4213802f0bae 0x17a42ec83390bda 0x14cc2bf84c106a2 0x72422e82010e2a) (w 0x12dc28a401187ca 0x59c1e188408027 0xe4111883905d6 0x17bc16085db0026))) (q (q (w 0x15fc26085e90022 0x179c0e485ed07c2 0x2612008c2010a66 0x4e1f280fb0746) (w 0x148c0e483a70bcd 0x442f285ed0b12 0x7c14a8012805f 0xbc2f781510027)) (q (w 0x148c0e485e7096e 0x17942f685e90b12 0x118c2ed402f8022 0xbe01780fb8576) (w 0x1840b3c80502a1 0xd2426282a30026 0x7242f384b7100e 0x17b400885e50a46)))) (q (q (q (w 0x4e1f0802f107e 0x179429184b702cd 0x17bc2c085e70a8e 0x59e29b89d30bda) (w 0x17740b382510bb5 0x151c2f28523096e 0x17b42f785810bce 0x176c15d815082cf)) (q (w 0x12dc0b38201802a 0x442f285230392 0x16042f38547005e 0x462f680130bde) (w 0x4e26281fd09d1 0x17b429185810401 0x17942f384b50a8e 0x20141e5402f8bde))) (q (q (w 0x12d41a741678bb2 0x16042f285230bce 0x274a0e4c5ef0bda 0x59c0e482bb13c2) (w 0x17bc2c085e7005e 0xbe2f285ed0a46 0xe2a0b3c2e30645 0x13041bd81c985f6)) (q (w 0x112445d88268403 0x342128c011005e 0x440178201104e 0x9441c08387107e) (w 0x5f6008817d005f 0x3420d7c399035d 0x5f421187e705ca 0x1792017c011005e))))) (q (q (q (q (w 0x207c01c40d19356 0x8064d7882682fb 0xcba128c4ad0bcd 0x147c03082c181f6) (w 0x14cc2f284af0a5e 0x179a171c02f0bd2 0x101401785e904da 0x2492136c4150bde)) (q (w 0x1ec38a81010762 0x178425881af00c6 0xdf44c683890706 0x174c07d802f0bd2) (w 0x9b4224835b05c6 0x123c22641af8022 0x6be008826d035e 0x17a407d82510101))) (q (q (w 0xee453b4081805e 0x442f0803d07a2 0xbc00c85e884a3 0x179c00881af0bde) (w 0x16cc0f68a188033 0x9442f384990032 0x1774030802f0bd2 0x204224835b0bde)) (q (w 0x4413681af154e 0x79c217807a8033 0x20c0c485d7059a 0x179c4fb85b3131a) (w 0x125c2f285db128e 0x42c040801904ae 0x184224844d06b6 0xbc2f480fb0bba)))) (q (q (q (w 0x9b40d78aa70bde 0x1f2c1df40198022 0x17a40f485e70032 0x131c0684081805e) (w 0x7a404083690bc2 0x17a400a85db00ba 0x20600c857f005e 0x120c1b489db077d)) (q (w 0x1c543b085e50bc2 0xbc2f4808100f6 0x17b42f3801901f6 0x14942c482c08103) (w 0x14bc00c80150bb6 0x17b429985e5095e 0xbe040802f0bd2 0x440a3836f0c59))) (q (q (w 0xbc2e940118032 0x722008c0110b66 0xb7401c4019898e 0x201c209893c805f) (w 0x1a42040c3ab031a 0x1e8c22640838a6a 0xeac0c6808108a2 0x346151876e8103)) (q (w 0x20604080fb80c2 0x420c4c5650b5d 0x241401c41af816a 0x7a60a280108393) (w 0x626040810b0311 0xeac07d814702f5 0x3ee04080610312 0x18400a83df0cd5))))))))) (q (q (q (q (q (q (q (q (w 0x2d40f480d08313 0x184040818901f6 0x184151873a8103 0x160433540818102) (w 0x34603080150cda 0xd5207dc41507f9 0xe20c4c4c306f6 0xa3420741e988aa)) (q (w 0x946030801509fa 0x95e26f84e104f5 0x422136c1450885 0xb0602f828d835e) (w 0xa32166c43f09d1 0x95c39d805b0216 0xdec0c286e50286 0x161426280d1002a))) (q (q (w 0xeac0c681fd0ede 0x1842b2808100f6 0x5ec160873a8287 0x34416d84d10216) (w 0x6340fe876f0b0a 0x1842b2808100f6 0x50e1d581430106 0x1ec0a181a10025)) (q (w 0x63403085650102 0x205c12840138756 0x1ec1d5818d03fa 0x4c03085650102) (w 0x20c1bd81768027 0x1dbc00a805b00be 0x1ec1d5818d03fa 0x42403085650102)))) (q (q (q (w 0x4c085814702f6 0x184068876f035e 0x1dbc13685650756 0x1cec1d5818d00c2) (w 0x233401c40138756 0x17cc024816880bf 0x1252030c89d05f6 0x7c25a82dd03d2)) (q (w 0x69c14c86b108ae 0x1c43d083190d52 0xa42bc408185fa 0x192c29784ed0d62) (w 0x8c00984cb00e2 0x1bd435480810f06 0x20600981508047 0x8c041c5370801))) (q (q (w 0x182011c4cb00e2 0x1534358406186d6 0x13b4066803d0072 0x34600986a90672) (w 0x18406880230be5 0x16c08486228047 0x12d4358406189da 0x46c03040d18d52)) (q (w 0x132c0ea89ad0cf6 0x188c51880710be6 0x186271806d0b9a 0x13b435484af065d) (w 0x7540fc86b710da 0x1c42f980ef0996 0x50e00984e31462 0x50c14d80a310f9))))) (q (q (q (q (w 0x17cc07780610166 0x18651884e300e2 0x17b406c883b0da9 0x92c04b80a3016a) (w 0x13b414d821300fa 0x5ac31184cb1312 0x1c42f980ef032a 0x5cc3358a3109c6)) (q (w 0x21f40c5406180c2 0x1f40518863036e 0x3bc14d81e10442 0x18426580050012) (w 0x78c038815e80fb 0x78443181b70fe6 0x18603e80610996 0x186030807d0045))) (q (q (w 0x11d41ab84e513c5 0x21143be8a9a80fb 0x1f436a82c681b3 0x5c414d80c506b2) (w 0x36406684d50c1a 0x24518806f03c6 0x18428f84cb0006 0xdac43685f280fb)) (q (w 0x1f403086f509aa 0x6040ef85f2819b 0x211406c8a9b00e2 0x186030807d019a) (w 0x8e03080ef0045 0x267c2f980c1071d 0x18637a8a9b0446 0x12142e681cf0d6d)))) (q (q (q (w 0x267c034862304ca 0x7740ef85f30f6e 0x1df40c0809303aa 0x13242b9851f037a) (w 0x1f601180f100c2 0x18403e88cd09a9 0xf6a03ec02301e2 0xc040ed8505003a)) (q (w 0xa6c2f981830276 0x1f428f84d510da 0x30601180610992 0x77c2f984590275) (w 0x18406088450302 0x218a030c07d0046 0x86c2ca823f036e 0x1942e6811b00b6))) (q (q (w 0x24e0de80930c46 0xa6a060c0bf0521 0x3640c081d50126 0x18403e85730a3e) (w 0x6dc11c40938992 0xda40ce40cd90c6 0x94c0fb86b70b9a 0x13540f080cd12f2)) (q (w 0x8c34784c90126 0x18403e856f0a3e 0x1843aa86f480c3 0x54335406180fa) (w 0xa203ec2bb0476 0x24002801f0df6 0x3bc1d289488127 0x1942f940cd8012)))))) (q (q (q (q (q (w 0x4fc1b6406580d2 0xe8c4d1807481b3 0x71c4e04143877a 0x2a6c0d881d102aa) (w 0x54422c851f00c2 0x136403e81430052 0x18600980cd00ca 0x73404c81df09a9)) (q (w 0x1bc03885f30046 0x264030406580c2 0xfec2bc86a88133 0x8c0e6807d0d62) (w 0x1bc03885f30126 0x26422c806500c2 0xf9c1af40618026 0x48c1af83f480cb))) (q (q (w 0x3e203ec10b01fa 0xfac07e810b131a 0x1f609183f500fa 0x1a2204cc01302b5) (w 0x1a8a066c6910a8e 0x45c2d941438a8e 0x46c2e941478b6e 0x13da096c147025a)) (q (w 0xe8c01c41478026 0x56e297803882a3 0xe20b5c21f0071 0x1bec01c41718a12) (w 0x606279845882f7 0xb3a0c2c4ff0071 0x13cc114418d8026 0x69e009843c833b)))) (q (q (q (w 0xe20e3c013068d 0xea401c41cd8736 0x7462818038839f 0xe20f1c0130875) (w 0x88c01c41e98a5a 0x87e11380388437 0x1d6a111c0130595 0x169401c422789e6)) (q (w 0x8ee00988908453 0xe2125c8410071 0x214401c4251925e 0x9b6474803884af) (w 0xe2146c7310071 0xad401c4291876e 0x8ce11980388533 0xe215ac4f30605))) (q (q (w 0x25a401c42c192a6 0xb2e4548038858f 0xe2167c5070071 0x266c01c42dd8d82) (w 0xb9628c803885c7 0xe2175c7530071 0x22fc01c42f1935e 0xcbe23380388607)) (q (w 0x28fa1a3c8b90071 0x13cc54d43498026 0x9660098258869f 0xe21a8c5110071) (w 0x28401c42398472 0xd5627984d48143 0xe21b4c9090071 0x13cc0e540c98192))))) (q (q (q (q (w 0xe0642280388397 0xe21c3c0130795 0x89401c403d807a 0xe2e2798940844b) (w 0xa202cc0590071 0x93c01c402989e6 0xb6600982d8849f 0x4c210ac2150071)) (q (w 0x4c05241318026 0xe3e0098490814b 0xe21cdc0130791 0x213c01c4135826a) (w 0xd76279835c8747 0xe2012c0250071 0x108401c407f80fe 0xea61de8038874f))) (q (q (w 0x4e27980130459 0xe2100c2010071 0x93434a40398c52 0x13140fe82cc845b) (w 0xb360148080849b 0x2a1d5c1511291 0x1ea1dbc1f703e2 0x1f0a1dcc5770972)) (q (w 0x1bcc04043bd80b6 0xf2620281c6877f 0xf2e30081130c39 0xf221efc7a50101) (w 0x71c32f43eb87ba 0x38446b82cc8803 0xb8454940e186aa 0xd6c20281e285c3)))) (q (q (q (w 0x196415085f683c7 0x3ca207c11f0226 0x25fa079c36902a2 0x103c307441b8566) (w 0x183a1b0c3610cbe 0xd842ed85f7021a 0x45c15b8658881f 0xd842ed840f0c1e)) (q (w 0xd8415b837086c3 0x17dc087860e881f 0xd861b085bd081e 0x16f2207c9630cbd) (w 0x43c2ed865f142e 0x17dc307810d0226 0x103e20785f68843 0x16f408586c906bd))) (q (q (w 0x3e408685db021e 0x176c08785bd0842 0x103c2fb860f021a 0x1fac4b940f98216) (w 0x3e421284bb0cb2 0x1974554866486bf 0x197c09c81270cce 0x7d4322860f023a)) (q (w 0xd84336810b12e6 0x49e1af85bd01f2 0xd6c0f687cb0cc9 0x197c09c844f0cce) (w 0x42c09386590266 0x16f407c83610cda 0x105c32f412786be 0x16f407c86590266))))))) (q (q (q (q (q (q (w 0x372099c12706be 0xe4c06ec3110836 0xd7c09980f90216 0x7b6093832d0d92) (w 0x7b409c80dd0721 0x4cc1af80f90216 0x376093832d0d92 0x7b632f811d0c1d)) (q (w 0x3e406e86c30b7a 0x9f206ec12706be 0x4cc06e81ed0852 0xd7c2de80f9024e) (w 0x197c085863881bb 0x16f407c860f023a 0x1544332412786be 0x49c06782db03ba))) (q (q (w 0x3741b0866d0216 0x197c09c866706e2 0xd7c2de860f023a 0x113a067c65d01f2) (w 0x2b41e881278216 0x4ce06780f901ba 0xf440998713114d 0x3e406e80ad0216)) (q (w 0xd7c2de81ed019e 0x196408b860e819f 0x3e406c80cf0bb6 0x3644b5865e81b3) (w 0x5e2067c0cf0bb6 0x27fa06cc13f13fa 0x364453842906ea 0x12d433240d9827e)))) (q (q (q (w 0x3e6079844881bb 0x11b4254832906a5 0x7641bf8995060a 0x62a099c4cb00da) (w 0x4fe0b184c5035a 0x3a0bcc8690d29 0x185a0c5c71f023a 0x8140444125824a)) (q (w 0xd941b386670b7a 0x201c14a883a8113 0x4120ecc02f02a2 0xb842bf88e10fca) (w 0xa340ec80b3019e 0xb0405e860f01be 0x5441ed83fd01e2 0x76420041ed82b6))) (q (q (w 0x3c416082cb07ba 0xe9c202815b019e 0xcac044823a83eb 0x1b84173865d0cbe) (w 0x6c1ee829103b2 0xea416582f905fa 0xff40f680f10582 0xbc11981f506d2)) (q (w 0x2260a8815b019e 0x1f920f6c0cf0209 0xf6c05981ed00be 0x2240ad84570602) (w 0x54430783fd01be 0x7b41a3873e83db 0x5441b483fd0092 0x33c41584008093))))) (q (q (q (q (w 0x126024840507ba 0x124146846f05c5 0x12c53340498112 0x1022044c2cd0097) (w 0xd744a441ed8992 0x81620b89d883eb 0x188a11dc6810e3d 0x54308872f0262)) (q (w 0x274507807b0b6e 0x1984040413189da 0x59c41389ce84fb 0xfcc276839e851b) (w 0x166414683d10032 0xa361e1809d029a 0x4b413f82f51411 0x1f9c30f844906fa))) (q (q (w 0x1844276828d075e 0x9fe1e180bf002a 0x59e0b386e90115 0xf0c0a683210b31) (w 0x208c12c428d813a 0x59c13f86170262 0x5342cc828d0732 0x4c61e6809d0786)) (q (w 0x9fe03386e706a5 0x16641cc828d0262 0x2741e1814d079a 0x19c41a687ca8263) (w 0x96434f86970d32 0x1ec1d883af124a 0xd6c1be86e706e6 0x20841a988230f42)))) (q (q (q (w 0x9660a6801509da 0x19c38e82310bad 0x2cc276825900b6 0xf0c0a68015013a) (w 0x8440ea4231817e 0x16ec0aa815d0376 0x5404e84cb00de 0x1be20aac3c3029a)) (q (w 0x1ec22f810b0dee 0x2cc276808b02aa 0x4c411883c3002a 0x3fc07e415580b6) (w 0x10401d81090216 0x8c400a80b309da 0xebc1d9805b0262 0x4b427d403b82aa))) (q (q (w 0x2cc02d803b0e3a 0xf0c0a68015013a 0xee0988231017e 0x5438e856b001d) (w 0x16cc13c85cc82ab 0x13b4096818d0ad6 0x1b1405f81310166 0x1342ee41bb802a)) (q (w 0x20843d0807b0376 0x2cc27682310076 0xee05f8131002a 0x132c03d832102a9) (w 0xc84007404d89da 0x5427683d90ad6 0x4b42c9801082ab 0x540aa81bb8df2)))))) (q (q (q (q (q (w 0xf0c0a680bf0076 0x556059809d0262 0x13b40aa84e700f5 0xf0c0a6803b009a) (w 0x136059809d0262 0x16c02284fb0e39 0x27405981bb009a 0xf0c0a68131002a)) (q (w 0x292026c03b017e 0x1ec0e681c10a4e 0xd5c18a86e706fe 0x83c2cf83f309da) (w 0x55604e83c3029a 0x130c03d86ed0381 0x45c32881550996 0x2cc276871d0bae))) (q (q (w 0x5340988015013a 0x99402680bf0786 0xea026c03b0642 0xf3c0268a470642) (w 0xee04e83c3029a 0x13603d83b9158d 0x20201dc3cd0075 0xa84094413194de)) (q (w 0x53600f81468253 0x16ec1fd8a67077d 0x604014803b09da 0xf341cc808b02a2) (w 0x1e94025808082ab 0x13b4045815502d2 0xe641e683cf0076 0x12e0a881810052)))) (q (q (q (w 0xa4045c4ed077d 0xfec0b4ca6702ab 0x60402583210b76 0x18fa0ddc1510076) (w 0x1ee414583570316 0x2cc27681bb0986 0xc841cc83cd013a 0x1274040418b8096)) (q (w 0xa427680770377 0x13b40c583bf14ce 0xc6c1738029013a 0x16ec1fd8a670732) (w 0xec0c0804b0642 0xfec533827d02a2 0x60402583210b76 0xec27681510052))) (q (q (w 0xfc3b182e68097 0x1b9c033827f063a 0x1c7406c85b0807f 0x3c084811b021e) (w 0x16c00e806d141e 0x12c04e80b309da 0x3c10b8356801f 0x3e02583cd0996)) (q (w 0xe641e880af06a5 0x1cc1be83c480cf 0x3c033801d018a 0xf341e1803b013a) (w 0x2240a8400f8096 0x12ac01d83cf09da 0x3c1e680d308ae 0x11241d783c30032))))) (q (q (q (q (w 0x12c10b83c30096 0x6403780668033 0xf0c1e6804b001e 0x661a48610801f) (w 0x20200ec2b90d3d 0xaec16c403b85aa 0xb52025c0150cbe 0x1a64256804b0546)) (q (w 0xa8c126404b8d2e 0xea025c04b00e7 0xee3af865f0576 0x1a5c34a84b5002a) (w 0x53c16b40778546 0xa8c03b84c50096 0xaec151801c8097 0x1a5c02586990cbe))) (q (q (w 0x7638a80150862 0x12e03c800f086d 0x1de03882fd0dc5 0x1c9a03cc0c30495) (w 0x1b8a040c04b0d92 0x131c17d804b07c2 0x2761ce89208113 0x2be261837f0f89)) (q (w 0x1842061c7df1061 0x4b42ee85bf022a 0x12c189896481a7 0x4b642f88068237) (w 0x45434f813d0b9d 0x4563128ab10232 0x27c18080f102ad 0x7c0a8830307b6)))) (q (q (q (w 0x1bd415e409f82b6 0x62e0de83de829f 0x277a0e0c275028d 0xc342e4420f83f2) (w 0x2acc089810f0d32 0x1f82108c6030c3e 0x105c34c40b7816e 0x85e30f82110232)) (q (w 0x93c22b805f0fc1 0x3bc0e7800502f6 0x4ac0a342318012 0x47c10286988257) (w 0x2da126c61f0422 0x19da05bc0090442 0xe94108824d0542 0x8c44ad86b68443))) (q (q (w 0x1ae41d28759080a 0x88411142318546 0x88627682310cee 0x882127c0b91061) (w 0x8c407780b704ce 0x886276830a816f 0x412118c4ed071d 0x2e41eb410589da)) (q (w 0x636276818c84b3 0x4220e9c4ed03a5 0x13b4083410989da 0x9262768248820f) (w 0x16e2111c4ed0445 0x13b446f426589da 0x1ee276807a84cf 0x102a103c4ed040d)))))))) (q (q (q (q (q (q (w 0x13b41c3427989da 0x29627680a484fb 0x103213fc4ed0735 0x13b4222428b89da) (w 0x2662768098851b 0x6ea009c4ed0025 0x13b416641bb89da 0x4c627681308523)) (q (w 0x62a026c4ed0099 0xa8c52b418b89da 0xaee1b181468573 0x232a15cc2b905f6) (w 0x29d415c42bd863e 0xf0c15e42b9802a 0xae41e942bd8daa 0x31415e815b02a2))) (q (q (w 0x16b2004c0150012 0x2600482b9816e 0xae429f82eb0535 0x1b542498a60857b) (w 0xa7c19081b50856 0xff441d80c50546 0xa840a8853f1196 0xaf415c816b043e)) (q (w 0x2600a815b0012 0x24062c53f0605 0xda419683348013 0x9942e4814105be) (w 0xea409a86d50d32 0x6c405868b0596 0x6e0a8815b07b6 0x199c00d847f0bd1)))) (q (q (q (w 0x41200dc009002a 0x180c108801b0166 0x6e30f80ed01be 0x17a434c8217038d) (w 0xf7405e84051056 0x544165830307fa 0xff2004c0090036 0xb2c1ee81510792)) (q (w 0x8cc530401b823e 0x115c03d81f103ee 0x39c19582c3005a 0x107407987ed0b92) (w 0xc0435c82650a82 0xf6c2a5868b05d2 0x67c05e86d51016 0x3b4301847f0bd2))) (q (q (w 0x2433b801b01be 0xb2c1ee83a90d32 0x54441480790cce 0xe200dc61f02b6) (w 0x7841db8239107a 0xd0c2e48a7b00f6 0xd8c345861f049a 0x2cc17583190642)) (q (w 0x3142d6840307fa 0x19dc34c801b0a7e 0x6e05b81510012 0x1ec1c080f7051d) (w 0x1a2c53d82eb008a 0x209c16582990b5a 0x100c1fe80fb1056 0x8143018111016e))))) (q (q (q (q (w 0x2433b81510036 0xb406f8104805b 0x180c00486770222 0x2cc0a8801b040a) (w 0x8f40ec40098c3e 0x2406283a307b6 0x260ad81510036 0x6e34c85a10ced)) (q (w 0x492016c4cb00ed 0x132c138403983d6 0x960ad802480ef 0x70a03cc3390079) (w 0xbec0258167075a 0x23c40a340b78986 0x58c2458792818b 0x30c14d801700a2))) (q (q (w 0x5b4007841f0086 0x232c1ff8537106e 0x5419080b701e2 0x132c0b640178986) (w 0xd3c118404380de 0x5c04083f300a3 0x1e4078832107fe 0x5e19080f10086)) (q (w 0x204177832300a1 0xffc007823f05ce 0x10d429b872d0176 0xfcc19080f11196) (w 0x51a007c01700f2 0x11c4984017869e 0x1bc19088230006 0xc84265816d001e)))) (q (q (q (w 0x12b40a3400380de 0x11e53382908087 0x20453388f10521 0x1ec190817d07fe) (w 0x1872001c00f0006 0x3c4001400f84fa 0x14605981088007 0xb7a037c15107f9)) (q (w 0x37c13340798056 0x2de02d81068103 0x17a205dc801028d 0x47c08b8699084a) (w 0x19dc30f8385078e 0x189408f867c8187 0x3ce1b2828c81cf 0x14ac0a340f780c6))) (q (q (w 0x4462908146820b 0x8da08bca7900f5 0x98208fc0bd0056 0x442f1412592b6) (w 0x4d652181468023 0x5064ff8413089d 0x56c40381cd0201 0x5041458383131a)) (q (w 0x1c5445683791566 0x43452e81a10326 0x4408a80a9053e 0x42c11a81fb0696) (w 0x2872054c13d09a2 0x2af41c18389100e 0x482054c10b0152 0xd2c00e80a90542)))))) (q (q (q (q (q (w 0x5415b803a803b 0x4f400e834b0f4e 0xec41380388077 0x4361f2836e8153) (w 0x42c054812d0899 0xe601d8039021a 0xe409784170241 0x2a656586228077)) (q (w 0xda2086c5250269 0xc94054810d0052 0x1134227893d100e 0x48409780d90076) (w 0x4400e807b0072 0x54067810b0696 0x761f386388023 0xe6304828b0c05))) (q (q (w 0x43c2e6895b0b9d 0xec17686228077 0x113420a84050072 0x42c008801d07ce) (w 0xe43d184508073 0x441f3810b089a 0x1144100844c8073 0x4401c803b87ce)) (q (w 0x42c00880650216 0x225c089897a8073 0xf2c34b406594ba 0xa7c3f580648153) (w 0xa7401c82a10022 0xb1a008c0390252 0x21201cc15902ae 0x27a032c08d0662)))) (q (q (q (w 0x115c11440858052 0x36609e80d2811b 0x4403e82cb07ce 0x1be403c86d4821b) (w 0x42c1b4810d0122 0x1e61d482cb0022 0x68c20f83e90121 0x4403e82cb00f2)) (q (w 0x36c101831680f3 0xfa40bf82f9023e 0x1be405e841f0056 0x44085809107ea) (w 0x4344158450821b 0x982086c1270216 0x1ec25f80790026 0x21c035830f00d2))) (q (q (w 0x42c1fa86d500aa 0x4437c80910056 0xbe4388406b821a 0x15402982e7000e) (w 0x66429b828880a7 0x14c043808f0042 0x47c06b80db015a 0x1be405e802b00d6)) (q (w 0x42c086809107ea 0x36409140538022 0xf9c453844c80d7 0x42c06986f901fa) (w 0x1e602983110022 0xac048813d0245 0x1aa015c01100f2 0x42c00e806b8022))))) (q (q (q (q (w 0x74058844c803b 0x2f41f3823701ae 0xac002810b00d6 0x1ec0df83c0800b) (w 0x14dc144819911ca 0x36c08f835b0afa 0x35c05689d7127e 0x244015810b017a)) (q (w 0x4400286f907ea 0x6dc003401d80a6 0x19408f80db0332 0x74010819f05ce) (w 0xac05e80d7015a 0x4437c83f50122 0xfe200ec0050216 0x741f186e10d92))) (q (q (w 0x4402980050122 0x98407182068043 0x741f189d70186 0x14c00286f90122) (w 0x4441b4402b8022 0x840158179010a 0x1b8413086c9017a 0xc3c4eb80c30962)) (q (w 0x24400e83e30dce 0x1400880530df2 0x76073869e800b 0x1ea010c06d00f5) (w 0x7741db805b1356 0x2ac065808f010e 0x7fc03d402b809e 0x23c0cc80da80a7)))) (q (q (q (w 0x11411540658062 0x107c11d803305e2 0x1bc0be883b049e 0x1408580ed02a2) (w 0x4437c83f50122 0xaa41fa403382b6 0x82c19d406b8022 0x2162a7833680f3)) (q (w 0x1b5413080790036 0x2c01880330216 0x7437c809100d6 0x21e00883f5055a) (w 0x6c019808504c1 0x2c048803100f2 0x42c1fa86f900d6 0x2fc4a7401b8022))) (q (q (w 0x4400d801c80f3 0x3a420281248037 0xfe179803e810b 0xbdc032802b02f1) (w 0x2b417380cf060e 0x6c00e8079010a 0x1ac00582ad010e 0xfd415286f90066)) (q (w 0xae008810b0122 0xc3c01580350255 0x21405682e7007e 0x1e406785290036) (w 0xab400e8029010e 0xa9400580330df2 0x42c008809107ea 0x1b80d6)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,299617459219596615550576746528),(1,1695883),(2,1105953),(3,98967590600839),(4,16107061360),(5,98967590600843),(6,98967590600851),(7,68727395967006),(8,1581089),(9,8121114734),(10,1581239),(11,126452025417838),(12,105565330341918),(13,123154698690593),(15,1458299),(16,113809185431598),(17,113811198918776),(18,1135031365005271154),(20,1007731),(22,977397681264910471),(23,15168061554),(27,1035928528602734689),(28,76171403244534109643522162),(29,123705796796530),(30,12281856078),(33,67078129066091),(35,126456051949678),(36,12214747190),(37,15503917263),(38,783705507449004047),(40,83015275634702),(41,132503030603822),(43,1139543211977105612),(44,1107983376076423282),(47,15503581298),(48,11745222776),(51,8302007726701180141710),(53,15033802785),(55,14765211762),(57,132504104591520),(59,7637758287067730985106),(61,1425454),(62,12886179873),(63,1139534414810308722),(64,698111270704111638),(65,1071970523049738375),(68,127008694198414),(69,131956831371382),(70,9298267025116013150322),(72,123158188458017),(73,1204347),(74,105560230273079),(76,67078128787503),(78,7859114700806605160595),(79,127003660345458),(80,1108009763550158962),(82,67078129066031),(84,123155772162081),(87,132505043869831),(91,78617229123610),(93,113257885909039),(96,7084382990852926275735),(98,126452025442351),(99,4612235521360111607837),(100,1040450275407134834),(102,138552290533454),(104,15436021871),(105,105563317993505),(110,100063008055350),(112,12214755382),(117,8892118859784725340299),(121,519968972712984417544630951950),(122,8892402614052060274830),(123,519968972712984417545637593119),(124,1013430876934619250),(125,139103322128538),(126,105563586428961),(128,9076834030940744982734),(129,1134987379708313723),(130,67077592113207),(131,17594266632206),(132,17594266599438),(139,15503646766),(141,127008761307337),(152,138546384846878),(153,623994625218235238373639159953),(155,1071962825998852264),(156,132506251927705),(157,127008761045127),(158,15100780689),(159,8892366571509669814445),(161,126452226809958),(163,8188248174),(164,105565331324985),(166,11946344558),(167,8486367065098595188783),(168,1728626),(169,91819019944070),(170,131956831338611),(172,124804368777350),(173,2023538),(174,92918531571846),(175,95117554827398),(176,99515601338502),(180,131956831862899),(181,12148170866),(182,1071970524324905102),(184,1108019663919792242),(187,72845455409661261185933454),(188,1035951072483262497),(189,98415552807026),(192,1859699),(194,134705409843314),(195,609138438938087855067531428008),(196,1085491219147604110),(197,131949583581231),(198,35737886392352),(199,14765670539),(206,819754100241612915),(210,824256592706215966),(211,53332220182560),(212,13825663123),(213,12349530259),(215,1013393482733314071),(217,247715573772009494),(220,72846377850447738093035690),(221,8486159875327285739638),(224,126457662619766),(226,8781460923237484789902),(228,16175128690),(229,1139543211977056371),(230,14295916658),(231,14161174642),(232,135803847467122),(233,4362469408),(239,12282282131),(240,12148097178),(241,121510061416480),(244,16577781874),(246,9076838540037728886919),(247,4482848325663525781442146834940040),(250,62266395135742582327427187),(260,1035927979517992976),(262,9076770977245547618456),(263,8892375593004656091305),(266,15167807602),(268,1085481323139809415),(269,12282388594),(271,12013690994),(272,66524816007200),(273,4362534944),(274,100615649935474),(275,105561103163456),(278,126458870489184),(279,135252212621478),(281,15168086130),(285,8265006116423945207841),(288,294663884419202946561789394975),(289,4390617853758443618327),(290,16912441464),(291,4353683833214512390166),(292,531455546046595094),(293,100616455241842),(296,139103389261938),(297,1085494515534741673),(298,138550679920694),(299,1108009767979884658),(300,1108004269683056787),(302,932341891634372743),(303,2914833287466285522969),(310,1108009767442727026),(311,6604479378817808588825),(313,72543813750604074475446304),(314,15436726383),(315,98967590625448),(316,67078129041473),(317,8892402623948336267424),(318,68727396458543),(319,67078129016879),(320,6789108968389117878408),(322,927847088569040953),(323,7526992244335807979656),(328,7919788142),(344,510086307918688286936800813088),(346,819751349784764531),(349,131955220758646),(351,126456723005504),(354,1085466478256726191),(356,15973408882),(357,14496620658),(359,16376414322),(360,1085464278964977830),(361,131956899332303),(366,1135008273449427058),(369,1949810),(370,15503843442),(376,14027399282),(385,10335993970),(388,9076807007143957037206),(390,15100747921),(394,8781438389294415822982),(403,121510599155912),(407,1139545960823038066),(409,7748326125779135619086),(411,123158188081185),(414,1080987069696835665),(415,16979787809),(416,127008089776263),(423,15436013683),(424,100617059131506),(426,12214788211),(428,1071970524526592142),(430,950359589014364275),(433,16107815023),(436,14765604978),(437,1040445325121503367),(438,15100805277),(443,1135039611141693582),(448,100616723710066),(453,819748601005752435),(459,1035941176207663182),(464,1040437628540108969),(469,113260033556594),(474,1482875),(477,864775251229229120),(478,1071970524055871503),(501,121510598287392),(502,8781442908837163155579),(503,105560700477504),(504,116010692018355),(505,13893034107),(506,123158188490785),(507,1085491220020060364),(509,127008761307302),(515,1499259),(524,139099765014663),(531,13825851539),(534,65289410557456870878118033),(540,139103322218713),(555,1884387),(565,74660061741312600339505294),(573,96218744242310),(590,1035908187906162799),(601,101716369694887),(625,932341341543014542),(634,6752310067930112245898),(637,292751570045681678),(668,16577388658),(693,292759816382890001),(701,1085498366040080557),(711,4353895502396998934550),(726,1080944184179867760),(760,2914878323462559227926),(767,126454307086364),(773,80273610948714),(794,4464621029226963206169),(797,76171219038348335122047176),(874,14564294809),(886,508942495779250208),(889,16108011631),(890,15436529783),(892,123158188392481),(902,1949879),(908,1085468127255675049),(913,123709890896079),(915,127007553347786),(926,113261912449102),(929,1008911881861857337),(934,7986405406),(935,12214788126),(942,105565331054656),(943,123157517099104),(978,16107552879),(982,1802387),(983,9298244511517264707756),(989,98968060395688),(990,76171219038348332974309544),(998,113259361722383),(1000,932329795529891983),(1013,106114214731921),(1015,1654931),(1017,130853629173902),(1024,13825335343),(1027,15101272268),(1029,1108000970946822279),(1030,123709622444235),(1043,15101305032),(1045,15101305049),(1052,16913440980),(1074,120960373604556),(1086,127007687565462),(1092,98967590600810),(1125,14094516363),(1144,15435948079),(1160,131953610055734),(1166,8781442908838840983698),(1167,16175128759),(1177,1108012516020265095),(1188,115462546604170),(1197,68727597850716),(1199,819738705199775883),(1202,127558852821199),(1212,1040428282691272873),(1220,1071958427885191337),(1221,1071953480082866331),(1231,100617260753031),(1235,16175194339),(1250,1085466478122491934),(1257,16510754991),(1274,1071984816164249742),(1277,8855364996965891448886),(1290,1013430876934668495),(1300,100616723824797),(1310,1071952930192629902),(1313,131955220668463),(1318,62126769430560),(1331,126456051982451),(1335,16912441374),(1338,131953610121328),(1339,1035927980054863896),(1341,355810211233259542),(1363,138548666654744),(1376,100617327558790),(1378,138553901154415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573632 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xc4140819903dd 0x29c15280ff001a 0x6c11d80e50172 0xfd404880050216) (w 0x6e03580110df2 0xb9c006821d0139 0x2e4053842d0062 0x8ec36a828701ca)) (q (w 0x1ac00d804f00aa 0x42c04883f50df2 0x4f4002c0050022 0x3f200dc01100fa) (w 0x42c002801b06da 0x58401c40058022 0x6e13482488023 0xacc15787eb1111))) (q (q (w 0x47408c85c70bce 0xcdc219861d0152 0x274c03d401d8866 0x5ec05e880a8057) (w 0x9d414840318006 0xd605a81088067 0x1ea01fc1f300f5 0x1fcc03d404f835a)) (q (w 0x196116814680ab 0x1ea035c1f3027d 0x3d4026407983ae 0x54c1fd404d80b6) (w 0x21e13f8674810b 0x1ba047c4c900f5 0x21f405983eb0102 0x1ea040c04b02a2)))) (q (q (q (w 0x1494024405f80be 0x104c41580c8813b 0x20341b440a78822 0x2ae02580a70153) (w 0x702056c0290575 0x37433140b1869e 0x326262807a8187 0x51a065c53913a5)) (q (w 0x1a403d40cf8dea 0x130c31d818880d3 0x21206bc37b06ee 0xef40d3408582b2) (w 0x2f404240d98212 0x7434b40858172 0xdfc0368176803b 0x2e60b9807a80db))) (q (q (w 0x1ea038c07100f5 0x5d403d40db8306 0x38e0ea807a81bb 0x1ea073c1f900f5) (w 0x76c03d40e983fa 0x3fe0d8807a81eb 0x1ea086c1f700f5 0x6f43d2410f8996)) (q (w 0x44e271807a8223 0x1ea08ac46b00f5 0xad403d4119862a 0x47e4bc807a823b) (w 0x1ea090c9c500f5 0x262403d4123923a 0x49e168807a824b 0x1ea094c99f00f5))))) (q (q (q (q (w 0x4dc03d412b93ea 0x4be4c5807a825b 0x1ea09aca3d00f5 0x3ac03d41378e32) (w 0x4ee09d807a81d7 0x1ea09ec4f500f5 0x71403d413f8372 0x55e0de84268283)) (q (w 0x1ea0b1c25300f5 0x97403d416786d6 0x1de03b807a82e7 0x61a0bac2c500f5) (w 0xfb403d4177837a 0x186030807a82fb 0x1ea0bfc35100f5 0x11ec03d40238046))) (q (q (w 0x61e0f6807a8307 0x1ea035c06b00f5 0x1cc03d41338266 0x626107807a80e7) (w 0x1ea016c02d00f5 0x32c03d41938742 0x1b6036807a8197 0x1b2026c1bd0099)) (q (w 0xfbc33b406d80a6 0x15e02b886480f7 0x3241c6805304f5 0x4e609c80fc8333) (w 0x22a0cfc1cd07f9 0x9fc30e41a1869e 0x3ce0a880f28347 0x78414d811d03e9)))) (q (q (q (w 0x43c0898140823b 0x69e37a808a8227 0x6b62a3826b0cf9 0x1bcc0678293003d) (w 0x5ec01682ca8363 0x115c001802f04a2 0x9401c402d82d2 0x56c0a882150466)) (q (w 0x4d41788394804b 0x9c089835906ae 0x7c081807700e2 0xb40d38093076a) (w 0x6c40b4810f0006 0xb614a83aa804f 0xb3c0168557031d 0x9c0b4845702a2))) (q (q (w 0x63a013c1a7003e 0x56c012851d04ae 0xb611982cf02a2 0x9c0b4803988ae) (w 0x43c0388082804f 0x20e20381a080ef 0x115c041821b005d 0x1f440954027804e)) (q (w 0x4b409987af0296 0x3a403982a30542 0x33a041c06b0192 0x8840684093803e) (w 0x20c04980c3057e 0xff2041c0270306 0xbf41cc835703c6 0x30e07381728127)))))) (q (q (q (q (q (w 0x5b418d809305cd 0x32404180710432 0x1bd40324083804e 0x19404181c080cb) (w 0x1ef2041c01f0dea 0x31a049c0c901d2 0x2b142ff82bf0a26 0x30c04980cf01a2)) (q (w 0x20a049c02700d6 0x622041c293052e 0x44c201813f068a 0xa6c0518175001a) (w 0x1ac1c5811d03c2 0x44c05b81208147 0xa9c0498160816f 0x3b406f806b016e))) (q (q (w 0x28c09780ef01e2 0x19401380c90106 0xa437a81c10052 0x24e22b802e80cb) (w 0x11446581d10055 0x49c03c80dd02ba 0x5ac10f81750f76 0x32404180650126)) (q (w 0x11a015c02700d6 0x42c0398179096a 0x1a40be4045803a 0x25240e781470476) (w 0x14c25a804500da 0x1be40bc80ed01d6 0x74039809107ea 0x32437a802b0216)))) (q (q (q (w 0x12cc0d5401d804e 0xdc116402b83be 0x101c0a3403781a2 0xce401e8045869e) (w 0xde00e8077006e 0x32c023c4070161 0x7600e8027006e 0x28a415282a904ed)) (q (w 0x256c0848624804f 0xf5402d80610166 0x1c8c41382f306ae 0x1eb407d880d080a) (w 0x43c00e83a50fde 0x28c04540378306 0xde01486f5006e 0x3ec40682fd00cd))) (q (q (w 0x35c045406180e2 0xdc038816d00c2 0x1bd400e810f0052 0xdc37a8032806f) (w 0x186208819e806f 0x5440ad80fb0119 0x502030c01d00c2 0x15403c80f50322)) (q (w 0xdc030405583c2 0x1860e98658806f 0x196149883902e1 0x43c03882fd06ad) (w 0x19c077818280cf 0xdc00e816906f6 0x19e37a80290382 0x69c0e583f700ad))))) (q (q (q (q (w 0x15e014801d082a 0x35c05b807102c1 0x43c097815500d6 0x3c406f86f5003a) (w 0x15c01b806701de 0x15e01486f50382 0x19e0cd819501c5 0x15e087805705c5)) (q (w 0x9d437a82950299 0x1ae2a3867c80d3 0x1a2036c1ad0129 0xde002803700ae) (w 0x42c0cc813901a5 0x13c015818280af 0x1dc0018ac10536 0x2e409e402b806e))) (q (q (w 0xdc14982a704ee 0x11a027c0ff009e 0x192023c0370056 0x14dc023821b04da) (w 0x11e0278457006e 0x101c02380170701 0xae01b802b04ea 0x96c131822f0181)) (q (w 0xa5c0154047802a 0x1bcc0228036809f 0x54c0ae804680cb 0x2840bf85370252) (w 0x115c03285390436 0x6ea023c0370056 0x1064153800d0016 0xb22032c4070556)))) (q (q (q (w 0xdc02380c9008a 0x104077849c808b 0x11413a807701ae 0x13c09b802b00ca) (w 0x11c06482c9069e 0x53200ec037003a 0xb4c00e402b86aa 0x88403d40378302)) (q (w 0x7401b805e8083 0xdc1b1802a806f 0xa4c015c01d00be 0x11606a80d2806f) (w 0x7841c5829f0019 0x11e01b801d0326 0x8c0a380411221 0xa40238355006e))) (q (q (w 0x8e1aa80290576 0x3401082a901f9 0x23c0f080550716 0xdc0118047003a) (w 0x112006c355015a 0x67408680970136 0x59408f812500ce 0x11c011810b001a)) (q (w 0xdc015801d011e 0xd5a006c01d00be 0x1c40c38479022a 0x8604780db05fe) (w 0x46c3f783270f59 0x60401081830096 0x60a010c01d001a 0xe940c0801d0276))))))) (q (q (q (q (q (q (w 0x8601080ff1292 0xa6a011c03f0af5 0xd14011402b8042 0x1541ae87bb0806) (w 0x58c047811d03c2 0xde05982468047 0x7400680230055 0x3600e805f0042)) (q (w 0x10c2d64021852e 0xa41aa81670c16 0x7407780f10576 0xa41aa8021001a) (w 0x23c03a81188047 0x57c05b402b803a 0x3bc078812f02c2 0x740b380df011e))) (q (q (w 0xfe0108023001a 0x4bc029813b0055 0x3404780ef01e2 0x60400e80210046) (w 0x15c37c402b807e 0x14c0728122807f 0x1cc02b803f07ea 0x23c015810b0046)) (q (w 0x17c010800d003a 0x3600e8117003a 0xa4533801d818a 0x8e53d800c8043) (w 0xa429480bb0019 0x25940cb81768057 0xfe263853307f6 0x84015800d0302)))) (q (q (q (w 0x3e00786248043 0x1ada010c02101c1 0x89c04c40138026 0xa400680150cde) (w 0xa60068a4d0042 0xa40068a430025 0xa648f80208027 0xd3c01940138026)) (q (w 0x60416940138026 0x4c1f980170026 0xfcc00b80290042 0x82009c0210026) (w 0x1400984ab0e1a 0x196412f866e8027 0x89200bc5dd0c22 0x29ec08380b301be))) (q (q (w 0x18c009803d001a 0x86009803d001a 0x2200bc0170019 0x24400b40298dda) (w 0x84c01b8048802f 0x5240a3801f013e 0xae009800d1002 0x1d7c33589fb0001)) (q (w 0x4c004800d0482 0x4c00680090562 0x24401580130392 0x3340a34001802e) (w 0xeac0d4895e8057 0x54418440338606 0x115c12880230166 0x244009815b0002))))) (q (q (q (q (w 0x6cc06f8032806f 0x178432e80b50083 0xde0488013006e 0x17c405a8aa7028d) (w 0x9540a34043801a 0x17c2021c043008b 0x10c53b8049016a 0xaa021c013001a)) (q (w 0x200401b8043072e 0x400b8091001a 0xde00981c88003 0x244009800d0052) (w 0x174c00b860f04d2 0x9f431240298002 0x6e00d85d28087 0x94400f83f10611))) (q (q (w 0x4c0ad8457065e 0x5bc00d80b3028e 0x200400780290c36 0x400b860f001a) (w 0x8a000c0010e9e 0x4c024800f835e 0x19740d78040802f 0x140008013002e)) (q (w 0x7c14a80328003 0x344008013028e 0xba000c0010e9e 0x140104017934e) (w 0x5c164401b8002 0x184200bc0130436 0x694376401b8036 0x5c00480210436)))) (q (q (q (w 0x5e00680050026 0x1ba000c0010036 0x19ea00dc013014e 0x4c17140238c6a) (w 0x19c405a80d88053 0xf430885dd0cb2 0xf7417d84c70672 0x3400486ed0096)) (q (w 0x419c803d0292 0x14400c40338026 0xca42ad818507b6 0x201c21c872700b6) (w 0xbec019807f0112 0xce401e803f0096 0x4c006815b0002 0x19640828672807f))) (q (q (w 0x19c401186728083 0xce401e81490bba 0x3437680130002 0x419c803d0292) (w 0x2a410640238026 0x29400f8151082a 0x2401f86f50046 0x419c803d001a)) (q (w 0x7a011c01302b6 0x170c057814702f6 0xc006856b0102 0x4c0a8887d0166) (w 0x8c2618028807f 0x19d2011c33f0002 0x1d7400680870a8e 0xce401e80230cfa)))))) (q (q (q (q (q (w 0xca014c0130002 0x4c00080ab007e 0x20434e40298052 0xce401e809d0156) (w 0xfe00080338026 0x179c332804d0069 0x4c19c803d05f6 0x62c00684b9098e)) (q (w 0x3401f80290ad2 0x1d3c02140298002 0x8c00680290c3a 0x4c0008339007a) (w 0x401180388003 0x68c00640018026 0x14000402394de 0xa600982e48003))) (q (q (w 0x3ca01ac2a30001 0xf600680630026 0x178a01fc1430d55 0x2004004825f007a) (w 0xf600680130392 0xf4015c73d0055 0x200401a8001002a 0x3c015403d801a)) (q (w 0x200401a8015007a 0x540248001001a 0x4c2007c0130002 0x400a800f0e9e) (w 0x3e0068801006a 0x91400f826f154d 0x400a86f50382 0x344008035008a)))) (q (q (q (w 0x400a800f0dea 0x200400786f50262 0x400a800d006a 0x163c01f400f8052) (w 0x7c55380b50426 0x3c006856714de 0xa740034029806a 0x3c37a801c800f)) (q (w 0x760148001002a 0x400a803504aa 0x7433184bd028e 0x54006800f0dea) (w 0x9ca000c0050002 0x73c12c400f8e86 0x76009815b0002 0x32014c0b30605))) (q (q (w 0x90c27d402b81ee 0xac001866e806b 0x4c04f81510776 0x19dc00681110002) (w 0x444338875d028e 0xc142403d801a 0x2f4015818d02f6 0x2404f815103ce)) (q (w 0x4440008013001a 0x34007801f001a 0x90439e4009807a 0x2413c8a750066) (w 0x260068111007a 0x24007c0130091 0x1b41224009806e 0xae14a8028803f))))) (q (q (q (q (w 0x3453d8285048d 0x4c01782130dea 0x4c017802b08ae 0xbc018800908ae) (w 0x4009815b02a2 0x26007800908ae 0x3e307874d0045 0x92a004c0090031)) (q (w 0x86c00080bf00b2 0x1400480130a72 0x4c14182dc8013 0x2ac07c40198002) (w 0x1054000801307ce 0x40422440238012 0xf9c0ad8151142a 0x105412880010026))) (q (q (w 0x2401184570026 0xbe03586748057 0xbc12a801f0445 0x23c40a7401f8056) (w 0x8e00f800d0046 0x7400d80f102b1 0x4c1f3802d0682 0x6e01180090002)) (q (w 0x26004830d0001 0x6c478801f0081 0xd4030401d801a 0x51c104805d03ca) (w 0x23c400f8009003a 0x8c007800d0036 0x3e0108009800a 0x1f41568019004d)))) (q (q (q (w 0x22007c009001e 0x260078611002e 0xa74005400f8546 0x1c008400b8012) (w 0x4c3f5829f0016 0x7a400780010012 0x1e00681570026 0x29bc066802914f5)) (q (w 0x1cf2005c013001a 0x3c400581470666 0x544016893302b2 0x3c00a8001000a) (w 0x1f340ab8a4303d2 0x724003833d001a 0x4c01c80130012 0x21443e4005801e))) (q (w 0x4c0a8802508ae 0x14001800f0002 0x514009803a8007 0x80090006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h93 h94 h95 h97 h107 h109 h111 h114 h117 h124 h125 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2573632 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1222,(R (R u109 Z2327 109) u125 125),(R Z3956 u117 117)⟩,⟨Z387,Z1426,Z2647,(R Z4093 u117 117)⟩,⟨(R Z745 u143 143),(R u107 Z1792 107),Z2948,(R Z745 u143 143)⟩,⟨Z961,Z2051,(R u63 Z3265 63),Z961⟩⟩,⟨⟨(R u65 Z127 65),(R u93 Z1273 93),(R u109 Z2365 109),(R Z3978 u79 79)⟩,⟨(R u65 Z450 65),(R u94 (R u93 Z1529 93) 94),Z2793,Z4147⟩,⟨Z788,(R u109 Z1893 109),(R u63 Z3019 63),Z788⟩,⟨(R u82 Z1011 82),Z2100,Z3496,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1350,Z2472,(R Z4014 u124 124)⟩,⟨(R u107 Z554 107),(R u63 Z1571 63),(R u127 Z2837 127),(R u107 Z554 107)⟩,⟨Z820,Z1985,(R Z3094 u188 188),Z820⟩,⟨(R Z1154 u151 151),(R u107 Z2199 107),Z3906,(R Z1154 u151 151)⟩⟩,⟨⟨Z310,(R Z1392 u95 95),(R Z2615 u179 179),Z4042⟩,⟨Z619,(R u98 Z1735 98),Z2898,Z619⟩,⟨(R u82 Z903 82),Z2017,(R u63 Z3234 63),(R u82 Z903 82)⟩,⟨Z1187,(R u107 Z2250 107),Z3928,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1226,Z2343,Z3960⟩,⟨Z402,(R Z1442 u124 124),Z2692,(R Z4109 u117 117)⟩,⟨(R Z749 u143 143),(R u98 Z1827 98),(R Z2960 u125 125),(R Z749 u143 143)⟩,⟨Z966,Z2055,(R u63 Z3269 63),Z966⟩⟩,⟨⟨Z139,Z1285,Z2370,Z3983⟩,⟨Z489,(R u94 (R u93 Z1534 93) 94),(R (R Z2804 u114 114) u117 117),(R Z4156 u124 124)⟩,⟨Z792,(R u98 Z1937 98),(R u63 Z3031 63),Z792⟩,⟨Z1027,(R u109 Z2109 109),Z3644,Z1027⟩⟩,⟨⟨(R u65 Z238 65),(R Z1366 u155 155),(R (R Z2482 u111 111) u128 128),Z4022⟩,⟨Z592,(R (R Z1628 u30 30) u160 160),(R u127 Z2850 127),Z592⟩,⟨(R Z824 u79 79),Z1991,(R u63 Z3135 63),(R Z824 u79 79)⟩,⟨Z1159,(R u107 Z2206 107),Z3914,Z1159⟩⟩,⟨⟨Z332,Z1400,Z2624,Z4047⟩,⟨(R u93 Z652 93),Z1746,(R Z2907 u128 128),(R u93 Z652 93)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2021,(R u63 Z3238 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1192,(R u107 Z2258 107),Z3936,Z1192⟩⟩⟩,⟨⟨⟨Z88,Z1234,(R u109 Z2356 109),(R Z3966 u79 79)⟩,⟨(R u1 Z417 1),(R Z1446 u124 124),(R Z2722 u181 181),Z4113⟩,⟨Z780,(R u98 Z1838 98),Z2965,Z780⟩,⟨(R u82 Z997 82),Z2059,(R u63 Z3273 63),(R u82 Z997 82)⟩⟩,⟨⟨Z184,(R u82 Z1322 82),(R u63 Z2402 63),Z3999⟩,⟨(R Z510 u66 66),(R u94 Z1539 94),(R u63 Z2814 63),(R (R Z4160 u117 117) u124 124)⟩,⟨Z796,(R u98 Z1944 98),(R u127 Z3057 127),Z796⟩,⟨(R u93 Z1063 93),(R u98 Z2151 98),Z3868,(R u93 Z1063 93)⟩⟩,⟨⟨Z277,Z1371,(R (R Z2486 u111 111) u128 128),Z4030⟩,⟨Z610,(R (R Z1632 u30 30) u160 160),(R Z2880 u184 184),Z610⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2005 u111 111),(R (R Z3200 u30 30) u190 190),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1171,(R u107 Z2216 107),Z3918,Z1171⟩⟩,⟨⟨Z345,Z1406,Z2633,Z4070⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z1770 u43 43),(R Z2911 u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨Z936,Z2040,(R u63 Z3242 63),Z936⟩,⟨Z1211,(R u109 Z2307 109),(R Z3940 u79 79),Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1251,(R u109 Z2361 109),(R Z3973 u79 79)⟩,⟨(R u65 Z443 65),(R u93 Z1490 93),Z2755,Z4137⟩,⟨Z784,Z1852,(R (R Z3013 u114 114) u124 124),Z784⟩,⟨(R u82 Z1007 82),(R u109 (R u107 Z2091 107) 109),Z3327,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1329 82),(R Z2458 u176 176),(R Z4008 u117 117)⟩,⟨(R u107 Z542 107),(R u94 Z1552 94),(R u63 Z2821 63),Z4164⟩,⟨Z816,Z1958,Z3079,Z816⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3899,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z299 u66 66),(R Z1388 u95 95),(R (R (R Z2539 u97 97) u114 114) u117 117),Z4035⟩,⟨Z615,Z1649,Z2886,Z615⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2010 u111 111),(R u94 Z3223 94),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1180 u95 95),(R (R u107 Z2221 107) u111 111),Z3922,(R Z1180 u95 95)⟩⟩,⟨⟨(R Z351 u79 79),Z1413,Z2643,Z4076⟩,⟨(R u94 Z714 94),(R u107 Z1781 107),(R Z2935 u185 185),(R u94 Z714 94)⟩,⟨Z951,Z2044,(R u63 Z3246 63),Z951⟩,⟨Z1215,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3946,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1223,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3957⟩,⟨Z388,Z1428,Z2652,Z4097⟩,⟨(R Z746 u143 143),(R Z1795 u97 97),Z2954,(R Z746 u143 143)⟩,⟨Z962,Z2052,(R u63 Z3266 63),Z962⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1274 93),Z2367,(R (R Z3979 u79 79) u124 124)⟩,⟨(R u65 Z452 65),(R u94 (R u93 Z1530 93) 94),Z2794,(R Z4153 u117 117)⟩,⟨Z789,(R (R Z1901 u97 97) u117 117),(R u63 Z3023 63),Z789⟩,⟨(R u82 Z1012 82),(R u109 (R u107 Z2102 107) 109),Z3613,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1351,Z2474,Z4016⟩,⟨(R u107 Z558 107),(R u63 Z1572 63),(R u127 Z2840 127),(R u107 Z558 107)⟩,⟨Z821,Z1987,(R Z3096 u188 188),Z821⟩,⟨(R Z1155 u151 151),(R u107 Z2200 107),Z3909,(R Z1155 u151 151)⟩⟩,⟨⟨Z320,(R Z1393 u95 95),(R Z2616 u179 179),Z4044⟩,⟨Z620,(R u98 Z1736 98),Z2901,Z620⟩,⟨(R u82 Z906 82),Z2018,(R u63 Z3235 63),(R u82 Z906 82)⟩,⟨Z1188,(R u107 Z2253 107),Z3931,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1227,Z2345,(R Z3962 u79 79)⟩,⟨Z403,(R Z1443 u124 124),(R (R Z2697 u114 114) u124 124),Z4110⟩,⟨Z777,(R u98 Z1828 98),(R Z2961 u125 125),Z777⟩,⟨Z967,Z2056,(R u63 Z3270 63),Z967⟩⟩,⟨⟨Z172,Z1288,Z2381,Z3984⟩,⟨Z497,(R u94 (R u93 Z1535 93) 94),Z2806,Z4157⟩,⟨Z793,(R u98 Z1938 98),(R u63 Z3036 63),Z793⟩,⟨Z1039,Z2117,Z3651,Z1039⟩⟩,⟨⟨(R u65 Z239 65),(R Z1367 u155 155),(R Z2483 u111 111),Z4025⟩,⟨Z593,(R (R Z1629 u30 30) u160 160),(R u127 Z2852 127),Z593⟩,⟨(R Z825 u79 79),Z1994,Z3177,(R Z825 u79 79)⟩,⟨Z1165,(R u107 Z2210 107),Z3915,Z1165⟩⟩,⟨⟨Z333,Z1401,Z2629,(R Z4048 u124 124)⟩,⟨(R u109 Z653 109),Z1752,Z2908,(R u109 Z653 109)⟩,⟨Z917,Z2028,(R u63 Z3239 63),Z917⟩,⟨Z1201,Z2262,Z3937,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R u109 Z2357 109),(R Z3967 u79 79)⟩,⟨(R u65 Z434 65),(R u94 (R u93 Z1478 93) 94),(R Z2724 u181 181),Z4133⟩,⟨Z781,(R u98 Z1839 98),Z2966,Z781⟩,⟨(R u82 Z998 82),Z2060,(R u63 Z3274 63),(R u82 Z998 82)⟩⟩,⟨⟨Z185,(R u82 Z1323 82),Z2435,Z4000⟩,⟨Z512,(R u94 Z1540 94),(R u63 Z2815 63),(R Z4161 u117 117)⟩,⟨Z797,(R u98 Z1948 98),(R u127 (R u107 Z3061 107) 127),Z797⟩,⟨(R Z1072 u117 117),(R u98 Z2152 98),Z3895,(R Z1072 u117 117)⟩⟩,⟨⟨Z287,Z1375,Z2488,Z4031⟩,⟨Z611,(R u94 Z1643 94),(R Z2881 u184 184),Z611⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2006 u111 111),(R (R Z3201 u30 30) u190 190),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1176 u95 95),(R (R u107 Z2217 107) u111 111),(R Z3919 u79 79),(R Z1176 u95 95)⟩⟩,⟨⟨(R Z347 u79 79),Z1407,Z2636,Z4073⟩,⟨(R u94 Z700 94),(R u107 Z1777 107),Z2912,(R u94 Z700 94)⟩,⟨Z948,Z2041,(R u63 Z3243 63),Z948⟩,⟨Z1212,(R u109 Z2309 109),Z3942,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u93 Z1262 93),(R u109 Z2362 109),(R Z3975 u79 79)⟩,⟨(R u65 Z446 65),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2757,Z4138⟩,⟨Z785,(R u109 Z1880 109),(R (R Z3015 u114 114) u124 124),Z785⟩,⟨(R u82 Z1008 82),(R u107 Z2093 107),Z3328,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u94 (R u82 Z1331 82) 94),(R Z2459 u176 176),Z4010⟩,⟨Z546,(R u63 Z1560 63),(R u63 Z2823 63),(R Z4165 u124 124)⟩,⟨Z817,(R Z1982 u167 167),Z3081,Z817⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u98 Z2161 98),Z3900,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z300,(R Z1389 u95 95),(R u34 (R u18 Z2560 18) 34),Z4036⟩,⟨Z616,(R (R Z1657 u95 95) u128 128),Z2888,Z616⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,(R (R Z3224 u125 125) u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1181 u95 95),(R (R u107 Z2222 107) u111 111),Z3923,(R Z1181 u95 95)⟩⟩,⟨⟨(R Z352 u79 79),Z1421,Z2644,(R Z4077 u124 124)⟩,⟨(R u94 Z716 94),(R u107 Z1789 107),(R Z2938 u185 185),(R u94 Z716 94)⟩,⟨Z952,Z2045,(R (R u63 Z3247 63) u191 191),Z952⟩,⟨Z1216,(R (R u109 Z2324 109) u111 111),Z3949,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1224,Z2329,Z3958⟩,⟨Z400,Z1432,Z2679,Z4105⟩,⟨(R Z747 u143 143),Z1799,Z2958,(R Z747 u143 143)⟩,⟨Z963,Z2053,(R u63 Z3267 63),Z963⟩⟩,⟨⟨(R u65 Z129 65),Z1277,Z2368,(R Z3980 u79 79)⟩,⟨Z455,(R u94 (R u93 Z1532 93) 94),Z2795,Z4154⟩,⟨Z790,(R u98 Z1932 98),(R u63 Z3025 63),Z790⟩,⟨Z1021,(R u109 (R u107 Z2103 107) 109),Z3639,Z1021⟩⟩,⟨⟨(R u65 Z233 65),(R Z1363 u155 155),Z2476,Z4017⟩,⟨(R Z559 u79 79),(R u63 Z1573 63),(R u127 Z2841 127),(R Z559 u79 79)⟩,⟨Z822,Z1988,(R u63 Z3125 63),Z822⟩,⟨Z1156,(R u107 Z2204 107),Z3912,Z1156⟩⟩,⟨⟨Z329,Z1394,(R Z2620 u179 179),(R Z4045 u117 117)⟩,⟨(R u93 Z650 93),(R u98 Z1739 98),Z2904,(R u93 Z650 93)⟩,⟨(R u82 Z907 82),Z2019,(R u63 Z3236 63),(R u82 Z907 82)⟩,⟨Z1190,(R u107 Z2254 107),Z3934,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1230,Z2348,(R Z3963 u79 79)⟩,⟨Z404,(R Z1444 u124 124),(R (R Z2699 u114 114) u124 124),Z4111⟩,⟨Z778,(R u98 Z1836 98),(R Z2963 u125 125),Z778⟩,⟨Z969,Z2057,(R u63 Z3271 63),Z969⟩⟩,⟨⟨Z174,(R u82 Z1316 82),(R u63 Z2390 63),Z3988⟩,⟨Z498,(R u94 (R u93 Z1536 93) 94),(R u63 Z2808 63),(R Z4158 u117 117)⟩,⟨Z794,(R u98 Z1942 98),(R u127 Z3055 127),Z794⟩,⟨(R u93 Z1051 93),(R u98 Z2145 98),Z3756,(R u93 Z1051 93)⟩⟩,⟨⟨Z244,Z1369,(R (R Z2484 u111 111) u128 128),Z4028⟩,⟨Z596,(R (R Z1630 u30 30) u160 160),(R Z2855 u117 117),Z596⟩,⟨(R Z826 u79 79),Z1996,(R Z3198 u190 190),(R Z826 u79 79)⟩,⟨Z1167,(R u107 Z2211 107),(R Z3916 u124 124),Z1167⟩⟩,⟨⟨Z336,Z1403,Z2630,Z4049⟩,⟨(R u109 (R u93 Z654 93) 109),Z1765,(R Z2909 u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨Z924,Z2031,(R u63 Z3240 63),Z924⟩,⟨Z1202,Z2267,(R Z3938 u124 124),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1239,(R u109 Z2358 109),(R Z3969 u79 79)⟩,⟨(R u65 Z437 65),(R u94 (R u93 Z1479 93) 94),(R Z2726 u181 181),Z4135⟩,⟨Z782,(R u98 Z1840 98),Z2997,Z782⟩,⟨(R u82 Z999 82),Z2063,Z3317,(R u82 Z999 82)⟩⟩,⟨⟨Z186,(R u94 (R u82 Z1325 82) 94),Z2440,Z4006⟩,⟨Z518,(R u94 Z1541 94),(R u63 Z2817 63),Z4162⟩,⟨Z814,(R u98 Z1949 98),(R u127 Z3062 127),Z814⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u98 Z2154 98),Z3896,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z288,Z1376,Z2499,(R Z4032 u124 124)⟩,⟨Z612,(R u94 Z1644 94),(R Z2883 u184 184),Z612⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2008 u111 111),(R u94 Z3221 94),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1177 u95 95),(R (R u107 Z2218 107) u111 111),Z3920,(R Z1177 u95 95)⟩⟩,⟨⟨(R Z348 u79 79),Z1410,Z2641,(R Z4074 u117 117)⟩,⟨(R u94 Z703 94),Z1779,(R Z2933 u185 185),(R u94 Z703 94)⟩,⟨Z949,Z2042,(R u63 Z3244 63),Z949⟩,⟨Z1213,(R u109 Z2311 109),Z3943,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u93 Z1267 93),(R u109 Z2363 109),(R (R Z3976 u79 79) u117 117)⟩,⟨(R u65 Z447 65),(R u94 (R u93 Z1527 93) 94),Z2767,(R Z4139 u124 124)⟩,⟨Z786,Z1882,(R (R Z3017 u114 114) u124 124),Z786⟩,⟨(R u82 Z1009 82),(R u107 Z2094 107),Z3488,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u94 (R u82 Z1332 82) 94),(R Z2460 u176 176),Z4011⟩,⟨(R u107 Z547 107),(R u63 Z1562 63),(R u63 Z2824 63),Z4166⟩,⟨Z818,(R Z1983 u167 167),(R Z3092 u188 188),Z818⟩,⟨Z1129,Z2166,Z3901,Z1129⟩⟩,⟨⟨Z308,(R Z1390 u95 95),Z2594,Z4038⟩,⟨Z617,(R u34 (R u1 Z1663 1) 34),Z2889,Z617⟩,⟨(R u82 Z901 82),Z2013,(R u63 Z3232 63),(R u82 Z901 82)⟩,⟨Z1182,Z2223,Z3925,Z1182⟩⟩,⟨⟨Z353,Z1423,Z2645,Z4078⟩,⟨(R u94 Z717 94),(R u107 Z1790 107),Z2941,(R u94 Z717 94)⟩,⟨Z953,Z2046,(R u127 Z3257 127),Z953⟩,⟨Z1217,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3952,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1225,Z2341,(R Z3959 u124 124)⟩,⟨Z401,Z1437,Z2680,Z4108⟩,⟨(R Z748 u143 143),(R u98 Z1826 98),(R Z2959 u125 125),(R Z748 u143 143)⟩,⟨Z964,Z2054,(R u63 Z3268 63),Z964⟩⟩,⟨⟨(R u65 Z130 65),(R u93 Z1280 93),Z2369,Z3982⟩,⟨Z486,(R u94 (R u93 Z1533 93) 94),(R (R Z2802 u114 114) u117 117),Z4155⟩,⟨Z791,(R u98 Z1936 98),(R u63 Z3029 63),Z791⟩,⟨Z1023,(R u107 Z2106 107),Z3641,Z1023⟩⟩,⟨⟨(R u65 Z237 65),(R Z1364 u155 155),Z2479,Z4019⟩,⟨Z565,Z1606,(R u127 Z2849 127),Z565⟩,⟨Z823,Z1990,(R u63 Z3126 63),Z823⟩,⟨Z1158,(R u107 Z2205 107),(R Z3913 u117 117),Z1158⟩⟩,⟨⟨Z330,Z1398,Z2623,Z4046⟩,⟨(R u109 Z651 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2906 u128 128),(R u109 Z651 109)⟩,⟨(R u82 Z910 82),Z2020,(R u63 Z3237 63),(R u82 Z910 82)⟩,⟨Z1191,(R u107 Z2256 107),(R Z3935 u117 117),Z1191⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1231,Z2349,(R Z3964 u79 79)⟩,⟨Z405,(R Z1445 u124 124),(R Z2721 u181 181),(R Z4112 u124 124)⟩,⟨Z779,(R u98 Z1837 98),(R Z2964 u125 125),Z779⟩,⟨Z970,Z2058,(R u63 Z3272 63),Z970⟩⟩,⟨⟨Z176,(R u94 (R u82 Z1319 82) 94),(R u63 Z2392 63),Z3994⟩,⟨(R Z506 u66 66),(R u94 Z1538 94),(R u63 Z2811 63),(R Z4159 u117 117)⟩,⟨Z795,(R u98 Z1943 98),(R u127 (R u107 Z3056 107) 127),Z795⟩,⟨(R u93 Z1057 93),(R u98 Z2148 98),Z3866,(R u93 Z1057 93)⟩⟩,⟨⟨Z275,Z1370,(R (R Z2485 u111 111) u128 128),(R Z4029 u117 117)⟩,⟨Z607,(R Z1631 u160 160),Z2859,Z607⟩,⟨(R Z827 u79 79),Z1997,(R (R Z3199 u30 30) u190 190),(R Z827 u79 79)⟩,⟨Z1168,(R u107 Z2212 107),Z3917,Z1168⟩⟩,⟨⟨Z342,Z1404,Z2632,Z4067⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z1768 u43 43),(R Z2910 u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨Z935,Z2039,(R u63 Z3241 63),Z935⟩,⟨Z1210,(R Z2275 u124 124),Z3939,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1245,(R u109 Z2359 109),(R Z3972 u79 79)⟩,⟨(R u65 Z440 65),(R u94 (R u93 Z1481 93) 94),Z2753,(R Z4136 u117 117)⟩,⟨Z783,Z1850,Z2998,Z783⟩,⟨(R u82 Z1000 82),Z2064,Z3319,(R u82 Z1000 82)⟩⟩,⟨⟨Z187,(R u82 Z1328 82),(R Z2456 u176 176),(R Z4007 u117 117)⟩,⟨Z541,(R u94 Z1542 94),(R u63 Z2820 63),(R Z4163 u124 124)⟩,⟨Z815,(R u98 Z1950 98),(R u127 (R u107 Z3063 107) 127),Z815⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u98 Z2157 98),(R Z3897 u79 79),(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R Z298 u66 66),Z1381,(R (R (R Z2537 u97 97) u114 114) u117 117),Z4033⟩,⟨Z613,(R u94 Z1646 94),(R Z2884 u184 184),Z613⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2009 u111 111),(R u94 Z3222 94),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1179 u95 95),(R (R u107 Z2219 107) u111 111),Z3921,(R Z1179 u95 95)⟩⟩,⟨⟨(R Z350 u79 79),Z1411,Z2642,Z4075⟩,⟨(R u94 Z713 94),(R u107 Z1780 107),(R Z2934 u185 185),(R u94 Z713 94)⟩,⟨Z950,Z2043,(R u63 Z3245 63),Z950⟩,⟨Z1214,(R u109 Z2320 109),Z3944,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u93 Z1268 93),(R u109 Z2364 109),(R Z3977 u79 79)⟩,⟨(R u65 Z449 65),(R u94 (R u93 Z1528 93) 94),Z2768,Z4140⟩,⟨Z787,(R u109 Z1887 109),Z3018,Z787⟩,⟨(R u82 Z1010 82),(R u109 Z2096 109),Z3495,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1341,(R Z2461 u176 176),Z4012⟩,⟨(R u107 Z548 107),(R u63 Z1563 63),(R u63 Z2826 63),(R Z4167 u124 124)⟩,⟨Z819,(R Z1984 u167 167),(R Z3093 u188 188),Z819⟩,⟨(R Z1153 u151 151),(R u107 Z2198 107),Z3903,(R Z1153 u151 151)⟩⟩,⟨⟨Z309,Z1391,Z2596,Z4041⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),Z2897,Z618⟩,⟨(R u82 Z902 82),Z2016,(R u63 Z3233 63),(R u82 Z902 82)⟩,⟨Z1184,Z2242,Z3926,Z1184⟩⟩,⟨⟨Z385,Z1425,Z2646,Z4085⟩,⟨Z719,Z1791,Z2946,Z719⟩,⟨Z960,Z2047,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z960⟩,⟨Z1218,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3955,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
