import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2576960 : Store4 := (node (node (node (node (node (lf 90119) (lf 25841409253391) (lf 16443482325) (lf 1056865)) (node (lf 9731956871) (lf 16443187381) (lf 6376087639) (lf 126454038577176)) (node (lf 119307280507017) (lf 106115557187741) (lf 4501501009324950503466) (lf 639030)) (node (lf 1384611) (lf 14564335817) (lf 1117027413064843444) (lf 16643981390))) (node (node (lf 9597689991) (lf 1071952929991475342) (lf 1777753) (lf 3326251)) (node (lf 114910844559503) (lf 66524279136281) (lf 106993846205060452603936802) (lf 126454307012636)) (node (lf 10537361547) (lf 1581121) (lf 7584210991) (lf 12482986042)) (node (lf 127005338443943) (lf 14832738445) (lf 4722911483303528431672) (lf 16241279066))) (node (node (lf 92919001391241) (lf 132503030849681) (lf 119311441666201) (lf 3219847)) (node (lf 12013756563) (lf 1531963) (lf 4353927054535982596134) (lf 14362632278)) (node (lf 121508719730829) (lf 811075) (lf 132507057856721) (lf 126456722931776)) (node (lf 15637881001) (lf 123709085556881) (lf 8255332411) (lf 15435907174))) (node (node (lf 86321394720907) (lf 63225878470707) (lf 1810525) (lf 9664544784)) (node (lf 47832447000599) (lf 1126003273486450858) (lf 66528037642281) (lf 13087653934)) (node (lf 35736342732817) (lf 1630279) (lf 138005018599635) (lf 1597546)) (node (lf 837765199679471754) (lf 102158438002440724053245970) (lf 1056831) (lf 837765199679471754)))) (node (node (node (lf 1204359) (lf 4058562945234340462606) (lf 4353854988144777773078) (lf 8658034753)) (node (lf 11745222791) (lf 65424767508519) (lf 4722803383716721393744) (lf 136349643374616)) (node (lf 119309428007049) (lf 106115557073053) (lf 7315742797) (lf 827446)) (node (lf 1482921) (lf 14564270217) (lf 8121147447) (lf 15369683030))) (node (node (lf 10134610055) (lf 35737416622097) (lf 53332287332377) (lf 3260741)) (node (lf 936845489248256140) (lf 106115288703129) (lf 1089996469384528034) (lf 136349911810076)) (node (lf 12550627475) (lf 4722659250934311682080) (lf 7449927759) (lf 126456320278586)) (node (lf 1035920284480454790) (lf 44535523106831) (lf 136904835801273) (lf 15033253984))) (node (node (lf 1138699) (lf 106114751733905) (lf 136903762026649) (lf 95667175669776)) (node (lf 46731190542357) (lf 4501284810151336230938) (lf 128108608643271) (lf 1876131)) (node (lf 990895282651873420) (lf 1859779) (lf 1085498367919390896) (lf 136352327729216)) (node (lf 58827026571307) (lf 132505178546321) (lf 16846315707) (lf 16107044970))) (node (node (lf 112710479093899) (lf 133603213598867) (lf 6241869853) (lf 85772107743256)) (node (lf 14429659287) (lf 1548349) (lf 136904835915977) (lf 123156980039726)) (node (lf 53328528744465) (lf 56630687883271) (lf 1126034063570387122) (lf 16241942642)) (node (lf 12684992683) (lf 1089988771796639938) (lf 1007679) (lf 12684992683)))) (node (node (node (lf 1335435) (lf 97318524477583) (lf 119311441748119) (lf 3162371)) (node (lf 44532435656719) (lf 4353710855362368028694) (lf 123709890961617) (lf 102265050841116)) (node (lf 7969822186296669536392) (lf 851282596235411612) (lf 132507057627309) (lf 16107044918)) (node (lf 1876149) (lf 58829979639883) (lf 7986798679) (lf 133055269191766))) (node (node (lf 13355901063) (lf 106114751783085) (lf 66526426767385) (lf 3277139)) (node (lf 1812127763) (lf 136902151184553) (lf 958565) (lf 1335350)) (node (lf 2213753419977885646860) (lf 106115490054320) (lf 16175194287) (lf 136351925076026)) (node (lf 7046897705) (lf 4058707078016750108686) (lf 136904768684216) (lf 15436914790))) (node (node (lf 10403029131) (lf 7084346957107568115856) (lf 136903761928345) (lf 9664225296)) (node (lf 117108525703317) (lf 138001394393267) (lf 1071984270166999238) (lf 16107044899)) (node (lf 10335993998) (lf 1745091) (lf 4501537042520553046098) (lf 14362894422)) (node (lf 58827831861259) (lf 1080987069898653840) (lf 576527830298230844) (lf 136355548954736))) (node (node (lf 112711552966797) (lf 1482805) (lf 123709890863261) (lf 102264782405656)) (node (lf 963853893275631750) (lf 33539064438813) (lf 8855486620552901755048) (lf 11677810734)) (node (lf 352291) (lf 127008023044231) (lf 8121131123) (lf 737358)) (node (lf 11879686285) (lf 7852466261) (lf 909407) (lf 11879686285)))) (node (node (node (lf 873787397950750854) (lf 792729753094504590) (lf 118761685926038) (lf 3178789)) (node (lf 97316511015053) (lf 66524279136309) (lf 15101264080) (lf 117658213859356)) (node (lf 50031738724379) (lf 4362592303) (lf 1957999) (lf 12482797626)) (node (lf 30239724199943) (lf 14832771277) (lf 66528440393785) (lf 1876058))) (node (node (lf 22541666230281) (lf 97318524493969) (lf 123709622509769) (lf 3342691)) (node (lf 12013707411) (lf 1116998273120764072) (lf 2007269) (lf 1597603)) (node (lf 121506572230805) (lf 106115490054320) (lf 62129856946257) (lf 117660629778496)) (node (lf 12416589993) (lf 53331750412305) (lf 1007707) (lf 16108003440))) (node (node (lf 11476885643) (lf 1466419) (lf 4501428942933745877066) (lf 9664413712)) (node (lf 1237015) (lf 138001260109995) (lf 1071983720075411622) (lf 11677384750)) (node (lf 10335993998) (lf 1745101) (lf 138005152948435) (lf 1876163)) (node (lf 102815948431499) (lf 63228026200147) (lf 1056891) (lf 102815948431499))) (node (node (lf 43431850270731) (lf 12148170901) (lf 121510263619740) (lf 117657945423896)) (node (lf 3246879176145877778440) (lf 4362575901) (lf 59930564976683) (lf 12482723894)) (node (lf 1400995) (lf 3837319128084159971336) (lf 136905641320661) (lf 15435874382)) (node (lf 15906218125) (lf 14295916693) (lf 2056431) (lf 15906218125))))) (node (node (node (node (lf 286727) (lf 4058562945784431853606) (lf 14832803989) (lf 1056833)) (node (lf 96216999387271) (lf 12685058197) (lf 6376087631) (lf 10201415704)) (node (lf 119309428007063) (lf 103916399665309) (lf 4501501008774590709802) (lf 14362001462)) (node (lf 1417379) (lf 15638077641) (lf 8121147507) (lf 14362034262))) (node (node (lf 10134560903) (lf 1450033) (lf 66526963769431) (lf 3350935)) (node (lf 114910844559501) (lf 35737953542169) (lf 106994141352965631956762658) (lf 10469851164)) (node (lf 12550643867) (lf 2398355985748246003744) (lf 7449960551) (lf 123157785346106)) (node (lf 127004935774343) (lf 8707854109071898132620) (lf 4722911483302723125304) (lf 16643981402))) (node (node (lf 900812294115631238) (lf 106114751766673) (lf 136903762043033) (lf 83572547584016)) (node (lf 14161240211) (lf 33539064422427) (lf 4353927054535982366758) (lf 737315)) (node (lf 846763051944411276) (lf 1630403) (lf 132506789224625) (lf 12885770304)) (node (lf 15637749897) (lf 132505178579089) (lf 8255266907) (lf 131956831289446))) (node (node (lf 95117487743115) (lf 63225610002451) (lf 6510321755) (lf 131951059927056)) (node (lf 10268893331) (lf 1126003273486450842) (lf 136905372803303) (lf 11677581358)) (node (lf 53328528777233) (lf 47834058006599) (lf 133605898215603) (lf 16107044931)) (node (lf 1417261) (lf 133605092925651) (lf 1007735) (lf 1417261)))) (node (node (node (lf 1335431) (lf 97318524510375) (lf 4353854988144777674774) (lf 8657969249)) (node (lf 783705509597364358) (lf 65424633258023) (lf 4722803383716721393696) (lf 10940022812)) (node (lf 828746454143238280) (lf 864795044787683500) (lf 7315742765) (lf 1876022)) (node (lf 1876137) (lf 15638012041) (lf 7986896999) (lf 126458199326806))) (node (node (lf 11208351879) (lf 62126769446959) (lf 66526426865689) (lf 3293509)) (node (lf 936845489248256136) (lf 136902151184565) (lf 827491) (lf 11677319203)) (node (lf 12550627467) (lf 4722659250934043246624) (lf 7449927727) (lf 12483117114)) (node (lf 1035923583015338118) (lf 4058707078566841499718) (lf 136905574121688) (lf 131956428636256))) (node (node (lf 5033287691) (lf 132504104607913) (lf 136904298930377) (lf 9664118800)) (node (lf 86321931657363) (lf 4501284810151336165402) (lf 128108608413863) (lf 15436374118)) (node (lf 990895282651824268) (lf 11953940565911115726914) (lf 1085498367650955440) (lf 639043)) (node (lf 32438747488267) (lf 132506252353681) (lf 16846307514) (lf 16241279082))) (node (node (lf 95118293082253) (lf 837768498751226002) (lf 6510321693) (lf 10939990040)) (node (lf 118207768879239) (lf 35738222026781) (lf 136904835915945) (lf 11677769774)) (node (lf 53330676293657) (lf 98531217821732469624815622) (lf 1099011914909499570) (lf 16643981379)) (node (lf 11611234445) (lf 963886882651390098) (lf 974959) (lf 11611234445)))) (node (node (node (lf 1597579) (lf 131403519221903) (lf 119311441649815) (lf 3187075)) (node (lf 2951695242168969052172) (lf 4353710854812276670486) (lf 123709823844560) (lf 105563585773596)) (node (lf 972878684850667656) (lf 864795044384964764) (lf 131957302001868) (lf 16241279030)) (node (lf 1026919682631073954) (lf 50033081278475) (lf 7986798647) (lf 136353804124246))) (node (node (lf 13356032135) (lf 97318524526737) (lf 123709622509781) (lf 3318163)) (node (lf 5570256915) (lf 136902151184537) (lf 1876195) (lf 12482723875)) (node (lf 3394471143134332141580) (lf 12953551032) (lf 16040911023) (lf 12885450816)) (node (lf 11879653543) (lf 1712209) (lf 2056315) (lf 868453))) (node (node (lf 10403045515) (lf 8855301943827497320616) (lf 8265118743802991411352) (lf 13087408144)) (node (lf 954848893111279762) (lf 103916399583387) (lf 1071984270166999206) (lf 16107462768)) (node (lf 1261718) (lf 1679561) (lf 4501537042520553046066) (lf 737347)) (node (lf 90067113590792198824411146) (lf 1080987069898621072) (lf 576527830298099772) (lf 136355683172466))) (node (node (lf 918828891648401546) (lf 7852204085) (lf 123160135106764) (lf 105563317338136)) (node (lf 1253401) (lf 4094124077) (lf 9150634525732254580904) (lf 131953073193006)) (node (lf 417827) (lf 963880284776317062) (lf 8121131093) (lf 15033172046)) (node (lf 15906250925) (lf 14564368595) (lf 909375) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 1071953480082866342) (lf 972895731106496662) (lf 3309861)) (node (lf 114908697059469) (lf 35737953558553) (lf 123709823844560) (lf 10469720092)) (node (lf 50031738707987) (lf 4228341815) (lf 7584211051) (lf 13087752250)) (node (lf 56628540203047) (lf 15906513101) (lf 66528440164409) (lf 15435874394))) (node (node (lf 40133852274697) (lf 132503030849705) (lf 136904298930391) (lf 3285391)) (node (lf 10403111059) (lf 1116998273120764056) (lf 1892455) (lf 639011)) (node (lf 103914386186381) (lf 581699) (lf 132507192074449) (lf 12885639232)) (node (lf 11879653513) (lf 62127843434513) (lf 1007675) (lf 16241279077))) (node (node (lf 15944059559947) (lf 32439284441139) (lf 4501428942933745877018) (lf 123154966773776)) (node (lf 30238247673875) (lf 138001260109979) (lf 1908841) (lf 102266258800686)) (node (lf 18143888220177) (lf 1876173) (lf 134706483716307) (lf 15435874371)) (node (lf 102816082649227) (lf 63228026216531) (lf 1056887) (lf 102816082649227))) (node (node (lf 43431850270727) (lf 16443154611) (lf 6510338139) (lf 10201284632)) (node (lf 101715094462613) (lf 4094009373) (lf 58830516477995) (lf 12885426230)) (node (lf 1466531) (lf 14027399367) (lf 136905641320629) (lf 868430)) (node (lf 8707709976289488486540) (lf 14832836821) (lf 2048238) (lf 8707709976289488486540))))) (node (node (node (node (lf 9518817198302440800262) (lf 4058562945784431853582) (lf 1761367) (lf 8658034801)) (node (lf 11745239183) (lf 16443220149) (lf 6376054863) (lf 131951596797976)) (node (lf 101715094446217) (lf 103916399599773) (lf 1941613) (lf 737334)) (node (lf 1482915) (lf 14027399305) (lf 8121147495) (lf 123159664394326))) (node (node (lf 11208302727) (lf 35737416622125) (lf 53332287348761) (lf 3178821)) (node (lf 792713258540826760) (lf 66524816023577) (lf 1035953273856082082) (lf 131951865233436)) (node (lf 102814874558611) (lf 4722659250934311747632) (lf 7449960527) (lf 12483076154)) (node (lf 127005338427527) (lf 44535523139655) (lf 136905641238745) (lf 15369764960))) (node (node (lf 900812294652502150) (lf 132504104607917) (lf 136904298930389) (lf 85771570872336)) (node (lf 14161436819) (lf 34638576115739) (lf 4353927053985891008550) (lf 1335386)) (node (lf 990878240020267148) (lf 1663171) (lf 1085498367919587536) (lf 131954281152576)) (node (lf 1400875) (lf 132506252353737) (lf 8255266875) (lf 133056342933606))) (node (node (lf 112709673787531) (lf 102816485367955) (lf 53332555816989) (lf 133050571571216)) (node (lf 118207768879251) (lf 1126003273486385306) (lf 132506789404873) (lf 117659421818926)) (node (lf 53330676293661) (lf 56630687948871) (lf 1126034063570518226) (lf 16107724912)) (node (lf 4094009387) (lf 118211795902611) (lf 1007727) (lf 4094009387)))) (node (node (node (lf 1597575) (lf 97318524510351) (lf 4353854987594686316566) (lf 8657969217)) (node (lf 1187857) (lf 4353710855362368127014) (lf 4722803383716721328160) (lf 95667980976156)) (node (lf 972861642219094152) (lf 864795044787683484) (lf 7584194637) (lf 15435874358)) (node (lf 1482925) (lf 50033081294923) (lf 7986896983) (lf 14362165334))) (node (node (lf 13355835527) (lf 62125695688721) (lf 53332287234073) (lf 3342661)) (node (lf 936845489248239752) (lf 136901614280857) (lf 860261) (lf 11678277678)) (node (lf 837755303000948874) (lf 106115557171377) (lf 7449731119) (lf 131953878499386)) (node (lf 1384489) (lf 4058707078566841499662) (lf 136905574121656) (lf 133055940280416))) (node (node (lf 5033385995) (lf 132503030800529) (lf 123709622395033) (lf 102264245534736)) (node (lf 99516339626131) (lf 4501284809600976371738) (lf 131407143526599) (lf 868387)) (node (lf 10403111055) (lf 1646787) (lf 1085497268139327664) (lf 1597518)) (node (lf 58827831894059) (lf 1008921229187940496) (lf 8657936477) (lf 16643981418))) (node (node (lf 112710479126669) (lf 1089973376486105250) (lf 6241820701) (lf 95667712540696)) (node (lf 14429642899) (lf 4362575931) (lf 136905372803273) (lf 15369355310)) (node (lf 53330676293649) (lf 127008023060679) (lf 1126033512673722546) (lf 16644595832)) (node (lf 15906218155) (lf 1089987672217763986) (lf 974943) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 96218744414351) (lf 118761685926086) (lf 3326211)) (node (lf 2951695242168969052168) (lf 1515577) (lf 15101296856) (lf 13087506460)) (node (lf 972878684850651272) (lf 4362592315) (lf 131957302001836) (lf 16643981366)) (node (lf 1368103) (lf 13624688778) (lf 7986667575) (lf 15033172058))) (node (node (lf 7305658333200028598407) (lf 132503030849709) (lf 136903762043093) (lf 3162467)) (node (lf 10134659219) (lf 136901614182553) (lf 1908965) (lf 12483584058)) (node (lf 86322065875085) (lf 12953551024) (lf 131957436235950) (lf 13087801408)) (node (lf 12416524455) (lf 44535523123217) (lf 1007731) (lf 1876074))) (node (node (lf 11476787339) (lf 8855234388183685070992) (lf 9150562459341049888920) (lf 9664315408)) (node (lf 954862087250813074) (lf 138001394393259) (lf 1044962122311188646) (lf 16241680498)) (node (lf 1261710) (lf 1745097) (lf 4501537042520552914994) (lf 1597530)) (node (lf 102816082665643) (lf 1728595) (lf 576527829761228860) (lf 102816082665643))) (node (node (lf 918828892453707914) (lf 12416622771) (lf 123160135106716) (lf 13087473688)) (node (lf 3246771085906328846344) (lf 4094124061) (lf 9150666052578913616040) (lf 133052584837166)) (node (lf 811043) (lf 1035937878814244998) (lf 8121131061) (lf 827470)) (node (lf 12684992653) (lf 14832804051) (lf 778303) (lf 12684992653)))) (node (node (node (lf 4764852231) (lf 1071953480082866318) (lf 118761685827734) (lf 3326245)) (node (lf 97316511015049) (lf 66524816023607) (lf 1859683) (lf 123155772080156)) (node (lf 50031738707979) (lf 4228341807) (lf 7584211047) (lf 12482887738)) (node (lf 56628540137479) (lf 14027432077) (lf 4722911483303528562776) (lf 868442))) (node (node (lf 84122371432583) (lf 106114751783057) (lf 123709622509721) (lf 3342709)) (node (lf 12013723795) (lf 1116994424494424216) (lf 65427854876711) (lf 1335374)) (node (lf 121508719730843) (lf 614467) (lf 132507192074417) (lf 123158187999296)) (node (lf 15637815465) (lf 62128917192721) (lf 8255332459) (lf 16242221170))) (node (node (lf 24740957921293) (lf 63225610018867) (lf 4501428942933745811482) (lf 15369109520)) (node (lf 47830433718291) (lf 138001260044443) (lf 66528037642343) (lf 105564793733166)) (node (lf 35736342732825) (lf 1876181) (lf 134706483716275) (lf 15436636262)) (node (lf 783720904639398026) (lf 50033618214931) (lf 1056879) (lf 783720904639398026))) (node (node (lf 43433863553039) (lf 12685090997) (lf 6510338135) (lf 123155503644696)) (node (lf 119307280507029) (lf 106115557187765) (lf 4501501009324950700106) (lf 548918)) (node (lf 1859747) (lf 14564270279) (lf 136905641074869) (lf 16107044942)) (node (lf 1433647) (lf 16443449557) (lf 1056889) (lf 1433647))))) (node (node (node (node (lf 1138823) (lf 4058562945784431820814) (lf 4353854988144777773126) (lf 8658034785)) (node (lf 11745222795) (lf 9002857885867424759956) (lf 1843297) (lf 133051108442136)) (node (lf 119309428007061) (lf 106115557138589) (lf 7584194667) (lf 15033172022)) (node (lf 1417385) (lf 15638143177) (lf 8121147479) (lf 14362124374))) (node (node (lf 13355786375) (lf 35737416622121) (lf 66526426882073) (lf 3195205)) (node (lf 936828446616682632) (lf 66524279021593) (lf 8929260084949279064226) (lf 133051376877596)) (node (lf 102814874558603) (lf 4722659250934311747616) (lf 7449960495) (lf 15369453626)) (node (lf 783718705347707014) (lf 44535523139599) (lf 136905641107641) (lf 126458870415456))) (node (node (lf 900812294652559497) (lf 132503030833297) (lf 123709622493337) (lf 10939924496)) (node (lf 15944596496403) (lf 4501284810151336230954) (lf 131407277777123) (lf 15033720928)) (node (lf 990895282651873428) (lf 1728707) (lf 1085498367919587504) (lf 133053792796736)) (node (lf 32438747504683) (lf 123709085524113) (lf 8255135803) (lf 136354877866086))) (node (node (lf 95118293049483) (lf 133603213615283) (lf 51133398294557) (lf 136349106503696)) (node (lf 10268893319) (lf 1126002723126591642) (lf 132506789404841) (lf 11677679662)) (node (lf 35736342700049) (lf 47834057990151) (lf 1126034063570518194) (lf 16241279043)) (node (lf 11879686315) (lf 133605092909203) (lf 1007711) (lf 11879686315)))) (node (node (node (lf 1204363) (lf 131403519221931) (lf 119311441748167) (lf 8657838145)) (node (lf 9346855575561) (lf 4353710855362368126998) (lf 4722803383716452892704) (lf 10469425180)) (node (lf 972878684850667668) (lf 864795044787617948) (lf 7584194605) (lf 868406)) (node (lf 1876141) (lf 58829979623499) (lf 7986896951) (lf 131955757547606))) (node (node (lf 11208417415) (lf 62126769446929) (lf 66526963769369) (lf 3211591)) (node (lf 1204243) (lf 106115288604825) (lf 893029) (lf 442403)) (node (lf 1286173) (lf 106115490054320) (lf 16175194343) (lf 133053390143546)) (node (lf 3825606697) (lf 4058707078566841466894) (lf 136905573990584) (lf 136354475212896))) (node (node (lf 9597722763) (lf 132504104607889) (lf 136904298930329) (lf 105562780467216)) (node (lf 99516339658901) (lf 103916399648923) (lf 127008828350631) (lf 1335402)) (node (lf 10335993998) (lf 1679555) (lf 1990771) (lf 14362001475)) (node (lf 58827026554891) (lf 1080978823225868432) (lf 576527830298230876) (lf 133057014022256))) (node (node (lf 112711552868493) (lf 1089970077883973778) (lf 123709890928797) (lf 10200989720)) (node (lf 14429642887) (lf 4094124085) (lf 136905372803241) (lf 126455514972206)) (node (lf 319523) (lf 118210990497927) (lf 2007157) (lf 14362001486)) (node (lf 12685025453) (lf 1744981) (lf 974911) (lf 12685025453)))) (node (node (node (lf 1597587) (lf 131403384971407) (lf 972895731106496662) (lf 3350935)) (node (lf 2951695242168969035784) (lf 31339772813337) (lf 15101296848) (lf 10469621788)) (node (lf 1269787) (lf 4362592311) (lf 130307430383788) (lf 105565599039546)) (node (lf 30239724216359) (lf 1679437) (lf 2039929) (lf 827482))) (node (node (lf 13745036271623) (lf 106114751783081) (lf 119311441764505) (lf 3309923)) (node (lf 10403094675) (lf 864792845361676440) (lf 1941733) (lf 12886237248)) (node (lf 103914386186389) (lf 12953518256) (lf 1974385) (lf 12885540928)) (node (lf 15637749927) (lf 62128917192783) (lf 1007723) (lf 16107044965))) (node (node (lf 13624270987) (lf 8855301943827363070096) (lf 9150593986187708924056) (lf 117657408552976)) (node (lf 954862087519248530) (lf 102816351084699) (lf 1071984270166769830) (lf 16644333688)) (node (lf 1228942) (lf 1876169) (lf 138005152948451) (lf 15033983072)) (node (lf 96218878664843) (lf 50033618231379) (lf 549502933462122556) (lf 96218878664843))) (node (node (lf 1171471) (lf 12685058227) (lf 123160135041180) (lf 10201186328)) (node (lf 3246879176145877778452) (lf 4362575925) (lf 61030211084387) (lf 136351119769646)) (node (lf 1368227) (lf 1646665) (lf 112434528969722038816768052) (lf 1876046)) (node (lf 15906349229) (lf 16443416787) (lf 4722915986902753198142) (lf 15906349229)))) (node (node (node (lf 4764917767) (lf 1071953480082833550) (lf 118211594469526) (lf 3162407)) (node (lf 114908697059465) (lf 31339772715033) (lf 63229100089443) (lf 15369207836)) (node (lf 10537361555) (lf 4228309039) (lf 7584211023) (lf 117660227125306)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 4722911483303528562744) (lf 16107044954))) (node (node (lf 92919001325703) (lf 132504104607919) (lf 136903762043081) (lf 3187075)) (node (lf 14161207443) (lf 1116998273120665752) (lf 4353927054535982596166) (lf 14362001443)) (node (lf 121508719730837) (lf 680003) (lf 132507191877809) (lf 15369502784)) (node (lf 12416524425) (lf 132506252353741) (lf 8255332443) (lf 16644874360))) (node (node (lf 42333143965709) (lf 32439284424723) (lf 4501428942383386017818) (lf 126453501706256)) (node (lf 30238247673863) (lf 846779546229620890) (lf 66528037642313) (lf 11677491246)) (node (lf 53328528777241) (lf 1026937276964864194) (lf 134706483585203) (lf 868419)) (node (lf 837764100167843978) (lf 63228026183699) (lf 1056863) (lf 837764100167843978))) (node (node (lf 9731956875) (lf 12416622741) (lf 6510338127) (lf 15369175064)) (node (lf 101715094462601) (lf 106115557187757) (lf 4501501009324950700074) (lf 1597494)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 1103514964915290292) (lf 16241279054)) (node (lf 26941189349415) (lf 14564368533) (lf 1056881) (lf 26941189349415))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f56116822f0db9 0x1f54324822b0c9d 0x147c23f83aa8fab 0xe041af47d7876e) (w 0x1f6e1b084148fb3 0x1f763e185210ddd 0x1f7428e852b0de5 0x1f7e114832a8fbb)) (q (w 0xcaa3f0c19b0989 0x1f9614d87e3845e 0x16723f3c44106bd 0x1b622cec4dd0b0a) (w 0x17da3f4c319062e 0xa7414647eb8a3a 0x6dc27a47ed862e 0x1fc60cd82028fdf))) (q (q (w 0x1a923f9c22b0655 0x55a3fac79f08ca 0x5a424747f781ce 0xc7436e47f9877a) (w 0x1ff6075841c8ff7 0x1ffe2e185c50e41 0x200618a83170df1 0x200e28d85230f85)) (q (w 0x201637b85870dc9 0x201e2c385950e29 0x201c3c985890e05 0x16142c4870c9013) (w 0x1c542c987c69017 0x734102480b9016 0xc6418a86da901b 0x2046211848e901f)))) (q (q (q (w 0x204e0bd82690031 0x160240ac2ed0649 0xe0420e48178502 0x13742d1481986f6) (w 0x20762c285fd1037 0xc9a40fc27504d5 0xaa40c9482185da 0x209622684989047)) (q (w 0x54a413c0e902ad 0x20ae372882981d2 0x20b60a980e90e05 0x20be0a980e90edd) (w 0x20c63a886c10031 0x1ac4419c0870031 0xca241ac6d90dfe 0xf1424c4837862a))) (q (q (w 0x1d5436280189073 0x1cd435b80188d8b 0x1b1c3ab80188d6f 0x1c6c35a80188d8f) (w 0x20f608f81211077 0xccc19b81ef0621 0xd2c30b862c907f 0x7cc19a462d8c3a)) (q (w 0x208e15788229083 0x1e0a3f3c4370fcd 0xa42421c483090a 0x1b2400c4845852a) (w 0x1c02423c35f0d93 0x1bea424c7810b12 0x62425c7390b2a 0x872426c6ff0d62))))) (q (q (q (q (w 0x8c419a484f83ae 0x1c0c14e879290a3 0x108c38a48538e72 0x16ba42ac7070e06) (w 0xa743d748578886 0x64a42cc7070e7a 0x1b0437282fd046e 0x216e0f7871f0f12)) (q (w 0x1c2c35882ff1045 0x8c436d485d8df2 0x1c9c37c8823063e 0x16d42e946b58d6a) (w 0x1e2436081929047 0x217e312834a8d83 0x218621e844f1011 0x185e0bf86170c39))) (q (q (w 0x1b7430ec08702a9 0x1bec35b831f0256 0x38c0a948638e2e 0x218c433c12910cb) (w 0x12e42b348638e2e 0x219c00c48698966 0x1ac637c86ff0d62 0x1b12435c0870dc5)) (q (w 0x562436c12b0252 0x107a437c12b010e 0x1b72438c343068e 0xc5c3804873863e) (w 0xc5c42648758e6e 0x21de09581290d6e 0x21e609581290031 0x21ee39e83170e0d)))) (q (q (q (w 0x21f637d85890e91 0x21fe38385890f5d 0x17ea440c23f0661 0x3b441948838a32) (w 0x1232419c15302aa 0x17f43a4488588fa 0xf6c22d48878c06 0x1f4411f86f69113)) (q (w 0x1e2a445c5ff0bfa 0x1eba446c78f09c6 0x1d22447c6010bfa 0x1eba448c73d0c0e) (w 0x2246448860f0c12 0x1a12449c2450669 0x4fc06b48958bfe 0x1e7244bc2830806))) (q (q (w 0x1ffe3ff872b0b8e 0x1e6a44bc0b5112d 0x1d1a44cc7c507b6 0x226e2e4873b07b6) (w 0x1cda44ec2f90d45 0x136244fc6dd0a5a 0x62450c3430692 0x35a356c6ad0dc2)) (q (w 0x228e05b84030272 0x1af63a686bd0031 0x229625984b90ac9 0x1062453c5110a89) (w 0x22ae21b88a987ca 0x15242a3838309e5 0x148c28e87c8915b 0x12d425c85ac915f)))))) (q (q (q (q (q (w 0xe041c3854a9163 0x1f2429386f29167 0x148428d86f0916b 0x108c37b48b5916a) (w 0x149c3d448b78dca 0x1e5245dc6e91173 0x168245ec69d08d2 0xbe419348bf8ae2)) (q (w 0x230e0e682ca9183 0x62415d48c585ea 0x63415e42bb857e 0x109c2d042bf830e) (w 0x232613082c8918f 0x145a465c50709fd 0x23362a585470732 0x152c2a3839b0a2d))) (q (q (w 0xae2467c18b0382 0x4b2468c187031a 0xd1c20b48d38012 0x66c3cd48d58686) (w 0x141c2e748d78e0a 0x236e130855291b3 0xc4246ec11f02a5 0x12dc28b48df84fa)) (q (w 0x206e2ef881a91c3 0x238e13a827d05c5 0x822472c2f50ba9 0x17d42f888e7839a) (w 0x1dcc241879491d3 0x23b631f861091d7 0x23be0bf80050c32 0x167a0e4c1c9039e)))) (q (q (q (w 0x27408548f189b6 0x23d61ff80d691e7 0x1d0a47bc3890085 0x208a47cc7cd053a) (w 0x184400248fb85ea 0x179c46146118c26 0x141c2ea46138bea 0x23fe2b785d091fb)) (q (w 0x24062fa85e70595 0x77a481c2a10521 0x88c194490583ce 0x17d42ef8820920f) (w 0x242e12c828e9213 0x1a22486c1950521 0x140a487c29b053a 0x73437b4911893e))) (q (q (w 0x11fc3b849138e62 0xa42475c8eb08f6 0xa842d049158336 0x179c13082cc922f) (w 0x66c10449198bea 0x247617a85d29237 0x56248fc2a10cf5 0x12cc253492181b2)) (q (w 0x66c10344a782fa 0x249614e832a9247 0x1db2493c2610519 0x812494c735053a) (w 0x984147492b845a 0x23a60cd88e8925b 0x872497c1cd1231 0x872498c1e903de))))) (q (q (q (q (w 0x92405249338366 0x24de1748328926b 0x168a49cc0e1051d 0xe24056493b89b6) (w 0x17d42ef87e2927b 0x1bcc11486628fc7 0x25060fe822b127f 0x206a49fc7d5127d)) (q (w 0x73410149438bda 0x251e1508748928b 0x1a4a4a4c4830e75 0x10cc24a494b85ea) (w 0xbc019841e929b 0x10641fd835e929f 0x13ca4a8c3991032 0x254e2a28549037a))) (q (q (w 0xd7a4aac3fd0929 0x240a4abc4330872 0xd7a4acc5f50bda 0x15c42a8495b8896) (w 0x23a603e88e892bb 0x15fa4afc3f506bd 0x25862d585b10502 0x258e2f685df0b41)) (q (w 0x54a4b2c0c302a5 0x1f410249678182 0x25264a4873692d3 0xb9a260c19b0981) (w 0x127c3a1496b84b2 0xa54147496d8e82 0x25c62b785aa92df 0x13c24acc19b12b1)))) (q (q (q (w 0x13c62d585af0382 0x20324b9c1bd0b61 0x21024bac5f50be2 0x19ac00c484183ee) (w 0x120c35e466b8cea 0x25e607689778d8a 0x25ee3bb84830f31 0x1f4116880d0f39)) (q (w 0x120c4bec5f50be2 0x14cc40d879a92ff 0xa844bfc97f0dce 0x19ec39086590f46) (w 0x17b4241879f0e0a 0x14cc40d87789303 0x168240dc7810bda 0x177c13585690ade))) (q (q (w 0xcd24c1c5f90bda 0x9544c2c33704fa 0x1e024c3c189031a 0x24b43bf49839306) (w 0xa8440d89871306 0x1c0433b87810efa 0x17b443c89810e3a 0x206e00980110bea)) (q (w 0x7344c189190efd 0x2466380871d0232 0x24644c1c90b05cd 0x1e0434b82a10ef6) (w 0x1dc443587010cee 0x442fc85f50bda 0x17b44c1486b80aa 0xa844c085f90bea))))))) (q (q (q (q (q (q (w 0x120c382867b0f46 0x261c06a814510d6 0xe740aa883300aa 0x12441e083bf1036) (w 0x4407680e901b2 0x25ec1af843b0842 0x10e44bc80130866 0x120c2f6897e9037)) (q (w 0x92402280a690d7 0x1e6a48cc07f0152 0x14bc373879d11d2 0x120c435879f0a62) (w 0x14476862490d7 0xec01b86258696 0x3dc07c80c9018e 0x55402a898291d3))) (q (q (w 0x1964435872110da 0x1c1433d87a30542 0x17e42fa85ed0906 0x23a60ad88e890d7) (w 0x19543c086970542 0x1d2c3ba87010cee 0xe8448c886b0d76 0xe5c40d849708e2)) (q (w 0x10ec219843906be 0x4c07480d90842 0x1aee4bc897b0092 0x1b8c3bf892f0e39) (w 0x1c823bac7010ef6 0x1e7437387a1125e 0x21e43ba84830e0a 0x159403f8155022e)))) (q (q (q (w 0x14bc2668401079e 0xe641ba835f0a66 0x126424a841506f6 0x4c00885f90d76) (w 0xcca35dc97912f6 0x1dd640f826b04ee 0x23ba40dc5330949 0x1b9a12fc25b04be)) (q (w 0x1dd42b3881b12fa 0x21ae24185f90e42 0x64a476c2850b01 0xccc15f82810372) (w 0x21ac497c8ed066a 0xc240a1486b8b2e 0x3540c9812100ce 0x16c42bd82b108f2))) (q (q (w 0x1e8a033c0110b56 0x159a4bec7810906 0x95413a897f9036 0xccc0dc82bf057a) (w 0x25fa4c0c5f9066a 0x25fe2fc898704ee 0x206c43c87750acd 0x11e2419c5f91066)) (q (w 0x45c16548798602 0x7344ba807702aa 0x1b8c116871d0ef6 0x17d42f386550efa) (w 0x1964435879e92eb 0x20cc43c89750906 0x25f4497898105d2 0xf1c1c183c500ce))))) (q (q (q (q (w 0xfd41cc83ed06be 0x1aec2088499092a 0x25e4008801312f6 0x1252033c0e901da) (w 0x20ce20c86bb87ea 0x21ae438895706be 0x30c0c0c1810031 0xcd420f827d057a)) (q (w 0x14cc1098375066e 0xf0424a808b087a 0x20644bd886b0732 0x23ea4bac05310e2) (w 0x1c8434d88fb8ae2 0x1c724bcc5df0f42 0x120c3bf869711f6 0x304497856912f2))) (q (q (w 0x25dc00a80c30252 0x25ec4be886b08e2 0x118402985f90bbe 0x10e421e849707f6) (w 0x55c0a989750932 0x30c4bb486b80ce 0x14c435843b0832 0x19e033815702a6)) (q (w 0xcd419981b90579 0x23ee1e2835e90d7 0x25d62d584b912c1 0x52a4bcc07f02a9) (w 0x120c38049838612 0x184c3ce49898e0a 0x1dea4c5c6e70e42 0x120c371871d0c26)))) (q (q (q (w 0x120c33d46139316 0x48c309498b8cee 0x722309c2e9022e 0x73c2ba88e901b6) (w 0x1a6c28382050ba2 0x19643cf822d0f3a 0x1d4c3cb86c30dce 0x17d42f885e70bbe)) (q (w 0x23f43bd40db8542 0x1df434b84690f2f 0x64c0d680db0906 0x2624309812d05fe) (w 0xefc4c3886b05d2 0x1c2f385df092e 0x108403b81530036 0x255c1cb843b12fa))) (q (q (w 0x224040898b12f6 0x10f4004800b001a 0x3bc0ab802d083a 0x1e5c3be461380ce) (w 0x26362f385df0f2f 0x6b44c6848301b5 0x260417482ff0326 0x262c4be897b130e)) (q (w 0xb3c133886a81b7 0x14bc25285671303 0x25ec2fc892f01b6 0x11c4096898908c2) (w 0xfb44ab83970c26 0xfcc21d843d12f6 0xb420f841d0842 0x54c03b80890102)))))) (q (q (q (q (q (w 0x3400d80ef02ae 0x19c00380090016 0x12641cc849480cf 0xd4c1ac845501b7) (w 0x1dc4240876e8c27 0x19e03388439086 0x24be0aa80bb02ad 0x17b44c6c5df0b45)) (q (w 0x18b6316817e931f 0x264619b81ef0665 0x174a461c8c30f19 0xe0424a49938ade) (w 0x6f412a4995892e 0x265e19b85ad1322 0x266637184850dc9 0x1a624cdc3830931))) (q (q (w 0x1b8a4cec7830232 0x17524cfc6550452 0x12cc25249a188d2 0x268e1be8372894b) (w 0x11d623a835908ed 0x159223bc7e70ff9 0x7042d747fd8802 0xf0424b49a58b56)) (q (w 0x26a62c185f6934f 0x26ae23d86010bed 0x26b601c82a701f1 0x1892444c5c71111) (w 0x135a4d7c38d0726 0x10624d8c38306f6 0x180c46049b38876 0x26d630483269183)))) (q (q (q (w 0x17da28bc39f0a2d 0xedc1d649b78c1a 0x141c27e49b98a3e 0x152a4ddc5b70a36) (w 0xf5c31249bd89c6 0x111c1af462587ba 0x11144ad49bf889a 0x23ee1df88fa92b7)) (q (w 0x152c2a281f30a2d 0x270e1c885029383 0x22cc2a3851106bd 0x9ec14282e0938b) (w 0x137421785a2938f 0x272e2e485fa9393 0x2b405480210089 0x16e4231845c939b))) (q (q (w 0x24ce4998220939f 0x17da4e8c1bf0085 0x16e437349d38b0a 0x275e070840a93ab) (w 0xeb24ecc07f029d 0xecc1d549db8772 0x277e217848a93bb 0x123a4f0c4630915)) (q (w 0xd9420549e38772 0x279e235848a93cb 0x17da4f4c3010665 0x167437949eb8b76) (w 0x27b607f80a48b3b 0x12324f7c16b064d 0x15042d549f18766 0x27ce23184888a83))))) (q (q (q (q (w 0x12524fac5b90bed 0x27e61fe89f78802 0x1bba4fdc5910bed 0xd941d5459d8b3a) (w 0xbd408c82c893fb 0x11bc500c68d13ff 0x105401884189407 0x281e0b5848a940b)) (q (w 0x245a504c2950b3d 0xa5419b4a0b884e 0x283e0e08336941b 0x1172508c2ed0ba9) (w 0xdd420a4a1388d2 0x10ec2784a15940a 0x286621d8492942f 0x101a50dc3b70911))) (q (q (w 0x11ec22c4a1d86ca 0x28861f986ba943f 0xdca511c5950db1 0x289626884d30066) (w 0x1fbe26887ef09b1 0x16aa513c4e30b55 0x118c50f4a2987ee 0x28ae08b845a943f)) (q (w 0x11724f9c47b13e5 0xecc24b4a2d822e 0x18ae315834a945f 0x1602518c4630dcd) (w 0x28ce2b2856d04f6 0x123251ac43b1429 0x181c2444a3788c6 0x28ee210848a9473)))) (q (q (q (w 0x117225fc365097d 0x28fe2e38a3d8232 0x2852520c31b0db5 0xfec24c4a438866) (w 0xc041714a45892e 0x7041984a478246 0x292e27185449493 0x55a526c5ff0bed)) (q (w 0x2592527c15300a6 0x45c1734a51817e 0x29561b083ae94a7 0x17da52bc29b0655) (w 0xd242534a598a32 0x12960be84a4894f 0x6aa0d3c177034d 0xd1c1f541ab82ee))) (q (q (w 0x15fe25c857e87d7 0xdca254c17d0951 0x5ec13743738686 0xfb61a383ec84df) (w 0x7720efc17903bd 0xd1c1f441dd82f2 0x6a60bb81a887d3 0x9b21bac34306e9)) (q (w 0x5ec135426d82f6 0x205e25c881684d7 0x7822c0c4b90b01 0xd141ca41e182f2) (w 0xe5625a84f4868b 0x145227ac4b70a25 0x12d42794513896e 0x14560bd881e89e7)))))))) (q (q (q (q (q (q (q (w 0x24fa40fc88b110d 0x5e4482488b8642 0x206e0be881a920b 0x23b249fc3431345) (w 0xcec1b548ed8802 0x15de258857686d7 0x74a1f0c33f07c1 0x5bc0cf41d382e2)) (q (w 0x128e0ba84a2833f 0x22aa250c1750941 0x11ec4e748ab81ca 0x1fe630587f89347) (w 0x1dd24e7c3151029 0x21c44a8477582f6 0x23162dd88c492a3 0xa4a4d5c5b91355))) (q (q (w 0x5c40e44a5b8636 0x26be19e89ae8393 0x122a52ec5b908b1 0x11ec4f04a5f8c1e) (w 0x189619f862493c3 0x2722530c60b0911 0x10944eb49c98c0e 0x298e2ca85f693af)) (q (w 0x124bfc18512fd 0x18640bf40058c2a 0x5fe30d817e8c2b 0xd2a30cc6270695) (w 0x18fc31a434b8c52 0x187e31f861e8c37 0xd2a30cc6410c31 0x18cc315434b8c76)))) (q (q (q (w 0x188631186208c4f 0x62002c6230009 0x61400c417782ee 0x5f60be8018830b) (w 0x620bcc1790031 0x60c00c417b82f6 0x188e36580188307 0x62314c6d50031)) (q (w 0x1a2c00c462b8da6 0x18d636b80188c67 0x6231dc6cf0031 0x2c0c940198c8e) (w 0x4600881928017 0x64a00ac0150325 0xd0425141938d72 0x12861a084a08947))) (q (q (w 0x1282251c4ab0945 0x1d6436444a18956 0x19061a484a48c7f 0x206a254c4b30951) (w 0x12e447646478966 0x5f61a4817c8d17 0x188a0c9c7590325 0x1da431446238eba)) (q (w 0x18ae3b2862a8c53 0x18d2319c6950c65 0x1d8431d46358eda 0x6632980188c77) (w 0x1fb235cc603139d 0xc7446246c98b12 0x1b3e23f89b88d97 0x2222369c60113c1))))) (q (q (q (q (w 0x16144e446d58902 0x1fb62ca89d68daf 0x27f240dc28512fd 0x17da444c5230722) (w 0x1bc4462c5c30a46 0x25fe1f9849491db 0x1b8a4dcc8fd0de1 0xc6c36c49c99112)) (q (w 0x27224ebc6db139f 0x275c2fb49c98766 0x1b9c2e1852313c3 0x1b942c889990de2) (w 0x170c50149fd8dde 0x273c12c86f1092a 0x1bb41af89fd0866 0x172436d856b0dce))) (q (q (w 0x273e37084a50aca 0x2f420c89390dc9 0xa5436c85150cda 0x1b7422285af0566) (w 0x17842fe86030dee 0x172412c89cf0bb6 0xd7c25285650ad6 0xd7c4fc86e10dda)) (q (w 0xd7c51086e10dda 0xdd24e7c6e10dda 0x17244eb49f9805a 0x1294501c56513fb) (w 0x26040964a218dc2 0x14d41df849708e2 0x1fa452781530dba 0x104421e85670bf6)))) (q (q (q (w 0x129452883eb01b6 0x28844fe83590dc2 0x2c0bd4981939e 0x29441f54a218022) (w 0x36c4c0843b1406 0x273c1ac86e1094a 0x23b62c288ec9303 0x23b4528c4830dc5)) (q (w 0x23b637789810dce 0x17da532ca510dcd 0x4643464a678b86 0x29a6230847108b6) (w 0x2802476c8ed0ded 0x13c41df849308e2 0x16444624a018dda 0x280421d86e51332))) (q (q (w 0x15ac2e482590db6 0x1b8425286ef0aca 0x1bc437385c3139e 0x1162462c8ed1302) (w 0x280637189818722 0x1b62535c0db139d 0x19b42c8840901c2 0x10ec22786e51332)) (q (w 0xf54535842114db 0x231637788ed118a 0xc42476c39f0a91 0x16a4122833304ee) (w 0xe7c23889c10a92 0xefc06d8497077e 0x180c37986f70dba 0x17e42e485ff0bfa)))))) (q (q (q (q (q (w 0x29be37685650ad6 0x1bcc1df8a69092d 0x159c2e486db0bfe 0x29ac21d83eb018a) (w 0x29bc1ea85fd0dee 0x1b8425288c50bbe 0x1b9c2e189cf06b2 0x247434648c58de2)) (q (w 0x14d248ec46108e2 0x17ec24b8a6f877e 0x29ce1df859c94e3 0x1b8425286ed1465) (w 0x167253ac9cf06b2 0x125c53986ed1382 0x16040c484f314e6 0x29ac2108a750bf2))) (q (q (w 0x15bc4e783590dee 0xa4078459d918a 0xb3c539c15502a6 0x2644199831104d2) (w 0x113c2d386dd08e2 0x36c3f48a710876 0x22243724a718af6 0xecc3718a150906)) (q (w 0x26644fd4a758926 0x29c4535843b0dca 0x148c37084a50ada 0x1b9c2e189cf0dde) (w 0x27ee462859d0de2 0x1bbc370891d14e9 0x1bc437385c3139e 0x172436d88c50ade)))) (q (q (q (w 0x16444f0491d93f6 0x247421d86e51332 0x148c2ce89fb0b92 0x1bc437385c30dde) (w 0x63402c81dc8b3b 0x1a2c2c082e305c2 0x77248ec49713ae 0x278617382e303d2)) (q (w 0x275c4fdc00f0186 0x29ac48e843b07d6 0x273c1ac85fb14de 0x23142ce855f0ab2) (w 0x29be2c985f6923b 0xb0c2804a718db2 0x20de17688368587 0x1bdc2c28a5114cd))) (q (q (w 0x1bc437386ef0a46 0x29ac2108a6d123a 0x1676377859d07aa 0x288248ec5fd0ded) (w 0x169c2a689910496 0x1b841cf80db0b4a 0x9a424b83bf0dda 0x1b8425285c90ada)) (q (w 0x29ae4e783bf0af6 0xb2c22e84f90bad 0x1a3408c82f50b86 0x15bc378846108e2) (w 0x125c36d85e10bbe 0x1bcc36e83bf14d6 0x273c48e85ff0c06 0xe44230845889f3))))) (q (q (q (q (w 0x27ec1f586e31432 0x1bc437385c306b2 0x29a22ebc3bf07aa 0xf5437886e70b86) (w 0xefc2eb86db092e 0x157c48e85ff0de6 0x16742ef84f90ab2 0x13e637389cf118a)) (q (w 0x157e1df85ff0de5 0x16761808123028d 0x15b22ebc3f50ff9 0x5523fec56707ee) (w 0x247603b88c5822e 0xe444dd49cf88ba 0x14bc37186f313f7 0x14945334a698bf6))) (q (q (w 0x29ae29785fa94cf 0x17ea536c5250bed 0x1bc253ac415099a 0x175c24e86e714d2) (w 0x1bcc4dd86f094d3 0x13e42fd852f14ef 0x29e637886e70722 0x29e253dc8050bed)) (q (w 0x7cc4704a79893a 0xc9a53ec5450a96 0x29e43714a7f854a 0x29e44aa856494f3) (w 0x1b84376835f14d2 0xd7c534897f09f2 0x255627c86e10dda 0x26ea4bfc12305c5)))) (q (q (q (w 0x28f43464a69893a 0xe4436d846108de 0x268617a89a0947b 0x289a53cc3610fdd) (w 0x13c0a24a818af2 0xcd2541c12102aa 0x27f42fb4a858612 0x1254219895b100a)) (q (w 0x1bc43718525147a 0x16cc37086ed06be 0x29444aa86e70b92 0x12743f748058dce) (w 0xecc1d584fd06c2 0x255606d88048fdf 0x28ca4fec0bf07d5 0x15bc5014a3d94d2))) (q (q (w 0x141c4dd85cf093a 0xe442e1845907aa 0x294606283ea9407 0x28f2543c4611405) (w 0xd64376845907aa 0x1bca51ec43b0b86 0x2a1e37886e3150e 0xfac519849d14ed)) (q (w 0xd64376845510ce 0x12742b64a77900a 0x1bc450186f29513 0x275a501c6e308d2) (w 0xa0c06a4a7794ee 0x54c0a28149016a 0x2a2c09189d69517 0x2a32547c44f151b))))))) (q (q (q (q (q (q (w 0xe745478a77087a 0x2a1c501868d092e 0xd6437886e30722 0x269a501c955100a) (w 0x298c36c4a7788e2 0x2a3602a81dc950f 0x55417182e705fe 0x1bc42e18a86951f)) (q (w 0x28f450188b50dca 0x1bc41c886f308d2 0x29ea51ec80512aa 0x280c37888b50b86) (w 0xac447f89969407 0x52c17483090016 0x20da4cbc98701aa 0x265c36e87d502ce))) (q (q (w 0x48408f86db0d5a 0x113c3368a8b0246 0x265e32486f30dda 0x3bc0ab80770759) (w 0x2a2c090811f0d5a 0xe744cb8a03087a 0x11c45178a77092e 0x20141ac8a3d0d1a)) (q (w 0x141c45a89550b86 0x1b8c37883910de6 0x265e08b814892ab 0x1ab2501ca6b09f1) (w 0x28be00880150016 0x255251ec3630c49 0x45c49049559406 0xd8c312845f0812)))) (q (q (q (w 0xeac03b801d00f2 0x22d43718391075a 0xecc1e083bf0c92 0x170c1cb86ab0dd6) (w 0x17da501c4210de2 0xf545444a7b8b12 0x45c22f4a8784b2 0x11741c886e29513)) (q (w 0x1a3408c84610b86 0x1b6c378880508e2 0x1fba548c9550b92 0x22d437185070722) (w 0x13e437683bf0de6 0x17e437885c3100a 0x1fbe548849712aa 0x10ec3728a231405))) (q (q (w 0x280e40287ef01b6 0x2682548c4e31381 0x1a3454886f30a0e 0x170c376849708e2) (w 0x241c2a54a938de2 0x280c549490789c6 0x17e42e486db0fde 0x1b9c40284f912aa)) (q (w 0x111454047ef94ca 0x17f437986f7100b 0x1b84376835f0bfe 0x1bda4aac4f90fde) (w 0x1bcc2fe852f1522 0x157c27c86ed0bfe 0x157c24b87ef12aa 0x26ba2afc7ef12aa))))) (q (q (q (q (w 0x236437843df87be 0x280e14a83328fdf 0x12fa52ec39114b9 0xac45174a93893e) (w 0x283254ac6ed0556 0x141c3784a0d8446 0xf6c2df8a00952f 0x157c37a84610dca)) (q (w 0x2772500c6e70de2 0x1bc424c85250722 0x280420a86e306c2 0xd7c37383f507f6) (w 0x277653286e10dda 0x12fa500c11908b5 0x277424a44bf8a46 0x2a6e28f85f69533))) (q (q (w 0x1fba54eca250ddd 0x2a7e2df857108d2 0x1b6c22f82c50aa9 0x15c454f868d0b3a) (w 0x160c37186f10722 0xd7c1ff86f30b7e 0x1bd41ed86e10dda 0x10cc37289dd0abe)) (q (w 0xb1637086ed06be 0x168254fc02b02ed 0xa94550c5710b06 0x19b421082c50dba) (w 0x1b84376835f088e 0x17ea162c55f0dea 0x1bd42df858314b2 0x2a6437b82c50abe)))) (q (q (q (w 0x29661b189ae858b 0x15bc2a84aa386ce 0x1bc44e486ee954b 0x1b9424b85fb0a5e) (w 0x1bb41af8a990866 0xb1616289dd0dc2 0x28724e4ca6b1429 0x2040ab4a1d87b6)) (q (w 0x2aa62de85f6954f 0x1742162c2c50dcd 0x6f45074aab8a0e 0x12542198998955b) (w 0x1bb41af82c51333 0xeaa162c9dd0dc2 0x55a557c5250722 0x2a240a94ab181b2))) (q (q (w 0xd8c06c80dd135e 0x1bac203840906ce 0xf6c2d985830d56 0x1bdc1f786e30dca) (w 0xb14223866d0842 0x1bb41af8a990866 0xb162af86f50dc2 0x1436287850d0c59)) (q (w 0xcdc19981ef04a9 0x18b606c81528a1f 0x1744544c2e90665 0xb1616286e69567) (w 0x1b84376899906bd 0xcd2162c2c513ba 0x2776122899985fe 0x1bc255ac543066d)))))) (q (q (q (q (q (w 0x111454c4ab794ce 0x1b84376835f058a 0x28a629d8a28858b 0x125254cc4e31449) (w 0x16fc22c4ab9888a 0x54c07e81449577 0x52405b80d4957b 0xb420f4abf8296)) (q (w 0x2b0e2c486d89583 0x297a517c6ed145d 0x2b0c5364ac582ca 0x2b0e37186f70de2) (w 0x1bc2563ca1b0de5 0x2b0e3738ac30b86 0x29b200ec01d06d5 0x3a420c436b8b7e))) (q (q (w 0x2b261ea845894db 0x3a420e89f902ad 0xeac317801c93f3 0x1052565c619075a) (w 0x2b3622c836107aa 0x2fc1f647d78fae 0xdb4567c41d082a 0x14bc27284d095a3)) (q (w 0xf5422d4ad386da 0xcd256bc11715ab 0xdb42684ad9849e 0x2b76074841c95b7) (w 0xf8256fc2a9145d 0x45c41443e18166 0x15241c1854695c3 0x268c1f0845895c7)))) (q (q (q (w 0xeb400e83aa87c3 0xd2c31883e0803b 0x1b7c37585cf0a12 0x93c2a5434b8722) (w 0xd4c2728a7c87c3 0xc1c00844e58a5e 0x18c61b684148a13 0x134a4d1c2ed0ba5)) (q (w 0x123a572c4d906fe 0xa142c04ae7876e 0x2bae1b8841c95d3 0xb9c172827704dd) (w 0xdbe1b7835e95db 0xb92577c81305cd 0x23ec24b4af1824e 0x2bd61c38a7c95e7))) (q (q (w 0x45257bc4210b45 0x225e1998113112e 0x2b3a4a6c94d15e5 0x2b4257cc35506f6) (w 0xe441d64ad186aa 0x18f630b863c95f7 0xb2257ec46b0919 0x93c19b4aff822e)) (q (w 0x241e4f889069603 0x12324f8c0ef15d5 0xcc0d34b03876e 0x2a42019c4d309a2) (w 0x1dc52a4a918a5e 0x13b41af4b05883a 0x10fc21a835e960f 0x2b6e2748ada9613))))) (q (q (q (q (w 0x2c2e268837d1449 0x1146228844906bd 0x2582586c2b3066d 0x138c5138b0f8802) (w 0xfec1cc87d89623 0xd5427689608fb3 0xbc0da81a69627 0x16c458ac41d09aa)) (q (w 0xb94060826e962f 0xe0c4b04b1985c2 0xa142bf496186aa 0xd541ac82c49637) (w 0x2c762308a2a858b 0x1bc437a836b0dcd 0xdac2c786d886d7 0xf641ef436b8dea))) (q (q (w 0xf7e2718ac687b3 0x54a563c58b1439 0x178c22c4b1f822e 0xf7e1ef86ee9643) (w 0x1b62591cac90ac9 0x118c1ef8b258b26 0x1b721efcac30842 0x192429783e1140e)) (q (w 0xecc1db83b90de6 0x297a1f0c6ef0912 0x2c941f04b2782d6 0x118c56184430cda) (w 0x91c2a64b298842 0xf7c5944b2b8a22 0x2ca6176890687bf 0x1b92596c38109c9)))) (q (q (q (w 0x1ba41ef8a239446 0x2c861ea8b2087bf 0x1f5a597c5350bf5 0x2852598c4630722) (w 0x13b42318b210dc2 0x2b0c59886f309c6 0x2c8637883910bc6 0x28ba598c5e31661)) (q (w 0x29f42a282b50a22 0x12241f083b30cda 0x1bbc29784631586 0x10b4214834a87c3) (w 0xd2e231836b0a9e 0xad4019855b14d9 0x14bc1f0834b0cda 0x15ec20285e30dde))) (q (q (w 0x15bc59886f30b62 0xdac3788b210b56 0xf7c5118b251586 0x7c40a542b58dd2) (w 0xad615a86e68697 0xf7e2bd82670ad1 0xad637382b5156d 0xf862b28a510acd)) (q (w 0x13a4377851f14e1 0x2b0c1b582b50abe 0x15bc3f74a2393aa 0x157c2258a230b56) (w 0x275456182b506d6 0x1fbc41c86f28fdf 0xad41b5855f0896 0x112c24a47ef9586))))))))) (q (q (q (q (q (q (q (q (w 0xad42af84611586 0x22a215ac7ef06d6 0x15f42d7436b81da 0x1fbe1fb835e8afb) (w 0x16aa454c06b0285 0x58c24649d58706 0x208e2b888229447 0x15c424485390b9d)) (q (w 0x294615983328a73 0x114a2bbc63d0aed 0xf9c20c445387e6 0x29c605e85148c7b) (w 0x9aa55bc1b90a95 0xa141994ac384ee 0x2b7e1218ade9643 0x10a592c2590acd))) (q (q (w 0xfcc1f64b31813a 0x2cd60d981a69667 0x9aa59bc4a30a05 0xf6c2044b3987ce) (w 0x2b7e56f866c9677 0x54256ec7e715b9 0x204c1714b3d823e 0x245e2b88916967f)) (q (w 0x1b8a5a0c479092d 0x287437a42b5856a 0x2d16200835e9687 0x1ba25a3c46508b9) (w 0x2b1c3724b498c02 0x1bd437784210876 0x1bdc27684e309f2 0xad42ff86f30bfa)))) (q (q (q (w 0x2d2437186e70932 0x287454e44f9856a 0x15ec37286f50952 0x16b4210844b0876) (w 0x92c54a8a2f0b62 0x1b8427c854b048a 0x2d2437186e70bb6 0x17f437b85ff0de6)) (q (w 0x13e615a86030dba 0x1b9436d81190da9 0xcdc54a8a3505fe 0xfd434686e1066a) (w 0x138c24a846108de 0x180c36e86e70a86 0x1bb437088fb088a 0x255437a85fd0dee))) (q (q (w 0x2d2427c83c5077e 0x1b5615a85ff0de6 0x255622289f70b55 0x1b5415a85fd0dee) (w 0x17fc37984f911f6 0xad45a486ed0dc2 0x157c5a186e489f3 0x176c210844b0876)) (q (w 0x1bbc24c85fd0dee 0xad42ff86f30a5e 0x1bbe1ed8aba8dab 0xad45a486d509f1) (w 0x255236ac6e70dc6 0x1bcc37b88fb0a76 0x1bb437085ff0bfa 0x2d2427c86d5056a))))) (q (q (q (q (w 0xe7c2a242b5856a 0xac42d844f986be 0x25562008b1a8dab 0x275a4fbc5af0666) (w 0x6f40f78a2f05fa 0xad42d483370666 0xe1c5568394943b 0x15fa50eca1d153b)) (q (w 0x2aee2d68aad87fa 0x174258dc2850b59 0x15bc54b85e90bc2 0xad419982e90b5a) (w 0x192250eca1d0de6 0x19b419a82430ff2 0x275c54a82b305fe 0x1ba437982b5143a))) (q (q (w 0xc044eb4a1d8842 0x17525a1c2b5152f 0x141c5a1868d08d6 0xad42f485e10de2) (w 0x1bcc374833305d2 0x1184083814a9687 0xef43fc84890cda 0x28bc12181f10c92)) (q (w 0x17bc2f088be9693 0x22fe15a82950842 0xc6c36d85c9148d 0x17845a482750db2) (w 0xad419a81b90842 0x192245fc8bf0dea 0x122c0b1815f15be 0x6e445f868d08d6)))) (q (q (q (w 0x108415a85e1066a 0x2b7e2f08822917f 0x2a5c346846b1371 0x17a42f088bf05d2) (w 0x1bdc5a186f3056a 0xe5245fc6e9143a 0x14324dcc387037a 0x168a286c5750ae6)) (q (w 0x17bc2f084e1054e 0x12241db86e2854f 0x2a5250ec2b50bc2 0x287254bc9d705fe) (w 0x123250ec6f31462 0x19241de8b4982d2 0x2a5415982430cda 0x35a5a5c2b50bc2))) (q (q (w 0x8420b810d07f2 0x48c09586ad005a 0x3a4415886702ae 0xaa436c831b0db6) (w 0x22dc21784230cda 0x28c45a544178dee 0x287420b8a97066a 0x1ba45a186f3056a)) (q (w 0x2fc0bb4417917e 0x16e438246db805e 0x1c3c29287009057 0x22fe2968700916f) (w 0x213250ec46314bd 0x2d0e0298a31823e 0x1c525a5c7f90cdd 0x3a43374b4d854a)))))) (q (q (q (q (q (w 0x2d4602c8178969f 0x1c5442a842f169d 0x8f410f4855890e 0x28c60908a30969f) (w 0x2d4e212847d091d 0x174a47ec5b711f9 0x9ce17b832704e6 0xbde238846f06bd)) (q (w 0x2b125aac5c914d5 0x89c0bf4ac588ca 0x444264225844a 0x1a3a113c70b002a) (w 0x2cd25abc47105f2 0x89a59ac02b0422 0xfcc2b24b598016 0x20c10f4b5b87fa))) (q (q (w 0x2d76120821c8107 0x8725afc5210db1 0x3b44264b61846a 0xfaa5b1c41f01de) (w 0x24141104b6587e6 0x90410f4905843e 0x2da6091815496cf 0xb824fec3f313f9)) (q (w 0x4a44264b6b84ce 0x1c2c5ac4b6d8256 0x2dbe157833696b3 0xc1c1134b718492) (w 0xaa419942278612 0x2a125bac30716e7 0x9a41714b778486 0x2dee183833296f3)))) (q (q (q (w 0x2df6184830716b1 0x2b40e1838b1399 0x2dfe0db81a88387 0x2e06133857b0acd) (w 0x29861db847f14c1 0x2e0e0ab802d0839 0x2e16170812b03b9 0x92c5ac8275151e)) (q (w 0x27742fc83350666 0x284e1c88a12970f 0x17e454781170e0a 0x1a3c38787010bd2) (w 0x16825c4cb870602 0x15bc5914b8b8bde 0x1c141c884691716 0xb3c0a980bd04de))) (q (q (w 0x92c19b82951712 0xc0417e868f16b2 0x1c0438784a5170e 0x17e437f852f13ba) (w 0x23f438744a58bd2 0x1be42528b238e22 0x7f418c831d0df6 0x2c8a252c7150bea)) (q (w 0x129625286d90a62 0x2d62591c1a10435 0xb825c3c2ff05fa 0x1c025c4c2e50182) (w 0x163459d4b8d876e 0x51c0fa80729677 0x4643654b8f828a 0x2cb454884549723))))) (q (q (q (q (w 0xeec3254b2d87f6 0x2cb40428b938e22 0xecc3868499092e 0xec41d6870306ca) (w 0x149424180ed01c6 0xa438088350722 0x1c3c36c870b00ee 0x2e561c8845c965b)) (q (w 0xabc5ac4b978e02 0x110c33e4b998552 0x13fa42cc29b10b2 0x6541034b9b839a) (w 0x2c3e58785aa973b 0x1072552caa50b55 0x135a5cfc4150db6 0x243426c4ba1921a))) (q (q (w 0x2f4014817a9747 0x2e9e0e68502974b 0x10725d4c29b064d 0x3bc3634bab9666) (w 0x2ebe05e817a975b 0x15b42b2827b04d5 0x88402c890484f7 0xdf61be83749763)) (q (w 0x20da5d9c41f0832 0x5dc1104bb5845e 0x3b43624bb782f2 0x6dc0d34bb981de) (w 0x19ea5ddc4d109b2 0x7343d44bbd82d6 0x2f060778156977f 0x1f8a42cc8590e0d)))) (q (q (q (w 0x17d414847e382ce 0x3b40a94bc38bda 0x19e4076866a978b 0x2f26429832a978f) (w 0x188a5e5c1951361 0x2eac20f4bcd8336 0xa4c0e2896a979f 0x23fc2d7496b8406)) (q (w 0x2f4645887be91ff 0x23ba5e9c22b14ad 0xb1a5eac3410956 0xb41be4bd7839a) (w 0x13621bec41f0832 0x13525ecc02b005a 0xfec20c4b9d973a 0x3c0784bdb87ca))) (q (q (w 0x66c3d34bdd800e 0x2f8627184d297bf 0xc6c12d82ef058d 0x240e070890284b7) (w 0x55a5f1c0b702a5 0x15c43d04be5805e 0x7ee0fd801097cf 0x5525f4cbdd02ad)) (q (w 0x1744774beb8242 0x17fc4f5405b80b6 0x23be369877080bb 0x21ce3f488730df5) (w 0x1c1a4f5c60b15cd 0x48c0a94ae797be 0x1c142ca878297bf 0x17d42f48b4697db))))))) (q (q (q (q (q (q (w 0x440058628968f 0x8c40054bef8f7a 0x7a40ef4bf1846e 0x54433872697e7) (w 0x11740818b1e97eb 0x1a7c43c8469092a 0x17d42f4835b06ba 0x294c22e4bf78602)) (q (w 0x18cc10d84690bf2 0x44510800b02f2 0x5dc0c985f50bd2 0xc045fb80110016) (w 0xabc1548193066a 0x44005883a94a7 0x294c5174bf78e4e 0xc6c5fa8bf7063e))) (q (q (w 0x294e15482af16b2 0x2fe6008800b0d89 0xc6c5fa8a530f32 0x294e15782a916b2) (w 0x20d45fdc31b1075 0x54c0aa80e7010e 0x2240ab4bfd83fa 0x2fec4264bff81ce)) (q (w 0x1c8418d870497f7 0x290618f8a409803 0x290442e831d0db1 0x86429981a89807) (w 0x17a422e4c05843a 0xe443874c078bea 0x464605cc071813 0x2174347870108d2)))) (q (q (q (w 0x301a606c3350612 0x45c3958c0f8722 0x1a4438e815308d2 0x30345fd831b01c6) (w 0x30045ff8c05010e 0xbfc18481e91806 0x18ea608c335055e 0x304e3da8bff0022)) (q (w 0x2c0bc81770435 0x1dda60ac1930022 0x304c60a87990722 0x76c0438c04982f) (w 0xb9c1c8886c9833 0x30640bc817b0d7a 0x304c5ff8c1b8326 0x2fd45fb8c170bf2))) (q (q (w 0x294c18f831b145e 0xabc1548c1116b2 0x21b460d8b4694a7 0xb9c31d8633022e) (w 0x305419a85f90602 0x5e431f817b0d8e 0x2fd65ff8c190326 0x2fd2608c3910d9d)) (q (w 0x11943824bf590ce 0x86c0298a9e9827 0x26645fa4a9f843a 0x266652982af0552) (w 0x2e1c17f831f145d 0xaa44cc833517eb 0x300c19a4999855e 0x21945fe4c039332))))) (q (q (q (q (w 0x2e646068c00982f 0xee45114c0d9332 0x3014042871d0c9a 0x11ac2fa85e10012) (w 0x2fec0298c049447 0x1a4460b8a2317fe 0x288e19a830903d2 0x288c60bc01517ed)) (q (w 0x303418d87270e46 0xaa452989991806 0x8c436c4999855e 0x288e18d831d1732) (w 0x834043817b05bd 0x219c0c98bff02aa 0x18ec60786bc94a7 0x45c436863308d2))) (q (q (w 0x2d1a601c1230256 0x2ffc6014b478722 0xaa4118886714a6 0x288c35a832d055e) (w 0x17241374a539332 0x1b8a601c2e505be 0x1a343788469181e 0x300c08b81230dce)) (q (w 0x303651781e710ce 0x11a4380831f1815 0x45c09187050d1e 0x2e640f388671806) (w 0x1ad45298c0d063e 0xaa44cc832d1446 0x2e2454f46b5855e 0x288e00a8c149333)))) (q (q (q (w 0x7544ccc99905c9 0x2e261ed855494a7 0x2bea605c3f507d9 0x11a447e4c0d8776) (w 0x178447e4c0f85f2 0x4400a86b6982b 0x2a7a60cc73f0016 0x303260dc531046a)) (q (w 0x205a606c5f50be6 0x1ada60ec5670ffa 0x14c410d4c1f8112 0x308e1cd88e09843) (w 0x218a612c5470a96 0x21cc37d831b17fe 0x4a40ac46b58d6a 0xe4439d486381c6))) (q (q (w 0x21c0448184984f 0x307e0438c1e9853 0x87c0eb808902f1 0x30ae11a8c210a62) (w 0x30b6094812b0d6d 0x2bea617c3b90919 0x30c62fa85f30772 0xdca3fdc7fb0e2d)) (q (w 0x30c439d4ae595ca 0x30d618d86fa9867 0xb8256fc46915bd 0x6d410d4c3784fa) (w 0xec261dc1b91873 0x21d261ec5f50be6 0x1c5a61fc0771862 0x2240ac4c35986a)))))) (q (q (q (q (q (w 0x310e618864a9883 0x39c071883502a9 0x1ad418b831902a6 0x30de13a8c36988b) (w 0x311e0dc81b50431 0x1fa437c8bff16d9 0x311435a8317062a 0xee41de877c8d6b)) (q (w 0x1a445a38720988b 0x4ac624c72b0e3a 0x4a46244c4b822e 0x2d1c4364c49822e) (w 0x18ec35e86331076 0x312608b8c4b1892 0x1c8c09581290d8d 0x1a340af866c9897))) (q (q (w 0x17e43238566989b 0x17d42f4845a989f 0x1e8c217867a98a3 0x1fee40787fa98a7) (w 0x16a407c8fb0a95 0xeec1d74c558072 0x17d42f089e298af 0x278e4f1871c98b3)) (q (w 0x2fea61ac8011869 0x55c62dc089010e 0x2fdc18d8b5898bb 0x2fec0778c5c97ef) (w 0x2fdc118821903ae 0x30d415582b118b6 0x317e2998bb298bb 0x240ac89050186)))) (q (q (q (w 0x1c1a630c0ed001e 0x310e38787011886 0x8c4631c1e90669 0xc6c3934c65986a) (w 0xdf2633c01516b2 0x319410d853312ca 0x3b4633823118c2 0x30d415582b118ba)) (q (w 0x10642108c5886fb 0x56c21d870718b3 0x2d0c061868f0832 0x214380864b02a6) (w 0xc6c00480ed180a 0x2f965f28c049687 0x19bc1be8b4318b6 0xc6c5ac82310d6a))) (q (q (w 0x318c61a82ab0562 0xac418d8b590462 0x312a5a1cc350556 0x56c20c8c590876) (w 0xc240a986910186 0x1c7432680ed18ce 0x2cd40428c5b066a 0x301262ccc350112)) (q (w 0x2fdc5fd823103ae 0x31640ab80ed005e 0x1ad41be8b430ce2 0xdf661a82ab0562) (w 0x29044eb831d0df1 0xd5423c437d86fa 0x1c0262cc3cf1687 0x1a3c600870f1426))))) (q (q (q (q (w 0x55407781171462 0xc6c2fa85e902ae 0xeec52a8b629427 0x9f419a823f0e22) (w 0x1dc61a85f50be6 0x54c0618701010e 0x192c044883501da 0xc7436c8a13010a)) (q (w 0x77c61c4a558636 0x295415e823718be 0x21c07681530186 0x30d45098089106a) (w 0x1b641be86b5057e 0x6a2509c31b063a 0x87410d8089036a 0x17d42f089e294ab))) (q (q (w 0x1cc435a8671085e 0x23a24f1ca1306fa 0x3b462d40df81be 0xf5408b841902aa) (w 0x1cac1c7845908ba 0x29042fa85e91802 0x255c24a84610df2 0xe3e393871b072e)) (q (w 0x137426f83911595 0xecc1df872d0e3a 0x1c9438c85f50be6 0x8fc466894c9597) (w 0x125423088fc919b 0x2b2c27f895703ca 0x189c31b817f0946 0x10142f985e90bc2)))) (q (q (q (w 0x1c9439387190e36 0x137c26e82a70d66 0x185c31c84a289ff 0x30041c784fe8c6f) (w 0xe4400e438f8e56 0x186438e862f0776 0xe3c24c8957072e 0xa9c26e84df0a1a)) (q (w 0x300439588cd0e5a 0x17cc2ba85710ae6 0x1c6c15f84050bea 0x1acc39287270e32) (w 0x1be452086b50ce2 0x168c26d85a1186a 0x284c39882950bde 0x2f1200ec5e106fa))) (q (q (w 0xc4462d82a7823e 0x8dc0da8335043e 0x1ad41be82bf057a 0x30d450986f91482) (w 0x278c00e8722871f 0x48462c401d9426 0x55407680ef1076 0x26bc60044ff82ae)) (q (w 0x1c740578037075a 0x13fc03b8c5b012a 0x9f419a8223047e 0x1c942fa85f3071e) (w 0x23437c8a410d66 0xdf439884310856 0x36c24a86b50ce2 0x7421084990766)))))))) (q (q (q (q (q (q (q (w 0x284c4f18723186a 0x125c1ce814a803b 0x47c0a1442b88e2 0x21c62d80730863) (w 0x255c24a849909fe 0x9f419a823f0856 0x1c8c348838f04fe 0x30d400e816902b6)) (q (w 0x1c9c38d837d057e 0x1be452086b50ce2 0xaf200ec08d1426 0x302c6238c4f0502) (w 0x316c41d815500b2 0x105407680ef0a2a 0x12641e7837b1032 0xdf435a849501b6))) (q (q (w 0x74298808d0e36 0xe3e50986f91482 0xe3a27fc3e71765 0xa542f785e115ee) (w 0x1cc4299872909ba 0x74298872d06fa 0xe3e50986f91482 0x1cb41c786d70e45)) (q (w 0x7429985310e52 0x1cc435a8671052a 0x284c37c8a4106fa 0xdf66238c04803b) (w 0x3b4077883b00b2 0x8f4042815702aa 0x1be4520801d0c9a 0xcd200ecc351426)))) (q (q (q (w 0x8f41be838f85a6 0x2db400c8317185a 0x55407680ef0256 0x2f122d1c01d02ae) (w 0x21c00c46198252 0x168c317c089010a 0x1e922d1c01d0c32 0x310236bc69f168e)) (q (w 0x85c2fd48cd81de 0x1d0c18b870e93c7 0x2b2e62187049427 0x2bde15582b10015) (w 0x22460f83171069 0x3bc43b4b4783fa 0x18645a3815702aa 0xcd416a85fa90ef))) (q (q (w 0x2d8e43b8217041a 0xb741c7820f0bf5 0x7443b8b6302aa 0xd3c1e78b40871f) (w 0xb825a0c34d06a2 0x2d8e5db8baf0bf2 0x2d8c6248b410d8d 0x48c602832d047e)) (q (w 0x55462380ef0256 0x168c04682c102ae 0x2d0600e8619071e 0x2d8e1c88469180d) (w 0x48c43686330c76 0x21c04486bd022e 0x2ece00e86191682 0x5dc13e82ff0325))))) (q (q (q (q (w 0x295410d83351646 0x30343154bc58bf2 0x18ec5dc8bc5047e 0x1af403b838f0b46) (w 0x18645a080870112 0x168e5d98153003a 0xd440c982b11465 0xbfc5d7826f068e)) (q (w 0x168c47182e505ce 0x5f431f8bb302a6 0xe3c5a08089010e 0x7443b801d0c32) (w 0xb7c13a8c02871f 0x21de18b87048b47 0x2a525a0c38f10e5 0xac41558b59063e))) (q (q (w 0x1c0403e8aca952b 0x14d2565c31f0c96 0x17ec170856309aa 0xfcc2d483ed0b92) (w 0x2cd4016841f083a 0x2ece30c80ef02ae 0x2ecc5b6831f0d59 0xcd40f38c030256)) (q (w 0xbfc15589dd0c32 0x2d0400e838f152a 0x1b9c18f87049767 0x1bc461886e2978b) (w 0xc7c4264c058c92 0xc7c38346ad8d5a 0x17245bc46e98dd2 0x118c235869a96f3)))) (q (q (q (w 0x31062b8877e9873 0xb92621c4210b41 0x311e095815500aa 0x2d0435a8c3710d5) (w 0x772624c01d1766 0x312419a8c5d83ce 0x31260038b41071e 0x19025e7c5c9179d)) (q (w 0x10e42af4c5f8a5e 0x11a42524c61882e 0x318418f84a58d1e 0x205c1f6856718be) (w 0x107421083f3178a 0x17d42f085fb083e 0x2b7c37a4c6385d2 0x318a632c68d0dee))) (q (q (w 0x48c5e78c49059e 0x3bc0ab8153005a 0x18645d98b41071e 0x36c23c4bcf803a) (w 0x1ba2631c4951893 0xb146314c05980a 0x30165e285e1180a 0x175c20a84cd1429)) (q (w 0x1254631835507ea 0x1dc0098c051596 0x554623830100fe 0x1864356812b0bf6) (w 0xba42f084a49597 0x317c5ad8a32894b 0x1044252831f18c2 0x62c5e28acb0842)))))) (q (q (q (q (q (w 0xc0415e826f0bf6 0x17d462388e305ce 0x1545d98b410d6a 0x1ab4095815302aa) (w 0x7430c838f179e 0x1c5456f8712894b 0x2b2e632831f0d1e 0x2ecc5a082e90602)) (q (w 0x742528bc50b92 0x9d416f44a5871e 0x15425285a295bf 0x2f3c356812b02aa) (w 0x129600e838f0c32 0x6342d1c1dd05bd 0x178448b4b4184ea 0x122a48bc4270bde))) (q (q (w 0xc7c3794bb3989a 0xc7c3724bcf8e22 0x2f740ee4c058e06 0x31a61ed8c50989b) (w 0x31ae347871308d2 0x19b437b89170de9 0xb842e48c6b063e 0x45c0918bc5189a)) (q (w 0x63413a82ab1682 0x1ad45ee8c0510e6 0x11a46284917894a 0x2d0608b81230d1a) (w 0x31360aa8ba505bd 0xf6c51781e71682 0x172419a86f50372 0x2e941714c6b8dc2)))) (q (q (q (w 0x112c6314ba582aa 0x277420b82c50abe 0xcd40dc82bd145e 0x21cc35a85f50bc2) (w 0x6e40f38a2e98db 0x31b413782e1066a 0x31ac5d280bb0246 0x12945ee8c0510e6)) (q (w 0x2f1437086b5122e 0x1c0403e8c0c945f 0x2f3c635c31f0e1e 0x2774121864b178a) (w 0xc7c19a81b916b2 0x245e4398917145e 0x28be16f80bd1805 0x1c42637c3650e19))) (q (q (w 0x17d42f9824518ae 0x17cc1da83ae98af 0x189420343b58bea 0xed46038393071a) (w 0x2bdc38a8469084e 0x17d42f7836518ae 0x1abc38586b50cde 0x1c421dac01b0e12)) (q (w 0x192c36c8a6b18d6 0x301443983b50e1a 0x1a3c5b68117094a 0xed632587050246) (w 0xe4438683651879 0x1724254870f09b2 0x20438083b50bf2 0x55c03b802b005a))))) (q (q (q (q (w 0x30144398917066a 0x1c145b686ff094a 0xf7402d8132876b 0x1abc37e815b18a2) (w 0x1d261ec01b0e12 0x314605280ab073a 0x15d461e864b0102 0x11a438a84271716)) (q (w 0x2e1c57b81ad037e 0xed4174832d05fe 0x2db4091868f0e0a 0x21cc2f081170256) (w 0x19bc2528c05052a 0x2a3a1dac70b0d6a 0xba45658a8f8b92 0xc045ee86ff175e))) (q (q (w 0xbfc54a81550052 0x21cc1da8153122e 0xed65e284a50d6a 0x17d42f084251765) (w 0x129460286b50cda 0x2a561da831f0246 0x31b40c681dd186d 0x157c1a9899510f2)) (q (w 0xb14439812b0246 0x2b2e1da831f0bc2 0x30145658c690de9 0x2f1418f8117094a) (w 0x1ba654a86e9076a 0x172437a83db1681 0x1294602831f0dd2 0x1a3423483b5178a)))) (q (q (q (w 0xed418f8123178a 0x2ebc5478c648dd3 0xa41748a970602 0x54c0aa8bdd122e) (w 0xc7c37084a510e6 0x1b9c37486b5076a 0x2e921dac3b5063e 0xbf45fa46e1988e)) (q (w 0xd9c51e46e990e6 0x1c04606870e922f 0x28f603b8bcf0c96 0x1ba4125824902aa) (w 0x2f1443983b5066e 0x1b8c60686f0951f 0x1dc547831f0c92 0x92c1248bcf02aa))) (q (q (w 0x21cc5e283b5066e 0xed443983330dd2 0x28f651e81568de3 0x2a3e1dd803b0129) (w 0x189437a8c611809 0x1bac43985f507b2 0x116c1c683930d56 0x42c336815b151e)) (q (w 0xb1406b8c63180e 0x105c32486e308d2 0x1dc51e831f0d1a 0x17d42f485e102ae) (w 0xcdc111801b178a 0x301a162cbcf10e6 0x11a41ee83d7135e 0x1bac355868d1682))))))) (q (q (q (q (q (q (w 0x6c5e28123022e 0x1bc409581290d5a 0xe34312845a87b3 0x1a3c2348c070726) (w 0xf6418f86af0e12 0x301400d85f50bd2 0x9245e282c501de 0x1ba419b81bb0496)) (q (w 0x45c091887305fa 0x4ac09486ad076a 0x1f4325401b8de2 0x192418f864a871b) (w 0x1c0418f86e28727 0x19bc0ad8a8e87b3 0x189618f807d0d1e 0x2d042af83db0de9))) (q (q (w 0x6c1bb8625082e 0x39c5e782230bea 0x2f1416280ef180a 0x48c17e81bb0496) (w 0x4ac09486ad022e 0xcdc12483930de2 0xf6443986e9076a 0x44c47a810a8037)) (q (w 0xcca01fc0e7007e 0x6e43983b50036 0xb1619a82d30431 0x882169c2fd0665) (w 0x19da1c9c5fb05ba 0x19a42348683172a 0x5545ff81170cf6 0x6c04485f50bd2)))) (q (q (q (w 0xf665b68154876b 0x6c1ec80870d61 0x6ec08543d98582 0xed41ec866e8c4b) (w 0x1926095815487b3 0xba42348c150c75 0x21b4199823f0c56 0x192435b833702aa)) (q (w 0x218c32486330036 0x3034362468d8d6a 0x8fc31580770c76 0x1aae04386bd0c5e) (w 0x1ad45a386ad866e 0x1a3634688670036 0x5417e826505bd 0x1ac61068231046e))) (q (q (w 0x1b8e2fc82d51875 0x23842a388fd0d09 0x11a4618867d0c26 0x19dc03b85e10cf6) (w 0x1b8c17382170d06 0xbfc00a81c10562 0x186419a82e904fa 0x19fc09486b1066e)) (q (w 0x54a371c0850c86 0x19ac09486e3175e 0x19d4339801b010e 0xf6418b868d0cd2) (w 0x4a40aa46e3876a 0x1a34324866a8dd3 0x1b8c1da83d9062e 0xcd21dac6e30dd2))))) (q (q (q (q (w 0x224043866b0d62 0x19cc091830102aa 0x6c337867f062e 0x1a3643383d9876a) (w 0x2d1c3558301065d 0xed400d80890d1a 0x28da1ecc3d90d6a 0xe84039468d877a)) (q (w 0x2da2371c143028e 0x5521dac3b507b2 0x48c00d83d9968e 0x224355832e8dd7) (w 0x1bc607881528d57 0x55404486ab094a 0x6c09186eb0602 0x1ab2355c3b501e6))) (q (q (w 0x2240a980f1071e 0x5541da80f30036 0x306418b8b58871f 0x1a3c18b8692876b) (w 0x6c1c783d88d5b 0x17d42f48b96871f 0x11a408b87051426 0x45c60343d98e0a)) (q (w 0x1cec39b84690722 0x1ab450983d9062e 0xcca1ecc38f0d56 0x17e45f882fd186e) (w 0x1bae04482210432 0x17ec107c20f0589 0x55c01786eb05ba 0x6c31d87b50112)))) (q (q (q (w 0xb761ec838f0256 0x17cc2f483910a01 0x55c017839291eb 0xe4e00d8089071e) (w 0x125c137887905c1 0x1ddc1e783e10dae 0x12e41ad835d0f32 0x8f4375819106ae)) (q (w 0x3bc01782c5041e 0x17e4298864702ae 0x6c00680890726 0xf641c781170d56) (w 0x2d8c35e420f85ba 0x18cc09586c5022e 0xe3c09582dd041e 0x12d4512420f8d56))) (q (q (w 0x540d484b306ae 0x2417e8337036a 0xc5c39d42c5802e 0xc5c32742dd8e0a) (w 0x1ba4107438f8c96 0x30cc61f88768727 0x4a44f182e687b3 0x1aae00d8393041e)) (q (w 0xf6643a807707b1 0x260236bcb2d0e09 0xc5c39c873b1136 0x17a41ec887b0dae) (w 0x21d430c81fd0bea 0x6c1c98085071e 0x83c09481531426 0x118c43b8c3287b3)))))) (q (q (q (q (w 0x2e3c1ce849710f6 0x2d41ec8461028a 0x3c35581531426 0x21d403b820f0252) (w 0x6c1c98085071e 0x1bae1a98b4287b3 0xc5c39c889b08b1 0x11a4618887b0dae)) (q (w 0x54c50982dd0722 0x17a41ec86ad0d56 0x186409481fd0bea 0xe3c43a8077041e) (w 0xe3e00d8393010a 0xe3c1ecc0bd02a5 0xcd21c7c20f0252 0x30e445e46ab841a))) (q (q (w 0x1b5e37589948d5b 0x21d600d89e30725 0xb9a162c2c50435 0x83c094887507b2) (w 0x197460687b490eb 0x1ac43dc87990eee 0xbfc1628077047e 0x18640078017189a)) (q (w 0xe3c00d8393010a 0x4a443a81530bf2 0xb54355420f841e 0xe4c1c78875041e) (w 0xac419b401b8036 0x17240618568841f 0x69410f42c596f2 0x172425484d285ab)))) (q (q (w 0xf041e3835e871f 0xa4017821e8727 0xf441a983d28d57 0xf4e1ac83cc87a3) (w 0x1ac610f805503bd 0x6e40da81871876 0xd3447d84e490eb 0x6cc19c44e586aa)) (q (w 0x14bc2a34339836a 0x120c57d487789c6 0x226e03b821c90f7 0x13ca45ec5c71401) (w 0x278e2a4854d0a5e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1531967),(14,118209983750207),(25,8781695141208057561256),(31,55617229291333586676498567),(45,16616688715103144019930474951534026758),(46,4353940568632795316283),(51,131406740594783),(65,8781442908838572466311),(109,15101264077),(111,1115157051948692065072375208819888735291260935),(187,873790146729820294),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(191,14905419600110310195234),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(201,107214464712872),(207,10847144907794660253702),(211,95668787273862),(212,126455112851590),(213,126455515504774),(225,8597119583838369095820),(228,2170465435547780508135207559380998),(233,10994520702001000833034),(238,95669055742090),(239,102266125508746),(240,102266259726474),(253,4787213223945863495938016134922379),(263,136902151110825),(274,122105197422654854925770786),(275,7121294485150973870134),(301,549471593823641642),(303,16616688732438838669006218255830958086),(309,102266662445202),(310,133053390684339),(311,133052988022930),(313,38690127647589022728364064),(317,9224466535823135162514),(339,14429692051),(346,95663820357678),(349,136352328261784),(351,136351858401432),(353,302090619030650835145106874395),(354,9003105586046356045971),(361,106115422945461),(362,8781690607368437612679),(366,12885639231),(379,8412728729037172129949),(412,106115489931431),(418,1663114),(421,8117414166480538542228),(437,118761685950611),(439,68916704772860842610278535),(441,117661167575174),(442,126457260597382),(446,6826088037025628405894),(454,648561780674912271),(455,75868876875959186622996646),(457,8412728724089973784721),(458,1117024664621220008),(474,864790096045735999),(488,131956429430928),(489,1008923428546740368),(492,12013748371),(495,9224493566766748229813),(496,9224471048769685340372),(500,133055269994707),(501,117661972979858),(502,133055135768722),(523,8855446067811665559598),(533,1013422628717961364),(536,846763051541749900),(552,9187505488733100589209),(553,8265118743802924302488),(570,15034196124),(571,68916704736828746720551047),(592,194620672491619),(593,194621209362531),(594,14429921343),(595,16242229475),(596,16242204866),(607,35667259750294327170621519),(608,35667370430758769427669039),(626,1085494519091962057),(632,75264635363109006095352008),(633,1117020816129196200),(634,16108069068),(636,4888650044064862661540323073261762),(639,8966153565944704819334),(644,68915893012521213693763723),(646,2454461274167221145002836253540386),(647,8855306451275415355536),(649,16108069036),(650,102266997989522),(651,130307430523052),(668,21270122686146549764092695193122996312),(672,9187577559523492823249),(687,1094498417932353582),(699,2434178864865468816020628893401122),(702,1121515068766748853),(703,134706416484532),(704,136355885252788),(718,990898033444233364),(721,56826413405907541311045770),(747,1126033512673812693),(776,14351864145614343323654),(777,1117016417008984216),(778,14315123789751604543522),(779,15089887040847405711394),(780,14429937811),(781,3187043),(782,11745312907),(783,3186983),(784,3350827),(785,1035908187906162790),(786,6789199049178161004692),(787,14942313105852063088706),(788,1089951383434608754),(789,1080944184179867760),(790,1261591),(791,96217066496016),(792,1040450275608510665),(793,702641815480746012),(794,1116972981198831736),(795,282281160255261575416230772770),(797,80273610948714),(798,1094493471136465043),(799,125903880405126),(800,1884387),(803,131406874820783),(804,12550520971),(821,684627416971264024),(837,136355885326525),(838,38689795628729638957875217),(853,1071953480082710663),(854,15033663581),(856,71937949248595609076981926),(858,12416393279),(859,864771402066083904),(860,35738087784496),(861,123709555384531),(862,80273610948686),(864,963869287847886934),(866,80273610948698),(867,1008886590141939808),(868,544971292731129894),(869,481917598876016666),(871,508960089509019662),(873,53332421574688),(874,1121523865061171369),(875,15101141148),(877,950366185211486346),(880,9224245838549129314455),(881,56825859908998741122744458),(884,12550561934),(885,14832705692),(887,4243174525901812195402),(888,963854992854368390),(954,106115355795602),(971,8855013683209272148028),(1002,864786795631353905),(1003,35893516906349038996672578884435828810),(1004,1026942225639678146),(1005,118761685925959),(1006,131956831797359),(1007,38688024583651682209234961),(1008,35667370426252419142180911),(1009,4169392038360845066257),(1010,316946804609817446646217383953),(1011,8412692696941886718105),(1012,11677474879),(1013,38690127764709004070862910),(1014,3579091736498079719449),(1015,9039931532844889342146),(1016,33249260347934903160397866),(1017,38689795484596856347287584),(1018,1080949679992873053),(1019,10268819591),(1020,4169401061505165893649),(1021,105565599940671),(1022,1126033512673747122),(1023,1523835),(1024,12482781247),(1025,131956831281259),(1026,9187573055923462873301),(1027,16643973207),(1028,16644751479),(1029,16644882551),(1030,33249407921889691860066318),(1031,596759038582136557562832109744),(1032,38690090776634818042658848),(1033,8965991420966902775942),(1034,4722659250934244638768),(1035,136355885252793),(1036,118211527385238),(1037,4929219817147943206627281653375120),(1038,544997684231733304),(1039,136351321169966),(1040,4722659250934244638752),(1041,576527280475177020),(1042,123709018415257),(1043,14429659278),(1044,14429667481),(1045,1007670),(1046,84672663699510),(1047,84672663699534),(1048,963850593868234838),(1049,1013428677844312214),(1050,657604169670508590),(1051,576496490391142432),(1052,132506252411081),(1053,837749804301860922),(1054,837755852756664378),(1055,869296995013394588),(1056,15906381997),(1057,1753183),(1058,6825826766117115576342),(1059,64080595611984007657504902),(1060,16643973198),(1061,117660630048832),(1062,80273610948662),(1063,8781442908839042203787),(1064,106115489980589),(1065,1117010368217661497),(1066,1116975727226069046),(1067,1121530462063755417),(1068,67707852753726703172853817),(1069,64684652643872754857623598),(1070,7121294494496553648182),(1071,14315123807345938333762),(1072,123709622001783),(1073,102814606057614),(1074,10336018579),(1075,12550611091),(1076,137455262802098),(1077,1116998823077904536),(1078,102814740168794),(1079,102816082477195),(1080,14430003350),(1081,12886327359),(1082,1071958978312134825),(1083,1121528814205984944),(1084,8154415755863763951803),(1085,4058765631409378418702),(1086,136352327721024),(1087,136354475204704),(1088,1085473625686343855),(1089,2048111),(1090,4722803382616874156064),(1091,16644571265),(1092,32342566127358913182040143),(1093,1080959577744744497),(1094,9187528005075795230806),(1095,16644833409),(1096,136354475802753),(1097,132504104698029),(1098,131951596937240),(1099,8154433764214355206280),(1100,1089997560506671187),(1101,1071953480082866191),(1102,85769021038653),(1103,105564794118208),(1104,130857387450534),(1105,121508115734677),(1106,137455262802130),(1107,8892402627796627202221),(1108,6936754980772325261457),(1109,118211795427475),(1110,614091106047893552814687125672),(1111,16107036775),(1112,16711983288),(1113,1085498366644265136),(1114,16107552879),(1115,909366),(1116,123152752181295),(1117,123156980162656),(1118,3468402267056396263453),(1119,7449526319),(1120,292768064397901853),(1121,529875212224760240690902196250),(1122,1163291),(1123,38690090871222504845148185),(1124,36876480528639309231087642),(1125,4501514521223344439338),(1126,118209245298823),(1127,8892402601955956195497),(1128,136352328261805),(1129,837755303000883335),(1130,118761685803158),(1131,126449877377063),(1132,4722915985803443003484),(1133,36876591452328370553446455),(1134,10537320595),(1135,851282596570955932),(1136,15906472108),(1137,1126002723596443802),(1138,4722915981403986812957),(1139,33249407921889691792883726),(1140,136127569817955574348880391086603411529738),(1141,1835103),(1142,8892402621749313249456),(1143,53332220166176),(1144,8596759265629327753272),(1145,55617118538808251510825103),(1146,3984978655114472972330),(1147,977373487780929670),(1148,1116998267818156087),(1149,8892357587952331268290),(1150,576522881891795004),(1151,75263602093183217020272700),(1152,427874953908797466),(1153,36574359866791184122036249),(1154,8781487944834846146698),(1155,2776770848967992793961636349407734983503085600),(1156,427877702687981600),(1157,6604465837232668205078),(1158,6161743979463638966294),(1159,1116976274834137143),(1160,36876480744837932821069866),(1161,9150422825756194070571),(1162,35667111987164711735386134),(1163,2028466291749516073565333873770506),(1164,515043509754826765136007618694),(1165,33249260347934903093248014),(1166,221199),(1167,684613669854060599),(1168,10335928343),(1169,33249260347934903160397838),(1170,38690090632502035633012768),(1171,35667554709024130099240998),(1172,1116999922856960055),(1173,34156212967058508525740046),(1174,35667554709024130099240982),(1175,1204366),(1176,1071960626908471438),(1177,1071952929991499918),(1178,7121204400513036157064),(1179,6973445756352802979872),(1180,35666521691354353029759001),(1181,8596759265629327523896),(1182,8006823787225169404044),(1183,119311374540934),(1184,1080943079768596527),(1185,4464621029226829250616),(1186,33249407921889691860066342),(1187,9150449786876590481433),(1188,12885680192),(1189,864776894657568827),(1190,8892357587952868188354),(1191,118211594215559),(1192,8412710711340798976150),(1193,614091106047893552814687387848),(1194,134706416558269),(1195,8412728726839155589314),(1196,36573806500493921026777110),(1197,9187505493132019597506),(1198,4501550554418946785362),(1199,8412710709141372993730),(1200,9187568545176003158217),(1201,544999332962304056),(1202,14161199251),(1203,12013715603),(1204,33248374904215516744073233),(1205,340313440749123201931280012346368383565846),(1206,1035933475129811008),(1207,6825826766117115674646),(1208,136904768684149),(1209,1121515066820534441),(1210,1121529363693240532),(1211,80273610948703),(1212,10335953035),(1213,1876063),(1214,16643981407),(1215,1126003273486450845),(1216,36876185524866912287866959),(1217,8117436682278578323596),(1218,12953493680),(1219,1080970025589129360),(1220,778294),(1221,10201325592),(1222,4464643547774721916984),(1223,544992735892537400),(1224,12953518253),(1225,1103452285637984316),(1226,15101296841),(1227,990895282651758619),(1228,619041957887140688030858600618),(1229,128108205899977),(1230,963856087936098331),(1231,783705505234690097),(1232,4722915981403919704093),(1233,4722915985802033373243),(1234,136905573990569),(1235,123709823754385),(1236,38690127778220902934364222),(1237,531485235679551550),(1238,36573252854964684002082833),(1239,2028466290842674116885172300431366),(1240,1071983718934585510),(1241,1121520016703504534),(1242,4464404833902378024992),(1243,36876591438814822623879230),(1244,1117024664621359281),(1245,62129588420682),(1246,9187564047074940551344),(1247,8412728726838417309849),(1248,8892402627797969510608),(1249,36876296263881448235851818),(1250,4888650044064862643525923624059053),(1251,1126034609567867050),(1252,75566756029453582529528002),(1253,16309403835),(1254,62871522110316104501043340),(1255,4501428942933745811471),(1256,900821639964467334),(1257,38690127778218153685532734),(1258,1121530462131069129),(1259,102266258841646),(1260,84672462856331),(1261,33249039131134402605752334),(1262,132504104689837),(1263,38690090776634818377809945),(1264,9224214307853307166858),(1265,74962293209714411527602344),(1266,35667112131297494145032214),(1267,4722803383716452499485),(1268,106115422945437),(1269,4169401061505166336032),(1270,55919313100224310939861132),(1271,38689205188786497910145049),(1272,127008090284167),(1273,576514084724998224),(1274,4722897968105123438654),(1275,9187568541327712329912),(1276,1035946675981058201),(1277,508965588342366287),(1278,119311374639255),(1279,4501415415640041603101),(1281,12953550905),(1282,118761685926023),(1283,38689205319407381657427993),(1284,6825871834553210798184),(1285,38690090871222504845139993),(1286,12952477745),(1287,128106058088617),(1288,4722915981403986862139),(1290,8486475169637500256450),(1291,616567892894588977933727752392),(1292,1121520017039089872),(1293,38689795628729639025442895),(1294,3579091738698311016480),(1295,549492486960726090),(1296,68915929865480813025755282),(1297,71939498793112749145948328),(1298,71939646596776410226426050),(1299,1121530463808970968),(1300,75264524678133266622603473),(1301,5719040153687721467986),(1302,5719040153687721467978),(1303,6936818043812565958807),(1304,86322065752118),(1305,75567014405474952301674706),(1306,75264118786712700272050370),(1308,4464548966684787671120),(1309,8006463442074871758880),(1311,3468402267055859392541),(1312,102266258841655),(1313,69521536631065378811347138),(1314,15101239504),(1315,1126006022265520285),(1316,1049444828667314345),(1317,9187564047075276284112),(1318,4501537040870950027326),(1319,1228939),(1320,136902151209113),(1321,619041957887140688030858600621),(1322,8781686108716679946410),(1323,38688024583651132520529945),(1324,16617195862012337906097615151594356742),(1325,4353697344013394558998),(1326,3948026620722459328591),(1327,3579091739248066830368),(1328,508960090381549647),(1329,38690127728669760617431095),(1330,11677720622),(1331,38689980141206372327481406),(1332,124802153930826),(1333,16779190503),(1334,118761685926041),(1335,38690127728674708889518135),(1336,102266997989527),(1337,117658080182418),(1338,9224412493177765421266),(1339,123708816728209),(1340,614090803816416130059610947655),(1341,38690127778218153081290807),(1342,1085498367650955468),(1343,38690090632502035968426009),(1344,9187573055923462799573),(1345,120956816359563),(1346,106114684657821),(1347,1126033504149856307),(1348,12953518141),(1349,8117522241875204046988),(1350,95669055742095),(1352,9187564043226448634064),(1353,292188609947429304022713688143),(1356,616566986126441793166385938626),(1357,38690127764709003466760254),(1358,1117024664621359297),(1359,71938244396500788295458962),(1360,576527280475144248),(1361,2028466291749552967052931537059858),(1362,616564265231199969267866681426),(1363,10067517575),(1364,38689980177243966513332286),(1365,4722915985803443003452),(1366,134706416525492),(1367,3948026620171965292614),(1368,1163287),(1369,7121271945160255504492),(1370,1085495617328259256),(1371,8892402627796627038377),(1372,136904298954965),(1373,9187568547375093317812),(1374,8117544759873340907660),(1375,66498742345067553988214924),(1376,968389378673074311),(1377,103916332540050),(1378,3579091738698311016477),(1379,34760417766588171598618703),(1380,7785075489943191248970),(1382,534855081235517508008307933255),(1383,1089989871509602502),(1384,1089998117913944265),(1385,1085494518957662409),(1386,7785075489943191248922),(1387,7785224124124191490139),(1388,132504104698001),(1389,9187550532427432255689),(1390,8412683683694915371161),(1391,6936818046562083356826),(1392,14429659163),(1393,1085498367919333552),(1394,71939609680763666593792134),(1395,1035951066040360999),(1396,136355885252797),(1397,1040450275608019079),(1398,9224462010780346433682),(1399,619043469044410693370374078598),(1400,9224218816400468451467),(1401,8892357587952868163778),(1402,8892402619550289985737),(1403,9187505475537685807239),(1404,1089989871509577929),(1405,33249408066022474269712398),(1406,4722803383715915628573),(1407,5719040136093387677746),(1408,132504104665233),(1409,38689795628729639025369120),(1410,534855082268755862413590003791),(1411,75264524651118265860980930),(1412,9187505488733838868674),(1413,71939646596776410427867330),(1414,136902151110809),(1415,9187568547375831818456),(1416,75264561580636860640370904),(1417,9187568552323634102473),(1418,574474002033400409435051335854),(1419,616564265785070719723181228206),(1420,9224462011331243311274),(1421,1121523863249158325),(1422,8154159005598382514258),(1423,1228827),(1424,134703127920821),(1425,8781690607368437842089),(1426,1126034063570518067),(1427,3579091739248066830361),(1428,2776770848967992793961636349407734983503077408),(1429,8892375593004521857169),(1431,137455061483694),(1432,7379494858986439647366),(1433,133055471313042),(1434,11879637135),(1435,876498424257900584413914808362),(1436,8966086009753687195827),(1437,4243174525351855054870),(1438,86321730314382),(1439,619043469044415206315850285190),(1442,9039931538342447481026),(1444,38689205319407381120229393),(1445,45943350546417413804965905),(1446,1116928445541433369),(1447,8781519470032237764750),(1448,873792346357121158),(1449,4722803379867624931353),(1450,133606837903547),(1451,8302030241391251529782),(1452,98967590600758),(1453,1126033512673779925),(1454,8892402596457995182222),(1455,95665095827510),(1456,8892402596458196713614),(1458,119311374639250),(1459,8892402596457726746766),(1460,12550643854),(1461,9224466514930870689962),(1462,102814740168758),(1463,106114684625049),(1464,106114214731921),(1465,106115490029721),(1466,106115020071065),(1467,106114483200145),(1468,1094478076094660755),(1469,106115221594269),(1470,869298643206905910),(1471,128108541042822),(1472,9224493566767821971637),(1473,118761685434503),(1474,75564800543957036742049947),(1475,869298644482064438),(1476,36876591452328370083913778),(1478,62128917192758),(1479,66498447057536491931697290),(1480,481935191867514909),(1481,1080943080842584118),(1482,36876185524866912287842330),(1484,869296444452053046),(1485,36876296268389996135145519),(1486,4706091024656951598352550139912206),(1487,7969961822627082592394),(1488,4827787959670097502203867470159894),(1489,4827785482278861656925031203528726),(1491,36876296263881447094837295),(1492,38688024583653881769361433),(1493,8929192521607073153170),(1494,8265109701964690702432),(1495,873796744135131270),(1496,8781487944834846253198),(1498,4722875425365625667601),(1499,71938244391981243870298246),(1500,118207634554970),(1501,8781690634857772073094),(1502,684600475714592801),(1503,1008859097048932395),(1504,14429569159),(1505,427872754617073686),(1506,11677679679),(1507,5608490317826732245016),(1508,5030567478075590503226951418118176),(1509,1071983718934585383),(1510,69518621698681120282239015),(1512,15369437304),(1513,316946804609817446647224074265),(1514,245127845437653925773738852358),(1515,36876185380734129878220847),(1516,1071983720074961031),(1517,995413729444282515),(1518,117657945956491),(1519,12550643862),(1520,9187564047074940698790),(1521,10067550355),(1522,6494042137350316023950),(1523,133049028091994),(1524,117657945882763),(1525,10537255051),(1526,14362271834),(1527,8929034874177625145458),(1528,8412584591307564245127),(1529,103916332474506),(1531,6862999537922155364415),(1532,8412526040113757700186),(1533,837749804301860927),(1534,6862977010027407228991),(1535,11745304711),(1536,12482986047),(1537,6936818043812565958802),(1538,117659421818943),(1540,50033081278518),(1541,133055739748498),(1542,34156102417216049057505294),(1543,4722875448457517604893),(1544,4169446099150908809230),(1545,53332555513885),(1547,8412553066109837049914),(1548,864790096045736000),(1549,72844938756707061037490322),(1550,9224489063168194584754),(1551,864787345521631296),(1552,1085464278964977830),(1553,15906513068),(1554,1085498367650693292),(1555,864749957629435968),(1556,873797845257437327),(1557,8892204438074592379026),(1558,864793943195304000),(1559,38689205319407381053177873),(1562,12886425663),(1563,1126002723596443818),(1564,10469777501),(1568,133049028091982),(1569,8006463455270622101560),(1570,131947905556497),(1572,1013431426690482332),(1573,1008891537675518010),(1575,9003105614084372316335),(1576,53199082445646305766228104),(1577,1116976276981891161),(1578,136123913954110099019494177768791812939782),(1580,8855432565810890244240),(1581,837765747757408319),(1582,97318457401482),(1583,16175194339),(1585,123709555376284),(1587,6862999537922155372607),(1591,1035875748353204278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576960,get4 s2576960 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576960 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280624388eb164d 0x27ba509c8fb0925 0x183c52b49ef8c1e 0x28f615885ac946f) (w 0x318a52bc3c906bd 0xdd2547c4950802 0x2a561f68acf0012 0x287624388eb1439)) (q (w 0x70454bc3870729 0x13ac2694acb8b52 0x2d06274835e965b 0xc36186818d061d) (w 0xc3e30086030e79 0x43a51bc16b146d 0x109c3384b438d6a 0x109c3374b478e62))) (q (q (w 0xba42e94b638e2a 0x15bc5ac8231066a 0x16c42d582b10556 0x11842f485e10706) (w 0x13c25c5c499092a 0x14ee2d5853b0a66 0x138c5cbc085079d 0x7a429d8a551262)) (q (w 0xaac5ac8231066a 0x10044d285ab0b5e 0x126424a8b8b06be 0x14ee37f870b01b6) (w 0xa140de81ef16b1 0x16bc2d88333066e 0x1c1c2128703003a 0xc5437d84210a76)))) (q (q (q (w 0xc6c160831d0db2 0x2e2e1c1839494ab 0x8fc11e8b7d18b1 0x12541998337046e) (w 0x1c1c00e80db0932 0x1c545b1842f0e06 0x1bec36c866f14aa 0xc7418a82c10842)) (q (w 0xe443c6401d8636 0x108c213867c94ab 0x1a2421287ae96c7 0x10bc33c4b6396c6) (w 0x36c1af4ba58f0a 0x12541c18b449767 0xf3a5a2c49901b6 0x1e4a5e7c35506b2))) (q (q (w 0x10625b1cb63174a 0xdfc50a4ba58186 0x10943414bf5882a 0x10943d64c078f52) (w 0x7dc5114c158d0e 0x30ce02a821a9863 0xa145a185af10a9 0x10843838b590506)) (q (w 0xcdc11882370666 0xb0436c8c350d6a 0x215600e831b063a 0x8f45a1c3850085) (w 0x125419b8897046e 0x1ad45ff8c350932 0x108442a86d91877 0x7418d831d0582))))) (q (q (q (q (w 0x2156619821e803b 0x30ce1a989bf1071 0x20da61ec0ed176d 0x13bc6124c3f82ca) (w 0x4400a863a988f 0xac415587b515ee 0x10541bf85b0989b 0x1c0c18b873898af)) (q (w 0x318629985fa98b3 0x3196125824516b1 0x2d625c6cb8d0e21 0x1262634c2430492) (w 0xe4c12a4c6b92ae 0x149c4064c6d91f6 0x38c073884c901b 0x12a61a484a898e3))) (q (q (w 0x23aa323c3490c8d 0xd1c36d406780ce 0x27f620889fc8db7 0x145a605c0c31815) (w 0x14bc5254517896e 0x31ce30188369497 0x2882595c3c31655 0x17245c04a21802a)) (q (w 0x96e2dd825a9703 0x23f2411c5fd1045 0x120459d48fd8bfe 0x2c8e2998b229677) (w 0xe3a63ac0e7154d 0x319c5fb438f8bf2 0x2226241888897ef 0x2be24ffc5b913fd)))) (q (q (q (w 0x120c5634af98702 0x2c4e1ab8b12958f 0x216220bc8eb082d 0x11fc4f548598642) (w 0x2f560ba8bd493d7 0x2e6a581c60b1605 0x10fc62b4b9b8b8a 0x11de0068476887f)) (q (w 0x1fb2519c8a51465 0x17f455047ed88fa 0x26862dd89a09543 0x2f4a5dac60d1769) (w 0x12d45a24bd3862e 0x282e2ca8a0a968b 0x311a01fc189007d 0x64440d4c47830e))) (q (q (w 0x246600389189037 0x27124d4c5fd1351 0x17fc2e749c5831e 0x2a6e3058a9a98af) (w 0x29fa633c6030ba5 0x120422f4a7f8c0e 0x31de23d848c88bf 0x1432139c60304e5)) (q (w 0xc6410244af895e 0x31e629885fa8a1b 0x21ea607c60d181d 0x146c5264c7b8a4a) (w 0x28de18b8a3698fb 0x14e263fc3190fe5 0x17f42fb45398be2 0x23fe2ff88fe8be3)))))) (q (q (q (q (q (w 0x2ca25d1c5891745 0x14bc4834315862a 0x2a962c78aa4920f 0x2c0a510c1931441) (w 0x9a41624b0388fe 0x2ca62938b9a858b 0x2f4a562c47b1589 0x2401f4b9b8c1a)) (q (w 0x26a62da89a8807f 0x2a6a4e1c5251385 0x120c533447f88fe 0x2a6e3008afc94cf) (w 0x29fa41bc60f106d 0x16dc63e4a7f82d6 0x120624086ee95fb 0x31fa377c60f187d))) (q (q (w 0x177429c4bd38c1a 0xc5630783148a73 0x2aa2483c60f120d 0x16444f24aa98b1a) (w 0x30fe299870d0e02 0x159a60bc727182d 0x2b0263ec7fd0b02 0xbe46334ac18052)) (q (w 0xccc11b822698cf 0x19bc34786b5066e 0x1784247816902c6 0x22461a801d0bea) (w 0xc7436c80850c96 0x862113c31b0582 0x3c45ee802f17e6 0xcdc19a86b5094a)))) (q (q (q (w 0x2fce0ab81550176 0x58c54d4c7f986a 0x1ad41998b7d0d1e 0x8dc11e864b0bea) (w 0x30d418d831d0db2 0x192c3888b4b0582 0x742fa823d047e 0xb0418e86d9186a)) (q (w 0x2f9410c4b4b8636 0x30d45a58bf297cb 0xc6c160831d0db2 0x89e18d8707044e) (w 0xc1c066811f0dc5 0xdc62a46e3801e 0x1abc37e80950126 0x2bc13882230e12))) (q (q (w 0x2fdc371868f02b6 0x8f43258231046e 0xc7436c82c1186a 0xde49780770636) (w 0x125c42f8397079d 0xec23080c9132a 0x56c04b81330262 0x1bf430a805b05e2)) (q (w 0x192c11187090d5e 0x2fdc138823f047a 0x45c61a8231046e 0x1b6401b8c5b02aa) (w 0xb04113831b063a 0x1c0c21d853a8077 0x32442f837906c6 0x3d402f81b10e2a))))) (q (q (q (q (w 0xe404b80f9135a 0x1bf400e86110076 0x36411187090d5e 0x89c01b8c5b02ae) (w 0x192c0ad807900f6 0x1b641608c35047a 0x4c201cc31b063a 0x3dc04782951512)) (q (w 0xe4063815b01ea 0x36411e864b003a 0x55408b8c3502ae 0xc7436c803718b6) (w 0x241201cc2c10636 0x3bc0178703187e 0x742fa8a310242 0x55418d831d0db2))) (q (q (w 0xee160815701b2 0x1c1202dcbdd0259 0x1a3c01c83ad1812 0x17cc2fa8c5b0076) (w 0xc7436c866f006e 0xc6c380831b0582 0x1c04551845c806f 0x45c1eb83dd08d2)) (q (w 0x10242058bfd0e0a 0x1a3c08580d901c6 0x10c18382830e06 0x2ffc199843d089a) (w 0x2fdc01b86b51876 0x17a411e8231046e 0x30d400e85f50bde 0x1c24357831d0db2)))) (q (q (q (w 0xde16082270636 0x300401cc3d7135d 0x742f780d90812 0xd9c1b187090d5e) (w 0xebc1d68c5b015e 0x1c042f985f500ee 0xcdc252870318fe 0x1b641608c35006e)) (q (w 0x22f200ec31b063a 0x1c144d7803908ce 0x740a9811f0d1e 0xeb41b18367015e) (w 0x1c0462d8703075e 0xcdc63f84a500ee 0x30d42fa85f3006e 0x1c24357831d0db2))) (q (q (w 0x234a00ec31b0582 0xafc1984037800e 0x8f411f8b928073 0x30d43808c7f0077) (w 0xc6c160831d0db2 0x704618405f803a 0x261429885490a96 0xeec3888337066a)) (q (w 0x1c04042803b0c96 0x1c2c00e83b300be 0xc741608c350db2 0xee434b401d8636) (w 0xd4c470403b8c8a 0x1e64ad849880bf 0x151a03dc2f51045 0x1072047c4b5096e))))))) (q (q (q (q (q (q (w 0x17c279409386ea 0x2560af869280bf 0x279204bc059153d 0x2faa063c5f50bde) (w 0x2140ab40c9810e 0xfd41e7849281eb 0x16b207bc35506b2 0xeec3b940f989c6)) (q (w 0xf6c22f41318cb6 0x6c600a8bb68267 0x8dc0c98bf10022 0x5431a42278462) (w 0xbc63df800b0022 0x136218dc8fd0e85 0x2c842d6431d95ca 0xd9e2b8879086c7))) (q (q (w 0xde617f82fd1445 0xf5e00780bb0b45 0x255a1eec4691045 0x15c43de445f88e2) (w 0x15c45f744678f7e 0x2c00880150c6a 0x540be446788ce 0x14ee259800b0022)) (q (w 0x15fa2d1c01502ed 0x11a43d1457f87ee 0x11a43d045e98d52 0x11a447e48bd8d4e) (w 0x26b623188fc91a7 0x23f24d7c2f911f9 0xe042d849e585d2 0x17c6124a898706)))) (q (q (q (w 0x2a862138aa080bf 0x13ac2d68aad0b61 0x6ec44b4aa38562 0x14ea572c337092a) (w 0x28f62d68a3d0556 0x2c8600e801b0ce1 0x2f1a5a5c43b0931 0x19aa5c9c40501de)) (q (w 0x2c33f8011002a 0x2c31d4bf38cfe 0x2ff63da80150022 0x30c600a800b02f1) (w 0x54008800b0d79 0x66c3804c3b8eee 0x741654c558ef2 0x127c2c984c08597))) (q (q (w 0x149c3e044c18a4e 0x275c15a4c5b8a56 0x162c24f84be93af 0x320600e880c98ff) (w 0x14025ebc01d17ad 0x320e2e281cd0a4e 0x32163b983910f29 0x321e00e831f0df1)) (q (w 0x83a464c5c11191 0x14bc0194c898496 0x2812646c4e31917 0x1dfa4afc00d12be) (w 0x16f43954c8f80fa 0x164c3e24c918b82 0x66c2c984c29927 0x1be40e6870e8987))))) (q (q (q (q (w 0x1b1c23286c4992b 0x2c3634c978c66 0x190a64cc011002a 0x1ca64dc16302be) (w 0x32760a5814700a2 0x327e00e858f124d 0x1c02493c01d124d 0x6257dc70f15f6)) (q (w 0x10bc51c4ca18022 0x32663d28c989473 0x4400a800b0c45 0x66c4934ca38f62) (w 0x2fbe00a8bee994b 0x329e38a819b0f8d 0x134a4efc9df0d05 0x7402e4ca98a5e))) (q (q (w 0x32ae00e82c880bb 0x205a656c22b0649 0xa40a94caf87fa 0x32ce27586d49963) (w 0x1e4265ac01d0bed 0x16c265bc58f0b2a 0x113c5a2c5af168a 0xe1404f80429973)) (q (w 0x54c05b810d013f 0x16aa65dc0e302ae 0x7ea65ec4b9096a 0x1d120fdc055009e) (w 0x1f023eac9410faa 0x81c406870f0336 0x14b4293877a997f 0x94e0dc82529983)))) (q (q (q (w 0x183630686090fa1 0x28ca661c23d0669 0x33161a4834706a2 0x331e00e801b0e39) (w 0x2d72664c0670bf5 0x90c19a4b5d810a 0xd9429483ae9997 0x333e2e3845c999b)) (q (w 0x7e60fc81f30151 0x2ffc668c1211061 0x3346668815499a7 0x48c370c6e102a5) (w 0x335e2df878299ab 0x2c924ccc1f71331 0x149c2fb4b258ade 0x336e0428b6899b3))) (q (q (w 0x219266ec1251061 0xd9c46d4cdf823e 0x55246dc5bb0f22 0x16e43c14ce1810a) (w 0x339628d805c99c7 0x25e2673cbd90639 0x16641934ce98242 0x16642f185d28b33)) (q (w 0x33ae1808cd48b33 0x16ba676c22318e5 0x6845964cef889e 0x180c00e8326965b) (w 0x7b46124cf185da 0xf2c2a44cf390ee 0x232e2f588ca99eb 0x33de11d82350d81)))))) (q (q (q (q (q (w 0x180c67cc5bb1969 0x1254237839299f7 0x26fc67fc49919fb 0x45c4174d0194ee) (w 0xb262dd801d0592 0x1a62417c9070f1d 0x59c0b0867919be 0x22404386571062)) (q (w 0x15bc5554d03810a 0x341602c88309557 0xfae2b687fd07d5 0x313c3c78aab0f19) (w 0x16ec2fd87510a62 0x1c7c39c82ed0c06 0x2aae0718b3c8ffb 0x2cf600e88430bed))) (q (q (w 0x1c7c683c6030b76 0x342639c8703196e 0x3422685c29d19e1 0x2cf23fec8830ffa) (w 0x1e2c2c9878d0a46 0x1aac6824d098e06 0x3422355c0bb043a 0x341639c86030b76)) (q (w 0x1e1423188fd105d 0xa6c33c8cb911d6 0x1d44678829510a6 0x1ce41768703003a) (w 0x20be682878d0f06 0x58433c8cd30d31 0x55c0aa80bb02ce 0x4841864cd39a06)))) (q (q (q (w 0x3f45ff82871062 0xa6c47f857b0cf2 0x141c35c829510a6 0x8cc11c878f0d82) (w 0x88c66986570482 0x55c0aa80bb0d56 0x1c0c3c6882f1a06 0x1c7c39c82ed0b76)) (q (w 0xb22355c7fd0bf2 0xb223fec78b0a52 0x1ff4483878f0a3e 0xbb400e878308c6) (w 0x1d4465c878511d6 0x19e465c88eb0bee 0x33c414a88530536 0x180c2dd801d0ea2))) (q (q (w 0x1e441308cb70e72 0x2bfc0aa42c98e06 0x98416487fd9a06 0x1ce417686ab0f22) (w 0x1c7c2dd8703003a 0x1aae11f83348593 0x1b02417c80511f5 0x261410788ff8612)) (q (w 0x65410c4907866a 0x23fe18388fe8433 0x2bfe3b785250f19 0x1e32669c51b0f19) (w 0x1a6417a878311a6 0x8fc3c7871f16ea 0xb2411b82310d82 0x24bc5f4812c99e3))))) (q (q (q (q (w 0x172681c15517d3 0x31843c585931086 0x1e3c669871f0e06 0x16ba669c2c9047e) (w 0x2412682c57b0556 0x4840788d09805e 0x1b8c614815502ae 0x343e17a88fc9a1b)) (q (w 0x141c68689a10d31 0x334c2fc87830f1a 0x8f438f875119e2 0x17fc11b82310d82) (w 0x334e164823f0f1e 0x296a346c5ff0d19 0x26746554cf181b2 0x34461558b7a9a1b))) (q (q (w 0x29ba689c2f51955 0x14cc3c7878b0bfe 0x742fd80670a62 0xb2438f85bb0e06) (w 0x210c5ca4aff95fe 0x1a644ce84690ede 0x1e0c3c6887511fe 0xcdc2fc871f0b76)) (q (w 0xb246698aff066a 0x2bfe17a88d28593 0xd7a669c3930931 0x19e268ac4511502) (w 0x21c5d74ba99752 0x45c5ff815302aa 0x9642dd87511956 0x1c7c39c82ed0592)))) (q (q (q (w 0x180c381801d1752 0x1ff438f873905da 0xb2412c85bb003a 0x1ff638f873905da) (w 0x8dc11882750d81 0x259a5d4c3350666 0x2ea413b826b017a 0x50a164c7fd0592)) (q (w 0xe142a547fd83e2 0x183c1944ba98716 0x34660158b7e9a2f 0x346e3c585230f19) (w 0x2bca68ec3cb0935 0x744644d1f9572 0x125c22383929193 0x9846554d21892a))) (q (q (w 0x349615583329a47 0x8ac6394d278d82 0x80c14582c69a53 0x16c41fe89c49a57) (w 0x223407c852f184a 0x27163c587510f1e 0x1b94696c5270f19 0x34ae00e8d2a9a5f)) (q (w 0x320e28383911905 0x2234402852f101d 0x1e2c3a887890f1e 0x34bc4758cfa9a63) (w 0x1c7c16487391012 0x1e2c2c98cfa9a67 0xbb42dd8d2a9a6b 0xf2468a82b69a57)))))))) (q (q (q (q (q (q (q (w 0x30942a5839b031a 0x195c2978877188e 0x8a44e2878f111a 0x73469582230456) (w 0x12ec67d8cb70f1a 0x23ac6998d2f1a6a 0x1c0c38f87510f12 0xf2639c82c90dca)) (q (w 0x2c431c81cb0009 0x232425082c70332 0x236c1308927125a 0x7435f874f0f22) (w 0xe7c1af40b18b76 0x2ca2459c5491166 0x341a496c50b0946 0xb2439c8d2f1012))) (q (q (w 0x32e433c49c58e3e 0x33ee35c82950536 0xe84683c1c30a99 0x125c4ad844f073e) (w 0x1e3c32b83cb0932 0x1e24111822b0452 0xf244e28cfb0ea2 0x1b9438187510e72)) (q (w 0xa321e4c71f0592 0x7416349c5803a 0xb2a68ac26119f7 0x65c12f4d338b76) (w 0x34d60e381cb0332 0x23ac2dd8d2d0bed 0x1b9400e87850c02 0x34de404871f0592)))) (q (q (q (w 0x249e1998295124d 0x92c12288ff1a4d 0x23f43c788ff920e 0x1e343c1899d08c6) (w 0xef42308b48933b 0x90c3c781490cae 0x19e4360824503e2 0x1a6415582b30562)) (q (w 0xba417a83350666 0xf2438f8117133a 0x34dc3c2860111d6 0x34cc0e6878c933b) (w 0x1a343c14d338dca 0x90c3c7865702d2 0xac433c86c1048a 0xcd419982ab0566))) (q (q (w 0x1c7c4ce8d3305d2 0x1e1447583c90592 0x18e4496499d9a6e 0x6640cb800504be) (w 0x7345eb82090336 0x1afc3c3874f0f1a 0x34b42a785bb003a 0x1dc3c1811b023a)) (q (w 0xa42002c11702aa 0x1dc06c8207141a 0x211208dc15502a6 0x88c0ab833701b2) (w 0x476104820300ee 0x1c0c00e80051185 0xb24372871f0b76 0x97c0258502800b))))) (q (q (q (q (w 0x36430d828f0946 0x6640cb81570c2a 0x203410180770336 0x88c3c681cd003a) (w 0xbcc1778a03066a 0x1d3c404800505d2 0x16ec38186bf0f0e 0xf24696854f0e3e)) (q (w 0x472025c2c90dca 0x1e3408ec1cd003a 0x28f23a7cd2d0336 0x29ac1228ca90aae) (w 0x17fc3c78d31111a 0x34b408e819519f2 0x210c3a7878b0f1a 0x195c01180a4823b))) (q (q (w 0x237c11680f103ea 0xcdc6988157125e 0x1dc4838335161a 0x7410182090446) (w 0x164c3c681cd1a5a 0xf24381804b023a 0xb24372871f133a 0x1264238895a8e9f)) (q (w 0xa2c1664845892e 0x1dc0aa874f022e 0xba419a8223101a 0x4743c681cd000a) (w 0x1b94381801d0096 0xf2438f85bb0592 0x45c08d4005933a 0x14ac00e804b9956)))) (q (q (q (w 0x33c40ab411b8336 0x98465b811a823b 0x12a145c7030f22 0x32dc2dd801d1a5a) (w 0x2f52025c79104c2 0x72c0e382990166 0xb1c05888db0aaa 0x16ec00e8bd71956)) (q (w 0xd9c3c88261196e 0xa2c02581970332 0x12e3c987030b76 0x1e4465b82e9124d) (w 0x236c66c84a08163 0x17f465b85bb003a 0x65c30b86391086 0xbbc5018ca50162))) (q (q (w 0x1e4c02582e905e6 0x1e4465b86bf0f0e 0x16ec08d404b8e06 0x1c0c3c88261196e) (w 0xf2438f86e5000a 0x241c68640b18592 0x47403b82070446 0x2cf2059c261003a)) (q (w 0x16ec0028cb71a5e 0x46e16487030e3e 0x223429784a909a5 0x65408d85ff0f1e) (w 0x16ec058878b0166 0x34bc3818cb70f22 0x1c7c37280050096 0x2932058c2c90792)))))) (q (q (q (q (q (w 0x1a6447f878f1086 0x12c69780b105ea 0x16ec1e48005196e 0x1b94381871f003a) (w 0x29ac3c740058592 0x2c61e584968097 0x33ba059c3fb1165 0xba4464411b8566)) (q (w 0xa2e1c88cce823b 0x15242a58511160d 0xb1e1e18a568533 0x91c36042998532) (w 0x1ac05442c9849a 0xbce1c8878285df 0x29dc422895b19f9 0xf044ad84948787))) (q (q (w 0x1f428643c9892e 0x11bc47d88448943 0x15561e388248a1b 0x1f0230bc1610d31) (w 0x1dfa35fc803115e 0x1e723a7c7cb0a4a 0x22123c3c5b70b72 0x122c21187810772)) (q (w 0x22162da87a09007 0x3092457c4630f45 0x1b4c38248b383aa 0x76e0ed8af09187) (w 0x174a46dc5711711 0x221247fc4630b72 0xbe434b48858b72 0x249e1b287e0920f)))) (q (q (q (w 0x24b60fb81ef10ed 0x199a4cec4630e75 0x200e401848b0846 0x280e292851b0ef9) (w 0x11ac354803b1021 0x138c388403b9006 0xedc33148038e1a 0x1eaa408cc450caa)) (q (w 0x16443864a0d8bfe 0xee43b84a578b2a 0x2bc6245848f08c6 0x2c1e325829b0c85) (w 0x2cf60ea82330439 0x2d364878b4d0cdd 0x251e48789470ce5 0x19dc5c4c5250d05))) (q (q (w 0x64c0088c30988b 0x248e29589229863 0x3296123824d1441 0x1ea266cc29d0fe5) (w 0x1ef45f74cf18b86 0x1dc42e1877a97df 0x34362308a3a99f3 0x1ea2250c2290941)) (q (w 0x14843be4d2f94ce 0xa743254d318a5a 0xc9c1148d338cce 0x1f43274d378652) (w 0x118c63b4d398e6e 0x34ee231865898ef 0x106a69ec2f90d49 0xa74460441b86ea))))) (q (q (q (q (w 0x1d4c533875e9a7f 0x1dc408c86969a83 0x1a5c56287709a87 0x1a3c2c486a8958b) (w 0x351e27185b09a8b 0x35261a4834309a1 0x3372177c24705dd 0x108c3694cdd824e)) (q (w 0xc9c3f98d3c9a97 0x2c00a8ca08fe7 0x353617c86a89943 0x3362489c9130f99) (w 0x171c3ca4cd98c12 0x354607386bc9a9f 0x19126a9c3190bed 0x315a6aac16502da))) (q (q (w 0x16545334c578a0e 0x35662db87c89aaf 0x356e1fd84030219 0xb8a493c595124d) (w 0x2040a74d5d84ce 0x141c3be4d5f81ce 0x1f640a24d618ef6 0x359618186c09ac7)) (q (w 0x1e026b3c2850b5d 0x1c0a6b4c701053a 0x295e52b878b0b26 0x18ca6b5c4651605) (w 0x35b6008800b002a 0x18aa4ecc12113b1 0x35be008800b002a 0x30926b8c1650d2d)))) (q (q (q (w 0x1e726b9c54703ee 0x34bc3ca4d7588c6 0x127c4934d2f8ee6 0x21cc2fb4d778a5a) (w 0x35ee2e1873a9af3 0x16b26bec87d0bed 0x11943494d7f8af6 0x360e0fb85469b03)) (q (w 0x18a26c2c1e71861 0x2c00880150b1e 0x162c3864d8796b2 0x324c3894d898b1e) (w 0x66c4734c939b12 0x1cbc2e287ca9b17 0x335c3c84d8d9922 0x288400a83ea9b1f))) (q (q (w 0x364e40585f69b23 0xbc26cac2450a75 0xaa41578b990b12 0x1e8c2c487049b2f) (w 0x366e51083ea9b33 0x1e8a6cec2850acd 0x1cc43e686a91722 0x1be42e2870e9b3f)) (q (w 0x1cb40e687c89b43 0x196c03e880c9b47 0x63412a4da58ee6 0x8b432a4da78312) (w 0x321c4eb4da98efa 0x16243984dab8036 0x16e432c4dad8df2 0x36c62dc879a9b5f))))))) (q (q (q (q (q (q (w 0x1d126d9c2ff1995 0x1cba6dac68502d6 0x19c26dbc5bf0b8e 0x1f426dcc67b0b8e) (w 0x1a026ddc7110b12 0x366a6dec66f0b26 0x2fe26cdc0150a76 0x1ee46b74bf9802a)) (q (w 0x19dc21787809adf 0x2e562e18b949b7f 0x190a5fcc79917f1 0x36fc1dc8667085e) (w 0x195a6e0c48b091a 0x32826e1c67902d2 0x5a43224ca18cba 0x35b26e2cc9b0cd2))) (q (q (w 0x37026e3cbf302be 0x93c6b74dc988c6 0x30e45814dcb8486 0x373e124820e9b9b) (w 0x37463b8807d0cb1 0x19dc6e9c15f0d2d 0x375e51f86a49bab 0x34ec0b484630cf5)) (q (w 0x1a140af86a49bb3 0x2fcc0af869e9bb7 0x100c06a4dc79b8e 0x28826eec1430292) (w 0xc1c5fc4ddf97a2 0x17143964de18612 0x118c5814de38f92 0x34ec6298af09bcb)))) (q (q (q (w 0x1ff2578cdc11b92 0x360c19847fd8612 0x11ca6e0c5f9048a 0x16143984dc98732) (w 0x1b2c34b4de78e52 0x142618485089bd3 0x37ae3bf83b90cc9 0x168a6f6c1cd0595)) (q (w 0x168e00881930016 0x92c6f7c4e71849 0x104c49f4df1830e 0x1a7c6b6493f8062) (w 0x37ce47e879e9adb 0x1e326facb9105ea 0x109438f4c07980e 0xe6c0fc4df78ce2))) (q (q (w 0x344a0fcc51309ea 0xd2c19a44f584b2 0x16143e6434b8612 0x9146c183349a27) (w 0x37e6029812c9b07 0x29405483850089 0x37f665a883a9bf7 0x54a6ffc3091125)) (q (w 0x1f43c04e018242 0x323c3324e038cce 0x27e010809e991f 0x2e4a3eac1fd0fa9) (w 0xacc6cb4b9381d2 0x372e1248dca9b2f 0x27fa166c01d0599 0xd5c27249ff803a))))) (q (q (q (q (w 0xf7e2e483de89cb 0x33325aec53116b9 0x120c5574485890a 0x270e2e189c2955f) (w 0x1b8a1ebc0bd07ad 0xd3461946e3831a 0x161e2c388c69867 0x2b92463c1891545)) (q (w 0x11ec3464aa3855e 0x1a3618c87de88f7 0x23923efc529124d 0x23c45648e58b76) (w 0x249e1ab8960915b 0x240a07bc3f301ed 0x2465d49038b12 0x2b962e28bd692c3))) (q (q (w 0x34d25ebc5eb1a55 0xc7c4914cbb82e6 0x128629684a09247 0x12fa666c31f19b1) (w 0x14b410244bf8b22 0x32fe00e8cbe99b3 0x2492695c3190649 0x5cc12f4925862e)) (q (w 0xa660c7829884bf 0x2932473c52711cd 0x176c2cc4d358a4a 0xee23e803a8b33) (w 0x244223ec01d1b49 0x16d452649118a46 0x36962fa8daa949b 0x23fa619c3571865)))) (q (q (q (w 0x120c5ca48ff8c02 0x249e1c08926972b 0x32fa29cc5e50a71 0x182449245e598b6) (w 0x2ce04780b2924b 0x34d214cc2470531 0x17bc2cc4cbf8b6e 0xc5629783148b33)) (q (w 0xf4a2dec5bd1221 0xe642a643d386aa 0x264c2784911873e 0x36ae04c83349a6b) (w 0xb45d54e059bba 0x7b46184bab9582 0x1c7403e89da83db 0x8b464049db8c9a))) (q (q (w 0x382640884889c0f 0x2b9465581190d45 0x383628387a89c17 0x1932707c07d0909) (w 0x171c32c4e118b82 0xd1c2b24e138c9a 0x385e67486c69c2b 0x386624c8a4508a9)) (q (w 0x55270dc613079e 0x2d1c38f4e1d825a 0x2d1e17a83dc8e3f 0x387e39084690d21) (w 0xbc2710c0530115 0x2fba711c2ff05fa 0x1262712c2ff05fa 0x111c5794e27937e)))))) (q (q (q (q (q (w 0xd943cd4e29892a 0x54a715c40b1676 0x18da710c1571c42 0x24f44e644ab8956) (w 0x382c3ce46378932 0x1e6a49ecae50ffe 0x1a02705c6a10232 0x1f12716c78b084e)) (q (w 0x22b2717c7cb0a46 0x2ea4021405f80be 0x12645a181149753 0x214618488509687) (w 0x1932718c2590ad5 0x8c41984e3388f6 0x255c4194e358612 0x20ce1e088710726))) (q (q (w 0x11f6391847d0f51 0x28ca318c63106bd 0x14943bc4e378bae 0x38ee12c8ae49c73) (w 0xcda358c6b10435 0x353c3914e3d846e 0x38fe08c8b949a9f 0x3362720c07d1901)) (q (w 0x2ddc64c4e4380fa 0x391e6148bea9c8b 0x7ae10e81eb1bf5 0x1922724c1690c9d) (w 0x5b43174e4b810e 0x5ac3384e4d983e 0xbb453f4e4f8e2e 0x394e36987209ca3)))) (q (q (q (w 0x54a72acce90c55 0x35ec3a14e578252 0x4a409186329af7 0x18aa72dc12b1cb3) (w 0x1d0a72ec12b0252 0x166c5e94e5f8b8a 0x3924339459b8bee 0x20ec2e386c49c93)) (q (w 0x397e72f87169cc3 0x42a6c0cd810e75 0x15aa47bc10f11ee 0x4ac31a4caf995e) (w 0xd943bf4e638252 0x399e11a8bf89ccb 0x39a63a085230e85 0x2cec2058e650f89))) (q (q (w 0x39ae00e89aa9ccb 0x1f022c3c2a50b0d 0x14a43bd4e399c72 0x190a71cce390a46) (w 0x3962736c16d02d6 0x39be616812b02ca 0x355434981630c9d 0x10741f1836e9ce3)) (q (w 0x344758957140a 0x1e6c241877886df 0x2eae0048baa9ce7 0x39d63cf84830ef9) (w 0x2f9a73bc4830cb1 0x16845f3cc410906 0x39ee2b08a6a9cf3 0x28ca73ec1610c65))))) (q (q (q (q (w 0x39fe21d843313fa 0x89e113884f0021 0x23aa427c579142d 0x10ec65e4e818932) (w 0xd1c1a184149d07 0x3a1e49383ce9d0b 0x1512744c49711d5 0x1522745c4b5096e)) (q (w 0xdfc1ba4e8d8a2e 0x1c7424187209d1f 0x1a5c4d0871c9d23 0x39dc32a4e938ee2) (w 0x3a4e6b08e929cef 0x3a56061805312ed 0x3a5e34b84830d35 0x10e43df876d06bd))) (q (q (w 0x10ec7424e998876 0x381e03e8e069d37 0x199c37b87310fa2 0x1be237bc7810f9a) (w 0x1c3c32586d91c82 0x5c4bb4e9d8e02 0x37a74fc00d0026 0x58432140018002)) (q (w 0x2a9e0778aa681bf 0x39e2750c11f1515 0x39e621085ed0bbe 0x3a8e09080691515) (w 0xdc40ab802b09ad 0x5744604ea581de 0x3aa61508ea78bea 0x141c755c4830f39)))) (q (q (q (w 0x39e26b0ce751ac2 0x10f44c5897d0542 0x1d2a73cc98911d6 0x17b42fa85df1a82) (w 0x17b4150898c9d5b 0x240768e20931b 0x151426d898c9d5f 0x262421e898b0842)) (q (w 0x25ec74f8957073e 0x2e82758c06711d6 0x17d62f685f509b6 0x104c4c684dd1ce6) (w 0x14c0ab898d81b2 0x39d403382a10842 0x2e844c681529743 0x39d403382a10842))) (q (q (w 0x5cc4e286b2931b 0xbec2ea41738bda 0x67c0b984af02fe 0x12c415085e70bbe) (w 0xc00041738aea 0x217c313861f02e6 0x12c415084e109be 0x25dc75781fd0ae6)) (q (w 0x136c26e8e731d4a 0xe5c73b898d131e 0x23ac4bd8e9f12ae 0x39d475680671d2e) (w 0xe21082a112c6 0x5ce3ce86cb0e41 0x120c3bd86cb0e39 0x3d408b8a6502e6))))))))) (q (q (q (q (q (q (q (q (w 0x2a9c4bb80ed02a6 0x172475880031232 0x10f44c584611cf2 0x11c474b83a112fa) (w 0x23ac4bd8e9f12ae 0x5ce6648e891312 0x255c2388ea71d2d 0x25ec74f81731292)) (q (w 0x10f44c5897d0542 0x5ce744898911d6 0x3a020bfceab0ef5 0x3a407a417382e6) (w 0xbee47e8e74833f 0x19da241c0771901 0x5cc42144dd884e 0x5740b3864482e7))) (q (q (w 0x15ce076863c89c3 0x126206fc0df0cd1 0x210c47581730872 0xd4c077836e82e7) (w 0x59c00c436f86ae 0x1a2c40b83328aeb 0x16bc28a856a8c3f 0x22c231ec57907c6)) (q (w 0x1a2e0c8818b056e 0x1ace34786cb0df1 0x1cb240bc4e31615 0x258e348872b135e) (w 0x32a44c6c1b3188d 0x210a4e2cc8d09c6 0x5cc47584990876 0x133c7188a5a82e7)))) (q (q (q (w 0x172c7488221032a 0x1874043812b00b2 0x10044c485ed18c2 0x25dc06c8415142a) (w 0xd7c1fa895101da 0x1244421895f1d3e 0x5cc1cc897b11d6 0x1b2c7208d429743)) (q (w 0xaf419b4ca99d2e 0x32a41118cc9930a 0x5fc48489491be2 0x56c4be89890542) (w 0x5cc47583cb1cee 0x319a484ce971316 0x150c4c24c678bce 0x27746f880110066))) (q (q (w 0x12a45f38c671292 0x11844848e911396 0x29b450a82f71d2e 0x2544076897712fa) (w 0x257c74f835f07ea 0x25ec47584911086 0x2e8453281730732 0x4ac3658e909213)) (q (w 0x24241e78979022e 0x25dc17b8e9702fe 0xd7c1fa895101da 0x1244421895f1d3e) (w 0x5cc1cc897b11d6 0x2f0a484cba114ca 0x3644ac8e731796 0xa840b988431032))))) (q (q (q (q (w 0x2fac36b49599312 0x262c4ac8a65010e 0xdbc2b98add12ee 0x210c4848af906f6) (w 0x23ac2488e9f12f6 0xdbe4be81730732 0xbe450a852f05f5 0xbdc1af8e9707ea)) (q (w 0x118474f897b1086 0x5cc1cc88eb0922 0x262a17dc0671292 0x39d473b8add0fc6) (w 0xbec1e283c706f6 0xdbc0338949053a 0x3a7c4bd817f1086 0x5cc1cc88eb1312))) (q (q (w 0x1924748436f92fa 0x25dc1e7807f1bea 0x28d453280ed144e 0xfd42008ba112a2) (w 0xd7c4af82fb1d2e 0x3a7c4bd817f05ee 0xe64475849108c2 0xbee421836f02e6)) (q (w 0x16ac2b78d610b9d 0xdbc17d83c50706 0x179c2ef84610922 0x23aa17dc17311d6) (w 0x3a7c4bd8843129a 0x173e754898886df 0x3a5c5538ce912ed 0x39dc42185730b9e)))) (q (q (q (w 0x10cc4c482a10fc6 0x23ac3f18e770726 0x3a7c4bd884302e6 0x18422e7c9890542) (w 0x45c48081d10002 0x2ee44bb8153015e 0xbd44c482a11086 0x63a9885f0d86)) (q (w 0x262406c84130be9 0x3a940008a4f1086 0x11b425684db09be 0x4bc001898f08d2) (w 0x255c1cb8e9100ce 0x5fc21089431ce6 0x39dc73a89890542 0xbec24a84330726))) (q (q (w 0x5cc74f897b1086 0x2a74752400191d6 0x3a8c545811f12ee 0xe7473980011d2e) (w 0x108421989571286 0x252403389cb092a 0x23ac07982a10b9e 0x3a7c4bd884302e6)) (q (w 0xdbc73a897d1312 0x10f424a400185f6 0x210c47580011316 0x1254475400185f6) (w 0x17b42ef82a11886 0x2eac74a40039312 0x3a4536882702a6 0x2f9c001898b087a)))))) (q (q (q (q (q (w 0x25f442188eb0002 0xf8c51a400185f6 0x1252001c43b1502 0x23ac00080678876) (w 0x15aa000c2fb1086 0x55a0b9c3f50802 0x2e0a0bfc92f01e2 0xdec20a41d181de)) (q (w 0xcd415f88de85f7 0x1d941af436f866e 0x5c13d446d8f72 0x23f2256c349068e) (w 0x8b424144df85da 0x173e14d88208907 0x25e22efcc551205 0xfd450a45e78256))) (q (q (w 0x249463987308bdb 0x4b40768bda8beb 0x23f46b7464998c6 0x60c31d83c505da) (w 0x211c41d8181030a 0xb442346c381de 0x206420e81570fc7 0x1924237811f0d86)) (q (w 0xcaa361c39908c2 0x3c0fe8a9f103e 0x3a7240fc80100b2 0x17d61e5881f0bea) (w 0x198432c828b0c99 0x87415a82290caa 0x37a145c0010446 0xa2c2fa80df89c2)))) (q (q (q (w 0x48408b84610796 0x2d34400805300b2 0x1724400832a8517 0x368c16545f58c1a) (w 0xad4115872d1a7a 0x44008223043a 0x19c40ae8690903f 0x217e2c4870e9087)) (q (w 0x207c2fa88151085 0x20045a6828b0c1a 0x48402c8053104e 0x17242fc85b30d86) (w 0xcca145c499022e 0x6040c286b7057a 0x17d60ab882701de 0x53440c87e30839))) (q (q (w 0x11bc08f813d0bea 0xa1a2fac3990c92 0x1a4c15d830d09ea 0x24cc11f80110e2e) (w 0x3c08b8c1b153e 0xaee02980590242 0x1d0c27ac2f51bd9 0x16246cf460d8d26)) (q (w 0x3202361c0010bee 0x32ea3f1c7cd1c06 0x734148875f0f66 0x1ece2c482cb127a) (w 0x1c043878e410c95 0x20563f187b31003 0x351240fc0010bed 0x330440f48eb85ea))))) (q (q (q (q (w 0x17f417a86a89203 0xf2c40a88eb1202 0x1c745ca872a902b 0x261415e48eb8e42) (w 0x88c6f88cc89203 0xaec15a88150c1a 0x400e8121022e 0x18364a386fa8577)) (q (w 0xa8416581cd0d05 0xba415a87e31002 0xcdc1998223047e 0xf2c15d82950c1a) (w 0xaee000801d022e 0x1a4c3a18d0f0e89 0x1aa2306ca9f047a 0x1a3a481c7cd0d96))) (q (q (w 0x1b0a484c70f0d96 0xad448189090bfa 0xaec1e7860d116a 0x36450a88eb003a) (w 0x209c1ae83f50806 0x1bac6318a8f02ae 0x3c090805900a6 0x16cc230828b0bea)) (q (w 0xe6408b85c90bf2 0x105202cc0010932 0xe0c1bd85ab0ab2 0x1054264863c8517) (w 0xc42785ab001e 0xd7c547864907ea 0x16465e828b05ee 0x1662e484990732)))) (q (q (q (w 0xaee5d7817d02e5 0x54c63180ed01de 0x202c57e45f580b2 0x23ec4d88d6f0516) (w 0x60c31d8bfb108e 0x18fc0c08177030a 0x12640a980ed01de 0x17e42fa846f08e2)) (q (w 0x17d600080590b92 0x1a4c3a18e3f0e6d 0x1f22306c7170e76 0xc8a31eca030a3e) (w 0x2494398432385da 0x1e72191c3230df2 0x4643d946499be6 0x192c32c86450cce))) (q (q (w 0x58433446c3990e 0x321c114832309c2 0xbb43614323969a 0xc8e5a683230c9a) (w 0x466083af1a85 0x1ece15086828d87 0x205440087e31902 0x1b0e64383b30d86)) (q (w 0x88c36183af0e39 0x5cc2648d83184a 0xd84191860d0eea 0xc50a84151982) (w 0x3a403b83f50abe 0x18741d983cf01b2 0x36c0a9815518c6 0x16cc23086eb0932))))))) (q (q (q (q (q (q (w 0x25e400785c90bf2 0xc8e00080590bea 0x88c361c1cd19b1 0x23c3bb87b50e4e) (w 0x17f46c947e391f6 0x275c6608c870dee 0x1584268828b0002 0xf3c1c1837b082a)) (q (w 0x1dc4eb8c870fc6 0x2fac23884990c3a 0x17d44bc832308de 0x17242fc85b300b2) (w 0x248c39440598002 0xa420e428b8df2 0x2bfc3a1402d805a 0xc8e3a286930e76))) (q (q (w 0x1f422facb4d064d 0x1df237bc5fd0bfe 0x200674987e38bfe 0x1de240ac58914cd) (w 0x1a0a475c7810b0a 0x1ea43a187cd1ca2 0x314c5004903803a 0x24ce3ca873b0cf6)) (q (w 0x24f637d85930e81 0x1d0a4a1c0011301 0xdd24a3c7a9106e 0x250c4a34375805a) (w 0xbb46b48326928f 0x1dcc32a873702da 0x252602c830f003a 0x18ec36288150c69)))) (q (q (q (w 0xf9c01681211462 0x3a4536815702a6 0x42d9845892a3 0x16cc4e783b092b3) (w 0x25641ea87db0002 0x14942fb8d990722 0x25243edc9511206 0x7423a85b308c2)) (q (w 0x240e0008059061e 0x391c0ab86db1209 0x1b6e0c682511852 0x152436d89f9056d) (w 0x156423985af073e 0x13b45fa83e707ea 0x17244818a9109de 0x3a2c4e0805908ea))) (q (q (w 0x5a424546db8bf2 0x1dcc32a86771b7e 0x187c2b549038002 0x1324076877502e6) (w 0x172420a841917ea 0x1a0c1dc8b488c3f 0x252600087a90cc2 0x25244a18dd11019)) (q (w 0x30ea406c01d1206 0xf544068b7512a2 0x16cc230888f0c3e 0x187e00e805908ea) (w 0x1804481c59314cd 0x32645fc8ca318ca 0x16bc1558c4d1876 0x187c5488bf50ab2))))) (q (q (q (q (w 0x88c125823f13ae 0x1b6c6ff85170a92 0x7402c84750b92 0x42fc8e8b1382) (w 0x330407a89d68c3f 0x162453f85f71726 0x1cdc3c0870105da 0x400e85b30ee6)) (q (w 0x17242d987db0db7 0x44478ce9003a 0x37fc1278e8c8fb7 0x1dec62a89449293) (w 0x25624a2ce39003a 0x251431d86c50722 0x15245ae822313ae 0x11cc14c839f03be))) (q (q (w 0x2fd41ea83e707ea 0x33a44a487db1522 0x118474589c10c3e 0x16423a85c90bf2) (w 0xaea2a4c00103a2 0xfd4674841901da 0x15241cc847307a6 0xaee02c847503a2)) (q (w 0xe442d98acd155d 0x29ec3d745498002 0x400e85b30e0e 0xe640b988468c3f) (w 0x14ec0088ae31442 0x7044a480150016 0x23c4c28517184a 0x17e41278b771602)))) (q (q (q (w 0x1cdc17687968fb7 0x196a4a4c30f108f 0x5b432a4951976a 0x1ea24acc7730e6e) (w 0x257e39e87ab09be 0x25de32c816d0e75 0x20824bdc16d0cc1 0x36a46404821803a)) (q (w 0x18745f589d700ee 0x1dec35e812119d2 0x120c4eb497d8002 0x18745f5865b0907) (w 0x1ea4363812119d2 0x20424c4c0010f56 0x12344c5c3b71caa 0x7444be89890c02))) (q (q (w 0x118400085c90ae6 0x7444be498f88ea 0x273e2e4897d8ae6 0x198c07481690d09) (w 0x18ac0908ce902a6 0x1874241865893f3 0x1b140908ce917d6 0x120e00081d10a92)) (q (w 0x198407481690d05 0x18ec0908ce902a6 0x26244c589f90906 0x273c2e4857303a2) (w 0xaec23a8461131e 0x74441d42bb80b2 0xee42a441d199d2 0x17242b981d08907)))))) (q (q (q (q (q (w 0x11d423084830c9a 0x1c8c395871d0e42 0x1662e482bb00b2 0x19dc0e8c2a51041) (w 0x10ec21e86030f02 0x2e52152c7730e6e 0xe4429283ad123a 0x31cc30642bb8002)) (q (w 0x3a2c05982f70446 0x17e423084910872 0x2ca241c0590b92 0x11cc39e839919da) (w 0x1641fd85f90906 0x152608b8b948907 0x187407680ef0c65 0x247608b811902a6))) (q (q (w 0x262e639888b172a 0x2144eb822b1bad 0x31cc111898b0152 0x118423c83230742) (w 0x28424c5c0010722 0xbdc236873f0a0e 0x1184443898b08e2 0x10ec24883fb0b66)) (q (w 0x239434d498b8872 0x1e7c17b88870a0e 0x10ec230898b0f32 0x221c0e8498b8872) (w 0x262c3a187cd0d06 0x1642e4843b087a 0x164152846112be 0x57434b41d18906)))) (q (q (q (w 0x10f421c82f70cee 0xa963b987770e6e 0x17dc6cc8e3f1a89 0x742d988870907) (w 0x1a8a4c5c0010a4a 0x262c341898f82ba 0x10e474582f70c1a 0x1184248843b087a)) (q (w 0x183602c85c90bf2 0x1c1a30fc30f0c3d 0x187c54887a714de 0x1ea418783990a4a) (w 0x16cc30684730f4a 0x744152801d07f6 0x3202306c00100b2 0x1a944eb80770456))) (q (q (w 0x45c08c891d02aa 0x1a6a30fcb950002 0x187e30f867b02ba 0x187c23888fd08d9) (w 0x10f41fd846105da 0x1cfc17b461f8872 0xbdc4c7491d8646 0x247430f87b50d06)) (q (w 0x18344af843d0872 0x74415285c908c2 0x350c27a41d180b2 0x28fa27ac77b0d2e) (w 0x36642fb460d8002 0x400e84828c3f 0x1e8c71f86a88907 0x29ea241c4830bfa))))) (q (q (q (q (w 0x120c3e6870f0bfa 0x8fc4eb8cc109ea 0x10e474580b305ee 0x16cc23084910876) (w 0x7402c85c90bf2 0x16a422b498b8002 0x32644c7cb7b16ea 0xe644e080b30496)) (q (w 0x11cc3d28dff06a6 0xfec2fc898b08ea 0x187a0e8c1d100b2 0x187e00086f7003a) (w 0x4643528d4500b9 0x42d9861f172a 0x1bdc53d870e9317 0x200431e898b0f9a))) (q (q (w 0x2006000801d0b66 0x17fc28f8a7b0e15 0xbdc2368e990eee 0x10ec21c880108e2) (w 0x741fd85b308c2 0x402e48018002 0x3b4077898880bb 0x1ea45ca811702a6)) (q (w 0x200423a87950ee6 0x1642e4846103a2 0x19dc22186da83a3 0x28744ac816b19d2) (w 0x10842e487710e6e 0x343236dc601090e 0x1982400c0010c02 0x1d0c31d816d18ea)))) (q (q (q (w 0x47c72689d71902 0x55c0a980770242 0x24f24c4c00101d2 0x275a4c5cdbd02d6) (w 0x3b403b8e4d0bca 0x273e000815302aa 0x1a0a508cbbd0e75 0x2e5451ac74302d6)) (q (w 0x2a444e781171422 0x1184400898908ae 0xe641ad835308ea 0x20061fd848708e6) (w 0x1b6a4e7c0011475 0x17e405982231002 0x11cc1cc84750b92 0x74402c83fb090e))) (q (q (w 0x200630088468db7 0x192251dc0010915 0x222a51fc73b05da 0x27e4726874518ea) (w 0x54c03b811f0d9e 0x27e6074898902ae 0xe444fc8a1b1b69 0x237431d49f98002)) (q (w 0x1a0c6748c7501d2 0x1d0c0b6816b0cc2 0x10844e78a3f13f2 0x16cc23086db1002) (w 0x16424384750b92 0x6236dc1d10c02 0x5400881cd1c86 0x263c61d8bfd0016)))))))) (q (q (q (q (q (q (q (w 0x6f4111823f13ae 0x1f6c4e080b31bfe 0xd4c00e85c90bf2 0xfec239839906b6) (w 0x1f6e000848708ea 0x200600086010915 0x1e04380858915f9 0x1df43bd801d139f)) (q (w 0x373c61d49f98002 0x5a432a8b771a22 0x20044fc84430cee 0x35ba4fcc42108c2) (w 0x2ddc5ba8dcb16de 0x34446e78d6e949f 0x20445bb8a4f08ae 0x1f32527c487076e))) (q (q (w 0x293c244485f90be 0x11843ed860113f2 0x11cc1a984750842 0x1641fd81d1090e) (w 0x2e520e8c0010db6 0x1be2161c3910586 0x17e40598223124a 0x210c21d87310fb2)) (q (w 0x1c9c21c82f7087a 0x10e417b89630b92 0x1b6e2e4872708c2 0x20ea3edc0ef175d) (w 0x54c4ec8c75023e 0x393c0b680e90c9a 0x11d4391848b0e2e 0x16421084610db6)))) (q (q (q (w 0x17240e887170c06 0x321c53d46db8002 0x10ec39885fd0df2 0x27e600085c90b66) (w 0x275c4fc898f08e9 0x6f4122823f182e 0x17e44e080b3070e 0x172439387d907f6)) (q (w 0x29a4019498f8002 0xdbc4dc823d0492 0x1ca415d83bb0c9a 0x19c437c82a1103a) (w 0x10f421c82f70e62 0x10842fc84610876 0x26e639683910e4e 0x26e439183b70575))) (q (q (w 0x1c84230898f0e5a 0x1b6c2e4872b0a4a 0x172402c81d10e3a 0x7461508ba280b3) (w 0x17f442685891bf9 0x3a142398e990a4a 0x5c1a7874d0ec2 0x16400683510026)) (q (w 0x16600085b30b92 0x11e215dc83905ed 0x16406d8a6b0bda 0x744fa45ed8dd6) (w 0xaec2f646db8002 0x175c631498f8eee 0x318a4dcc5fb18be 0x1644dc40038006))))) (q (q (q (q (w 0x239c25e87b09373 0x14bc4e18a6700fa 0x30940e688870cba 0x1ed465e83cb04a2) (w 0x62c0c784b50f32 0x744dc82bb0932 0x16463c89d7131e 0x31f225ec0010582)) (q (w 0x64465e83370a2a 0x126415d8c5f0a7e 0x15cc25e85ed0bf6 0x1af225ec2c100b2) (w 0x267c67480a9005a 0x175c23983990742 0x15cc23a805918be 0xd5423948e78446))) (q (q (w 0x239c4a2498f86a6 0x31e44eb85fb0a5e 0x1cdc25e82c100b2 0x1642fd49458002) (w 0x192c481865e933f 0x744a382290cc2 0x140c5438458928f 0x41c881cd15ca)) (q (w 0x27e6016808a9373 0x4160894713ad 0xb40748092928f 0x15344a380a90386) (w 0x14bc63c8c730446 0x2ee45c186c48127 0x734250865919d2 0xe7c1d080930f3a)))) (q (q (q (w 0x285423983d50732 0x267c62f852f0bae 0x263c23a87ff08c2 0x251425e830f0ae6) (w 0xb0402c8c7913ae 0x25ec3d440938002 0x1a0c63a863a8943 0x251e250816b19d2)) (q (w 0x1ffc23089b90f52 0x251425e857308ea 0x16463c89d71982 0x404982ed0582) (w 0x88c5eb85f6928b 0xdd24bdc001003a 0x25ec2fd80a90a5e 0x1c1423983990742))) (q (q (w 0x3a4536841d07ea 0x1e745088977039a 0x1ffc04989450f2a 0x330425e830f131e) (w 0xb0402c8c7913ae 0x461740938002 0x25162bd8a2686eb 0x164c2fd852f0e81)) (q (w 0x1cec39e86fb1cd6 0x31e44eb8cc10126 0x425e82c100b2 0x19f40b3865a8127) (w 0x4844fc497b9cda 0x27e6074815302ae 0x2612527c87d14cd 0x1dd44068c7d0446)))))) (q (q (q (q (q (w 0xb044eb87ff111e 0xdd2406c0010c82 0x326400c860102d2 0x30ec005801117e6) (w 0x27e44068d111912 0x29ac63c8dff0ae6 0x4f441481c2901b 0x203412783350a9a)) (q (w 0x11cc1ad83990742 0x190450a85d707aa 0x24c6ff8a6b0a2e 0x263c23a805908c2) (w 0x14943a14093897a 0x14943b844bd8e6e 0xe64476480d8f3a 0x27e624e8e3691db))) (q (q (w 0x29965488a811b91 0x29ee3b98b950f51 0x29fe5be8ad90c95 0x197c651824f1309) (w 0x32246ff8a7f0b26 0x37fc6888c98950f 0x2f420d4a9d9912 0x2c340e140bd8012)) (q (w 0xe7c1cc824f0a9a 0x164c382441b8742 0x16bc05e8514959b 0x2f61fa84010ad2) (w 0x18c2571c05d0e89 0x452e4631914a 0x32ac59285d294bb 0x280c31e877a95ff)))) (q (q (q (w 0x36ec47e885e9407 0x1df457e877a964b 0x17da5a4c001003a 0x400e86f71406) (w 0x2e0e04982c10ffe 0x11bc2388ac90c61 0x21241c889a11a8a 0x217c4058dbb0a0e)) (q (w 0x1ffc02c84611706 0x404986f70582 0x25f6160897c9707 0x2e8600e86f714cd) (w 0x1a0c41380e91609 0x1f243e683b71472 0x2d240008ba10f52 0x141c1614a399406))) (q (q (w 0x2c946dd885f0587 0x11845c18a391092 0x24c50182c10ffe 0xb043ff8a030c3e) (w 0x465a461f8126 0x6442598c7c9473 0x32f45a085aa960b 0x1b6a592c46f08e2)) (q (w 0x21125a0c0931406 0x1dea4eaca1713aa 0x38fc3524b499bd2 0xa545a24b838f92) (w 0x2d245c1822b0d72 0x1a8c47e86a4968b 0x24741768b450232 0x2c5a48ec4610dd6))))) (q (q (q (q (w 0x18c4274836d0ab6 0x11bc2388b2505ee 0x31844eb891d162f 0x32f404982c100b2) (w 0x211a48ec0010c3e 0x1d12423c2c10ffe 0xb0c3a1431b8636 0xb0e17687370e8a)) (q (w 0x2c0a5a2cce90c75 0x2e543e487a9128e 0x9cc0d78576928f 0x28ec1f8882118e6) (w 0x17542e9850b003a 0x6bc4148db4835f 0x23f43d586d10f6e 0x18bc0aa41af8a9e))) (q (q (w 0x4115822f13ae 0x5ac4c4868284e7 0x1f243d48273106e 0x1ffc4a38117035e) (w 0x211c18d85730582 0x1ffc2cb85eb0586 0x118448e84750582 0x6be5a0861f0126)) (q (w 0x9ce3bc85930e01 0xc6e3e085930e1d 0x34d21f8c99313a9 0xb043ff84610dd6) (w 0x187c65e81af0126 0x24c3ff846107e2 0xb040d7861f197a 0x15de176893c87e3)))) (q (q (q (w 0xfc60d78b4107e2 0x106421f8a710ad9 0x13c42308992887f 0x187c04982c10ffe) (w 0x28541fa847306b6 0x15dc0d783f1131e 0x13c20d7c1af1682 0x180c3a243f1997a)) (q (w 0x24c0d784f18bfe 0x175c26385aa835f 0x156c58a45778802 0x2c94274836d1512) (w 0x15dc23c835f0c62 0x318a368ccbd18c2 0x2f602c86eb017a 0x116413983910635))) (q (q (w 0x208600e84610bee 0x41ea85fb0a32 0x1ff609087fc908f 0xbdc1bd88470829) (w 0x36c24c86d1017a 0x17ec65e82c10ffe 0x159a368c0590c3e 0x211e2d58775098e)) (q (w 0x27c448ecb950c75 0xacc6ee81170242 0x15bc2e982e90666 0x25f423983a1108e) (w 0xb043ff84610aee 0x344402c85fb0ae6 0xf54410457788ea 0x263c2bb8a150002))))))) (q (q (q (q (q (w 0x1642fd85190da2 0x6bc04982c10ffe 0x13242b245778c3e 0xe0c42246d18b56) (w 0x32f450b85ab0dd6 0x1f0c2c987109043 0xac44b9820e908f 0x251e2c9864a927b)) (q (w 0x25ce6308cbd162d 0x187c02c84611706 0x18042ff87ab0efa 0x2f24bec0930aee) (w 0x1ff431540bd8582 0x35418480ef066a 0xacc20a8d6f07ce 0x2a241bd88190562))) (q (q (w 0x15ec05e82f70932 0x1eac4be88210802 0x32f42bb86010bfe 0x2f630f8093035e) (w 0xfd420086d10829 0x24c2308a3e835f 0x1bac5d94577817a 0x1e6402c8973035e)) (q (w 0x1e72368c61f017a 0x1b44410856f11b2 0x17fc16087ff08c2 0x187c04980bd0f3e) (w 0xacc0908ddc8da3 0xccc3628bf903e2 0x15cc4f88d11066a 0x187c2bb8cb31bc2)))) (q (q (q (w 0x1ff605e86d108ea 0x24f45fc88510a69 0x15ec05e84750bf6 0x263c3fe809307e2) (w 0x1b4402c861f0aee 0x2c542998ada8127 0x43eb40bd8b62 0x1236000848c8aef)) (q (w 0x1ed230fca5d0f69 0x1ffc27a46d194ce 0x2e4442f44f58582 0x29ac37b86db1a8a) (w 0x41608c6113ae 0x1f5c241879c8faf 0x1ffc2308cc109ea 0x24c63089d70876))) (q (q (w 0x120e00082c100b2 0x6444528b391609 0x14644a986be89eb 0x23ac2fe86da8faf) (w 0x364a3fec7710f02 0x208600087d7003a 0x17f43548e3f0f99 0x1ff63eb87fd1042)) (q (w 0x1e8c3cd85fd13a5 0x120c1cf87d70ffa 0x10e427a845f12ae 0x16423084910876) (w 0x24c16087ff003a 0xc3c36d44838002 0x1f5e17689b889eb 0x13d23fec05914d5))))) (q (q (q (w 0x137c42f48219406 0x1ff44108dbb10fa 0x28fa26fc48308c2 0x16423084df14d6) (w 0x208670687aa89bf 0x2084593847f0d09 0x1ea2452c0010baa 0x36d2475c7ab11fa)) (q (w 0x1f224b9ca3b11fa 0xb0c4af89731436 0x2a445018949147e 0x1ffc23084df0886) (w 0xe641ad84210582 0xc3c04983fb08e6 0x54a161c0010906 0xb043ff80011456))) (q (q (w 0x1fc040817a89bf 0x45c2b781510ace 0x122c4bb8aff0ba6 0x137c39d879505da) (w 0x28cc1ea89fd07ce 0x108416087ff0c82 0x1642308001061e 0xb0c241809307f6)) (q (w 0x1cdc503867682f7 0x137e000830f0ee6 0x1f5e39e87d70f51 0x8a42a681c30cc1) (w 0x1a0c0b58c730446 0x70e3eb82ed1372 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95),(1,5050921703014441269886774054240412),(2,14362820694),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1531967),(14,516155),(22,118761685377159),(25,8781695141208057561256),(27,102265051635847),(28,9150454358653925695640),(29,74959156848846727807688736),(31,828755250638954631),(37,1126026914797846614),(44,138005018550487),(45,64684394240824845022716050),(46,64878770241595),(47,74962293218733703799603368),(51,136904298954967),(60,9187505493131415617730),(61,544998783004925981),(65,8781442908838572466311),(71,132507124932784),(73,8966113034102176759867),(74,7084252339176946802713),(75,71938244396500787288752267),(79,114910240563337),(88,132506252443793),(89,72846562277375322143342768),(94,616564265785070719723181252806),(99,3800425643785434161174),(100,11745337483),(109,15101264077),(111,702645114417717281),(122,11745280145),(123,1080987619922960528),(124,1121530463808970936),(141,1121530462734917785),(142,851243555451494426),(152,1008885488952279121),(153,4501523517975896342554),(185,1094498969097773234),(187,873790146729820294),(188,873792345753075846),(189,74962366929140559843426363),(190,124804368777350),(191,117657945882758),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(201,107214464712872),(207,118209245290641),(211,95668787273862),(212,126455112851590),(213,126455515504774),(215,619045284241119220962984386773),(216,39549157744366023161490262293113553030),(225,102856238995851287365991759298736050781934565358709228047987859503),(228,2170465435547780508135207559380998),(232,4827785482278861670435830018285590),(233,10994520702001000833034),(237,9224218816400803995787),(238,95669055742090),(239,102266125508746),(240,102266259726474),(245,4827649293459813953034050209955974),(246,1067478468093370536),(252,131957301321870),(253,584376614251204040031361687691),(263,136902151110825),(268,792729753094307879),(274,122105197422654854925770786),(275,589328374592813001318297878667),(297,8855301948225745174700),(301,32439284441130),(303,2028404386284037923462673126735878),(309,102266662445202),(310,133053390684339),(311,133052988022930),(313,15436013646),(317,9224466535823135162514),(325,8486339975326143471630),(332,75264524673627466696597649),(338,547235089522825930720517144609),(339,14429692051),(346,95663820357678),(349,72846193360510446021918877),(351,136351858401432),(353,73450766932764504345804859),(354,1099011912359174291),(355,8892357580805304238225),(356,8892294512816187121750),(357,549472143847800858),(358,549471593488007194),(361,106115422945461),(362,8781690607368437612679),(366,12885639231),(375,8892267487368790024334),(376,1116991675178483832),(377,963829149901381707),(379,8412728729037172129949),(381,972895731106586825),(390,105565801365660),(391,15033958529),(394,5050916748227246663339448310652960),(397,15436013674),(398,8781690634858845749382),(401,1080969474154692667),(412,106115489931431),(418,1663114),(421,990898032504709268),(433,1121523863517593781),(435,1089988765688963158),(437,118761685950611),(439,9150454357554413928600),(441,117661167575174),(442,4722803382616336891921),(444,589328374592853540312551121064),(446,6826088037025628405894),(454,648561780674912271),(455,9261310487122358526118),(457,8412728724089973784721),(458,1117024664621220008),(474,864790096045735999),(481,9187505493130475708561),(484,9187505493132220842129),(488,131956429430928),(489,123159598211216),(491,6936818040514165268627),(492,12013748371),(494,544998782937825309),(495,1121529911972421813),(496,9224471048769685340372),(500,133055269994707),(501,9224466535823403532434),(502,133055135768722),(504,9187577558973267247304),(523,1080987068824666158),(525,9187564037727346761873),(533,1013422628717961364),(536,846763051541749900),(543,5071218968503064168169482772619450),(552,9187505488733100589209),(553,8265118743802924302488),(559,68917073748281861346967709),(563,9150675030637351862389),(566,1080980472493310064),(570,15034196124),(571,8412683683694915035271),(573,508960090313981969),(574,8264979093723850080303),(575,4501537040870077489214),(576,517964540790104138),(577,8966131051249465311291),(578,463918595744325646),(582,576514084792041504),(592,1008885488482263073),(593,194621209362531),(594,14429921343),(595,16242229475),(596,1982691),(597,34458149440692921592774690),(598,137455262523578),(599,299616854756740847033538379810),(606,12885811264),(607,3948071662766516789327),(608,4243233079294842822703),(609,4058752127206894788655),(622,684613669787197518),(623,8265006119719392706638),(624,702640711069343769),(626,132506655137993),(632,16107700353),(633,1117020816129196200),(634,8265006101028903018555),(636,4888650044064862661540323073261762),(639,8966153565944704819334),(644,8412584596254762442891),(646,75264524628598619060584605),(647,8855306451275415355536),(649,16108069036),(650,102266997989522),(651,15906611372),(668,36574249303447273030254680),(669,124806650757288),(672,9187577559523492823249),(676,698116772289273935),(682,123708548259985),(687,1094498417932353582),(697,133605160050835),(698,44131105699797613446176793),(699,4381532825482060424397408585769034),(702,1121515068766748853),(703,134706416476340),(704,136355885252788),(707,4722911482202070458393),(716,4464648044775266025504),(717,174244845044907582999968627446744032337952),(718,990898033444233364),(721,1026919682631073959),(734,517972787932512298),(743,38688024583653332013547545),(747,1126033512673812693),(751,569488991287403052671080718361),(754,1035860353109843982),(755,12550545547),(756,136349911810141),(758,601711705175356842457383321756),(760,4501550554418611208254),(762,74959009202801907128041504),(774,414381198463688733),(776,14351864145614343323654),(777,1117016417008984216),(778,14315123789751604543522),(779,7895909072372920229905),(780,14429937811),(781,3187043),(782,11745312907),(783,1031374898310299727),(784,3350827),(785,1035908187906162790),(786,6789199049178161004692),(787,14942313105852063088706),(788,1089951383434608754),(789,1080944184179867760),(790,1261591),(791,96217066496016),(792,5071204109595446345375573373190338),(793,702641815480746012),(794,1116972981198831736),(795,68009751991583457846370444),(797,80273610948714),(798,16107036751),(799,125903880405126),(800,1884387),(803,16040878255),(804,131947570085948),(821,684627416971264024),(837,136904567160984),(838,4722659247634904252433),(853,132504104698031),(854,15033663581),(856,8781487945385206186150),(857,6862891415789319348250),(858,12416393279),(859,864771402066083904),(860,35738087784496),(861,123709555384531),(862,80273610948686),(863,16108011631),(864,963869287847886934),(865,32341680539510592244146190),(866,80273610948698),(867,1008886590141939808),(868,544971292731129894),(869,481917598876016666),(871,508960089509019662),(872,8449185311388571656254),(873,53332421574688),(874,1121523865061171369),(875,15101141148),(877,576525630872182843),(880,1126006572088516762),(881,869294244422115472),(884,12550561934),(885,14832705692),(887,436884901942657053),(888,963854992854368390),(891,16644964481),(911,9150548933144977547322),(935,16241279087),(954,106115355795602),(963,123),(971,8855013683209272148028),(985,684613670927802423),(1002,1080969473349263407),(1004,1026942225639678146),(1005,968380584526274698),(1006,131956831797359),(1007,3800470679781707800623),(1008,35667370426252419142180911),(1009,16107184206),(1010,316946804609817446646217383953),(1011,8412692696941886718105),(1012,11677474879),(1013,38690127764709004070862910),(1014,436896997308817433),(1015,9039931532844889342146),(1016,33249260347934903160397866),(1017,594258371686606753423436406816),(1018,1080949679992873053),(1019,10268819591),(1020,4169401061505165893649),(1021,105565599940671),(1022,1094507216106135767),(1023,1523835),(1024,53332488683552),(1025,1121524407836917814),(1026,9187573055923462873301),(1027,16643973207),(1028,16644751479),(1029,16644882551),(1030,909402),(1031,596759038582136557562832109744),(1032,131951059804241),(1033,8965991420966902775942),(1034,38690090821669164511903799),(1035,616566986126441793166587379906),(1036,118211527385238),(1037,601711403460289163027889430672),(1038,544997684231733304),(1039,576527830432464958),(1040,131956428611680),(1041,66528171753532),(1042,123709018415257),(1043,14429659278),(1044,14429667481),(1045,1007670),(1046,84672663699510),(1047,616567590700032066023480500418),(1048,963850593868234838),(1049,8412728725739240865937),(1050,657604169670508590),(1051,436884901942657056),(1052,132506252411081),(1053,837749804301860922),(1054,837755852756664378),(1055,869296995013394588),(1056,15906381997),(1057,6862891440529069260833),(1058,9187505493131415535773),(1059,131956831346800),(1060,16643973198),(1061,117660630048832),(1062,80273610948662),(1063,5050921702712394336472547949453512),(1064,106114617548957),(1065,1117010368217661497),(1066,1071953480082833547),(1067,1121530462063755417),(1068,8265118744344961491001),(1069,64684652643872754857623598),(1070,7121294494496553648182),(1071,16643973226),(1072,123709622001783),(1073,102814606057614),(1074,10336018579),(1075,12550611091),(1076,137455262802098),(1077,1116998823077904536),(1078,102814740168794),(1079,102816082477195),(1080,14430003350),(1081,12886327359),(1082,1071958978312134825),(1083,1121528814205984944),(1084,8154415755863763951803),(1085,4058765631409378418702),(1086,136352327721024),(1087,136354475204704),(1088,1085473625686343855),(1089,2048111),(1090,1982587),(1091,16644571265),(1092,3948067152569081397327),(1093,1080959577744744497),(1094,9187528005075795230806),(1095,16644833409),(1096,136354475802753),(1097,132504104698029),(1098,131951596937240),(1099,8154433764214355206280),(1100,1089997560506671187),(1101,1071953480082866191),(1102,85769021038653),(1103,105564794118208),(1104,130857387450534),(1105,121508115734677),(1106,2676394342082364308283254667261350039404396604),(1107,8892402627796627202221),(1108,6936754980772325261457),(1109,118211795427475),(1110,74962293218737005958398120),(1111,136347495702621),(1112,16711983288),(1113,72846562326898423222362283),(1114,16107552879),(1115,909366),(1116,123152752181295),(1117,123156980162656),(1118,133051376877661),(1119,7449526319),(1120,292768064397901853),(1121,53332219969568),(1122,1163291),(1123,1121529363625943209),(1124,517946946456313882),(1125,4501541544470376103978),(1126,118209245298823),(1127,8892402601955956195497),(1128,136352328261805),(1129,508965587872350237),(1130,118761685803158),(1131,126449877377063),(1132,4722915985803443003484),(1133,36876702141800011595964466),(1134,10537320595),(1135,851282596570955932),(1136,15906472108),(1137,1126002723596443802),(1138,576520132105822237),(1139,330794508488575766288541922815604572037169),(1140,136127569817955574348880391086603411529738),(1141,1080987062314434620),(1142,1085498366912733360),(1143,53332220166176),(1144,8596759265629327753272),(1145,55617118538808251510825103),(1146,3984978655114472972330),(1147,55616786497414924738887814),(1148,1116998267818156087),(1149,8892357587952331268290),(1150,62129588371516),(1151,63778184716348),(1152,9150454357004658213016),(1153,38689574294820702134976567),(1154,8781487944834846146698),(1155,85767141990461),(1156,702593981087080474),(1157,6604465837232668205078),(1158,6161743979463638966294),(1159,1116976274834137143),(1160,1085495068377850032),(1161,1116994973847191595),(1162,35667111987164711735386134),(1163,2028466291749516073565333873770506),(1164,62871522186868501603516555),(1165,33249260347934903093248014),(1166,44130884320831242423099418),(1167,684613669854060599),(1168,10335928343),(1169,463901001410535438),(1170,544971292731113504),(1171,136905439715529),(1172,1116999922856960055),(1173,34156212967058508525740046),(1174,1121528813870096557),(1175,1204366),(1176,1071960626908471438),(1177,9150593972439786160218),(1178,7121204400513036157064),(1179,6973445756352802979872),(1180,35666521691354353029759001),(1181,8596759265629327523896),(1182,136903694753961),(1183,14564253847),(1184,1080943079768596527),(1185,4501487489728901693519),(1186,9187573055923462799541),(1187,79172823998480),(1189,864776894657568827),(1190,8892357587952868188354),(1191,118211594215559),(1192,67705159069672000947970080),(1193,614091106047893552814687387848),(1194,134706416558269),(1195,8412728726839155589314),(1196,1008911879311573025),(1197,9187505493132019597506),(1198,4501550554418946785362),(1199,8855446067256675237947),(1200,972892429752672403),(1201,8855274910679357202490),(1202,14161199251),(1203,12013715603),(1204,33248374904215516744073233),(1205,340313440749123201931280012346368383565846),(1206,1035933475129811008),(1207,6825826766117115674646),(1208,136904768684149),(1210,1121529363693240532),(1211,864770299802632225),(1212,10335953035),(1213,1008889889078911009),(1215,1126003273486450845),(1216,36876185524866912287866959),(1217,8117436682278578323596),(1218,12953493680),(1219,1080970025589129360),(1221,8486367048605719339041),(1222,1121528814339694759),(1223,15034196169),(1224,12953518253),(1226,15101296841),(1227,990895282651758619),(1228,5071191732007630438134941798998186),(1229,128108205899977),(1230,105559626588224),(1231,133606636495063),(1232,576520132038713373),(1233,4722915985802033373243),(1234,136905573990569),(1235,123709823754385),(1236,544998784213172286),(1237,531485235679551550),(1238,508965588275257404),(1239,508965587939500061),(1240,1071983718934585510),(1241,1121520016703504534),(1242,4464404833902378024992),(1243,36876591438814822623879230),(1245,62129588420682),(1246,9187564047074940551344),(1247,8412728726838417309849),(1248,8892402627797969510608),(1249,481939042305957930),(1250,9187564047074940698798),(1251,1126034609567867050),(1252,75566756029453582529528002),(1253,16309403835),(1254,62871522110316104501043340),(1255,9150094026148011425854),(1256,900821639964467334),(1257,38690127778218153685532734),(1259,102266259095598),(1260,86321730297995),(1261,460557220002388185974732963887),(1262,132504104689837),(1263,376372462033572772433760059424),(1264,9224214307853307166858),(1265,74962293209714411527602344),(1266,103911433003100),(1267,4722803383716452499485),(1268,106115422945437),(1269,508960090113040416),(1270,55919313100224310939861132),(1271,3578961118364319547417),(1272,127008090284167),(1273,576514084724998224),(1274,4722897968105123438654),(1275,9187568541327712329912),(1276,9224489063167859245155),(1277,508965588342366287),(1278,14564352151),(1279,50031738896413),(1280,436899747295928345),(1281,1966191),(1282,118761685926023),(1283,38689205319407381657427993),(1284,6825871834553210798184),(1285,4722911482202070376473),(1286,131956428775520),(1287,128106058088617),(1288,864774697849143329),(1289,72846193360509896266252482),(1290,8486475169637500256450),(1291,616567892894588977933727752392),(1292,1121520017039089872),(1293,38689795628729639025442895),(1294,436899197540114464),(1295,549492486960726090),(1296,1026919683100868776),(1297,71939498793112749145948328),(1298,71939646596776410226426050),(1299,1121530463808970968),(1300,75264524678133266622603473),(1302,5719040153687721467978),(1303,6936818043812565958807),(1304,86322065752118),(1305,9224489063168194805970),(1306,864774698453180449),(1307,436884901674221593),(1308,576527830432464955),(1309,576514084792107040),(1310,9187577554575019221164),(1312,102266258841655),(1313,69521536631065378811347138),(1314,15101239504),(1315,1126006022265520285),(1316,1049444828667314345),(1317,1121528814205984976),(1318,4353949577482391502910),(1319,614076292647738536613206556734),(1320,136902151209113),(1321,619041957887140688030858600621),(1322,963820353808359499),(1323,15436791927),(1324,16617195862012337906097615151594356742),(1325,4353697344013394558998),(1326,481935743771099215),(1327,3579091739248066830368),(1328,508960090381549647),(1329,38690127728669760617431095),(1330,616567590700032066023413489880),(1331,4722897966455654572094),(1332,124802153930826),(1333,16779190503),(1334,118761685926041),(1335,38690127728674708889518135),(1336,102266997989527),(1337,117658080182418),(1338,9224412493177765421266),(1339,123708816728209),(1340,614090803816416130059610947655),(1341,1008859099263885338),(1342,1085498367650955468),(1343,8892199930625599651856),(1344,9187573055923462799573),(1345,120956816359563),(1346,106114684657821),(1347,75264524637588221833699344),(1348,136903225057464),(1349,8117522241875204046988),(1350,95669055742095),(1351,134705275666588),(1352,9187564043226448634064),(1353,292188609947429304022713688143),(1354,73148498561854702704287944),(1355,1117024664621359272),(1356,616566986126441793166385938626),(1357,436900846270414877),(1358,9187564039375808602208),(1359,71938244396500788295458962),(1360,544998782669357081),(1361,1013428676367556761),(1362,616564265231199967617458257975),(1363,14429593735),(1364,38689869474259875979255870),(1365,86321931640974),(1366,134706416525492),(1367,481935193277063238),(1368,1163287),(1369,7121271945160255504492),(1370,1085495617328259256),(1371,8892402627796627038377),(1372,136904298954965),(1373,9187568547375093317812),(1374,8117544759873340907660),(1375,66498742345067553988214924),(1376,118211594018951),(1377,103916332540050),(1378,702614874089963585),(1379,4243215057748501389391),(1380,7785075489943191248970),(1381,131957033476281),(1382,7986798682),(1383,1089989871509602502),(1384,1089998117913944265),(1385,1085494518957662409),(1386,7785075489943191248922),(1387,7785224124124191490139),(1388,132504104698001),(1389,9187550532427432255689),(1390,8412683683694915371161),(1391,6936818046562083356826),(1392,14429659163),(1393,8855301911387608449083),(1394,481918149437308975),(1395,1035951066040360999),(1396,136355885252797),(1397,1040450275608019079),(1398,9224462010780346433682),(1399,619043469044410693370374078598),(1400,74959009274894138131333152),(1401,8892357587952868163778),(1402,8892402619550289985737),(1403,9187505475537685807239),(1404,133055337078985),(1405,4058707084614222397454),(1406,531486885618106430),(1408,132504104665233),(1409,508960090381475872),(1411,684626312560058384),(1412,9187505488733838868674),(1413,71939646596776410427867330),(1414,136902151110809),(1415,9187568547375831818456),(1416,75264561580636860640370904),(1417,1121529364297220297),(1418,574474002033400409435051335854),(1420,9224462011331243311274),(1421,1121523863249158325),(1422,8154159005598382514258),(1423,1228827),(1424,10201063448),(1425,1040428282691272873),(1426,616567892562525062759924121757),(1428,486447590205251631),(1429,1085495067303846033),(1430,9187550532427431927977),(1431,137455061483694),(1432,7379494858986439647366),(1433,133055471313042),(1434,11879637135),(1435,876498424257900584413914808362),(1437,517963990832963606),(1438,8781492448434943303822),(1439,619043469044415206315850285190),(1441,557138306461838821665126088838),(1442,707145415577878634),(1443,544998782937817117),(1445,136904298914000),(1446,136349642924089),(1447,8781519470032237764750),(1448,873792346357121158),(1449,4722803379867624931353),(1450,133606837903547),(1451,8302030241391251529782),(1452,98967590600758),(1453,1126033512673779925),(1454,132502896590993),(1455,95665095827510),(1456,8892402596458196713614),(1457,1117015867252736089),(1458,119311374639250),(1459,8892402596457726746766),(1460,12550643854),(1461,9224466514930870689962),(1462,102814740168758),(1463,106114684625049),(1464,106114214731921),(1465,106115490029721),(1466,106115020071065),(1467,106114483200145),(1468,1094478076094660755),(1469,106115221594269),(1470,869298643206905910),(1471,128108541042822),(1472,1121529913046163637),(1474,75564800543957036742049947),(1475,869298644482064438),(1476,83570333442072),(1477,1117024664621293736),(1478,131947905556534),(1479,66498447057536491931697290),(1481,118207634554904),(1482,481935743771074586),(1483,8855378519866314449039),(1484,869296444452053046),(1485,4169256924873861890073),(1486,4706091024656951598352550139912206),(1487,7969961822627082592394),(1489,4827785482278861670435830085640214),(1490,972895727415115923),(1491,36876296263881447094837295),(1492,72846562074686396581355654),(1493,1089989317391147143),(1494,8265109701964690702432),(1495,873796744135131270),(1496,8781487944834846253198),(1498,508942495980453905),(1499,71938244391981243870298246),(1500,118207634554970),(1501,8781690634857772073094),(1503,1008859097048932395),(1504,14429569159),(1506,11677679679),(1507,5608490317826732245016),(1508,5030567478075590503226951418118176),(1510,69518621698681120282239015),(1511,131955691233424),(1512,15369437304),(1513,508942495779250208),(1514,29922832695026112912244742),(1515,35967941476007417995452458),(1516,1071983720074961031),(1518,117657945956491),(1519,12550643862),(1520,9187564047074940698790),(1521,10067550355),(1522,792729753094520974),(1524,7896044218850689089678),(1525,10537255051),(1526,14362271834),(1527,1089970077414260850),(1528,8412584591307564245127),(1529,810742502202212376),(1530,8597218685024632193218),(1531,837768498281513023),(1532,98967590600794),(1534,98967590600810),(1535,11745304711),(1536,12482986047),(1537,6936818043812565958802),(1538,117659421818943),(1539,1008923974476578905),(1540,50033081278518),(1541,133055739748507),(1542,34156102417216049057505294),(1543,508965587872391197),(1544,4169446099150908809230),(1545,53332555513885),(1546,8929233021562488823895),(1547,837768498281513018),(1548,864790096045736000),(1550,9224489063168194584754),(1551,864787345521631296),(1552,1085464278964977830),(1553,15906513068),(1554,1085498367650693292),(1555,864749957629435968),(1556,873797845257437327),(1557,8892204438074592379026),(1558,864793943195304000),(1560,1026919682631098536),(1561,132506252288153),(1562,12886425663),(1563,1126002723596443818),(1564,10469777501),(1565,98967590600782),(1566,589324445620770210726877937798),(1567,72239774505786640855121942),(1568,133049028091982),(1570,10201456664),(1571,1121528814339752105),(1572,1013431426690482332),(1573,1008891537675518010),(1574,1121502422503882858),(1575,9003105614084372316335),(1576,53199082445646305766228104),(1579,549502933797789788),(1580,117660629778495),(1581,15435948079),(1582,97318457401482),(1583,16175194339),(1584,16779108527),(1585,123709555376284),(1586,1085473625149415478),(1588,869293696008462390),(1589,8412728725739174199490),(1590,4624946526731039330177480918401192),(1591,1035875748353204278),(1592,84122774093878),(1593,35738087718944),(1594,10268844167),(1595,576514084724932640),(1596,16779190447),(1597,481935193277063182),(1598,9224489063168194543794),(1599,4243233079294843084879),(1600,481917598943272974),(1601,4169446095851568455727),(1602,123152483745867),(1603,12482764847),(1604,136905372475561),(1605,8892375605650314870952),(1606,9187564043226314031272),(1607,1089950282311655439),(1608,12483256435),(1609,16242229367),(1610,102258205646891),(1611,8264843986837359870045),(1612,1008905284121591904),(1613,684626314707345437),(1614,66498447197157976588845200),(1615,517946396499173414),(1616,810742502202146832),(1617,1035926881885814886),(1618,8892357563211104788625),(1619,1117019159478525991),(1621,549472143847866394),(1622,38689795484596856615796783),(1623,74962366951659658565591218),(1624,10335936647),(1625,1121523315305357481),(1627,133055269232695),(1628,1121520015294005401),(1629,247607957310063223079140941863),(1630,16711983320),(1631,4353940566983528013886),(1632,909359),(1633,106115489980561),(1634,137455598461123),(1635,639039),(1636,1116998822272499864),(1637,106115489964177),(1638,4464621008333423632416),(1639,3468402267055859392538),(1640,7895913608963064643670),(1641,8412728726289198366865),(1642,1126006572088516765),(1643,117655999504470),(1645,102816082534545),(1646,7896048723000072126550),(1647,10537345171),(1648,11745312913),(1649,14362304598),(1650,531486885618106427),(1651,8781690634858845749391),(1652,10537279627),(1653,1126006572424061085),(1655,1121530462734844057),(1656,123153557487707),(1657,75264524673638464295927979),(1658,8892402629996791070865),(1659,8892294512816187367510),(1660,1007694),(1661,549472143847866410),(1662,68917073725759463754014865),(1663,8412728726287990104209),(1664,8412728714190879137937),(1665,963872585308897422),(1666,1121529912375124149),(1667,72846488431829688402452620),(1668,71937949244078813296541831),(1669,544971292999606304),(1672,136902151151773),(1673,136347428667495),(1674,4501523500931586908202),(1675,3578961118364319481888),(1676,128108541042831),(1677,126458199400534),(1678,1085491220020134033),(1679,9187564041576979857602),(1680,8412728728487013326993),(1681,4501523500931586908186),(1682,136902151209141),(1683,75263528346772307533168726),(1684,508942495980576800),(1685,4722659249834531618863),(1686,117655193960495),(1687,1008876693194801214),(1688,16107036719),(1689,1116971876787626000),(1691,614061785537713993934566711328),(1692,864770297587687439),(1693,79171347521552),(1694,1080949679992610877),(1695,4464404833902042284061),(1696,576525628791611454),(1699,1121528813870317752),(1700,130857454854339),(1701,544988887333396512),(1702,1116978477548445757),(1703,123157785567328),(1704,689133765914607694),(1705,38690127764707354199203887),(1706,702640713217089569),(1707,38689574240775307583275063),(1708,16107135088),(1709,995412625906122888),(1710,9224466514930870689946),(1711,84672664182919),(1713,564566249851460306447029665932),(1714,64684505060910222651138134),(1715,1121515067156136117),(1716,136344676868153),(1717,4169401059855294529565),(1718,810742502202245148),(1719,1080962878159519856),(1720,702614873418768417),(1721,1085498367650799792),(1722,7114334301),(1723,34760565381070958293868591),(1724,58034859384967681742323806),(1725,12885909568),(1726,614076292647806101053984211006),(1727,1121529913448792245),(1728,864776896872423488),(1729,1085498367650832557),(1730,1026919682966642856),(1731,8929251051358054056055),(1732,15436013683),(1733,272379151208766886608579715086),(1734,16241868923),(1735,133055269265494),(1736,619043470298964954959091957928),(1738,8892353066758370107560),(1739,869296444452053111),(1740,16643973210),(1741,75566829870472521126871208),(1742,9224466535821725835442),(1744,12483256374),(1746,1425471),(1747,1080963428250927248),(1749,869298091907473549),(1750,136351925067834),(1751,9664684048),(1752,15436046438),(1753,106115422855313),(1754,8855301930079440609313),(1755,133053390217307),(1756,102264782938136),(1757,136355548946544),(1758,126454038716440),(1759,1116976276981882958),(1760,9261351020068693541037),(1761,7895891089862395871265),(1762,702645114417979425),(1763,54408008319310178454085665),(1765,869293696008462448),(1766,702623670786973728),(1767,136902151053457),(1768,79170877382671),(1769,702614873418506265),(1770,702645111263707169),(1772,684626314707836961),(1773,8855139800492855271457),(1774,56826155056903920744022156),(1775,6789212565475876470904),(1777,131953878589552),(1778,508960090314367008),(1779,1117019163908300858),(1781,1089950282312065105),(1783,8892402627244723634345),(1784,1085498367583723689),(1787,7896044216647773003834),(1788,837755303000948879),(1789,53198934853679317580349574),(1791,132504104575133),(1792,10537320587),(1793,1116971880478531599),(1794,3914970573366998548740554527744143),(1795,4169446089253156413457),(1796,72540862415685063759593560),(1797,1035913683047768091),(1799,3800421136337515962385),(1800,837748703783444496),(1801,102264246067216),(1802,1126034063570518211),(1803,8264848490437457002592),(1804,9150598488137800417432),(1805,74962256266689966742110352),(1806,837755302396936330),(1807,102265051127866),(1808,95667579125894),(1809,9150454359204419666040),(1810,8929093430319905046642),(1811,8412728721890614984857),(1812,8892357587952868016281),(1813,569488085626128081716771414038),(1814,8486466127797655748697),(1815,133056342933615),(1817,56220363783333575288897568),(1818,869295894897729693),(1819,9224489063168194879698),(1820,1884271),(1821,806203161198420015),(1822,106115221545129),(1823,3948017612972643278877),(1824,3947959048583220944913),(1826,67706967152371988111171680),(1828,7084234350619175419937),(1829,12550791307),(1830,7084337934513203847201),(1831,7084387477404552478753),(1833,837722862910914592),(1835,12550586515),(1836,842258351731556380),(1837,102814740168732),(1838,1080966725309087856),(1839,105565599522880),(1840,837749804301860987),(1841,1116995522328051832),(1842,599232496602606884022834094102),(1843,8892141388779455053914),(1844,126456723005504),(1847,7084391982655930638369),(1848,864776900026572833),(1853,1094507216106184915),(1854,47153494035810481221148689),(1855,75566829861471371669463191),(1857,136904567431383),(1858,14497276099),(1859,9187568551772603121808),(1861,132507124932816),(1863,128108541304966),(1868,8302012232500166361208),(1869,136904298913987),(1872,8117522241875069788300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576960 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0427a85930df5 0x38e463c89d70386 0x416087ff09be 0x22944c58a5e8387) (w 0x108400e846105da 0x28ea27ac0010886 0x257c27a8ae31316 0xe841cf83990386)) (q (w 0x38e418783fb08e6 0x5ec22182c309be 0x1ffc04984210906 0x70e23080590582) (w 0x19ec39d8a070f29 0xc3c21084610386 0x24c0bd84430906 0x15240a9417b8002))) (q (q (w 0x11f20e1c45701d2 0xccc11182b11c8a 0xb0447582e9066a 0x8dc10742c3953a) (w 0x275c4288c9908fb 0xb040e18d110586 0x118400087a90ee6 0x263c23a879507f6)) (q (w 0x1af456a8ac08387 0xf5456042c38002 0x45ca845b0c76 0xee424442c38586) (w 0x1dc436280810cb2 0x45c090811f0586 0x441380e902a6 0x278c02080ac89bf)))) (q (q (q (w 0x118426f845689eb 0x263c23a84210ffe 0x120c0e1860107f6 0x137e160817b0126) (w 0x19546e78b771875 0x344433b880102d2 0x1f5e03e80188a93 0x2c0e68b591236)) (q (w 0x444eb8ca317fa 0x322463c8dff002a 0xb0400e8a910836 0x2296000839906b6) (w 0x198c6e58dcf1399 0x34443428a3b02d2 0x229400086011436 0xe642308d110a92))) (q (q (w 0x11d421088830742 0x70c1fd8473131e 0x120c26f844300b2 0x54a049c17b0126) (w 0xedc3cf417b95ae 0x2ddc65141c38ee2 0x120e32f8d111b9e 0xcca26fc2af1c79)) (q (w 0x2b343cd454984ea 0x25262b9827a914b 0x116a4afc8fb0931 0x344c3e0445b8002) (w 0x1ea44ef87cc92e7 0xca4bec00114ce 0x2626259818b096a 0x11844be898112e5))))) (q (q (q (q (w 0x28d43d449738002 0x264c4058a669327 0x2244230893312e6 0x24ce71f869c9123) (w 0x25ce6dd8b0310fd 0x1ea24dcc07f014d 0x19624e6c7730a4a 0x59434d49d582c2)) (q (w 0x24cc3b949df8e76 0x1cf2499c7a90f2a 0x1c1a503c97b1c92 0x7344e14a1b8b26) (w 0x28d66b887369457 0x28fe39b8a010ced 0x11ca368c6d10eed 0xd3c1a88cc51d36))) (q (q (w 0xb04256809294bf 0x318c23a409380b2 0x2a741fa89c8953b 0x5ea4e4c6eb00b2) (w 0x29ac3208a331cfe 0x16423089c907f6 0x5ee000878708ea 0x35f24b1c9630e2d)) (q (w 0x17d600088870bea 0x34f45ab8ccd1a99 0xe4451686e09393 0xba44e487370e86) (w 0x280c23088730bea 0x157c23c87870002 0x1184049896318c2 0x11d40bd86eb00b2)))) (q (q (q (w 0x19ac2f386428beb 0x13824e4c15d02c2 0x19a4319812b12f2 0x297434149c99392) (w 0x55c1ea808109c2 0x27241b880ef083e 0x221c6be4a2d8c32 0x28b65168acd8002)) (q (w 0x3bc0ab808101bd 0x28b24e4c6191392 0x17d41528a0310e6 0x11d42438c61153a) (w 0x24c0bd89630f0e 0xb0a152c46100b2 0x21bc0a98157022e 0xf9c3c38c631cfe))) (q (q (w 0x17ec161c5351466 0x258c23a82a50c82 0x118402c809302f6 0x18ec4d78c2c854b) (w 0xb40958e5d1cb2 0x3a4433882702a6 0x11844b182a5087a 0x5ee0bd84750126)) (q (w 0x1c7439589fb0e59 0x2854266899e854b 0xfd42eb8433082a 0x11d4375805902f6) (w 0x17d61fa8a4282f7 0x34fa437c80b1af1 0x1a6c3d1870505ba 0x318a4b1c17b0e76)))))) (q (q (q (q (q (w 0x19ec5aa843d0bea 0x11d4375896302ba 0x1cec34d80930e42 0xbe4230864902f6) (w 0x5ee0bd873b0d36 0x54c53586411cfd 0x11845ca81170bda 0x24c395871d0e42)) (q (w 0x206a2f6c05908ea 0x20fc19b8333047a 0x17ec5338a41094a 0x17f437c85890bda) (w 0x1c8438e872b0e62 0x17b60bd809300b2 0x206e4f18a0f0a99 0x271c1338c37050d))) (q (q (w 0x3884546800b05fa 0x206c125824f02ae 0x318c21e89fd01a6 0xe641cf83e713ba) (w 0x17d423c8a3306b6 0x1bac63c8a6b18be 0x11d40bd85ed0bf6 0x133471b40d380b2)) (q (w 0x1e1c40f417b882a 0x164441801b050f 0xfd4219817a92c7 0x2b245348a32938f) (w 0x217c6dd88490722 0x271c3c3846112c6 0x423a80590bf6 0x17d416149638dee)))) (q (q (q (w 0x118406989630c82 0x11d42f685fb0dd6 0x2f142fb42c380b2 0x17f46cc878718c2) (w 0x20722f6c0010f46 0x36c210843d123e 0x1e6c23c80d30f3e 0x1e8c38285ed0bea)) (q (w 0x1bac02c88830586 0x260418d40d388ea 0x17b6301873a8587 0x11d4375843b0005) (w 0x6bc427400381a6 0xc631843b197a 0x34c21d86eb00b2 0xd6c548400388ea))) (q (q (w 0x263c1fd845708e6 0x14bc0c38dee81a7 0x20760ed8b3e835f 0x2baa427ccbd14c9) (w 0x36fc51f40eb81d6 0xdc401a48838ee6 0x247e02c8c78806b 0x258e3d4887f14cd)) (q (w 0x20a4c0c00115e1 0x139417b4083834a 0x1cdc1ba864e938f 0x91c1268c1693c7) (w 0x283e40989e0848f 0x110c239839901a5 0x271a069c84f07f6 0x35e2427cb550e4e))))) (q (q (q (q (w 0x1e1c4058001110e 0x271e3fe891f1c72 0x118441488911105 0x10ec15d489187aa) (w 0x164c37c4a2d8e4e 0x1c8c3948e391356 0xc0498a2d0ff6 0x1fee48f89c70ffa)) (q (w 0x28b621d8cbd0575 0x28fc51b842111cd 0x1dcc39b87010cee 0x240c38348e788c2) (w 0x26aa481c7a90f4e 0x38e43c389030586 0x196a161c001061e 0x329424588590d1a))) (q (q (w 0x159421085a50a9a 0xb0c1ea8a150ada 0x418786411702 0x186404086b68587) (w 0x1cf44f18ce902aa 0x21cc15a88e70586 0xc3c4c7891f08c2 0x11cc1cf839906b6)) (q (w 0x1ff432085d7145a 0x17ec00181231052 0x402c89c70ff6 0x2ebc6748a068587) (w 0xc140778a8d05ce 0xb0c0aa86e102a6 0x28b448f81231052 0x16400189c70ff6)))) (q (q (q (w 0x116600084588587 0x161463c8d530dcd 0x17b43cd873b0f46 0x13bc733448b8002) (w 0xe64298854511da 0x48c41447fb873e 0x1cec18c8a6e90b3 0x1fec37387050002)) (q (w 0x122c5c08a2d08e6 0xb0c390879b0bda 0x1ff471c86410bae 0x1e1c001809300b2) (w 0x321c2c489aa8587 0x275c42787230df2 0x1cac2928003123e 0x122e00080930e3a))) (q (q (w 0x122c6f38c8714cd 0x1cac4eb87310bfa 0x448f80930e3a 0x1fee21e84988917) (w 0xb0c02c8ceb0915 0x213c069448b8006 0x1ff621d895e81a7 0x1c8c239841b13b5)) (q (w 0x275c29283910ffa 0x4393871d0e56 0x213e50d87a68837 0x19042eb8ceb0835) (w 0x164049891f01a6 0x34e16180030916 0x34c20dcceb0e41 0xc04980590586))))))) (q (q (q (q (q (q (w 0x11c422f863081a7 0x27e44fd42c388de 0x1cac3968a5d07aa 0x17da245c4610e3a) (w 0x1df22fbc94310be 0x239e000877b139e 0x280c23088730bee 0xb0c00083d5110e)) (q (w 0x34aa161cc610966 0x45456685f7969a 0x49c37082e9027e 0x1f5426a8b15173e) (w 0x12641c98383070a 0x21cc15a88871406 0xdb4161846f18c2 0x187c000845f05ee))) (q (q (w 0x3184230887311ce 0x11bc1618a3307aa 0xb9c5468154827f 0x158c4bf813d060a) (w 0x122c63085fb02f6 0x164049800301a6 0x221c527874282f7 0x115e42c84568587)) (q (w 0x4fc4c7817b07f6 0xc3c380d30916 0x25f20bdc0590126 0x33a4335461f92e6) (w 0xb0c30f897b02d6 0x21644f8888312c6 0xedc3e442c3910e 0x115c43982c28c3f)))) (q (q (q (w 0x5ec2eb8a3307ce 0x122c09f898f18c2 0xc049805908c2 0x2f209fc0d30f0e) (w 0x156c17b84e906da 0x10ec5928631197a 0x1eaa05ec46f08e2 0x13620bdc7a913f6)) (q (w 0xb0e2998371034a 0x204c092817905c1 0x76e0ed881d08af 0x3182245c5331659) (w 0x16453a44e980b2 0x19dc0b58b9a8c63 0x1dcc39b877d0e02 0x5f40938ddc903b))) (q (q (w 0x220c0928b789107 0xebc1c8861e824b 0x4921d7c0010762 0x2c241d0844307be) (w 0x3bc20f41258966 0xa94318812506e2 0x34c001813f093a 0x458e41258126)) (q (w 0x4941ea856305c6 0x16424e82a50f0e 0x1e5a092c09301a6 0xd841d7461f861e) (w 0x2a341738563082a 0x5ec501815500ee 0xa9430f8059093a 0x118424e87870126))))) (q (q (q (q (w 0x5f46748e088c3f 0x20740bd80010c32 0xc3c30f84210886 0x21cc15a813d05d2) (w 0x12741528125060a 0x34c02c8003017a 0x13a409f84610126 0x2b040aa417b8002)) (q (w 0x5ec00389e10ac6 0x12741528125027a 0x16400180d30126 0x110c2bb412589d2) (w 0x1c8c1c88b031c9e 0x5ee38e872b0e5a 0x5ea093c12708ad 0xa9623080bd19aa))) (q (q (w 0x12346da88fd1325 0x204c67488eb1022 0x21640aa8a8d05ce 0x115e18282e9061e) (w 0x2c5cf84eb09a9 0xc1422b800706e2 0x2e041ad82a5027a 0xa9623080bd02f6)) (q (w 0x443ea84eb1739 0x283c03b841319d2 0x2e04501815502a6 0x115e4398001056a) (w 0x2c27581a309a9 0x4f4182845706e2 0x5ec5c082a519aa 0x4942eb847306b6)))) (q (q (q (w 0x118409f80bd09d2 0x1e1c001809300b2 0x366457e412581a6 0x31843f48001027f) (w 0x68e3cf879d0e76 0x2842152c2e90c91 0x2f43ca8b0310b2 0x1dc4390879f0346)) (q (w 0x24c02c8461024a 0x2052092c0d30006 0x1cc44eb86f9190e 0x437b871d0e56) (w 0x446cb86d08347 0xb9447181d910d6 0x6e400d8127141e 0x49e18083350666))) (q (q (w 0x11dc24c82bf18d9 0x6e4238846f08be 0x1b442c487be88af 0x49c1b884570e16) (w 0xc0400d83350666 0x49e37b8c610346 0x188441d804903a5 0x28cc161863907ce)) (q (w 0x127425181e50bae 0x141c47e89bb0a02 0x1c74395872d0722 0x12ec501854f08c2) (w 0x8dc52441d383fa 0xdc40d284d7072a 0x14cc0e9830103b6 0x74c67581a283a7)))))) (q (q (q (q (q (w 0x1e1c0698127131e 0xc09280590126 0x400d813e824f 0x49c390879d0f3e) (w 0x276a093c0d30126 0xccc0dc8c1716ee 0x27940008d11066a 0x1c8c1c88c61082e)) (q (w 0x280c38e872b0e5a 0x106c05e846119d6 0x24c02c8125024e 0x1caa05ec0d30006) (w 0x496230871d14ba 0x1b343e684af0f91 0xddc0d685d50ba6 0x350417b8a2114ce))) (q (q (w 0x202c00d86d10f2e 0xba4181830518fa 0x190437b878708c2 0x28cc1ea812519aa) (w 0x34c05e86410bae 0x49e02c80030126 0x224209fc1231199 0x4fc0ed813d0036)) (q (w 0x1e1c51983d5024a 0x175c09380930006 0x21bc02c80bd0c82 0x34c05e86f71406) (w 0x49467580010f0e 0x28cc1ea80030126 0x2f432080590bae 0x335423082a4824b)))) (q (q (q (w 0x24c02c81250e42 0x10fa092c0d30006 0x118421d82f71592 0x11840bd41278002) (w 0xcdc11b8c16827f 0x12945208d111c6a 0x17fc37c859314ce 0x1ca41c88127027e)) (q (w 0x1c9c38e872b0e5a 0x85c57741278c82 0x48c5b4861d0112 0x24c0938b2f0bf6) (w 0x1e1c06980bd024a 0x11fa093c0590006 0x2fc419a413f8b26 0x16aa0bdc30103b6))) (q (q (w 0xbdc46c856f1336 0x1e743c384610876 0x1e64069879f0bfe 0x68e0018125024e) (w 0x1e5416e813f0e09 0x1e1c001817b0346 0x1e7c3b8879900b2 0x1c845c0879b01a6)) (q (w 0x19040928093024e 0x14d44cf4003817a 0xe06980bd0006 0x24e1fa83fb1429) (w 0x2f61ad835d08e5 0x34e3e1819b0e21 0xfc2092c6011419 0x5943a141278802))))) (q (q (q (q (w 0x28d43b9413f8d46 0x1a940b287aa82f7 0x1a0c2e1867a8347 0x74e4c3886a835b) (w 0xe02c8a5f0005 0xc50a80931529 0x76e620878080b3 0x7962c4858f0fa5)) (q (w 0x79438985830e29 0x1e0429287cc842f 0xbdc22f8ad0854b 0xd76000840685bb) (w 0x1fe21bbc001091d 0x422e43f18002 0x105e0008488880f 0x1032205c0010815))) (q (q (w 0x4204440d8002 0xeb600083ac8813 0xec21d5c0010755 0x44d443b18002) (w 0x10fe0008a628837 0xc5222bc0010be1 0x454d43158002 0xad600082b488bb)) (q (w 0x30fa23bc00115f9 0x455444898002 0x128e0008afa891f 0x333a257c00113ad) (w 0x44fa44d78002 0x158e0008cbe89d3 0x29322bbc00119c9 0x44db45d58002)))) (q (q (q (w 0x187e00089d28be3 0x38aa310c0010fd5 0x44f346318002 0x19260008e648c73) (w 0x172a000c0010b35 0x16a419985fb05fa 0x92c122854517de 0x125c4ad80b3073e)) (q (w 0x1d1c3b487bd0932 0x34445f7459b8c06 0x23ea366cc891bfe 0x1da43de82f71572) (w 0xac0d446d1878a 0x7a44988c210057 0x15f20d4c187125a 0x1ef41bc8bef11be))) (q (q (w 0x1b5627786d48f2f 0x1b5436881a90f2d 0x23ec22286030e8e 0x6a63b487bd0b36) (w 0x130a2bec2ab0af9 0x12542fa879106ca 0x1bd42a384db0e26 0xf143bf85dd0352)) (q (w 0x2fbc49687c503ee 0x23ec22286d50afa 0x1d1c3b487bd0b36 0x15f45f782450c06) (w 0x166c47d84450daa 0x180c3a387690f7a 0x15f44498bee8353 0x1ef447d84450daa)))))))) (q (q (q (q (q (q (q (w 0x180c3a381a90ed2 0x8c02241a98b36 0x55c24c80ab0896 0x93c1e58c89161a) (w 0x1cba261c077191e 0x2fbc17f87131b16 0x17744c28c89066a 0x14bc3e287cb0bc2)) (q (w 0x6a429886f50986 0xac455d86d48987 0x16b22cdc18909de 0x2fbc155833312aa) (w 0x14fc29e8245092e 0x6a60d4859b0986 0x6a60d486030e8d 0x17ea261c3491c29))) (q (q (w 0x1ce229ec56518be 0x38420445f58c06 0x180c2ed86730df6 0x138c2888a3d0bea) (w 0x23ec4ad86411496 0x113c21d84210966 0x130e29e83d50986 0x1e2433f89390e15)) (q (w 0x14462f085db11f6 0x19ca29ec6030df5 0xbfc13546d18c06 0x1e5e19882771bbe) (w 0xf823cdc6030e81 0x2592261c43b0986 0x15ac3f4cb6513fa 0x125a3f5c43b0c82)))) (q (q (q (w 0xa5428a80170a22 0x144612c844f0876 0x14442d68ab5092d 0x144626185c90fd6) (w 0x360c29d8193102d 0x138c07c8df10556 0x130c2fc843b0a22 0x1446301873e8987)) (q (w 0x183239fc6030e69 0x384205460d88d2 0x1cfc57947eb8bb6 0x1cda261c4c30a22) (w 0x9342af864f1c82 0x1d0c38b8c190476 0x2bca2afcc250446 0x30942af824b0326))) (q (q (w 0x23ec453895a8abf 0x157c2fc8dc10e7e 0x112c2fc85c90c06 0x169c2d2857b0972) (w 0x14fc19b455f8986 0x183229fc73f092e 0x14fc579460d8722 0x130c2d384b90bf6)) (q (w 0x15ec6c844c38abe 0x130c24a453f87c2 0x157e30187368987 0x130e0d48ab90985) (w 0x14f23fcc4ed1381 0x157c1b284210fd6 0x14f652585f50f36 0x205638b8c810e85))))) (q (q (q (q (w 0xe7c227853d0da1 0x144439f849912b6 0x4b229ecb4b0986 0x55c0a981fb0182) (w 0x172413a830d14e2 0x150c32085d702e6 0x16ac4d285af0a82 0x23ec17b8579100a)) (q (w 0x6a429e83c50922 0x7ee288873f0986 0x61c0dc85170a99 0xd3465e87fc861b) (w 0xbd4394453d86aa 0x37fc6cd45418d42 0x15ec36a8cbd0dd6 0x7ec29e84ed0b56))) (q (q (w 0x1fe229ec1a90986 0x130c1e2853d0bf2 0x29c44b3453d997a 0xfd4320856b0eea) (w 0x2a3c6318a270b5e 0x6a42e484c303f6 0x318a3fcc1fb1bfe 0x28840c9817305ee)) (q (w 0x1b5465e87f90a76 0x130c0fd8d050a7a 0x31220b9c5fb0352 0x175c001853f1bfe) (w 0x1b540b985f918be 0x6a426181fb197a 0x169c4c88d9082e7 0x32241f084b90af6)))) (q (q (q (w 0x6a40fd85fb18be 0x14f60b9843b088a 0x2d944fe80091c41 0xccc41f82770ad6) (w 0xbdc18381928a7f 0x93c122823f0a7e 0x16942d483370666 0x322454889c10c82)) (q (w 0x14f42fc85c91d16 0x112c21d81a903f6 0x5ce26181730922 0x1faa0d4c5dd0759) (w 0xd9420544c386ca 0xac41558a228a7b 0x308468c821c8a7f 0x17842ee82048fd7))) (q (q (w 0x1ff62ff8d6e8ff3 0x1aaa40ec2b10556 0x12a42e58c8d1c4a 0x324c2cd852f0bf6) (w 0xa45d5459b83ca 0x143c04e8b0c90df 0x110c07488270226 0x118c3d0409d8566)) (q (w 0x30c02986288a1f 0x3a4536815702a6 0x32dc2218c9313e2 0x1ef416e488383ca) (w 0xa0415b42dd8ed2 0x3bc07686289123 0x55a453cbeb02ae 0x35ac35348cd81da)))))) (q (q (q (q (q (w 0x3b43148ce90f42 0x1f9246cc15701de 0x1eb23f2c5ef0bb6 0x11843d0846500ce) (w 0x292471c1e5196e 0x18a4031824300fe 0x1142be80ed1b0e 0x2b441af83cf1066)) (q (w 0x36c24c89f1127a 0x324c3b487bd0876 0x239e0f28cb71106 0x1dfc4738b030f59) (w 0xdd2471c8e30a6e 0x1e8447387ad08c6 0x231c6c38b770cca 0x1dfc64985db0f7a))) (q (q (w 0x238c3538d110a6e 0x1446fd48e383ca 0xcac03f89790446 0x2c3c07684eb0c52) (w 0x1ef424c84951066 0x1d1c14d85ef0bb6 0x27c4441868711c6 0x32dc64981e50876)) (q (w 0x23ac3f2866491d7 0x220c34388e30e8e 0xad404288d891d7 0x1f9433285ef1736) (w 0x238c3a388eb0f5a 0x1dfc4418687196e 0x10ec16e84948fcb 0x5ac0ae87ad0d4e)))) (q (q (q (w 0x1d1c29b88e685bb 0x220c34387e505ba 0x23660f28cb71926 0x34446e78b771b0d) (w 0x5a40af86650d4e 0xb743a388d90f5a 0x324c0f287bd0fca 0xb7665b88830d0e)) (q (w 0x166e16e859b0f9d 0x9040428b3d1849 0x12a464683750cca 0x176c23183150e5e) (w 0x1f3c271852f0efe 0x5ac64981e505ba 0x220c343859b0e8e 0x26341c747e58f42))) (q (q (w 0xc5246cc4e30a5e 0x1f9446c872f0a1e 0x17ec2cd874702d6 0x79444186870ed2) (w 0x324c16e87cf0a5e 0x10ec588894c8b37 0xb743e7859b0f5a 0x1ef40f28cb71926)) (q (w 0x2eac31441e58ed2 0x166e63082b485bb 0x1fba3f2c0b30931 0x1fbe2d885af09da) (w 0xdda441c53116c1 0x14bc4de48e38766 0x23ae2ed8a3a91cf 0x7ce52581f311cd))))) (q (q (q (q (w 0x17bc2ed800106ed 0x1c4a000c5e30bd6 0x47c31441e583ca 0x240e4ec8c7502a6) (w 0x247e040807f0c51 0x19924afc521103d 0x594353816d1206 0x207a4b1c16b0d0e)) (q (w 0x14b440f496583ca 0x18a24bec77f12e7 0x258c07180e719d2 0x5b434386a70cca) (w 0x105a4b1c16b02ca 0x1f124bfc6070846 0x7bc5f78923118e 0x2c3468883330446))) (q (q (w 0x143c4bf87d30566 0x1a1c07487130f22 0x21c0b486f51bd6 0x33a45f5866500ee) (w 0x18a2287c9630e8e 0x1dfa3e2c0e701c6 0x2b643e781e508fe 0x48c397801d1b1a)) (q (w 0x24d45f7498782aa 0x24d618483070276 0x18a40aa8023130e 0x19944b18747123e) (w 0x143c3e2868702d2 0x26366d58142930f 0xc046c68601103d 0x14b418f81e5131a)))) (q (q (q (w 0x5543bf80850dea 0x261c05a80bb0e26 0x1f1434381690cca 0x143e4b187470a1e) (w 0x261e12789ed1601 0x2c341d9897f0fa5 0x182c4af498d8152 0x1f3c4c6823d0dea)) (q (w 0x1194397801d130e 0x1e8409580511b6e 0x1f1403f879102aa 0x58c343866501d2) (w 0x79428786a702be 0x2fba287c9630e8e 0xaa45f7498d8492 0x143c0a9499f855e))) (q (q (w 0x4343ec80ac9353 0x108430089f2936f 0x207a4e3c113137b 0x271c15987d30c0e) (w 0x1bd43bf8deb0a5a 0x36340448021003a 0x240c314872f0f42 0x14c0f2811f0246)) (q (w 0x223c40f460782ae 0x121c0f28243161a 0x240e00e86f50a5a 0x267c580847f0f9d) (w 0x1cbc6c6801d1206 0x3d448f877f0252 0x181c35381630cca 0x1d1c0f289a902ae))))))) (q (q (q (q (q (q (w 0x55a303c50f12c6 0x240e0a9811f123e 0x5a40af86650d4e 0x143e28786070d0e) (w 0x2ddc5bd898d066d 0x26419681428c0f 0x2c40a080ac8133 0x17439741418796)) (q (w 0x6fc0a083010f9e 0x26419a898517de 0x1bd43bf80b50a5a 0x7940a68085123e) (w 0x207a02ec60716ee 0x1f3c37a85210c0a 0x24d43e98ad91986 0x36340118af7003a))) (q (q (w 0x24bc5b486290e5e 0x240c303805d02aa 0x7943de8ce916ee 0x52a02ec50f0f5a) (w 0x28e439740998146 0x181e0f283010283 0x1b8c6148b690281 0x181c19a886b1b4e)) (q (w 0x14dc2fe888503ca 0x1ef43b488450fa6 0x50628787ad00ba 0x504303c51f0efd) (w 0x344423e8bee8283 0xe0470d447d90a2 0xe7475086289207 0x255c21980870112)))) (q (q (q (w 0x1eb423e8903114e 0x1f6429b805d0a1e 0x11f63de87690282 0x47c090814d05b9) (w 0x255c219839d1516 0x1f6428787ad114e 0xb763de87690282 0x16743898d8d087d)) (q (w 0x1f4c22a860507fe 0xe043de87690fb2 0xb743c886070282 0x1cbc64087ca8c0f) (w 0xe746478a8b0246 0x143c3d6895b088a 0x1ef43b481410fb2 0x199423e86f5045a))) (q (q (w 0x1674397447d80ba 0x115430383ff003a 0x1f641c082dd08fa 0x5063b487bd0282) (w 0xb7600e852d087d 0xad42988089043d 0xcdc38981b505ba 0x2214314824b0bfa)) (q (w 0xc1c08f801d17de 0x32743bf8b8f0e5e 0x184c1ff8a830b3a 0x1ef44a68af30f22) (w 0x1b343e98dff0ed2 0x143c3d681410f9e 0xc3419b405d80ba 0x7944be42dd8496))))) (q (q (q (q (w 0x8fc37a831f0bfa 0x1c4c16e8bef130a 0x124417b8885070e 0x1b346ff87d300ba) (w 0x1da43de81410f9e 0x259202ec50f0f5a 0x1dfc28f85ff110a 0x7400d872e8283)) (q (w 0x1f3c0a0c1410703 0x17424a82bb08fb 0x143c3d687690f7a 0x7941c0881e80bb) (w 0xcdc0e082dc8b3b 0x2fbc0fa863685bb 0x2c456c898505ba 0x5043e7824f0796))) (q (q (w 0x174353815b0cca 0x17628787ad0d0e 0x32ac1658cbb040d 0x1eec3bf8c8f0a5a) (w 0x1cbc08c81418ece 0x1bd419982e91c4a 0x914125823f133e 0xe0440d8223049e)) (q (w 0x1a9c3d088850e26 0x113c4df82f7073e 0x1da43de8499092e 0x17428787ad1866) (w 0x43c0738b428c0f 0x1d9e04388828d9b 0x50416581ff0521 0x3643e287670dea)))) (q (q (q (w 0x27c086414183ca 0x4640f4814102ae 0x914397833505ea 0x1b3414a899f13ba) (w 0x221455187130702 0xbdc20186a70f42 0xf2c47d8447092a 0x1da43de8c330c0e)) (q (w 0x17602e850f0f5a 0x50624a88a30219 0x167202ec05d08f9 0x1743a388850c06) (w 0x1f3c0ffc77f0a3e 0x58435382f71866 0x143c3d687690f7a 0x111e332805d0e8e))) (q (q (w 0x1c4a303c51f103d 0x126422787d3053a 0x1eb40ff87cf0796 0x111c02e87470a1e) (w 0x90469586f48d9b 0xe8436684f50446 0x113c4df82f9073e 0xf2c68084990d4e)) (q (w 0x111c0ff87cf1866 0x1eb43b487bd0c06 0x7fe02e87470a1e 0x348204bc00f012d) (w 0x143c3d687690f7a 0xe7455e444783fe 0x111c33281610d4e 0x12543b487bd137e)))))) (q (q (q (q (q (w 0x1d1c28787ad03fe 0x143c3d6849700ba 0x34c440f44f583fe 0x1f4c1df86090d9b) (w 0x125c24a844f137e 0x1eb40f287690f7a 0x746c681ff0a1e 0x2ffc37a81230e5e)) (q (w 0x13d408f81210c52 0x111c33281610d4e 0x1bd20ffc05d0e8e 0x7418c872f19b6) (w 0x153403588e0888f 0xbdc1c48387015a 0x29dc1e580b10576 0x1464301881e89eb))) (q (q (w 0x574353844703ca 0x7fc34381670cca 0x2592304c05d0e8e 0x19940ae86a7088e) (w 0x180c0ff868702ce 0x1dfa397c05d0e8e 0x18a2397c72f0a5a 0x336c67080bb1a12)) (q (w 0x1cbc15a808501ea 0x57435384470c12 0x7fc34381670cca 0x26e2223c05d0e8e) (w 0xe24442844700c2 0x1a9c67f82f70922 0x1a1c0b3866502ba 0x1eb402e874703fe)))) (q (q (q (w 0xe263de87690a1e 0x182603081210289 0xffc3048885088d 0x33fc1c484970726) (w 0x59c0ae86650d4e 0x1743a381ff0d0e 0x1da43de850f0f5a 0x148418c85f080bb)) (q (w 0xe261d983aa83ff 0xeb2223c3db0819 0xf74349450f984e 0x6c38b43dd8e76) (w 0xeec1d645f1803a 0x1cbe21289ea8d4f 0x1eee07780ed0d6d 0x2b22dfc5bf103d))) (q (q (w 0x4ca3dec1ef03ea 0x127c3e648838722 0x229e07086fa9147 0x113c36884211676) (w 0x7ec21d85f50c06 0x17b4187888709e2 0xb3608b82cc8da3 0x31fc301c6030e85)) (q (w 0x157c2fa89c109b6 0x14442498b110f36 0x1b4418781fb0a9e 0x6c2470c88709e2) (w 0x17b20d8c0110016 0x2a4c3cd4903955e 0x17742ed84db09c6 0x157c2fa888703f6))))) (q (q (q (q (w 0x247e301830f09e2 0x23841d989030abd 0x28943cd49038c06 0x12a448f890306ca) (w 0x153c39f88e1078a 0xc3c44384f103f6 0x2aba470c55f0bea 0x2c3c24985ed0766)) (q (w 0xd94368854f0a22 0x14bc3cd85f50abe 0x13c40fd88e10c06 0x12fa2f6c30f110e) (w 0x180c24f85ed09b6 0x157c470852f0f36 0x221c27881fb0bea 0x28a424944bf861e))) (q (q (w 0x14bc50a80591426 0x253458880928abf 0x2c4c288873f11f6 0xc3c0fd854f097e) (w 0x126427888870da2 0x2c62049c6d1061e 0x14bc6a441fb986e 0x229c339430f89c6)) (q (w 0x13c61b083b0897f 0x1202288c393092d 0x3a143a844818722 0xfa654a83e88bdb) (w 0x138c2facd491449 0x1b462d9881e8c07 0x207a145c5e50515 0x21cc15a45e58126)))) (q (q (q (w 0x742e0881e8e7f 0x14c411a8a528f37 0x221e18c881e90e7 0x1342453c591103d) (w 0x1cda470ca2506f6 0x147c35349039ad2 0x247e404881e8d4f 0xbf418186170e71)) (q (w 0x1ce45b986788c2f 0x335249ac16102b6 0x2dbc1bc49638ea2 0xf2c16e80b092cb) (w 0xabc33c815f0f0a 0xcdc18086c10d32 0x93c6d98ad9130a 0x13d434c497d800a))) (q (q (w 0x1d440b5815d0f0a 0x13d64be87390f12 0x31d467488671061 0x31d42f38830931b) (w 0x267e33c800510ce 0x17e457a44f589ea 0x211453b89631c32 0x1d441e58d010932)) (q (w 0x13d416483030f12 0x263433c42c9800a 0xb2427ac78502d6 0xb264be8739000a) (w 0x1a644b1c15d133d 0xb264be87390592 0x14844bec4e90f05 0x26363c787930c0a))))))))) (q (q (q (q (q (q (q (q (w 0x8f4372801b0592 0xccc1558809130a 0x25f24cfc00505fa 0x6c67086e51a62) (w 0x1e3c3c986051012 0x1b04124820f0592 0x26a60028db3133e 0x1d441880810149)) (q (w 0x184c4d4812b0252 0x1a6433c815f0f0a 0xcdc18082af037e 0x1b04124820f066a) (w 0x1d60028db3133e 0x6fe03a89630e71 0x17de37282e90bed 0x2d42fb88a907ad))) (q (q (w 0x2044ad822b1062 0x2f7c53b8cff0dca 0x336c6808b6912f2 0xb243c787890ea2) (w 0x1d439c80050126 0x1409181bf0d32 0x1a6427a81bf0d32 0x1d40028739037e)) (q (w 0x1a645558cd080eb 0x1e146e1865702c6 0xc0460140b580ea 0x14c02a8005037f) (w 0x337c5ba80b51062 0x5b439c81630d32 0x1d43c28dc30cae 0x54c0918004816b)))) (q (q (q (w 0x1a6405a82c981ce 0x195c3c281631b86 0x25cc3b740b580ea 0x1e3c30283d78b72) (w 0x1e4c40486c1048a 0xccc5288b73055e 0x13d6002801b066a 0xbfc36082af007d)) (q (w 0x143c184f50c2e 0x58439c8bff0dca 0x1d432b82c90d32 0x48c6588b68807f) (w 0x56c34c80050593 0x1d432b803f0cf2 0x13d65e78a8a807f 0x48c2fbca2f02a5))) (q (q (w 0x19e46c2815b0d32 0x195c3c482b30556 0xccc0dc800500ea 0x4ac6014785866a) (w 0x1401f88671062 0x6e43c4886b1b0a 0x1e163c283350666 0x33740a986e301e1)) (q (w 0x1e1415489350d32 0xfc03a86570666 0xf5c3c1403f800a 0x113c430898c87af) (w 0x2dbc551885b0496 0x1a64360815b0cf2 0xfc180861705fe 0x195c002801b0582))))) (q (q (q (q (w 0x38a201fc0b500ea 0x1a9a30bcc3305ee 0x185c3c7878314aa 0x1a645b480770ede) (w 0x1ce40b381610cf2 0x195c05a803f000a 0xfe3c4875100ea 0x2ac09a80290219)) (q (w 0x359203ac03d015a 0x26c6b140ab860a 0x1a9e0658144816b 0x1e163c685950e1d) (w 0x2c6a418c30105c9 0x13242d5485b84fa 0xcac14482029153 0x7142f585ef0bb6))) (q (q (w 0x32dc2e4803f05ca 0x24da144c0050e06 0x24d62f785db007e 0x2d543c78c0f0f09) (w 0x1a643818cb714ae 0x24d41448bed0246 0xb145b24289800a 0x17bc144859a858b)) (q (w 0x1c0c65b85c914ae 0xaac6bf4289800a 0x24d62e48c608b37 0x258e2b785071565) (w 0x178c2ed82b10b5a 0x1ce44048b550f1e 0x143818cb70512 0xbcc1d6497394ae)))) (q (q (q (w 0x195c03e83bb05e7 0x1dbc4b986c11b66 0x24d415a8b550f1e 0x295c2f585ef0b36) (w 0x143818cb71012 0xbca4b9c2890e72 0x1b02179c5eb00fa 0xbca4c6c2fd05fe)) (q (w 0xad46d986570776 0x24d469286c10bde 0x13ac446876f131a 0x164c4048a5712e6) (w 0x1ce40028703196e 0x1ce2144c78d0512 0x29ac3c7822b041e 0x32dc2e485ef056a))) (q (q (w 0xa2411180050e06 0x295c6308a571012 0x143818cb70b92 0x16ac44885b085e7) (w 0x24d6042821e9123 0x32dc2e48c6114ad 0x1ce24b9c0050e06 0x8b432b822b1b66)) (q (w 0x144b982b50512 0x295c360804b0bde 0x143818cb70b92 0x1724025422d85e6) (w 0x267e15583308097 0x12c1158739131a 0xbcc4b982b5045a 0x202465b82890446)))))) (q (q (q (q (q (w 0x1c0c00285ef14ae 0x8b62db881e8097 0x2f22144c04b103d 0x1ce462c8093007e) (w 0x12c62c881e85e7 0x874015821a92e7 0x12a40da80328057 0xa224d4c5f9071e)) (q (w 0x146c40f4289980a 0x207c00d80049373 0x1e3428d85ff0b6e 0x149440f49c78096) (w 0x274e68d881e939f 0x14c43a88b0b144d 0x2a624ebc79309c6 0x14c43a885a71626))) (q (q (w 0x2c2c6a349db8f26 0x14c43a889d713b6 0x271c3c7879309c6 0x276e5e4873893af) (w 0x14c42a389991849 0x8fc49287389333 0x1c0c01f89e38446 0x167a4f3c9c70f1e)) (q (w 0x17f42cb804b10a6 0x263450488808b3f 0x17f4025859f13db 0x167e4e3878f000a) (w 0x167c26d88e10a95 0x1e3c29887511646 0x1c0c01f89e3138e 0x23022cfc9c70f1e)))) (q (q (q (w 0x165c01f873910a6 0x14944f6897290a7 0x6bc61284db0ede 0x1e342cf81d513ce) (w 0x12c4eb85fd06ce 0x271c3c78531000a 0x23c461243679b1e 0x8fc2fe853103aa)) (q (w 0x1fac0c38c248b3f 0x238611f85310056 0x17c1508b6f0cf1 0x8fc47081d50b3e) (w 0x14c4002804b0e06 0x167e2cb89c70f1e 0x23c62fe8d1b12e5 0x167e1b38d8f0b3e))) (q (q (w 0x12c0498c5913a5 0x274e1b38d8f12e7 0x311c29f898d0661 0x8fc298878903aa) (w 0x1e4c4e989d791c2 0x271c3c780050b3e 0x275c002459f86ce 0x1e4c4b989c70f1e)) (q (w 0x363c1b3859f0ae2 0x26d21b3c4a90f22 0xd9c144459f853a 0x335c1b386e51a5a) (w 0x45c20342898f22 0x25ce293881e86cf 0x2774644898d1a4d 0x26d604985fd0f26))))) (q (q (q (q (w 0x271c3c780050512 0x274e5c282e28513 0x8b24ebc5b712e5 0x1b924f1c78d1a36) (w 0x1a624f3cc0513ae 0x1e4c4c680ab10a6 0x143c5888d09ce 0xf5a055c9c70f1e)) (q (w 0x1e3c1ebc9b50096 0x278a429c005138e 0x271c3c789b50096 0x6c05584bb000a) (w 0x318402f40ab800a 0x21cc0e0853f00bf 0x301411f88810a62 0x1e3c3c4875118b2))) (q (q (w 0x1414485c9138e 0x214e429898d8156 0xad4298887300bd 0xa242e4875110a6) (w 0x2ac00289c70f1e 0x2204478405f931a 0x1e3c27387930156 0x23c602f81c1138e)) (q (w 0x1e3c4da852b103d 0x12c4c68005138e 0x139c3c588f10dca 0x338c02f89c70f1e) (w 0xf5e1eb800480bf 0x1b04273c6411701 0x138c42982b510e6 0x1e3c3a8805f09de)))) (q (q (q (w 0x1414485c9138e 0x33da02fc98d0156 0x14ac4be40ab89ce 0x138c44680ab0dca) (w 0x144da82890096 0x271c3c7805f131a 0x1b0629587f089cf 0x214c15a823f13b5)) (q (w 0x263402f822309ce 0x271c3c789b5007e 0x24943c9405f800a 0x15ec16283de89cf) (w 0x8fc11182f3128a 0xa244e3878f19ee 0x26d401f8937000a 0x1ce462c80050446))) (q (q (w 0xb164e3878f047e 0x1ce416280ab09cd 0x1e3c381803f047e 0x88c0028289138e) (w 0x271c3c789b513ce 0x12e3c6804b000a 0x172462f8d9d13a5 0xf5a055c267031a)) (q (w 0x271c3c78703063e 0x14c44598998858b 0x1d4414485c900be 0x1b9402589c70f1e) (w 0x288a025c005058a 0x1c3a02fc3050606 0x1c4c38287011106 0x7400d86f88513))))))) (q (q (q (q (q (q (w 0xbce00e8456858b 0x3612181c3750e0d 0xc1619a83330372 0x2e521ebc6010c71) (w 0xe442de43df88d2 0x16f61ce814489cf 0x1c3a31cc0891781 0x101c3cf46e5972a)) (q (w 0x1df41d384610bb2 0xecc0aa8497022e 0xe9420343a780ee 0x1e3c1d2c40b0bb2) (w 0x45c37b879f0876 0x55c0aa877d01b2 0x1c0e21084610bb6 0x1ee43b288450ded))) (q (q (w 0x1e4e21d86f68f17 0x25523f8c0e10e21 0x6f42d68bdd141e 0x35bc40e820f0426) (w 0x1d9437082fd05fe 0xa437b85f90126 0xe943be421382a6 0x364109872d0232)) (q (w 0x108423085db02a6 0x1e4c3c7879f0d4a 0x113c24b878b0e06 0x84e1d984990dee) (w 0xe963be8b950f91 0x45c24b879f08c2 0x84e3d583b30426 0x17ea381c7930931)))) (q (q (q (w 0x130c3be438f871e 0x1c441c787938f86 0x83c0d981bd107e 0x1e3c04987650562) (w 0x2644049438f8842 0x10843c9878e90a7 0x21ce2e489a88f27 0x21cc3968c810f91)) (q (w 0x88c11886f30f26 0x1c4456580930eca 0xe9608c83a48de7 0x1bcc19a82ff0e5a) (w 0xe3c6b788530bf6 0x1a9423080930e06 0x113c342879f0f16 0xe921c7c4970932))) (q (q (w 0xbf4396879f08c2 0xe3c04982ab0666 0x1bdc3c586a5092e 0x1eac1d383b30426) (w 0xe3e1ea84588427 0x28e21d2c1f70a2d 0x178c46543a78b1e 0xd0427e875e88b3)) (q (w 0x149c51c4517867a 0x1f3c0b987d28de7 0xeb2381c5ff0bfa 0x26fc24a478b8a3e) (w 0xccc13a83048f27 0x2ce3ec80b28fa7 0x1f0a3eec7dd103d 0x1a1a441c7c10ac6))))) (q (q (q (q (w 0x16340f245b58b6a 0x111e1b28446911b 0x28ea459c52f17c1 0x226420448cb8d5a) (w 0x223420548998a7a 0x18c459d877091e3 0x204409887aa926f 0x1c0318dfa8263)) (q (w 0x255617c864480c7 0xcda4bec23f011d 0x1614310498d847a 0x266671987208c43) (w 0x24ce35689330e45 0xf1c3bb874d06bd 0x26d665e8cd29353 0x2a0407c8449056d))) (q (q (w 0x63429782990af2 0x20bc0f94299830e 0xc3c3b24449831e 0x271e4ad85b0905f) (w 0xbc24edcbbf0595 0x17f43c042f18bfa 0x279e1228c3a93c7 0x388a4f6c23f066d)) (q (w 0x12dc0f649f38bfa 0x924157832e83db 0x27e6678879493eb 0x3a62504c5b70c75) (w 0x14c40554a0d8866 0x26a61e089a88157 0x20a50dc52f1be1 0x4c04b40838a66)))) (q (q (q (w 0x207640e8092812f 0x1b023b3c1d70ecd 0xc3c22446c1863e 0x2ce04780b28893) (w 0x2702031c18700c5 0x3a2c4a949c19d16 0x28567428a1492a7 0x2fd2510ccbd161d)) (q (w 0x23d46634a259d0a 0x28a66068cc691eb 0x18c2063c0c7198d 0x182c1bb46318b1a) (w 0x192644686488c17 0xeba48dc52b1235 0x14c43f543af8c7a 0xc360e0830c8fd7))) (q (q (w 0x16fa361c01d0d85 0x64c0d845bf8b1a 0x6c61a387ee8327 0x14f23f7c58d0815) (w 0xc3c14c453d8b22 0x187e302861e8533 0x283a02cce8500b1 0x22141444a0f8b92)) (q (w 0x28b618c8d368513 0xcda18cc3190fe5 0x61c0f547f38446 0xc84049832883d7) (w 0x207640e86f68653 0x24a46cc30f11b1 0x181431049f393e6 0x246e18f891a8c43)))))) (q (q (q (q (q (w 0x271230fc5210c3d 0xc3c40b49c58a5e 0x7ae11981ea902f 0x308a119c5f11599) (w 0xa6643b88e70532 0x17163af85c50e31 0x28d63aa85c30ec1 0x82251fc55b0829)) (q (w 0x46434e4a4180fa 0x29262fe87a29487 0xcd2526c5fd0ccd 0x341a498c2311262) (w 0x206a527c1f503ee 0xcd40fb8dff0dae 0x17f43984a53848a 0x4642fe86a894ab))) (q (q (w 0x13c6ee4a5f9492 0x299603e866294c7 0x1f0a537c5ff0d49 0x198c109878f1c1e) (w 0x16450c4a758bfe 0x393c3914a8d8876 0x69c0d981ae951f 0x2a4e2c4881e8367)) (q (w 0x15b24a3c9470cbd 0x1cda54ac3e704d2 0x1d1439d84631606 0x15e02b83449533) (w 0x34ba54dc1e90435 0x238c1d14a9d824a 0xff61fe858091c7 0x2aa637c85930e51)))) (q (q (q (w 0x19da559cde50e41 0x1a4255ac7011736 0x1dc255cc2ed05f2 0x170c3da4abb88c6) (w 0x17c42f24abd8f32 0x2b260b483768bcb 0x170638d85c10ed1 0x13e61fd87d909f1)) (q (w 0x1a7439e81610cb5 0xedc39b47699ce2 0xfec0934acb8e8a 0x2b361db8416824f) (w 0x2b46073802102ad 0xdda56ac57906bd 0x100c08a4ad78262 0xb7c13c8142822b))) (q (q (w 0x31ac4ab8cfc84f3 0x16942b5440394ee 0x27fe13089fe95c7 0x172a4e0c5f91381) (w 0x88c4914aef8006 0x14bc27c8b1095e3 0x10ec02c44f989c6 0x2bde08c840695eb)) (q (w 0x44e089827f0219 0x126a57dc39109ad 0x2e40a24afd8766 0x226453c88f095ff) (w 0x161c33d4899911a 0x24c3c1873b0f46 0x23c61c8878a8b0f 0x29e654b8b8b0931))))) (q (q (q (q (w 0x1312582c2a10d1d 0x17742ed8369033a 0x1ebc0b68666833b 0x131600484fe86d3) (w 0x198a27fcb050cd1 0x1ebe32d846b1606 0x355a582c54f1625 0x2684326864b0036)) (q (w 0xc12585c5ff0a0e 0x172417182e504ce 0x110c659809c85c7 0x318453587af1936) (w 0x162432b85c90cce 0x163c2ca81e5128e 0x196c300801b14ce 0x19c33347af8c96))) (q (q (w 0x299c32b85890006 0x6c32585ff1616 0x29ac4a340678f5e 0x299c0b98a4c8caf) (w 0x172403386630cae 0x19e3d7801b0cca 0x328432bc2ab05a5 0x17fc33189dd1912)) (q (w 0x19c2c78a67149a 0x1932033c01b0c96 0x239a033c0670c1a 0x10623d7c8770736) (w 0x3652585c3e3086e 0x1ae45474b0f9436 0x207a195c0930656 0x19ca588c1cd17ae)))) (q (q (q (w 0x2c4e334867d02ca 0x1ca258ac15d0d39 0x125a58bc72b093e 0x38c5a84b1b85ee) (w 0x3d46708b5d17fe 0x2c8e296841a963b 0xec448d84fb0fbd 0x1d0227dc3650a4e)) (q (w 0x1ce42f88093114e 0x1f7e1d984848e73 0x1ce67348d7b0e71 0x229e0a9811f0d6d) (w 0x2daa592c2fd1ab9 0x118c4bf4b2785fa 0xb5604482d492ff 0x18406a82830291))) (q (q (w 0xee45644b2d801e 0x2cbe1f9810c9593 0x1ec259cc2f90d41 0x88c6c282030a56) (w 0x1ef41854b3d838a 0x2cbe1fc8b2e967f 0x30940038b7f10a9 0x311c01581e903be)) (q (w 0x2d062988881047e 0x20ce65e88330931 0x126469083a1137d 0x23ae21088ea9693) (w 0x221a2eac5830ba9 0x148420d40018002 0x17562ea86a8910f 0x13fe27f8aa10cd1)))))))) (q (q (q (q (q (q (w 0x1754550c51b0d45 0x3bc07686348bab 0x2d460018494969b 0x2bee3988afb0f99) (w 0x2d5e090811f0c69 0x2d5c2f48afb0f01 0x55c08b80ef1cc6 0x12c2c48d9902aa)) (q (w 0xeec43d45e98b2a 0x39ec5604afb8cce 0x163c0f285e917b2 0x202c29785950096) (w 0x176c457837496af 0x2d844a6887e96c3 0x1e0400187bf0eda 0x1654025858f03ca))) (q (q (w 0x2b843444b618b12 0x21fc4578169080e 0x1db42f18b61129a 0x1e041c880030f7e) (w 0x1654025858f03ca 0x22be6cc85890f9a 0x18d41f384f1083d 0x199c278c07f169a)) (q (w 0x1dc2f58b57115e 0x7942f487810722 0x1f342ca804b0b1e 0x13c2457cd990b12) (w 0xe4403b85eb0102 0x163c0f285e90f02 0x36643e685950096 0x1f4457d84f18b12)))) (q (q (q (w 0x17a403b8781115e 0x16242f58d990f9a 0xecc50c81308bd3 0x2d364288c9895f7) (w 0x3bc5c981690031 0x2bec1d64b5781da 0xc2f485eb0a6e 0x163c0f285950096)) (q (w 0x27c40d989b095f7 0xf4c1cd8b0906be 0xe6e2978989061e 0x105a1e9c49d1455) (w 0x1ae42ed873d133a 0x13f42828a4b0766 0x8fc2ab80f9052a 0x7942f185eb18f2))) (q (q (w 0x12c21d84210b1e 0x12741c882230b2a 0x17ac1e982b48bd7 0x24fc0ab43d38bde) (w 0xf4c26984d1166a 0xf4e457852f09c6 0x1ea44c98a1d0e85 0x166c1228bfc8bd7)) (q (w 0x10841e985eb1436 0x22bc27184430876 0x1654025858f03ca 0x1cec5088c7287a7) (w 0x9145fc45eb8446 0x1e542f58a1b0b36 0x138c221843b07a6 0x12c2c781e5115e))))) (q (q (q (q (w 0x166c4f343d38b2a 0x28722f5c4e31436 0x1dc42f5873702d6 0x10ec21087730cee) (w 0x1ebc58445eb8886 0xc3c2f587771313 0xf4c04789888bd7 0x7942ca804b0bd6)) (q (w 0x22bc187852f0b1e 0x2b4c2ab8c7887a7 0x1ebc163835f0736 0xe6e187887711ce) (w 0xd7c1bd8a3f15a5 0x22421bdc52f14fa 0x289c587855b14da 0x351c0dc84e3128a))) (q (q (w 0x271411a85a28bd7 0x14bc0dc85eb09a6 0x32f427189451a8e 0x134c407839a89a7) (w 0xf4c5408a27197a 0x12c457830f09c6 0x14bc2c781e50b2a 0x2a041bd8a268737)) (q (w 0x14bc04787af1612 0x22ca187c4e3061e 0x15aa1bdc5a30a76 0x12a1e9c5af14e2) (w 0x163c0f285950006 0x15e41e9841889a7 0x2adc2d8457987c6 0x27bc6de44ef89de)))) (q (q (q (w 0x1d0414a82ad05da 0x328c2bd8d050b5e 0x28643d385ef09de 0x163c0f285950096) (w 0xe6c2c9880b09a6 0x2294231894289df 0x317c18d894907aa 0x7942f184ef0bf2)) (q (w 0x1e9c3bc82c10b1e 0x134c2ca804b1432 0x13be2c9839b1016 0x1a840b48a871315) (w 0x2294231860d1476 0x36f421087790bb6 0x202c2ca804b0886 0x17ae1cd831b0b26))) (q (q (w 0x5a44c584830d41 0x229423188ea8907 0x12c50c87a709de 0xe6c40584d30b2a) (w 0x2a1c350480f8b26 0x22be0b4898b02be 0x13bc2218dbd101e 0x16540258a190f4e)) (q (w 0x164c1cd880b09a6 0x28642f587a689df 0x202c26985950096 0x36f22f5c5930736) (w 0x203e4058593115e 0x188a457c2451619 0x1a8417789d9005a 0x1d040b681650cbe)))))) (q (q (q (q (q (w 0x15cc40780e9115e 0x7942ca804b0b26 0x1e9c2f5880b0b1e 0x134c2ca804b1432) (w 0x13bc2c9839b1016 0x118c570845a85df 0x110c53683d5114a 0x12c50c87a70bc6)) (q (w 0x164c40584d30b2a 0x176c2e745eb8736 0x17ac6de82ef0bde 0x2e5418d42ef8736) (w 0x28643d3877908c6 0x202c26985950096 0x382a269c39b0b26 0x1d0412284d3150a))) (q (q (w 0xe6c2c988a505de 0xf8c50a42ef89de 0x10ec47d83c509a7 0xd5421a84d289df) (w 0xbee17d8a1489a7 0x341436a88af1945 0x164c0b6880f0e82 0x1234405858f03ca)) (q (w 0x1e9c1d985db08c6 0x134c163894709de 0x12c2c781e51016 0x1d743d882ef0b2a) (w 0xdda2e7c39b0b26 0x173c2108443101e 0x13bc3d383b30bb6 0x164c3d8875d05de)))) (q (q (q (w 0x163c0f2839b1016 0xe6c45285950096 0x16545a8804a85df 0x52a277c58f03ca) (w 0x328c15981f101aa 0x173e19a893d0666 0x178c2ed89a30e81 0x15bc45284630b26)) (q (w 0x24f41848ca28bd7 0x134c2b985eb0b9e 0x1e9c2ca804b0006 0x7942bd859309de) (w 0x174a2f5c80b0b1e 0x176c2b785eb0a82 0x1e9c23182c10bc6 0x15be2c988a509de))) (q (q (w 0x164c2a088fd0635 0x118c17788470582 0xf9c2e74541914a 0x16ac6518a250612) (w 0x173e2698d05134a 0x197c4ec8c750c45 0x262c0b6857301d2 0x15bc2a085cf0e82)) (q (w 0x12c00184ef0f4e 0x202c2c781e50b2a 0x1e9c2318b030b26 0x2294177884709de) (w 0x120a277c5930ef2 0x164c21d87a702be 0x12c40584431b7a 0x10ec3d389eb0b2a))))) (q (q (w 0x12c3bc84ef0842 0x202c17788470b2a 0x176c24644838b26 0x1af44f5862a89df) (w 0x144a2a0c0ed01de 0x2c241e883a31082 0x1504009807f009e 0x10ec2108aef00ae)) (q (w 0x20fc0018a828a83 0x15ec2d3817d01aa 0x1dd42a0856904f6 0x3bc20884350886) (w 0x54181da 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,21270122686145945190439363693699784736),(1,16309264599),(2,14362820694),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1531967),(14,516155),(21,8781686103768810471592),(22,118761685377159),(25,8781695141208057561256),(26,69823398930376540992635015),(27,102265051635847),(28,9150454358653925695640),(29,74959156848846727807688736),(31,14362001441),(37,1753174),(43,1663119),(44,1035949424827359432),(45,64684394240824845022716050),(46,16241279009),(47,589328374445270574476238848157),(49,6494033120253912924299),(51,58335983940634279239983120),(58,534852967607865303783185719431),(60,9187505493131415617730),(61,544998783004925981),(65,1040428282691068039),(71,132507124932784),(73,1572993),(74,7084252339176946802713),(75,1071953480082743435),(76,66498631664601462463430801),(78,75264487676546081145290905),(79,114910240563337),(85,1094507216642728117),(88,132506252443793),(89,8892402621749917139120),(90,4624926718783162830414067023356047),(94,15369765085),(99,463919145969770518),(100,11745337483),(105,1080990361922691111),(109,15101264077),(111,702645114417717281),(117,1040450275608043655),(122,11745280145),(123,1080987619922960528),(124,1121530463808970936),(137,972877035583225992),(138,8154433775209471484040),(141,1121530462734917785),(142,851243555451494426),(146,16107962497),(147,9187559539076595622088),(152,131956428898385),(153,4501523517975896342554),(159,864776897476436001),(160,68010047157495888950247560),(185,1121528813466951794),(187,873790146729820294),(188,873792345753075846),(189,1008911880116879393),(190,124804368777350),(191,117657945882758),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(201,71939498793112199188775054),(206,4759723895660592160775),(207,118209245290641),(209,8855446047466539458593),(211,95668787273862),(212,581008337698111502),(213,126455515504774),(214,10201554968),(215,132506654736553),(216,75264524628593670587252920),(217,1085494515467608198),(223,58337570689430827004280978),(225,131947905630289),(228,2170465435547780508135207559380998),(232,4827785482278861670435830018285590),(233,74962256122560483270262928),(237,136355683147854),(238,95669055742090),(239,102266125508746),(240,102266259726474),(242,16241320050),(245,71937543406702542388838534),(246,130304208887976),(249,1121528813870252205),(252,131957301321870),(253,9224462011331243352234),(255,549504033309073455),(263,136902151110825),(265,1080934836585889873),(267,16644980855),(268,792729753094307879),(274,122105197422654854925770786),(275,589328374592813001318297878667),(278,576525630872313918),(281,1116998268892332096),(291,8892168412026620747834),(297,8855301948225745174700),(301,32439284441130),(303,2028404386284037923462673126735878),(309,102266662445202),(310,133053390684339),(311,133052988022930),(313,15436013646),(316,56826413419416140163268748),(317,9224466535823135162514),(323,70376663924798),(324,133046745874458),(325,1035930172098207758),(332,75264598474125005643186321),(338,16643981423),(339,14429692051),(346,11677450286),(349,72846193360510446021918877),(351,136351858401432),(353,1040455773166362759),(354,516150),(355,8892357580805304238225),(356,12550643847),(357,549472143847800858),(358,698125016411553834),(361,106115422945461),(362,1071983716719779975),(366,8892326053407815499945),(369,8966144546653372637338),(375,132499137585207),(376,1116991675178483841),(377,549505682912428091),(379,8412728729037172129949),(381,1035946675981140177),(385,67704568679276703480283153),(386,1026926830530494635),(390,1085489020191318185),(391,9187573055923462791344),(394,616566985867583820107105132576),(396,72541305137525238052282400),(397,15436013674),(398,8781690634858845749382),(401,1080969474154692667),(404,292768064666468384),(405,554655172902065243656796176432),(412,106115489931431),(418,1663114),(421,990898032504709268),(430,531473140380483654),(433,1121523863517593781),(435,698125018626482250),(436,9150593946049359388705),(437,118761685950611),(439,9150454357554413928600),(441,117661167575174),(442,4722803382616336891921),(443,576514084523606048),(444,589328374592853540312551121064),(445,75264524642111064458494120),(446,6826088037025628405894),(448,16241279039),(452,941312800562167878),(454,648561780674912271),(455,950326597759230026),(457,8412728724089973784721),(458,1117024664621220008),(461,1085494511775735863),(466,15906611389),(467,4722915985253485469751),(469,495439944778072134),(470,495439944778072078),(471,8854874054577520951310),(472,495439394686681102),(474,864790096045735999),(481,9187505493130475708561),(484,9187505493132220842129),(488,131956429430928),(489,616567893005251421379398942871),(491,53332219789341),(492,12013748371),(494,7084252352374509142076),(495,481935193209544730),(496,9224471048769685340372),(500,8929260078351202803912),(501,9224466535823403532434),(502,133055135768722),(504,508960090112598033),(510,136355885293748),(513,8412728725738234290321),(515,549489738181591066),(516,531473140380483606),(517,531473140380385302),(518,531472590289027094),(523,576514084792107088),(525,66528171900990),(533,1013422628717961364),(536,846763051541749900),(543,4722915982503162921015),(547,35667554893689309088047126),(548,9187573055923462873261),(552,9187505488733100589209),(553,8265118743802924302488),(555,549505682912428094),(556,535990485245509674),(557,549489738181656602),(558,53331682918429),(559,68917073748281861346967709),(563,9150675030637351862389),(566,1080980472493310064),(570,15034196124),(571,64878770217022),(573,508960090313981969),(574,16242311282),(575,4501537040870077489214),(576,4243233072696968011855),(577,126451823632439),(578,463918595744325646),(580,8818331845552306044950),(581,1121523315976298665),(582,576514084792041504),(583,4722884457307113709630),(592,1008885488482263073),(593,495445992158969870),(594,14429921343),(595,16242229475),(596,1982691),(597,34458149440692921592774690),(598,137455262523578),(599,12483674158),(606,12885811264),(607,864774697177841687),(608,4243233079294842822703),(609,38991658108215576318369817),(610,1094501167717859475),(617,1121529913314828501),(619,414381198463688730),(622,684613669787197518),(623,106114617516185),(624,702640711069343769),(626,132506655137993),(627,4243233078744281899050),(628,576525630872182846),(631,535981688145707040),(632,136349173604407),(633,1117020816129196200),(634,594277717488507509180875276428),(636,616567288468577162365918314690),(637,32342566095827116572925966),(639,5756068764668912132124),(644,8412584596254762442891),(646,75264524628598619060584605),(647,58032498107127562383130638),(648,8412728728488221622417),(649,16108069036),(650,102266997989522),(651,67077592154179),(668,36574249303447273030254680),(669,124806650757288),(670,463919145969901590),(671,616566079062971041391935086764),(672,2776773571559174533575756026974307097563111456),(676,106115490029747),(682,123708548259985),(687,5050916750649931939555749536530626),(689,531486885617983550),(697,133605160050835),(698,44131105699797613446176793),(699,64878770217019),(700,75264598406562766439227578),(702,1121515068766822581),(703,134706416476340),(704,136355885252788),(707,9150548936443512651866),(716,4464648044775266025504),(717,1121529913448865973),(718,1089941486756053102),(719,4464404833902378016800),(721,1026919682631073959),(730,133051108515864),(734,8117508757464802345108),(735,4722884457306039967806),(736,133053994713211),(738,12483256387),(746,9150287685331309805596),(747,1126033512673812693),(751,569488991287403052671080718361),(754,864758206584176704),(755,12550545547),(756,16643973175),(758,14497112150),(760,12885426239),(762,8781695141208057888968),(763,846779546363838618),(769,75264524673637914204881096),(771,4722915986902954401854),(772,990878239617589387),(773,508960090113048608),(774,481935193209790493),(776,14351864145614343323654),(777,1117016417008984216),(778,14315123789751604543522),(779,8892357587951122882713),(780,14429937811),(781,3187043),(782,11745312907),(783,4501550551669362114607),(784,549505682576826430),(785,1035908187906162790),(786,6789199049178161004692),(787,14942313105852063088706),(788,1089951383434608754),(789,1080944184179867760),(790,1261591),(791,96217066496016),(792,8486020236247892090902),(793,702641815480746012),(794,1116972981198831736),(795,68009751991583457846370444),(796,14429839495),(797,80273610948714),(798,16107036751),(799,125903880405126),(800,1884387),(803,16040878255),(804,8929260009623403552790),(811,136902151200949),(821,684627416971264024),(837,136904567160984),(838,4722659247634904252433),(851,8117274542246364078220),(853,132504104698031),(854,15033663581),(856,8781487945385206186150),(857,6862891415789319348250),(858,12416393279),(859,864771402066083904),(860,35738087784496),(861,123709555384531),(862,80273610948686),(863,16108011631),(864,463901001410535466),(865,3947959048583220944910),(866,80273610948698),(867,1008886590141939808),(868,544971292731129894),(869,481917598876016666),(870,8855013683211016847407),(871,508960089509019662),(872,1130473883133919294),(873,53332421574688),(875,15101141148),(877,576525630872182843),(880,1126006572088516762),(881,869294244422115472),(882,414381198799192090),(884,12550561934),(885,14832705692),(887,436884901942657053),(888,963854992854368390),(889,4722915986902551584815),(891,16644964481),(897,133056007512178),(911,9150548933144977547322),(919,4169401057656271274009),(924,126458200064064),(927,12886327342),(935,16241279087),(947,132502896615563),(948,1008911880117420065),(954,106115355795602),(962,14362271850),(963,123),(965,508950743660183566),(969,8412728728487684751513),(971,58337460004466084392616056),(973,576525631207882811),(983,1121528813870227632),(985,684613670927802423),(989,968379483135492160),(990,936852637952909448),(994,1089955232597753970),(1001,1026926830530486443),(1002,1080969473349263407),(1003,44131105699797614385815567),(1004,1026942225639678146),(1005,968380584526274698),(1006,72544035462848368971006014),(1007,941308952808382478),(1008,35667370426252419142180911),(1009,16107184206),(1010,72846562295391919676080304),(1011,8412692696941886718105),(1012,14564376787),(1013,8892380108696830992554),(1014,436896997308817433),(1015,517962341498273814),(1016,1080925489058750487),(1017,12953518129),(1018,1080949679992873053),(1019,10268819591),(1020,580990743364321294),(1021,123709488234649),(1022,1080962878159519873),(1023,1523835),(1024,53332488683552),(1025,1121524407836917814),(1026,9187573055923462873301),(1027,16643973207),(1028,16644751479),(1029,16644882551),(1030,909402),(1032,131951059804241),(1033,8965991420966902775942),(1034,7084387429022752432142),(1035,75264524673637914204905686),(1036,118211527385238),(1037,74962293209714411527741616),(1038,131953811882113),(1039,576527830432464958),(1040,131956428611680),(1041,66528171753532),(1042,123709018415257),(1043,14429659278),(1044,14429667481),(1045,1007670),(1046,84672663699510),(1047,136904701403248),(1048,9224241334398605303962),(1049,9187491977385200500881),(1050,657604169670508590),(1051,436884901942657056),(1052,132506252411081),(1053,837749804301860922),(1054,837755852756664378),(1055,869296995013394588),(1057,6862891440529069260833),(1058,9187505493131415535773),(1059,131956831346800),(1060,16643973198),(1061,117660630048832),(1062,80273610948662),(1063,126458870554720),(1064,106114617548957),(1065,12349448321),(1066,1071953480082833547),(1067,1121530462063755417),(1068,118210050629785),(1069,136904768463029),(1070,7121294494496553648182),(1071,16643973226),(1072,123709622001783),(1073,102814606057614),(1074,10336018579),(1075,12550611091),(1076,137455262802098),(1077,1116998823077904536),(1078,102814740168794),(1079,133055336538247),(1080,14430003350),(1081,75868655510506361046114478),(1082,1071958978312134825),(1083,1121528814205984944),(1084,8154415755863763951803),(1085,4058765631409378418702),(1086,136352327721024),(1087,136354475204704),(1088,1085473625686343855),(1089,8855473048172911779902),(1090,1982587),(1091,544998784414236719),(1092,3948067152569081397327),(1093,1080959577744744497),(1094,16241320023),(1095,16644833409),(1096,9187523502581048737944),(1097,132504104698029),(1098,131951596937240),(1099,8154433764214355206280),(1100,337600322000811082713034240617569338384406),(1101,1071953480082866191),(1102,85769021038653),(1103,105564794118208),(1104,130857387450534),(1105,1116958686003912803),(1106,15436013658),(1107,7084256871918599192640),(1108,9187577554025263595719),(1109,118211795427475),(1110,74962293218737005958398120),(1112,16711983288),(1113,1121528813870399654),(1114,16107552879),(1115,909366),(1116,123152752181295),(1117,123156980162656),(1118,133051376877661),(1119,7449526319),(1120,292768064397901853),(1121,53332219969568),(1122,1163291),(1123,1121529363625943209),(1124,517946946456313882),(1125,8264843976939003379744),(1126,14429610126),(1127,8892402601955956195497),(1128,136352328261805),(1129,508965587872350237),(1130,118761685803158),(1131,126449877377063),(1132,9261387053816064991401),(1133,36876702141800011595964466),(1134,10537320595),(1135,851282596570955932),(1136,1085493966986928298),(1137,4787193422043981157802353867030560),(1138,576520132105822237),(1139,1121528813870252208),(1140,136127569817955574348880391086603411529738),(1142,1085498366912733360),(1143,53332220166176),(1144,4169446095851635728398),(1145,55617118538808251510825103),(1146,486447589735522346),(1147,55616786497414924738887814),(1148,1116998267818156087),(1149,8892357587952331268290),(1150,62129588371516),(1151,63778184716348),(1152,9150454357004658213016),(1153,136352327385145),(1154,8781487944834846146698),(1155,85767141990461),(1156,702593981087080474),(1157,6604465837232668205078),(1158,6161743979463638966294),(1159,1116976274834137143),(1160,1085495068377850032),(1161,1116994973847191595),(1162,35667111987164711735386134),(1163,2028466291749516073565333873770506),(1164,62871522186868501603516555),(1165,463901001343385614),(1166,44130884320831242423099418),(1167,9150548901257127247934),(1168,10335928343),(1169,463901001410535438),(1170,544971292731113504),(1171,136905439715529),(1172,1116999922856960055),(1173,34156212967058508525740046),(1174,1121528813870096557),(1175,1204366),(1176,1071962825931726990),(1177,123157785837664),(1178,1071953480082833553),(1179,8486033761890248351766),(1180,35666521691354353029759001),(1181,8596759265629327523896),(1182,136903694753961),(1183,14564253847),(1184,1080943079768596527),(1186,9187573055923462799541),(1187,126453501845520),(1189,864776894657568827),(1190,8892357587952868188354),(1191,118211594215559),(1192,67705159069672000947970080),(1193,74962293218737005958660296),(1194,702640711069573136),(1195,8412728726839155589314),(1196,1008911879311573025),(1197,9187505493132019597506),(1198,4501550554418946785362),(1199,4722915986902954262575),(1200,972892429752672403),(1201,74053827723341197206233195),(1202,589328374592853540312551121049),(1203,12013715603),(1204,33248374904215516744073233),(1205,340313440749123201931280012346368383565846),(1206,1035933475129811008),(1207,6825826766117115674646),(1208,136904768684149),(1209,4722915986902551609391),(1210,1121529363693240532),(1211,864770299802632225),(1212,10335953035),(1213,1008889889078911009),(1214,1085498367449505967),(1215,544988887333396560),(1216,9150269686876725846048),(1217,8117436682278578323596),(1218,12953493680),(1219,72844901764127625510502540),(1222,106115221545105),(1223,15034196169),(1224,12953518253),(1225,1008911879848673313),(1226,15101296841),(1227,990895282651758619),(1228,6862837375895211556896),(1229,128108205899977),(1231,1121502422705283248),(1232,576520132038713373),(1235,123709823754385),(1236,1013426478417846350),(1237,531485235679551550),(1238,508965588275257404),(1239,508965587939500061),(1241,1121520016703504534),(1242,9187491977384999534737),(1243,37887480772766443021092091777892057224),(1244,4722915986902954631230),(1245,62129588420682),(1246,119303521919056),(1247,8412728726838417309849),(1248,1130536013192208592),(1249,481939042305957930),(1250,1121528813870399662),(1251,75264192587205291147804856),(1252,7932942210597533524001),(1253,16309403835),(1254,15033294944),(1255,4722915986902551748670),(1256,900821639964467334),(1257,9224218816401005461676),(1258,648567828726947869),(1259,576525630670618671),(1260,86321730297995),(1261,67704347336351772450349082),(1262,132504104689837),(1263,864776896872398881),(1264,9224214307853307166858),(1265,16644055118),(1266,103911433003100),(1268,106115422945437),(1269,508960090113040416),(1270,132504104665263),(1272,127008090284167),(1273,1116996623987441793),(1274,869298093518168209),(1275,9187568541327712329912),(1276,15033393248),(1277,508965588342366287),(1278,14564352151),(1279,517963988886544413),(1280,436899747295928345),(1281,1966191),(1282,118761685926023),(1283,1008911879848984609),(1284,80273610948731),(1285,4722911482202070376473),(1286,1013429227600052344),(1287,73449401720558119835222150),(1289,72846193360509896266252482),(1290,1035946675981140168),(1291,616567892894588977933727752392),(1292,1121520017039089872),(1293,132506654875817),(1295,549492486960726090),(1296,1121529363693281496),(1297,71939498793112749145948328),(1298,1049465171511795922),(1299,1121530463808970968),(1300,4169446095850494369806),(1302,74958714054896727640891424),(1303,6936818043812565958807),(1304,86322065752118),(1305,9224489063168194805970),(1306,1597563),(1307,436884901674221593),(1308,576527830432464955),(1309,576514084792107040),(1310,9187577554575019221164),(1312,33248374904214966652682257),(1313,8264843959346414444571),(1314,15101239504),(1315,1126006022265520285),(1316,16644055130),(1317,1121528814205984976),(1318,136349106577424),(1319,72845455328593169156866193),(1320,136902151209113),(1321,9150670551779152240813),(1322,136351925149754),(1323,15436791927),(1324,16617195862012337906097615151594356742),(1325,4353697344013394558998),(1326,481935743771099215),(1327,1116978478152376347),(1328,508960090381549647),(1329,465519862226156918735029526667),(1330,8855085735304879267855),(1331,4722897966455654572094),(1332,124802153930826),(1333,16779190503),(1334,118761685926041),(1335,131951865372700),(1336,102266997989527),(1337,117658080182418),(1338,594280739987465425948097765423),(1339,123708816728209),(1340,1117024664621424808),(1341,1008859099263885338),(1343,8892199930625599651856),(1345,120956816359563),(1348,136903225057464),(1349,8117522241875204046988),(1350,9187514500331140153544),(1351,8265006138415116664865),(1352,9187564043226448634064),(1353,4722915988552020377655),(1354,9224466535823470715027),(1355,1117024664621359272),(1356,1080969470195269664),(1357,8781501456184088305830),(1358,1080987063790862398),(1359,71938244396500788295458962),(1360,85769491177500),(1361,1013428676367556761),(1362,616564265231199967617458257975),(1363,14429593735),(1364,126456320417850),(1365,86321931640974),(1366,134706416525492),(1367,481935193277063238),(1368,1163287),(1369,6862697755509462089760),(1370,5608319148050912501792),(1372,102265050898493),(1373,6510321742),(1374,1876091),(1375,66498742345067553988214924),(1376,118211594018951),(1377,103916332540050),(1378,702614874089963585),(1379,4243215057748501389391),(1380,4722803380417313579025),(1381,1080969470195408960),(1382,4722875442960026763343),(1383,1089989871509602502),(1384,10268778631),(1386,75264672270106851274195138),(1387,72543813966811493957304352),(1388,132504104698001),(1389,9187550532427432255689),(1390,8412683683694915371161),(1391,6936818046562083356826),(1393,75264598438093461523153074),(1394,481918149437308975),(1395,1035951066040360999),(1396,136355885252797),(1397,1040450275608019079),(1398,9224462010780346433682),(1400,797193762584780814),(1401,8892357587952868163778),(1402,9187514500331542864072),(1403,4501419935183594283037),(1404,133055337078985),(1405,43525720340166386731376654),(1406,123709823844433),(1407,8117373623087500779660),(1408,132504104665233),(1409,508960090381475872),(1410,1121528812863561843),(1411,684626312560058384),(1412,9187505488733838868674),(1413,1094492921246458006),(1414,136902151110809),(1416,21270122658909449277066971535796207663),(1417,8265006121922442043416),(1418,8264843959344669401113),(1419,1035930176594927674),(1420,9224462011331243311274),(1421,8412728721890346549405),(1422,1085474174569488529),(1423,1228827),(1424,10201063448),(1425,544998782132535343),(1426,9224466517679649759386),(1427,9224466517679649759402),(1428,486447590205251631),(1429,1085495067303846033),(1430,544757696146978173362172469387),(1431,959382729375531144),(1432,7379494858986439647366),(1433,133055471313042),(1434,11879637135),(1435,876498424257900584413914808362),(1436,1035913683047817277),(1437,517963990832963606),(1438,569506826264075194759058415654),(1439,62871227020967617787732104),(1440,75264524637588223780389039),(1441,557138306461838821665126088838),(1442,707145415577878634),(1443,544998782937817117),(1444,68917073689722417646280845),(1445,136904298914000),(1446,67706967152375837140164704),(1447,8781519470032237764750),(1448,133605764038871),(1449,4722803379867624931353),(1450,133606837903547),(1451,7932780074412939157537),(1452,98967590600758),(1453,1126033512673779925),(1454,132502896590993),(1455,95665095827510),(1457,1117015867252736089),(1458,119311374639250),(1459,8892402596457726746766),(1460,12550643854),(1462,102814740168758),(1463,106114684625049),(1464,106114214731921),(1465,106115490029721),(1466,106115020071065),(1467,106114483200145),(1469,106115221594269),(1470,869298643206905910),(1472,1121529913046163637),(1475,869298644482064438),(1476,83570333442072),(1478,131947905556534),(1479,66498447057536491931697290),(1481,118207634554904),(1482,481935743771074586),(1483,8855378519866314449039),(1484,869296444452053046),(1485,4169256924873861890073),(1489,4827785482278861670435830085640214),(1490,972895727415115923),(1491,36876296263881447094837295),(1492,72846562074686396581355654),(1494,8265109701964690702432),(1495,873796744135131270),(1496,8781487944834846253198),(1498,508942495980453905),(1499,71938244391981243870298246),(1500,118207634554970),(1501,8781690634857772073094),(1504,14429569159),(1507,5608490317826732245016),(1510,69518621698681120282239015),(1511,131955691233424),(1512,15369437304),(1513,508942495779250208),(1514,29922832695026112912244742),(1516,1071983720074961031),(1518,117657945956491),(1519,12550643862),(1521,10067550355),(1522,792729753094520974),(1524,7896044218850689089678),(1525,10537255051),(1526,14362271834),(1527,1089970077414260850),(1529,810742502202212376),(1531,837768498281513023),(1532,98967590600794),(1534,98967590600810),(1535,11745304711),(1536,12482986047),(1537,6936818043812565958802),(1539,1008923974476578905),(1540,50033081278518),(1541,133055739748507),(1543,508965587872391197),(1544,4169446099150908809230),(1545,53332555513885),(1546,8929233021562488823895),(1547,837768498281513018),(1548,864790096045736000),(1550,9224489063168194584754),(1551,864787345521631296),(1552,1085464278964977830),(1554,1085498367650693292),(1556,873797845257437327),(1557,8892204438074592379026),(1558,864793943195304000),(1560,1026919682631098536),(1562,12886425663),(1563,1126002723596443818),(1564,10469777501),(1565,98967590600782),(1566,589324445620770210726877937798),(1570,10201456664),(1571,1121528814339752105),(1573,1008891537675518010),(1574,1121502422503882858),(1575,9003105614084372316335),(1576,53199082445646305766228104),(1579,549502933797789788),(1581,15435948079),(1582,97318457401482),(1583,16175194339),(1584,16779108527),(1585,123709555376284),(1586,1085473625149415478),(1588,869293696008462390),(1589,8412728725739174199490),(1590,4624946526731039330177480918401192),(1591,1035875748353204278),(1592,84122774093878),(1594,10268844167),(1595,576514084724932640),(1596,16779190447),(1597,481935193277063182),(1600,481917598943272974),(1601,4169446095851568455727),(1602,123152483745867),(1604,136905372475561),(1605,8892375605650314870952),(1606,9187564043226314031272),(1608,12483256435),(1610,102258205646891),(1611,8264843986837359870045),(1612,1008905284121591904),(1614,66498447197157976588845200),(1615,517946396499173414),(1616,810742502202146832),(1617,1035926881885814886),(1619,1117019159478525991),(1622,38689795484596856615796783),(1623,74962366951659658565591218),(1625,1121523315305357481),(1628,1121520015294005401),(1630,16711983320),(1632,909359),(1633,106115489980561),(1634,137455598461123),(1635,639039),(1636,1116998822272499864),(1637,106115489964177),(1638,4464621008333423632416),(1642,1126006572088516765),(1647,10537345171),(1648,11745312913),(1651,8781690634858845749391),(1652,10537279627),(1653,1126006572424061085),(1655,1121530462734844057),(1657,75264524673638464295927979),(1658,8892402629996791070865),(1660,1007694),(1661,549472143847866410),(1663,8412728726287990104209),(1665,963872585308897422),(1666,1121529912375124149),(1668,71937949244078813296541831),(1669,544971292999606304),(1672,136902151151773),(1674,4501523500931586908202),(1675,3578961118364319481888),(1678,1085491220020134033),(1679,9187564041576979857602),(1680,8412728728487013326993),(1681,4501523500931586908186),(1682,136902151209141),(1684,508942495980576800),(1688,16107036719),(1689,1116971876787626000),(1692,864770297587687439),(1693,79171347521552),(1699,1121528813870317752),(1700,130857454854339),(1701,544988887333396512),(1703,123157785567328),(1704,689133765914607694),(1706,702640713217089569),(1708,16107135088),(1709,995412625906122888),(1711,84672664182919),(1715,1121515067156136117),(1718,810742502202245148),(1719,1080962878159519856),(1721,1085498367650799792),(1722,7114334301),(1723,34760565381070958293868591),(1725,12885909568),(1728,864776896872423488),(1729,1085498367650832557),(1730,1026919682966642856),(1732,15436013683),(1739,869296444452053111),(1741,75566829870472521126871208),(1744,12483256374),(1746,1425471),(1747,1080963428250927248),(1750,136351925067834),(1751,9664684048),(1752,15436046438),(1753,106115422855313),(1754,8855301930079440609313),(1756,102264782938136),(1757,136355548946544),(1758,126454038716440),(1762,702645114417979425),(1763,54408008319310178454085665),(1765,869293696008462448),(1766,702623670786973728),(1767,136902151053457),(1768,79170877382671),(1769,702614873418506265),(1770,702645111263707169),(1772,684626314707836961),(1773,8855139800492855271457),(1777,131953878589552),(1778,508960090314367008),(1787,7896044216647773003834),(1788,837755303000948879),(1789,53198934853679317580349574),(1791,132504104575133),(1792,10537320587),(1793,1116971880478531599),(1794,3914970573366998548740554527744143),(1795,4169446089253156413457),(1800,837748703783444496),(1801,102264246067216),(1803,8264848490437457002592),(1804,9150598488137800417432),(1805,74962256266689966742110352),(1806,837755302396936330),(1807,102265051127866),(1808,95667579125894),(1811,8412728721890614984857),(1812,8892357587952868016281),(1814,8486466127797655748697),(1815,133056342933615),(1818,869295894897729693),(1820,1884271),(1821,806203161198420015),(1822,106115221545129),(1829,12550791307),(1830,7084337934513203847201),(1833,837722862910914592),(1835,12550586515),(1837,102814740168732),(1838,1080966725309087856),(1839,105565599522880),(1840,837749804301860987),(1841,1116995522328051832),(1844,126456723005504),(1847,7084391982655930638369),(1854,47153494035810481221148689),(1857,136904567431383),(1858,14497276099),(1859,9187568551772603121808),(1863,128108541304966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576960 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232a2b7cbeb107d 0x169c2b745cf8bb6 0x5f42cd826b0ad2 0x10442fd827b098e) (w 0x120c2a080ed01de 0x79416082ef0bd2 0x9ee2ca804b0b1e 0x10842a0c5db15ad)) (q (w 0x12c2f4843b05de 0x2b8c26845698b2a 0x15a467488ca8adf 0x10ec21085db02fa) (w 0x12c2f480ed01de 0x8f456b45698b2a 0x15bc27585a90f2e 0x17e42b484d11776))) (q (q (w 0xbbc2c485db04f6 0x120c2f4843b0842 0x104c208858f03ca 0x165402580ed01de) (w 0x12e4135856a84f7 0x3b413d81910966 0x7942ca804b0822 0x1ee213dc2c10b1e)) (q (w 0x5da209c77713d6 0x103c2fc84d917b2 0x47c135856b0ace 0x21c40a981570242) (w 0xf9c060856a881f 0x54c0ab8053025a 0x9ec160840f09a3 0x12c2c781e50906)))) (q (q (q (w 0x2841e8440f8b2a 0xc2409d85130746 0x55c199833700ae 0x103c2d385cf02a6) (w 0xc4388b090876 0x9ec17784210826 0x7942ca804b0bd2 0x344426840578b1e)) (q (w 0x17a416080570af6 0x12c2c781e504f6 0x15842fd40578b2a 0xe8e26484c7083e) (w 0x22a1e8c4210b9d 0x2ddc0a981570242 0x28f41b883d110a2 0x10ec2b08557083e))) (q (q (w 0x17a413d80570746 0x12c2c781e50906 0x1c44c143d18b2a 0x156c06a8a3d1196) (w 0x17ec266841f07ce 0xc1d1859b07a2 0x21c402b84b31612 0x163c0f285db04f6)) (q (w 0x110c21d84210906 0x165402585e9086a 0x36044f58ac480af 0xbbc2ed8a3b0fea) (w 0x1502038c0570842 0x10844ec80d585de 0x12c2f480710876 0x238a13dc5690b2a))))) (q (q (q (q (w 0x354036808103f2 0x108417785db02fa 0xd1400180710876 0xd242598b0904f6) (w 0x12c2c781e50bd2 0x7dc47141f98b2a 0x5140a480cd0616 0xb042ed80d500da)) (q (w 0xc02b843b0842 0x1c408f827b068a 0x17a41a484b31612 0x7942ca804b03f2) (w 0x21456b40718b1e 0x56408f85ce819b 0x3b42f4843b0842 0x176c06685950096))) (q (q (w 0x17a421d842105de 0x26b2066c5950096 0x1b1435b814985da 0x354674862b0c76) (w 0xbbc16180cd0b9e 0x17a421d84210906 0x1c402b85950096 0x18ac69486b6819b)) (q (w 0x2eec49f88dd01ab 0x15b20fccce9154e 0x1b41f3811f15fe 0x2a9c3458b0901aa) (w 0x7e42fc84ad19d2 0x163c0f280030b9e 0x108424182ef0582 0x12c2f484430876)))) (q (q (q (w 0xad403880570b2a 0x176c56b85ef019a 0x17a421d842105de 0x1dca02bc5950096) (w 0x1eac2f782b51906 0x15c3ca87a905de 0x165402585e90876 0x33a461e815680e3)) (q (w 0x34445a640cd810a 0x33432d8bb50e7a 0x122c41089a10d3a 0x1e5403885330586) (w 0xbbc3d584830bb6 0x12c2f4843b0eae 0x1eaa038c0570b2a 0x1ea464282ef14d2))) (q (q (w 0x12c2f4843b00e2 0x254202bc0570b2a 0x1dcc52e86ad019a 0x1ea439e87950f56) (w 0xe4457d40718a66 0x1b1403b808501ab 0x2fac61c41f9976e 0x17b40fc80871606)) (q (w 0x79402b857313e2 0x165402585330b1e 0x239434b427b8906 0xbbc2ed813119d2) (w 0xb0c3178bb68587 0x9ec55d84ef077a 0x15cc4f885ed0a0e 0x794241853300ae)))))) (q (q (q (q (q (w 0x121c2ca804b0b1e 0x75c265822084f7 0x15ec11381931122 0x106420a83d314da) (w 0x21c65e848b0a66 0x75e68282268327 0x1df41c8838f0325 0x9ec3cf862b08c6)) (q (w 0x15cc4f882ef0bc6 0x12c2c781e50582 0x17a402b84830b2a 0x35d4581877a844f) (w 0x89e17782270f92 0x21c0eb80db00e1 0xd7c24582ef13e2 0x2b6c65e82c10af2))) (q (q (w 0xf5411385ed0a66 0x1654025858f03ca 0x1c602b85e90906 0x75e31d81f90d79) (w 0x27c42b9853300e2 0x79424180570bda 0x1c62ca804b0b1e 0xbbc03880db0f55)) (q (w 0x32f4160857906be 0x120c2f4853315b6 0x165402580570bda 0x1c6113858f03ca) (w 0x1c40c981d70c55 0x17b44f885730a66 0x120c17785e900ae 0x12c2c781e50582)))) (q (q (q (w 0x22a420a40718b2a 0x1c463085610aae 0x79402b84830bd2 0x1c62ca804b0b1e) (w 0x12aa031c07f00c5 0x73422c825b02ea 0x30d20bac58f0b26 0x23f439641938036)) (q (w 0x7e64288c1683af 0x125463184010b55 0x1cac48881d6844f 0x89c4ad82e91c3e) (w 0x2fdc4288231066a 0x64c6d282b10556 0x9ee00e871b0e4e 0x111413d8af303ad))) (q (q (w 0x1cac38d8727044e 0xba400e88511c3e 0xaac5fb8231066a 0x75e0c98da50562) (w 0x89e0f4892d0fd5 0x2e5c09385331261 0x126424a8c63044e 0x1b5c0eb85a901b6)) (q (w 0x2fdc1188851066a 0x64c6d282b10556 0x1cb4113833483af 0x2fdc1188cc714c2) (w 0x64c6d282b10556 0x75c3918df708c6 0x9ee252801d0d6a 0x1cb2161c5311b05))))) (q (q (q (q (w 0x37dc13d82c3159a 0x2fdc0eb872308c6 0xac425286b50556 0x331c00e8da50bc2) (w 0x38d441f41d78326 0x75c0c98da5031a 0xb0e71e8bf684f7 0x1cac1a2c9e50665)) (q (w 0x387c00e819303ae 0x7413d82c31a22 0xe3e0eb8da50326 0x8fc2988d731101) (w 0x369400e838f0e5a 0x2d021c7c1d70326 0x387c1a243a389c6 0x1cb413d82c31a22))) (q (q (w 0x64c0eb838f0746 0x75e00e872b1b4a 0x101a13dc3370325 0x1dc5bd8e1f118a) (w 0x8f460b864d1452 0x16e413d82370462 0x1cac1c88da50326 0x1cb213dccc7003a)) (q (w 0x64c6d2827b13da 0x24ec612427b803a 0xb0e14a823f0a62 0x1ca429988751201) (w 0x19c4070871f018e 0x74252804b0df2 0x75c0c986b51b4a 0x694078434584f6)))) (q (q (q (w 0x7140ab892f0442 0x193451488f500ee 0x1ca42998345047a 0xb0c3968507018e) (w 0x12c38f867101c2 0x9ec25286b5057e 0x1be439581d70e62 0x64c2f785e1003a)) (q (w 0x75e00d80c79b4a 0x88629889dd1849 0x288a13dc9650669 0xcdc4c289dd0382) (w 0x8861108531011e 0xc12161c60118ed 0x14fc15587eb044e 0xcdc298808f09c6))) (q (q (w 0xd160e08d72844f 0x1e840f28a670efd 0x1e8445e8b94871f 0xef6381859c8747) (w 0xf4604480870c51 0xc121e9c42307ad 0x1c0c3d643059a4a 0x113c551440f8c02)) (q (w 0x22141c089728827 0x1bd420787cb03ca 0x11663f28496886b 0x1f3c332853116cd) (w 0x10d43bf89eb1592 0xbc3c88c150c02 0x17421a808901de 0x1763e28687090e))))))) (q (q (q (q (q (q (w 0x1dfc5648ce10cc9 0x4a40768791182a 0x1f14343805d0c52 0x1763008487086a) (w 0x174095861d0869 0x88611f822080bb 0x1743d6874f0779 0xe041c7405d910a)) (q (w 0x103c40f438f8f96 0x103e2718cf2877b 0x2a5a245c62d0521 0x24c1c744a58876) (w 0x395a255c321071f 0xf440f481df00ba 0x14cc10f821b10aa 0x10d42558747066a))) (q (q (w 0x54c08b83a280bb 0xc243bf829101b2 0x1740ca81a117de 0xcd419b8985052a) (w 0x1f2c21a838103ca 0x17625587470e26 0x10d402e823f08f9 0x7941de405d871e)) (q (w 0x17471788850702 0x796531815480bb 0x181429285890459 0x17ec29786850cde) (w 0x1a0c33b843b0d12 0x106c02e422d9642 0x10ec344822d0b92 0x2c8433b86830a4a)))) (q (q (q (w 0xe062348af6845b 0x19ba1c7c5fd139d 0x8b46dc838f0b12 0x19dc341843b0d12) (w 0x160c23b422d9642 0x36e41798670871f 0x161433b86830a4a 0x10ec344822d0d02)) (q (w 0x149400d881e85e7 0x8b434085850cee 0x17f434185b705e6 0x3092116c43b0d12) (w 0x14c411f8d730072 0x284c1f182fa8073 0x8b424a42f38926 0xef611684988747))) (q (q (w 0x10541b08aaf0d05 0x8b433b894d07ea 0x19fc33a88fb0766 0x207a1dec67b077a) (w 0x1a0c02e851b0b1e 0x1a1463085b30b92 0x19bc0498b21077a 0x1474049828687a3)) (q (w 0x1a141e886811b7a 0x172143cb21077a 0xf8e2c783d196a2 0x19bc1f1878712bd) (w 0x19b40498b21045a 0xa1e1de8685050e 0x19a417588c907a1 0x19bc0aa81170242))))) (q (q (q (q (w 0x8b414386710ce6 0x222c361868287c7 0x1fc04386770cda 0x19cc1de83e300ee) (w 0x54a143c2870ce2 0x19aa1f1c2871726 0x2e4c0ab4415974a 0xb420a4435850e)) (q (w 0xa1c5c983e3086a 0x315c3414287845a 0x1a1402e85b50ae2 0x125423083bd0006) (w 0x2fca1f1c22d0d12 0x27dc74382ab1b66 0x126406d893d0006 0xf8c14383bd045a))) (q (q (w 0x2d421f1c22d092a 0x2be41e74415845a 0x27fc33d44358732 0xe8c21a84030cd2) (w 0x19d433f841500ba 0xef41f186710cde 0x1a0a1d1c22d0932 0x19aa1dec66d0a4e)) (q (w 0x55c05d81231a12 0xef40648ce1010a 0x47c0bc43bd8a32 0x183c21f43e38242) (w 0x11f62df805c882b 0x33a455382a70cd5 0x12ae59686088927 0x19bc24984150cf1)))) (q (q (q (w 0x2c4c0d683bd1642 0xc864bd867d0642 0x119433b8b950d05 0x55408b867d0cf6) (w 0xef6553866b00fe 0x19dc20383910d05 0x18643388db90232 0x19f43348465077a)) (q (w 0xc0c38043bd8cf6 0x177c33b43038c96 0x1a1220ac7010f02 0x109c3d144c78fe2) (w 0x102c20683db0cf6 0x5cc2a789f6881b 0x1ea422780930566 0x1ea422784950c02))) (q (q (w 0x38402544c98c02 0x143436b8af514b6 0x1a0c3e0819b1a3e 0x98425484c9138a) (w 0x7f42ed81730a9e 0x1ea43da87610e1e 0x244a264c7c90c02 0x7f439584c90bfa)) (q (w 0x2ff462682d28997 0x17f43e68c8913ba 0x17fc04987c90996 0x13ae30087228997) (w 0x22a277c4cb039a 0x54c0aa8bdd0052 0x388405d80f08a27 0x253228ec513006e)))))) (q (q (q (q (q (w 0x33140c585418006 0x27742e48b2705e2 0x1db22abc0930dee 0x62c17845618bfa) (w 0x2b0401a45698322 0x17f473180ef129e 0x17e416f89531816 0x11c1998c3704ea)) (q (w 0x92c12782f113e6 0x23ec4a6839f1036 0x155c2b0856912ae 0x10e421986f713ba) (w 0x714049843b087a 0x30dc1c389c0806b 0xbf45b9833308aa 0x11e24883fb0126))) (q (q (w 0x11c178824b05b9 0x124404986f713ba 0x38459d8bf8808f 0x5cc6448c6517e6) (w 0xd9c28942dd8126 0x7f42ec87e30722 0x132c2ff83678f3e 0xd4023844f08c2)) (q (w 0xb743fe8249038a 0x12c210833710a6 0xd4023844f0126 0x23a45374455838a) (w 0x1d8c3428663098e 0x277416e45578f6e 0xe5c238855705bb 0x108426581cf02e2)))) (q (q (q (w 0xd4023844f0096 0x372c22a8295038a 0xb7423641cf8126 0x24c0258421039e) (w 0x11c225844f07f6 0x73e2ff81c5006a 0xbfc1d2854d1039 0x11542d481cf066a)) (q (w 0xd402384910126 0x24c0238657038a 0x1f1a023c035038a 0x17f43c08e03090a) (w 0x150c2b08873039f 0x30dc40e83b30796 0x261419984970556 0x7f4049818d05fa))) (q (q (w 0xecc1e581ce85bb 0x27741788a1b092e 0x73e049804b0dee 0x271407089151945) (w 0x277429d8bf316b2 0x7f404985e10bb6 0x242c17043a5889e 0x1c443b284c710e6)) (q (w 0x17fc14a85e10bb6 0xbfc6d987e314ea 0x16a415883a50ffa 0x7f414a81cf089e) (w 0x12c02382dd090e 0xe960e28093006a 0x1f42ee887b0f3d 0x1f8c2ff82130cc6))))) (q (q (q (q (w 0x24c24387fd0492 0x328c2618c3a87f7 0x319429d8bf3138a 0x7f422783fb1912) (w 0x11c16e84210996 0x214c0e280350096 0xfee04983a5066e 0xfec37b824b05e1)) (q (w 0xb741d2833710a6 0x24c01a804b008e 0x29744f14035838a 0x29242eb805d07b6) (w 0x126424a88fb08c2 0xcdc0e08c250bf2 0x286c12585610c82 0x11e049818b1912))) (q (q (w 0x1724524848100b9 0xb741998461186e 0x277417889f313c6 0x35dc65142dd8126) (w 0xe9604982ab16b2 0x12121fdc9f70125 0x328c03e83fb15fa 0xccc58082fd1942)) (q (w 0x153c04989dd074a 0x195c61d445582e6 0x153c25489c508aa 0x7f402382dd02e6) (w 0x24c4ee84cb038a 0xc27c4047806a 0xb762f68cbd00b2 0x7ec2a1887305f5)))) (q (q (q (w 0xbc44f989850666 0x7ee2b0809313ba 0xfd40fd8a1b00b1 0x15842b488fb0006) (w 0x126424a883905ba 0x24c4ee80470096 0x11e01a81c503fa 0x3a1c4fb8db31039)) (q (w 0x126406d84950006 0x7ee37b80930096 0x72222ac5ff0cc5 0x65c0cc826304ba) (w 0x17842ed8291051e 0x17fc3db8763098e 0x12062ff871084bb 0x27dc14a82b304b9))) (q (q (w 0x1bdc049805d092a 0xa3a12ec48103f6 0xa5412c85ff098e 0xbfc4298a5105c2) (w 0x1724682893d0ffa 0x1bdc0fd848104ba 0x17842ed8035008e 0xd626581c50126)) (q (w 0xa7c131819d0391 0x3841488293052e 0x1c6439285e10bb6 0x1f7a023c19b039a) (w 0x193438e849b00fa 0xacc2278b0107f6 0x153c04980470ce2 0x7343948a5502e6)))))))) (q (q (q (q (q (q (q (w 0x253441c82dc808f 0x2c5c023804b0876 0x5cc2a784a9138a 0x1c9c52a85ff0e5a) (w 0x7f401a8c950e36 0x326201ac4cb039a 0x322432b80478c02 0x223c0cec09313ba)) (q (w 0xd601a84ef024a 0x1720e4c5ff0ec9 0x17fc3db41fb8b92 0x98e30087a684bb) (w 0x11a147cb5500b9 0xa5e04982ff05fa 0x1fe214fc6010e0d 0x1b0465143fb8446))) (q (q (w 0x14ec17889c5090b 0xd40fe827518ca 0x24c122824b0446 0x130e2fe87148923) (w 0x124604984910665 0x145216dc2db0bed 0x1f8a263ca7112ce 0x11542f085dd12d2)) (q (w 0x24c199881d0486 0x124624880350446 0x1244265c3350125 0x3e42ae84a88923) (w 0x16f41af44ef938a 0x14564228a8905ee 0x26d41c9844f0c6d 0x155e2ff87c28a87)))) (q (q (q (w 0xcdc3fe82ff098d 0x1bdc13b8093041e 0x271a2aec491098f 0x30405c851506b2) (w 0x9dc0498ac3107e 0x10ec22785128a2b 0x1bdc0fe8093127a 0x9240de8515059e)) (q (w 0x1bdc0e487fd0316 0x24c2ae832d03de 0xf6228ac49104ee 0x9b6136826f059e) (w 0x124413b81730a9e 0x33ec52a43d98a2a 0x24c2ec82f105fe 0x9dc1748259006a))) (q (q (w 0x2e3a2aec3d90922 0x175c1ac8b5b1a3a 0xd1419b456f9466 0x31405c856f0bf2) (w 0x2b0c188800f0182 0x286c320818704ee 0x150407840b98126 0x2dbc0a981550052)) (q (w 0x124405c82cf04d2 0x24c2ae818b0ac2 0x9dc13683d90a2a 0x13bc24240b98922) (w 0x7bc1258c6505e2 0x24c05c8223065a 0x124413b803503fa 0x24b402340b98a2a))))) (q (q (q (q (w 0x31644780931436 0x9642ec8cfb09d5 0x494447819d05d2 0x2e601a84910172) (w 0x6760498c89111d 0x9a62ac84530b5d 0x122a136c5d91a29 0xcdc14a82cb022e)) (q (w 0x66c2f085db0bb2 0xba40ce829709d6 0x9de01a829f0126 0x13b413489fd09a1) (w 0x216c68285670ad6 0x7bc0238285060e 0x9b402e8277065a 0xa7c44780b9006a))) (q (q (w 0x12ec32082e90126 0x9a60ce829709d6 0x34142b588570fd1 0x9b4023805d050a) (w 0x13ac13482b310a6 0x12ec320819d052e 0xa7c44780b9006a 0x312134c2e90126)) (q (w 0x9a413184e310b6 0x166c25440c5911e 0x98a134c4e3138a 0x88c0fe82690d82) (w 0x31444782ab0662 0x98e14f80350126 0x24c0ce8893008d 0x3072023c263018a)))) (q (q (q (w 0x22b402e80c58bf2 0xbc452a81f704da 0xcdc58689850986 0x2e401a809316de) (w 0x67625d864105d2 0x70402e80c51849 0x130c15e82bf04da 0x12ec32080b9006a)) (q (w 0x31630687008173 0x2df434782638e0a 0x5cc15884c904da 0x11c29b80350172) (w 0x2e613e809305d2 0x347c36b8af50a39 0x1c9c1588c170612 0x9f405c8a550e36))) (q (q (w 0x12ec02381fd0126 0x6760498337033a 0x66c104807d1875 0x17741588b871942) (w 0xcdc17e82ff0bc2 0x6760498035033a 0x29340cd8a4113c5 0x17842ee819d0986)) (q (w 0x17f43e3419d806a 0x24c4f98a1b04d3 0x328c29d89c484db 0xbfc17e826d1912) (w 0x3454386426d8126 0x153c25489c50e52 0xba401a85d902e6 0x7f4023819d04da)))))) (q (q (q (q (q (w 0x176452f82ca84ef 0xc24178429794aa 0x9a450d8297060e 0x24c0ce826d04ee) (w 0x676174803503fa 0xc34188894d039d 0x12a0e7c047030e 0xcdc61d83a51696)) (q (w 0xbc45fe817311ce 0x9a602383cb0126 0x13ca136c9850125 0x15341c5852f161a) (w 0x7dc52787bd19ea 0x9b41e5809304d2 0x73a134c047033a 0x24c19b8c890ac2))) (q (q (w 0x11c0ce826d0796 0x1cc20cec2690316 0x32245b787c70172 0x9a450d85fd066e) (w 0x132c049819d0602 0x1a8430687788173 0x1f043948333060e 0x9141258ca30556)) (q (w 0x153c25489c50172 0x7f4049804702e6 0x328c15588d705a6 0x12a44e282450496) (w 0x7f402381730a9e 0x1a3a0cec0930172 0xbf418386f9018a 0x319415588d70666)))) (q (q (q (w 0x2e40ce819b0e1e 0x5cc2a784a9138a 0x11e0fe8093008e 0x31661d89c317f1) (w 0x17842ee80470405 0x11e01a80b90446 0x17842ee896913c5 0xd41278223149a)) (q (w 0x11e02380930172 0xfea05cc56d00b9 0x6762658173806a 0x1e7a0e7c5ff0f91) (w 0x17742ec85010722 0x11c3f181cf006a 0x32cc21d836684d3 0x24c17f82fd1ade))) (q (q (w 0x66c2ab81cf0dee 0x11c2e681250902 0x186c0268b3684db 0x33ec30a825f04c2) (w 0x9b4396825b0596 0x17643b182690a16 0x67417480350bba 0x65c0b781cf04ba)) (q (w 0x11c240819b0332 0xd42f085dd1256 0x1e7a026c04708aa 0x73c1c8816f8bfe) (w 0x18dc1d983ad039f 0xcdc107881d03ea 0x17743f1804d02e6 0x49437b819d0126))))) (q (q (q (q (w 0x2b544fb404d808e 0x24c2d7849501b6 0x13410441739162 0xd601a85e10bba) (w 0x113c2d8899b02e5 0x72409280350566 0xd602380930dee 0x1f8a026c0470ded)) (q (w 0x11c124845500fa 0xac419b8093006a 0x2fa20b9c04d0126 0xbf467785af0876) (w 0x1ff41998d11050a 0x5cc0498155103a 0x13401a8077008e 0x90c031812c82e7))) (q (q (w 0x1f422a83c31b66 0x264415981c90fc6 0x11c049892f02aa 0x63c026803500ee) (w 0xd6023812502e6 0x6440c5818f0ff9 0x1364978e1c808f 0x12520b9c5ff0e59)) (q (w 0x25bc4fb405980b2 0x24c2f085db092a 0x67602e848104c2 0x214a104c3bb0425) (w 0x1162109c2f1057a 0x976127825b8796 0x2dba12fc18f0ad1 0x2cec02542698496)))) (q (q (q (w 0xad44f686f684db 0x9de04985e1006a 0x9dc0e08b6f0071 0x178401a82b5047e) (w 0x84a01cc6f70126 0xad437b823f130a 0xe404985e1006a 0x308407181768427)) (q (w 0x2ea40f487671ab6 0x2ffc17888ed08f2 0x84c714825b0c2e 0x14c401c84cb130a) (w 0x1bdc2b0825f047e 0x178401a82b5111e 0x24c58680398126 0xa0c5ff8b428427))) (q (q (w 0x4943fe844f14a2 0x8fc11b8231047a 0xd415a82b30426 0x84e01c80930bc2) (w 0xccc14285af0071 0x1804104425b8126 0xad411f823d08aa 0x82604985e1006a)) (q (w 0x1f8c10481cf0351 0xd415a823f00ee 0x10ec68180930bc2 0x2dec19982fd04b6) (w 0x8c409287fd103a 0xd415a823f046e 0x84c01c80930bc2 0xad41078be48353))))))) (q (q (q (q (q (q (w 0xe404985e1006a 0x12042ed890c839f 0x10843f742098bc2 0x155c02e8365033a) (w 0x17e429986470ada 0x3b402582090436 0x1f8c26380d9017e 0xbfc0b98039052a)) (q (w 0x22404381830996 0x49419b881d039e 0x24c2f08035056a 0x108456340bf8392) (w 0x15b42ab805d033a 0x86c2fc85330c8e 0x26cc02580e10412 0x2fc0a980c302de))) (q (q (w 0x73c04480870306 0xa5440e82ff02e6 0x132c26383370fc6 0x4940e488950902) (w 0x24c2f08035056a 0x2fe0d482130072 0x322429f892d0055 0xe40498337066a)) (q (w 0x2fc29881a9011e 0x2fe2f08035056a 0xcdc11b8d671b09 0x24c2f08035056a) (w 0x7a440e80470072 0x24c0238305017e 0x14fa0b7c0bf0072 0xe419b833503d2)))) (q (q (q (w 0x24c11f808f017e 0x178401a82b50a62 0x20720b7c16f02e7 0x5cc265833703d2) (w 0x340a0b9c0bf0126 0x113c049830705fa 0xccc01c816f024a 0x2fc11b8c31041a)) (q (w 0x10ec0238231103a 0x8fc01c816f024a 0x178401a82b502e6 0x11dc5fe40358126) (w 0x35bc023c5950073 0x8dc00d82fd170e 0x11c5ac40938462 0x386a023c01b1ade))) (q (q (w 0xccc02382ab0dae 0x8dc118823d0126 0x109c65340478096 0x105444c82890522) (w 0x17e443985c9094e 0x6440c680f313a6 0x9d4155829505fa 0xd448f4093856a)) (q (w 0x36408b8092817f 0x5fc0ab8155001a 0x29e436b8e190142 0xbf419982ab1012) (w 0x11c02581891b4e 0x11f2049c01b01e6 0x1c146c282e10b92 0xcb40dc804b0e16))))) (q (q (q (q (w 0x34c43684125806a 0x12c2ca801b056a 0x3174170416f806a 0x5be1968bdd02de) (w 0x79c31f808104a9 0x1b441704173860a 0x55c095812902e6 0x4942ca816f02a6)) (q (w 0x11c15a8d310096 0x24c15e832d0036 0xd40dc80f3025e 0x5be16c82da824b) (w 0x101a0b9c5951271 0x1c1441584691812 0xa540b9817f8e02 0x31a41c64173822e))) (q (q (w 0x5cc2fb419d8e02 0x49412c801b0096 0x5ce0978093065a 0xc1416b87590dc1) (w 0xcb4092816f02e6 0x3cc0978093057a 0xd6c00a41258372 0x125c52280f110f2)) (q (w 0x55412480a10102 0x5be17f851302a6 0xd402585950d99 0x45c15a817f0f0e) (w 0x11c049833302de 0x6c097812501e6 0x24e01a881e808f 0x1c542f48a670f45)))) (q (q (q (w 0xd43c0801b0f9a 0x4be01a8a66824b 0x13a20b7c4c500b9 0xd946d84173806a) (w 0xc8433941a999f2 0x73e0b4866a8393 0x2fb4347860d0df1 0x30020f3c5950f0a)) (q (w 0x11dc39640c7818e 0xc8c38b42098e56 0x84e01a8cac841b 0x2afa10dc0350c0d) (w 0xcca0f8c1f103de 0xd41d3425b95d2 0x2fe41218dd084bf 0xd42e189b884ef))) (q (q (w 0x2fac64186bc8513 0x165400282a71782 0x1dc0fe8da50512 0x1f5c35e42898582) (w 0x207c2ca804a852f 0xa5c0ab803501de 0x1dc17181290256 0xa7e3c38cc1063e)) (q (w 0x66c26c88830ef1 0xa5c148802f0062 0x55c094812b01b2 0x2c642c785f902aa) (w 0x1dc14f805d0952 0xc61998295063e 0x277461d807d1941 0x11a420340318062)))))) (q (q (q (q (q (w 0x300c72d8117052f 0x540058bfd0722 0x1e1c0188ccb1876 0xc60ce8d8504ee) (w 0x45c09182971ad9 0x5541c885b7031e 0xc43bb87b504ee 0x234c6b6403180ee)) (q (w 0x372c01882e90602 0x92413b824317fa 0x26841448d6c852f 0x67413b8297182e) (w 0x9246e58bfd0a0e 0x1df2144c0350486 0x91423b829794ca 0x19840c6819d063e))) (q (q (w 0x1dea14fc07d0486 0x91414b829f08ee 0x6340ce831f0486 0x6340c38030853f) (w 0x65c101403183de 0x5d60e6831f02ea 0x88c3bd80310e3a 0xa7c14b8d3103c6)) (q (w 0x914121818d033a 0x33ac03386448063 0x5d432685c904ee 0xc403e86530cc2) (w 0x88c14f858f00ba 0x6340ce81e3030e 0x90c12282971a62 0x19e01a879a8063)))) (q (q (q (w 0x19543b983f10ced 0x108421d8443052e 0x5d6659824b0492 0x1dcc4778d111ba9) (w 0x215c07c8421094a 0xaac2bd859b1a0a 0x165402581751876 0xc438082731092)) (q (w 0x118c688869a82eb 0x10841db841708d6 0x15a0f1c0351a0a 0xbf442b872d1bb6) (w 0x34442ca83330096 0xaac0ba81e30e22 0x251a0f1cd050af6 0x78c101c24f09c6))) (q (q (w 0x78e0ba807d0b36 0x217c5188b6d0d65 0x192c0aa8aa7022e 0x1dc0f188090bd2) (w 0x217a0f1c17500fa 0x3bc2018b6d0d66 0x55c37f864b022e 0x202443f85e902aa)) (q (w 0xbf449942458322 0xaac2528d110666 0x9de2cd8d050312 0x55c67782fd00b5) (w 0x1c1c1998155125e 0x9dc02585951a22 0xaac2bd859b0406 0x1f403b81e3048a))))) (q (q (q (q (w 0x258c330405b82ea 0x6e412585ad052e 0x178c0188ca1037a 0x6740ba85e900fa) (w 0x16c144803500b6 0x1c1c0af860a8063 0x246421084a50766 0x216c02885af070e)) (q (w 0x19bc05d884d050a 0x55455381570666 0x93c413868f0e22 0x624155864b16f6) (w 0x12c380819d00fa 0x17410b888d0b1e 0x26d2018c0770062 0x101421d857d0bda))) (q (q (w 0x5d601a8a9280b7 0x1720cec26700b9 0x159c02e41e38af6 0x99e2b2805c8407) (w 0x17213bc56b00b9 0x153c25442899026 0xa7e2ad805c852f 0x9ba15fc0350649)) (q (w 0x153c1f6426f8a9e 0xb4e01a8376859f 0x17216cc0350b41 0xd42e842db87ce) (w 0xb8e01a848c85c3 0x172a178c035082d 0xd419343058a9e 0xc962a78974861b)))) (q (q (q (w 0x172193ca3300b9 0xd421f43319396 0xd9e2a78ace868b 0x282a1bbc80500b9) (w 0xd451c4387806a 0xe362eb805c8717 0x249a1d2c0351341 0x153c57c43a78a9e)) (q (w 0xf661f0805c875b 0x28821f0cb8100b9 0x153c60543e78a9e 0xfc6627805c87db) (w 0x119a1fdc035091d 0x331402e44158a9e 0x109e2a788c6882f 0x17221fc54f1559))) (q (q (w 0xd434643eb87d6 0xee01a803a88a7 0x192222ac0351301 0x32bc02e44678a9e) (w 0x12062a78e8688fb 0x85a242c54f10dd 0xd41ba42178a9e 0xe001805c86eb)) (q (w 0x172245c94500b9 0x15cc02e448d895a 0x124601a86da891f 0x76a252ca0f00b9) (w 0xd42df41db8a9e 0x12a66cd805c894f 0x1721f4c54f07d1 0x153c2bf44ad9a0a))))))))) (q (q (q (q (q (q (q (q (w 0x131601a8a2c8987 0x172263c03516a5 0x2ac02e44c98b36 0x132e01a89d68157) (w 0x221214cc29900b9 0x112402e44d18a9e 0x13a62a78aec8893 0xc62275c54f1665)) (q (w 0x21a402e4319806a 0x13be01a86f289db 0x1702279ca9500b9 0x153c27c45018a9e) (w 0x141e592805c89f3 0x257a285cb2700b9 0xd43ee4515806a 0x601a80008a3b))) (q (q (w 0x25ca29dcb0b00b9 0xc3c02e4541806a 0x155e01a8b10861f 0x172269c4d300b9) (w 0x153c21a405d85e6 0xd601a830285e7 0x24a181cd330c9d 0xa3c39144358b16)) (q (w 0x153e2c987a70736 0x1c8c1d282a70d39 0x153c63081fb1042 0xb3a2acc5930f4e) (w 0x29ec3ca40f781ee 0x17c22aec2e30ab7 0x61c4674317862e 0x282450181748ac3)))) (q (q (q (w 0x49400d8619109a 0x88431c8155010e 0x126424080028acb 0x338421d80db092a) (w 0x159e1618bb88903 0x33843638b570262 0x18e430e861902a6 0x120611085650902)) (q (w 0xf7a2b2ca030125 0x18ec4368e5b022e 0x4a431c812b0d7a 0x24a240c4810ad3) (w 0x1494049456b8b1e 0x18e435e8481062e 0x120630c86390c76 0x7ec30c8c610c45))) (q (q (w 0x18e424085930b1e 0x120430c884c8903 0x15a430e87870c72 0x15a61ba87008903) (w 0x1c5c2dd8c350125 0x1c5c03884bd0902 0xdd439b456d8902 0x30d473480928adf)) (q (w 0x120438b84830b76 0x56c21e82868ae7 0x30c34987690832 0x21460f864f054e) (w 0xc8a2bcc15302ae 0x1a4c0ad864f0482 0x32430e80970ce6 0x14cc2bc87bb01d2))))) (q (q (q (q (w 0x120438b856d0ae6 0x15b61438b128647 0x338404b82230d71 0x574270829b0c66) (w 0x3b424088430ada 0x28322b6c0ef01d2 0xd0c1a78e851746 0x5ac00c86c7019a)) (q (w 0x2e4c0be829b02ce 0x3b4077856d0192 0x19aa066c53301b2 0x59c36382570c2e) (w 0x18fc0c18181153e 0xa9c1f1862f1c9a 0x95e0448087010a 0x10640618e7d0c5d))) (q (q (w 0x1da42708287087a 0x214043808904ae 0x334438815302ae 0x20bc3b640cd8a66) (w 0xd243a681d10a3e 0x1c74292872a83a3 0x138610b809284af 0x28522b6c4d10125)) (q (w 0x82c20743e987d2 0x24a105c5f91166 0x149c15a440f8b66 0x75c37345738be6) (w 0x130437c4579856a 0x24a2bdc72b0e52 0x5ac190457d8b1a 0x16165538e168aff)))) (q (q (q (w 0x1d043a184c10df5 0x33a4553884c8983 0x57c400459b854e 0x1c0408b86e48b3b) (w 0x169e38285a188c2 0x1c122d4c41b0e29 0x167438345ab894e 0x1676221843b0cde)) (q (w 0x16722dac4211001 0x1676347842108c2 0x16a21ebc15f07ad 0xb4a2cec8b70b3a) (w 0x304c40045b78772 0x16f634785bb8842 0x16ee383815f0b75 0x192c5538b6d1051))) (q (q (w 0x16f40af81630cde 0x269c32545bd8d1e 0x31ec38745bf82b6 0x1dc38283b30e02) (w 0x17065b68155092e 0x1726077848502ad 0x16742de87070b82 0x85c033459d858a)) (q (w 0x1be445b843b0b7b 0x16ee34785bb0b3a 0x16ec33784430b79 0x167645b859d0df2) (w 0x12c16288b70b55 0x15f4025459d8b3a 0x16ee45b80928b57 0x24a2dec58d0ad9)))))) (q (q (q (q (q (w 0x218445b85c1858a 0xd7c1ce8a8a8b97 0x13c04d8072873b 0x5140a3815103ea) (w 0x4cc52c870080e7 0x36406e8073022e 0xf6c1ae8409003e 0x10cc1ff82170096)) (q (w 0x1c241ac83ef088a 0x1c1433784210d5e 0x7e2ce84970b96 0x1ce06c80ef04d9) (w 0x1214025858d0a29 0x1c440ab8089056a 0x28c4039801f15e6 0xb1438586ff0e0a))) (q (q (w 0x7c1ce84210b3a 0x1bfc3858995092e 0x16a200fc5cb0b3a 0x1c2c00f87d9108a) (w 0x167416288b70dfe 0x2df419a401f89a2 0x1ce0b586fb1b9e 0x68429982391269)) (q (w 0x3765bb8b988137 0x28c20a2cce918e1 0x20ac049414798ea 0x22dc33788610473) (w 0x1a3c16280db0b7e 0xd76162817284db 0x8f41f7cb5f0e21 0xfba1ffc3371602)))) (q (q (q (w 0x2a40fb80851036 0x2e64634806f1996 0xd4c1ff82b30552 0x424536880880df) (w 0x332c3de883f161a 0x57c337818d0486 0x7de34781630c96 0x7dc5cc88f3066d)) (q (w 0x55c43380c3016e 0x31d4638884d02a6 0x58c325815f0cde 0x12b20fbc68f0e0e) (w 0x20240808c690b1a 0x55c05480a70096 0x7dc03f8065104e 0x192c382806f06ba))) (q (q (w 0x1c1c0af866f02c6 0x79a0fbc68f04da 0x209c0aa804b16da 0x1b620f3cc750142) (w 0x21740cf81191212 0x2c3419b83351012 0x58c325870503ce 0x24c347815f0cde)) (q (w 0xb1c38087110a3e 0x192c38285b903ee 0xd64136870702c6 0x1a3c16286ff0e16) (w 0x2e641ff835c83cf 0x1c020fbc7050486 0x22fc36c426d8a3e 0x24c136871116ba))))) (q (q (q (q (w 0xcdc19a8b9903d2 0x1c142dc82c503ee 0x1be408c890883ef 0x1b641998b8704db) (w 0x90c124823d1732 0x4b21f7c7050d1e 0x1f9c247882d00fe 0x20244038b87104e)) (q (w 0x2c345b78335042e 0x1bfc38581f707de 0xb1411c41f783ce 0xffe40488b707df) (w 0xf2424a85110866 0x57c38386ff0e16 0x7de34781f70cde 0x58c33787930e0d))) (q (q (w 0x1c2c0fb864b02b6 0x79e0f3868f0dfe 0x46c40441f788ea 0x1c44536851f0126) (w 0xd7c1e583f50802 0x15541628e27137e 0x1c2c37f87050b72 0x424056411b8e02)) (q (w 0x24a1e4c3370213 0xe6406d806f10c2 0xb1438285b90236 0x1b62037c1f703ce) (w 0x93c11e804704da 0x7c00187050cde 0x7dc03781e701b6 0x83c2a140478d1e)))) (q (q (q (w 0x7c0018613008e 0x1c2c1ac83a101b6 0x1bc0fb81e70dfe 0x1c4447e870e808f) (w 0x1c2c03c811b8796 0x7dc0f384610dfe 0x9b619a82e9008e 0xe864118003017d)) (q (w 0x29141e587110a3e 0xb1438284790b72 0x11c0fb81e708c2 0x9b438a833505d2) (w 0x91428a426d8e02 0x11e42dc8a450142 0x121c0f382c50e0a 0x1c44023808d03ee))) (q (q (w 0x8f436c8c69049e 0x284681424584da 0x91403c805b0cae 0x1bc023826d18d2) (w 0x11e0fb86ff0e16 0xe14021809f0fed 0x113c1598499112e 0x45c0bf40438826)) (q (w 0x102a02dc68f02aa 0x1c0406c8409122e 0x1c02480871c42 0x54a024c6af0e12) (w 0x12c0248c710b42 0x108421e88610e0a 0x1c2c7138499072e 0x192c0ad866f0dfe))))))) (q (q (q (q (q (q (w 0x1a3c0f381f7008e 0x14b4049404980b6 0x38c07388350e02 0xb142dc8c631ab6) (w 0x1f6402d8aa3013e 0x202438586ff0092 0x192c0ad866f0086 0x1a3c0f381f7008e)) (q (w 0x504416406f8e0a 0xaa4037840501d2 0x1f64551809f112e 0x56c337805b0092) (w 0x1bfc38580470c96 0x11e0fb868f03ce 0xafa024c4910df1 0xbe414a82c50446))) (q (q (w 0x16e34780470df6 0x1fc052805112f1 0x318c6908d5b18e2 0x1bfc38285b90b96) (w 0x192c0ae866f0e16 0x1bec0b2870702c2 0x16e02d868f008e 0x3fc07a82130db1)) (q (w 0x12641e5871100b6 0xbe416282950b96 0x57433787050b72 0x59438381610c96) (w 0x16e34780470df6 0x118417c811b1489 0x59438386ff1a42 0x19bc0b0864b0e16)))) (q (q (q (w 0x1a3c02386fb02ba 0x54c5b6804880df 0x318c45b88610202 0x1c1c382803d00de) (w 0x19bc0b0864b02ca 0x1a3c02386fb02ba 0x21345f1810a8093 0x19bc03f808118e2)) (q (w 0x1bec0b0864b02ba 0x12402d868f008e 0x1f6408a839280df 0x3fc5a480a681ff) (w 0x348402d804900de 0x584383866f0c96 0x11c37d816502ba 0x11e37f870b0d1e))) (q (q (w 0x2132024cc710215 0x16e09a80cb1abe 0x1be023814702a9 0x3fe03f80811099) (w 0x1fc02441018196 0x11c037810100de 0x2df44db814a8203 0x1c2c15482af18d2)) (q (w 0x41c08180470dfe 0x29c1638252822b 0xa9c07f411b814a 0x45446880f50236) (w 0x10dc22187e700da 0x40c02386ff0e16 0x9f459f41358202 0x47c0a88143016a))))) (q (q (q (q (w 0x1c2c083810317be 0x2d608080470dfe 0x46c3ec81ef0131 0x3d407f80a5014e) (w 0x1bfc3858359016a 0x4040838103008e 0x2f7c6d080928133 0x26405ac4511012)) (q (w 0x11c16286ff0e16 0x4d40808103116e 0x26403680b48133 0x11c16286ff0e16) (w 0x4d40808103116e 0x2e6403581148133 0x26608080470132 0x264638805b0219))) (q (q (w 0x11a02dc04700c2 0xbb415f40b5828a 0x2941118bdf0df2 0x16c0808295058a) (w 0x32c07f8047016a 0x11c04c80b5021a 0x1bec06e810080b7 0x219202dc04700b6)) (q (w 0xf402380ff1462 0x12201ec06f00b6 0x2df45b78a830376 0x2e62024c0470666) (w 0x12602380490696 0x2184380882b0435 0x1c1c30b84950e22 0x1c2c02486fb02da)))) (q (q (q (w 0x192c02382c50dfe 0x23c43874049807a 0x32436c807d00b7 0x4341d9870118e2) (w 0x113441283850e0a 0x1c1c30b82f70e22 0x1bfc38586fb02da 0x12401e864b008e)) (q (w 0x266703870e80df 0x2d637c824b0e22 0x50c5be830116de 0x4845f586d9009e) (w 0x11c03787010192 0x54a037c03d0c96 0x1240378c710b4e 0x25fc575804a8093))) (q (q (w 0x4c430f87070e1a 0x319438a84950e22 0xccc19a82b3020e 0x1b64067803d058a) (w 0x4dc065884d17fe 0x54c41580490272 0x1be0238c710e0a 0x1bec1148c810e1d)) (q (w 0x54c09186f900de 0x2ffc36c807d18e2 0x2134380803d0c96 0x1be02380490196) (w 0x1c441d9805b0e09 0x5b438386170932 0x192c03e86ff0e16 0x3f406486d9007a)))))) (q (q (q (q (q (w 0x11c090804902a6 0xcdc05a8b7c80b7 0x16c37d833313d2 0x48436c815301f6) (w 0x192c023806f0192 0xf63808049007a 0xf0c20188090471 0x11c16286ff0e16)) (q (w 0x20242e04049916e 0x1c2c22f80be80b7 0x22dc02382c50dfe 0x28c403b8bc080df) (w 0x2024219839d0946 0x265424b83b30126 0xcd45be820f00de 0x59c37d88b7058a))) (q (q (w 0x19bc32587050b72 0x1c2c37f8047007a 0x1c3c703870080df 0xc0411b86f90db2) (w 0x1c44023886b16fa 0x59c37d806f18ca 0xf433780490c96 0x1be404c86d8816b)) (q (w 0x1c045ac8123046e 0x111417b81f1073a 0x1c4405a844b108a 0x59c37d806f18ca) (w 0x1bfc38580490c96 0x12601e866f008e 0xbdc62b838312e1 0x1c3c415849508c2)))) (q (q (q (w 0x1bfc023849900df 0x1c4204cc0490e16 0x1c2c24a80990a1a 0x26602480470dfe) (w 0x208c11b80030a25 0x21ac1748b7d027a 0x192c23081670df6 0x26467f84950e2a)) (q (w 0x19bc02386ff0e16 0xe8204cc049007a 0x59c37d833505d2 0x1c0432585b90a3e) (w 0x118417b83c70e0a 0x1bfc38584950932 0xf43378047058a 0x2d604c80490e2a))) (q (q (w 0x1bfc38582bb0929 0x83c5be40cf808e 0x192c0b386fb066a 0x11c37f870b19fe) (w 0x1c4405a803d0cde 0x1260248099019e 0x1c3404d85150db1 0x166c40482c50c42)) (q (w 0xc046d08b7d0e2a 0x192c634807310d6 0x1c1c0b586fb02d2 0x11c01e866f0092) (w 0x36842cd805a8133 0x31a4039886b0602 0x1bec02381690c96 0x19bc024870702d6))))) (q (q (q (q (w 0x14642b0405b807a 0xcdc04c871100b6 0x31a4039886b16fa 0x1bec02381690c96) (w 0x19bc024870702d6 0x261437d4049807a 0x12401e866f02d6 0x59c67f864a80b7)) (q (w 0x1c1c00f89850df6 0x11c37f870b00b6 0x1ce024803d0cde 0x192c383801f19fd) (w 0x1bfc385816702d6 0x26601e866f008e 0x1c04388851f0835 0x125424c82f7078a))) (q (q (w 0x1c5416286ff0e16 0x11c18383330556 0x7c02480990df6 0x1c4444386d8803f) (w 0x5a43258a7f047a 0xaac38a801f0e0e 0x26437d83070666 0x19bc02382c500e6)) (q (w 0x7e0248189007a 0xb142dc847f0e01 0x124688859b1012 0x192c1278711008e) (w 0x19bc0b586fb02d2 0x1c14383805b007a 0x1ce40485ba80b7 0x12468882c50b36)))) (q (q (q (w 0x34240ab4099808e 0x324614884d16d2 0x9d400f86ff07e2 0x1240238b7b0502) (w 0x31b46358072803f 0x1b8c64e846f003e 0x2dec13f842b0132 0x1bfc38583071a22)) (q (w 0x6340c48047058a 0x1c142dc805b0092 0x100c1e18072803f 0x1ce37d81670c96) (w 0xb1437f870b003e 0x16c01e866f008e 0x1ca00fc7050b72 0x11c16286ff0e16))) (q (q (w 0x16e402d803d0cde 0x12400f89850e0a 0x100c1e183fe803f 0x12a01ec70b0dfe) (w 0x1c4422f84e518de 0xecc1dd84971636 0x1c3c1c884a30762 0x192c37f870b0e0a)) (q (w 0x11e45b8701007a 0xbc02584891209 0x2da406c8a3101de 0x1b640ab815517d6) (w 0x1084023807700fa 0xf6380803d0c96 0x1c44382851f06b9 0x1254380846f11f6)))))))) (q (q (q (q (q (w 0x11e24c870b0dfe 0x11c40482170005 0x1c42023c03d092a 0x211424a850d00de) (w 0x11c01e870b0dfe 0x11e1778dac807b 0x384a024c3690e91 0x16e72f8d4f02da)) (q (w 0x1c5c34881650e45 0x1ce1d683e880df 0x26639e856f0c9d 0x69a05aca430f29) (w 0x2a9c35b40cf8672 0x1b1a06ec2a719d2 0x3ee5e0815716ae 0x1e9433f81690cb9))) (q (q (w 0x4060768bac81fb 0x1cf2081c16b1629 0x2560e48103012a 0x196434d815b0cf5) (w 0x32840b18d6c8207 0x1a440b1864c820f 0x1dc2878742821b 0xeec60f86dd0a5a)) (q (w 0x45639b80810c9e 0x46e36e852d0bc9 0x46c3a180d50e75 0x1adc03f86fb1af6) (w 0x1dc39b8c1f022a 0x1c1c00f88c281ab 0x46e2318976822b 0x21c0448e4d0d8d)))) (q (q (q (w 0x1c1c2ca8a9c826b 0x1af41ef863a8273 0x218c72d886d027b 0x12d42fa4145822e) (w 0x280c2de414786ae 0x5fe18f82c482a3 0x1e8a0f3cd4b0f01 0x7c60708b3b0836)) (q (w 0x7de33b8b230d11 0x14b43c081db070d 0x4560fb811503e2 0x3400581a51855) (w 0x5b435b41db8012 0x51a0f8c0190d8e 0x108c15241478966 0xa041bd41f7939a))) (q (q (w 0x8ec11a8d47144e 0x5460a8804a8427 0x159210dc5330639 0xe4435e42398b1a) (w 0x4a443681330c76 0x24a099c4d1022e 0x8e402542458a36 0x8e6268801b047e)) (q (w 0x3c2129c13302b1 0x87c0d282530dd2 0x3c62998e4b0096 0x694078814502a9) (w 0x8e47258533043e 0x1aac50d837881e3 0x516299823f011e 0x2240d082970435))))) (q (q (q (q (w 0x2ff447887988437 0x30ec6508d6f0776 0x1dc299821b1446 0x86e17e8145010a) (w 0x8dc6b7801b0071 0x12c2c682fd0436 0xcd201cc0f1028a 0xa5c299831d0422)) (q (w 0xe607880390112 0x3c626888db0d89 0x14cc04482970639 0x96413280f0828b) (w 0x3c62c6813305be 0x5dc31d8563105d 0xb7c09282650d7a 0x2240c9813301e2))) (q (q (w 0x12c2c68215010e 0x3e40c9815081e3 0x13fa07cc27d050a 0x4ce411846910ce) (w 0x161a0a8c1610b3d 0x12c2b8813310ce 0x21340a886328267 0x4941ee81330c5e)) (q (w 0xba402f819301f2 0x8440a385a301e2 0x22404381450342 0x15f202fc0390a66) (w 0x2032078c4d10326 0x13442c6855107b6 0xb84152857109ee 0x3e6152857109a2)))) (q (w 0xb64210849503ed 0x118415285710b1a 0x3e438788f91046 0x3c602580f1054a) (w 0x3e626881930b55 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2474753587291223978450729214271520),(1,14832820338),(2,14362820694),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1531967),(14,516155),(15,442401),(21,8781686103768810471592),(22,118761685377159),(24,869292042847903759),(25,8781695141208057561256),(26,1008885487542648864),(27,102265051635847),(28,69823362158505926692536435),(29,9150287701273154871328),(30,15100780598),(31,14362001441),(33,9187491980132503199888),(35,1117025211222253623),(36,9150593972439249518625),(37,1753174),(38,102265051529354),(43,977346544041123872),(44,1035951623850614984),(45,8265006138414580326433),(46,4888630235815197590875453120856178),(47,69823362131477731656982643),(49,792728652374745227),(51,64878904459323),(55,8265006138415385100321),(56,788195359691563040),(57,8486475169637634547827),(58,534852967607865303783185719431),(60,9187505493131415617730),(61,544998783004925981),(65,1040428282691068039),(71,132507124932784),(73,67078129041470),(74,1008911880117485601),(75,1071953480082743435),(76,8265006115321345998880),(77,127005338443921),(78,75264487676546081145290905),(79,114910240563337),(85,1085498914386649202),(88,132506252443793),(89,8892402621749917139120),(90,1008892084880891931),(92,1126024165750882418),(94,15369765085),(95,1117010363520237630),(98,6641602578037504491562),(99,1523775),(100,11745337483),(102,571993284996987863299082608673),(103,869298093853827206),(105,1080990361922691111),(106,864771402401456192),(109,15101264077),(110,968379483538202688),(111,702645114417717281),(117,1040450275608043655),(120,1117010368217899068),(122,11745280145),(123,8855450581305018941555),(124,117660630016110),(125,67707778655975648854622241),(126,1031447470171881505),(127,80274080784438),(128,1008924524165546080),(129,702645114417922081),(131,54408008319310177917214753),(132,65591900392890994256912524),(134,6862891436133170233377),(137,972877035583225992),(138,614085964939775196332951060527),(141,864770299802656801),(142,851243555451494426),(146,16644530296),(147,9187559539076595622088),(151,531483586009358398),(152,131956428898385),(154,8265006132367400755233),(156,1080987062314393662),(158,5387070839945152405530),(159,864776897476436001),(160,68010047157495888950247560),(164,4169446099150908694587),(183,1035946121862733938),(185,64878568759358),(186,549505682375163959),(188,873792345753075846),(189,1008911880116879393),(190,124804368777350),(191,516143),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(206,102816485367922),(207,118209245290641),(209,8855446047466539458593),(211,95668787273862),(212,126452092297287),(213,126455515504774),(214,10201554968),(215,132506654736553),(216,75264524628593670587252920),(217,1085494515467608198),(223,58337570689430827004280978),(225,131947905630289),(228,1008911879848075288),(231,45944568216195854193926161),(232,4827785473816270207632987264327702),(233,74962256122560483270262928),(235,745535),(237,72846304054463144421294215),(238,95669055742090),(239,102266125508746),(240,102266259726474),(241,136905640812658),(242,56826155056903920744022155),(243,9150021959757410713632),(245,71937543406702542388838534),(246,130304208887976),(248,67706930105748257946779681),(249,1121528813870252205),(252,58337533795945429102469178),(253,16845856882),(255,549504033309073455),(257,1126034062429274226),(260,1080966173069656122),(261,75869282744861207026852011),(262,1080969476168712256),(263,136902151110825),(265,75264524642111066874454191),(267,16643973235),(268,792729753094307879),(272,132504104689839),(274,122105197422654854925770786),(275,9187564044323611082927),(278,1013429227599626264),(281,1116998268892332096),(290,549504033309417534),(291,8892168412026620747834),(299,12483158074),(301,1117027411990945976),(302,8892402623947396882577),(303,549502383840256055),(305,58827831951389),(307,1126034062429536370),(308,132504104542361),(309,102266662445202),(311,98968060182643),(313,15436013646),(315,1099002567986659442),(316,56826413419416140163268748),(317,71939498851665591682850969),(323,1013428126544494616),(324,7158178972145177116786),(325,1035930172098207758),(327,132506654826610),(331,1859699),(332,75264524642091272980537458),(335,134705409843314),(338,16643981423),(339,14429692051),(346,11677450286),(353,53332421509152),(355,8892357580805304238225),(356,12550643847),(357,549472143847800858),(358,698125016411553834),(359,116562393710707),(361,53332220182560),(362,1071983716719779975),(365,118211661160562),(366,75264524597068473464062038),(369,53332488618016),(375,132499137585207),(376,53332488683600),(377,8855432569109760573555),(379,8412728729037172129949),(381,1035946675981140177),(385,1116998270368292880),(386,16845848691),(390,292768064666533920),(391,9187564043225575850098),(394,616566985867583820107105132576),(395,12885418039),(396,8855139752660340957216),(397,15436013674),(398,8781690634858845749382),(400,1008889883777048600),(401,968379484745498679),(402,1121523865061326963),(403,9224489053821406429298),(404,292768064666468384),(405,554655172902065243656796176432),(408,15973441650),(418,549499633517707319),(433,1121523863517593781),(435,972895731240714355),(437,118761685950611),(439,9150454357554413928600),(441,117661167575174),(442,436899746691678225),(443,9187564043226247241842),(445,75264524642111064458494120),(446,6826088037025628405894),(448,549489187284803613),(451,544999332425162777),(452,941312800562167878),(453,67078129041467),(454,1126024166489366642),(455,544998784414605374),(457,8412728724089973784721),(458,1117024664621220008),(461,1085494511775735863),(462,4624934147330646503405674399219864),(465,123709487775768),(466,59379735289885),(467,136903225057395),(469,495439944778072134),(470,118211527385203),(471,8854874054577520951310),(472,495439394686681102),(474,864790096045735999),(478,8265109704713872482328),(481,9187505493130475708561),(484,65591900428919791275876492),(488,123709555400818),(489,544988887064510493),(491,53332219764761),(492,9224471039423031181426),(495,481935193209544730),(496,1121520564580032626),(497,873792346491412614),(499,1121523865396904051),(501,9224389968030252286066),(502,121510196109427),(503,7919747126),(509,517974437468495934),(510,136355885293748),(513,8412728725738234290321),(515,549489738181591066),(518,74959009157793400322834454),(519,137996629033022),(522,9150395803062139527283),(523,137455598067826),(525,66528171900990),(531,1121523313761656947),(536,846763051541749900),(538,549502383840616510),(543,134704738500723),(547,35667554893689309088047126),(548,9187564043226246914162),(553,292764765259038737),(554,1116976280136065056),(555,549505682912428094),(556,8892402623948336414896),(557,549489738181656602),(558,53331682918429),(559,68917073748281861346967709),(563,8486020237897226706966),(566,1080980472493310064),(571,64878770217022),(573,508960090313981969),(574,74961739721824905826025586),(575,4501537040870077489214),(576,14429937839),(577,126451823632439),(578,118207097659507),(581,9187564043225642999922),(582,137452041224306),(583,118761685409906),(584,64878568759355),(585,968360241749172248),(592,1008885488482263073),(594,58639802117304089165480050),(595,517974436394754110),(596,75566276405081222822559858),(597,66498742205441671552966795),(598,1121515067424546930),(599,12483674158),(606,12885811264),(607,864774697177841687),(608,8486367028263747321903),(609,134704335847539),(610,9150233614644433772576),(611,436896997979717657),(612,1121523863517569138),(613,64878367195183),(616,1007731),(617,1121522765482598514),(619,414381198463688730),(622,684613669787197518),(623,106114617516185),(624,1116959785515597886),(626,132506655137993),(627,4243233078744281899050),(628,9224214303453918412915),(629,119311172780147),(630,137454322860146),(631,549504032906371119),(632,136349173604407),(633,9224389968580612087922),(634,594277717488507509180875276428),(636,616566985868173862585851461747),(637,32342566095827116572925966),(640,107214866964595),(643,9224241334399343476850),(644,8412584596254762442891),(645,9224241334399343607922),(646,75264524628598619060584605),(649,963865988104913040),(650,549504033309048879),(651,67077592154179),(654,8855473078960579854398),(668,36574249303447273030254680),(669,968391028141899890),(670,463919145969901590),(671,616566079062971041391935086764),(672,549504032906395695),(676,106115490029747),(679,8892339515273127919671),(683,2474726350795310606058571310694447),(684,4543792118330795375371122176122935),(685,123151745515546),(686,1008856899434840090),(687,5050916750649931939555749536530626),(688,1085498364496576681),(689,531486885617983550),(690,131949583581246),(691,7932780071111652671520),(692,436899745013956625),(693,549502383840280631),(694,64878904459326),(697,11677851755),(698,44131105699797613446176793),(699,64878770217019),(700,1425454),(701,8486340006665983049775),(703,1008889885924794401),(704,136355885252788),(706,8265109705263225643104),(716,4464648044775266025504),(717,118208037265462),(721,1026919682631073959),(730,119303521927200),(731,436897547668422673),(734,63229301284926),(738,12483256387),(740,14429511795),(746,9150287685331309805596),(755,12550545547),(756,16643973175),(758,14497112150),(769,75264524673637914204881096),(774,481935193209790493),(776,14351864145614343323654),(778,14315123789751604543522),(779,8892357587951122882713),(780,14429937811),(785,1035908187906162790),(786,6789199049178161004692),(787,14942313105852063088706),(789,1080944184179867760),(792,8486020236247892090902),(793,702641815480746012),(794,1116972981198831736),(796,14429839495),(797,80273610948714),(798,16107036751),(800,1884387),(811,136902151200949),(837,136904567160984),(851,8117274542246364078220),(854,15033663581),(856,8781487945385206186150),(859,864771402066083904),(861,123709555384531),(862,80273610948686),(863,16108011631),(865,3947959048583220944910),(866,80273610948698),(867,1008886590141939808),(868,544971292731129894),(869,481917598876016666),(871,508960089509019662),(873,53332421574688),(875,15101141148),(880,1126006572088516762),(882,414381198799192090),(885,14832705692),(887,436884901942657053),(888,963854992854368390),(919,4169401057656271274009),(924,126458200064064),(927,12886327342),(947,132502896615563),(948,1008911880117420065),(954,106115355795602),(962,14362271850),(963,123),(965,508950743660183566),(983,1121528813870227632),(985,684613670927802423),(989,968379483135492160),(1001,1026926830530486443),(1002,1080969473349263407),(1004,1026942225639678146),(1005,968380584526274698),(1008,35667370426252419142180911),(1014,436896997308817433),(1017,12953518129),(1018,1080949679992873053),(1019,10268819591),(1021,123709488234649),(1023,1523835),(1024,53332488683552),(1025,1121524407836917814),(1028,16644751479),(1029,16644882551),(1030,909402),(1032,131951059804241),(1034,7084387429022752432142),(1035,75264524673637914204905686),(1036,118211527385238),(1040,131956428611680),(1041,66528171753532),(1043,14429659278),(1044,14429667481),(1047,136904701403248),(1048,9224241334398605303962),(1049,9187491977385200500881),(1051,436884901942657056),(1053,837749804301860922),(1054,837755852756664378),(1055,869296995013394588),(1057,6862891440529069260833),(1059,131956831346800),(1061,117660630048832),(1062,80273610948662),(1063,126458870554720),(1064,106114617548957),(1068,118210050629785),(1071,16643973226),(1074,10336018579),(1075,12550611091),(1077,1116998823077904536),(1078,102814740168794),(1080,14430003350),(1082,1071958978312134825),(1083,1121528814205984944),(1086,136352327721024),(1087,136354475204704),(1092,3948067152569081397327),(1101,1071953480082866191),(1102,85769021038653),(1103,105564794118208),(1104,130857387450534),(1105,1116958686003912803),(1106,15436013658),(1107,7084256871918599192640),(1109,118211795427475),(1112,16711983288),(1113,1121528813870399654),(1114,16107552879),(1115,909366),(1116,123152752181295),(1117,123156980162656),(1120,292768064397901853),(1126,14429610126),(1129,508965587872350237),(1130,118761685803158),(1132,9261387053816064991401),(1135,851282596570955932),(1136,1085493966986928298),(1144,4169446095851635728398),(1145,55617118538808251510825103),(1147,55616786497414924738887814),(1149,8892357587952331268290),(1150,62129588371516),(1151,63778184716348),(1153,136352327385145),(1155,85767141990461),(1159,1116976274834137143),(1164,62871522186868501603516555),(1165,463901001343385614),(1166,44130884320831242423099418),(1168,10335928343),(1169,463901001410535438),(1170,544971292731113504),(1172,1116999922856960055),(1174,1121528813870096557),(1176,1071962825931726990),(1177,123157785837664),(1179,8486033761890248351766),(1182,136903694753961),(1183,14564253847),(1184,1080943079768596527),(1187,126453501845520),(1189,864776894657568827),(1190,8892357587952868188354),(1194,702640711069573136),(1195,8412728726839155589314),(1196,1008911879311573025),(1198,4501550554418946785362),(1200,972892429752672403),(1205,340313440749123201931280012346368383565846),(1206,1035933475129811008),(1211,864770299802632225),(1212,10335953035),(1213,1008889889078911009),(1214,1085498367449505967),(1218,12953493680),(1219,72844901764127625510502540),(1222,106115221545105),(1223,15034196169),(1225,1008911879848673313),(1226,15101296841),(1227,990895282651758619),(1228,6862837375895211556896),(1231,1121502422705283248),(1235,123709823754385),(1236,1013426478417846350),(1237,531485235679551550),(1238,508965588275257404),(1239,508965587939500061),(1241,1121520016703504534),(1245,62129588420682),(1246,119303521919056),(1250,1121528813870399662),(1252,7932942210597533524001),(1254,15033294944),(1256,900821639964467334),(1258,648567828726947869),(1260,86321730297995),(1261,67704347336351772450349082),(1262,132504104689837),(1263,864776896872398881),(1264,9224214307853307166858),(1270,132504104665263),(1272,127008090284167),(1274,869298093518168209),(1276,15033393248),(1277,508965588342366287),(1280,436899747295928345),(1281,1966191),(1282,118761685926023),(1283,1008911879848984609),(1286,1013429227600052344),(1290,1035946675981140168),(1291,616567892894588977933727752392),(1292,1121520017039089872),(1293,132506654875817),(1295,549492486960726090),(1297,71939498793112749145948328),(1298,1049465171511795922),(1299,1121530463808970968),(1303,6936818043812565958807),(1306,1597563),(1307,436884901674221593),(1314,15101239504),(1315,1126006022265520285),(1317,1121528814205984976),(1321,9150670551779152240813),(1323,15436791927),(1328,508960090381549647),(1333,16779190503),(1334,118761685926041),(1337,117658080182418),(1339,123708816728209),(1349,8117522241875204046988),(1350,9187514500331140153544),(1351,8265006138415116664865),(1352,9187564043226448634064),(1356,1080969470195269664),(1357,8781501456184088305830),(1359,71938244396500788295458962),(1360,85769491177500),(1361,1013428676367556761),(1362,616564265231199967617458257975),(1363,14429593735),(1364,126456320417850),(1365,86321931640974),(1368,1163287),(1369,6862697755509462089760),(1370,5608319148050912501792),(1372,102265050898493),(1374,1876091),(1376,118211594018951),(1381,1080969470195408960),(1384,10268778631),(1388,132504104698001),(1390,8412683683694915371161),(1391,6936818046562083356826),(1394,481918149437308975),(1395,1035951066040360999),(1397,1040450275608019079),(1400,797193762584780814),(1401,8892357587952868163778),(1405,43525720340166386731376654),(1408,132504104665233),(1409,508960090381475872),(1410,1121528812863561843),(1411,684626312560058384),(1412,9187505488733838868674),(1414,136902151110809),(1419,1035930176594927674),(1422,1085474174569488529),(1423,1228827),(1428,486447590205251631),(1429,1085495067303846033),(1431,959382729375531144),(1432,7379494858986439647366),(1434,11879637135),(1436,1035913683047817277),(1438,569506826264075194759058415654),(1442,707145415577878634),(1443,544998782937817117),(1445,136904298914000),(1447,8781519470032237764750),(1451,7932780074412939157537),(1452,98967590600758),(1454,132502896590993),(1457,1117015867252736089),(1458,119311374639250),(1460,12550643854),(1462,102814740168758),(1463,106114684625049),(1464,106114214731921),(1465,106115490029721),(1466,106115020071065),(1467,106114483200145),(1476,83570333442072),(1478,131947905556534),(1481,118207634554904),(1482,481935743771074586),(1485,4169256924873861890073),(1491,36876296263881447094837295),(1495,873796744135131270),(1496,8781487944834846253198),(1499,71938244391981243870298246),(1500,118207634554970),(1501,8781690634857772073094),(1507,5608490317826732245016),(1510,69518621698681120282239015),(1511,131955691233424),(1512,15369437304),(1513,508942495779250208),(1514,29922832695026112912244742),(1518,117657945956491),(1519,12550643862),(1525,10537255051),(1526,14362271834),(1529,810742502202212376),(1531,837768498281513023),(1532,98967590600794),(1534,98967590600810),(1535,11745304711),(1537,6936818043812565958802),(1539,1008923974476578905),(1543,508965587872391197),(1544,4169446099150908809230),(1547,837768498281513018),(1548,864790096045736000),(1558,864793943195304000),(1560,1026919682631098536),(1564,10469777501),(1565,98967590600782),(1570,10201456664),(1571,1121528814339752105),(1573,1008891537675518010),(1576,53199082445646305766228104),(1579,549502933797789788),(1581,15435948079),(1583,16175194339),(1584,16779108527),(1585,123709555376284),(1589,8412728725739174199490),(1594,10268844167),(1596,16779190447),(1600,481917598943272974),(1602,123152483745867),(1604,136905372475561),(1605,8892375605650314870952),(1606,9187564043226314031272),(1608,12483256435),(1611,8264843986837359870045),(1612,1008905284121591904),(1615,517946396499173414),(1616,810742502202146832),(1617,1035926881885814886),(1619,1117019159478525991),(1625,1121523315305357481),(1628,1121520015294005401),(1630,16711983320),(1632,909359),(1633,106115489980561),(1635,639039),(1636,1116998822272499864),(1637,106115489964177),(1638,4464621008333423632416),(1642,1126006572088516765),(1647,10537345171),(1648,11745312913),(1651,8781690634858845749391),(1652,10537279627),(1653,1126006572424061085),(1660,1007694),(1669,544971292999606304),(1672,136902151151773),(1675,3578961118364319481888),(1679,9187564041576979857602),(1680,8412728728487013326993),(1681,4501523500931586908186),(1684,508942495980576800),(1688,16107036719),(1692,864770297587687439),(1693,79171347521552),(1699,1121528813870317752),(1700,130857454854339),(1703,123157785567328),(1704,689133765914607694),(1706,702640713217089569),(1708,16107135088),(1718,810742502202245148),(1719,1080962878159519856),(1722,7114334301),(1723,34760565381070958293868591),(1729,1085498367650832557),(1732,15436013683),(1739,869296444452053111),(1744,12483256374),(1750,136351925067834),(1751,9664684048),(1753,106115422855313),(1754,8855301930079440609313),(1757,136355548946544),(1758,126454038716440),(1762,702645114417979425),(1763,54408008319310178454085665),(1765,869293696008462448),(1766,702623670786973728),(1767,136902151053457),(1769,702614873418506265),(1770,702645111263707169),(1772,684626314707836961),(1773,8855139800492855271457),(1777,131953878589552),(1778,508960090314367008),(1788,837755303000948879),(1789,53198934853679317580349574),(1791,132504104575133),(1792,10537320587),(1794,3914970573366998548740554527744143),(1795,4169446089253156413457),(1800,837748703783444496),(1801,102264246067216),(1805,74962256266689966742110352),(1812,8892357587952868016281),(1814,8486466127797655748697),(1820,1884271),(1821,806203161198420015),(1833,837722862910914592),(1837,102814740168732),(1838,1080966725309087856),(1840,837749804301860987),(1841,1116995522328051832),(1844,126456723005504),(1847,7084391982655930638369),(1857,136904567431383),(1858,14497276099),(1863,128108541304966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576960 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da444e8525120d 0x17c07880f9097a 0x205c582405f8072 0xa5c07c8a030c06) (w 0x15e401c853300be 0x17e55c894a8073 0x2fda078c97d0f71 0x63c0c581910036)) (q (w 0x6440c583b481f3 0x5160498133831e 0x32f20a3c5230125 0x1ed20a8c68b089e) (w 0x16240a241778a4a 0x54638581510f7e 0x5420c9c43d14d9 0x5dc3bb4151957a))) (q (q (w 0x964276415182a2 0x51655e814482ef 0x904161816d0cb9 0x14c42a2808f0766) (w 0x1e9460c84b7096a 0x6440c7818b02a2 0x15cc3da41f78f32 0x5142c7870a8423)) (q (w 0x2f420a2c1f70422 0x66c14686c9052a 0xad46458ca30b26 0x306425a84b318f2) (w 0x4cc0c781910316 0x7ec27682590e16 0x265c34f4145828a 0x118c377839109ae)))) (q (q (q (w 0x1e943cc80bd0f6a 0x63c0c58c1902a2 0x38ec27640bd8322 0x6440c58c1905da) (w 0x2f43bb4151831e 0x23c11182510146 0xc2c25b84b50a8a 0x63c0c581450e4e)) (q (w 0x1c9a051c1f70322 0x127c06240bd82a2 0x1ed465181cd017a 0xad405185f90a5e) (w 0x62c0a2872703ee 0x28e099818f0322 0x1efc65e84430d15 0x1c2c2ca85890f12))) (q (q (w 0x4cc12287b4817b 0x2f405187b9157a 0x2f628d87b48147 0x118c3dc842114c1) (w 0x1e641cd8cbd0eee 0x7ec3df87b10e4e 0x1c2c2c785890b26 0x62c5fb840f018b)) (q (w 0x15ca099c191031e 0x1ed4099851b01e2 0x28a078c5f90146 0x300a099c5f912fa) (w 0xc040918867167a 0x328c08380fd0336 0x93c15a80330586 0x151404781330766))))) (q (q (q (q (w 0x1c2c25b84b50966 0x75c2fc84870146 0x63c0c580f10f32 0x11fc3bb40338322) (w 0x1e640eb80330f72 0x22c2019c5b3018a 0x24a062c0a30566 0x1ee405e80f1957a)) (q (w 0x32f41db89bc817b 0x16243df87770f32 0x3e405e40fd8e16 0xf3205ec7b901fa) (w 0xd5c2a2808f049e 0x121c25b84b506b6 0xa32047c0a3017a 0x1624019841b02ee))) (q (q (w 0x63c2978ca30336 0xad438581910316 0x3f605e808f0a62 0xf3403e8af10a99) (w 0x12d41ad83570cba 0x328c243870b096e 0x6440c7818b0a5e 0x2f404785310dda)) (q (w 0x1efc14a80fc828b 0xc7c28c80c51602 0x2f404785310dda 0x3160a280a30e16) (w 0xcd434f83010e4d 0x108410183d7193e 0xaf41468cbd04b2 0xcc25c84b3052a)))) (q (q (q (w 0x164c0a2824f0336 0x62c0c7852f1946 0x14c4376831f0322 0x28c38580bd011e) (w 0x3f2019c0c50cfe 0x19fc0198bd10542 0x1464376831f018a 0x2f4385808f0a62)) (q (w 0x14b407840338eee 0x23e07c82b50eee 0x16243c48e830f7d 0xcc3d2870b0b2a) (w 0xcc07c84768067 0x23c0998c788147 0x28c3dc40338066 0x1c5a019c7b50066))) (q (q (w 0x24a02fc05f1572 0x136c552408f8f0e 0x2f62418aa88147 0x316349845d0e79) (w 0x1422078c64104ed 0xcc20140f98066 0x14c44288a2281fb 0x158419b41338066)) (q (w 0x5fc08a41458496 0x546019835e822b 0x23ea0bbc03312ad 0xcc50b417f8066) (w 0x63e0198a908317 0x4200ac0330029 0xcc00540118066 0x6460198b088017)))))) (q (q (q (q (q (w 0x2bca0ebc0331299 0xcc3ec41f78066 0x8460198adc8407 0x288a10dc0330725) (w 0xcc69042378066 0x9160198c308473 0xbda128c03308bd 0xcc16342538066)) (q (w 0x9b601984a884cb 0x157a13ac0330a7d 0xcc0d8427d8066 0x9fe01986168363) (w 0x168a140c03318d5 0xcc1e1428d8066 0xaee01984f8856b 0xdea13dc03304f5))) (q (q (w 0xcc3e942bf8066 0xb1e0198d1e858b 0x17216cc0331c51 0xcc03c405d8066) (w 0xb86019850c80f3 0x76a17bc0330739 0xcc10941db8066 0xd4c12981f68067)) (q (w 0x24a0fbc34f06b2 0x1c1c177801d139a 0xcdc43a82368427 0x14c46ff830b930a) (w 0xce6177838a863f 0x84e6a782130e45 0x1a721a5cab10521 0x15641d286c70192)))) (q (q (q (w 0x1c8c2c786390f2a 0x1c1c2ca804b0902 0x1c1c2c7854f1042 0xd5e110821286a7) (w 0x24c00e801b0e45 0x27e41ab87ab0a36 0x1d4a00ec7a906a6 0xd044ae43538b86)) (q (w 0x162414784d1067e 0xa5c1108c8c867f 0xcfc3b58a1b051e 0x12bc2b98ba6867f) (w 0x1c642e28341067a 0x71444d83b086af 0x1d2c29283598a06 0xcfc2e28357047e))) (q (q (w 0x14bc1a0833d0676 0xcec2e28358867f 0xd5e2928341067a 0xd0419e833b06b1) (w 0x163c19843598a4a 0x2494525876a8663 0x145c1d980910a0a 0xcf419d83b10756)) (q (w 0x246292833f0e66 0xcc617783310e31 0x88c12080910ca1 0x246297835306b2) (w 0x292c3b5829d0695 0x1dc10083b30a0a 0x140c1d883ab0a2e 0x1ccc1a0833d0676))))) (q (q (q (q (w 0x24439f8525062e 0x1d2c2978331067e 0x2dd4099409186a6 0x1d7a099c23f09be) (w 0x1f8436f40918122 0x8fc11083568403 0x51a198c5310ebe 0x164c198831706a6)) (q (w 0x51e3af80910eb6 0x1d7c2918593011d 0x51c66380910eb6 0x164c3af85230402) (w 0xd0419d80910eb6 0xd0419e89ba811f 0x23e3af808f0ec6 0x2862048c5c70125))) (q (q (w 0x8ec10f41478712 0x23e04786fc8403 0x80629981a10401 0x200211dc4d109c1) (w 0x5b43294317885e 0x5da198c7570e6a 0x70a19dc495134e 0x70e40082d308ca)) (q (w 0x24c00dc01b018d 0x5ca169ce39018f 0x36ec04941738036 0x36d46758dda867b) (w 0x118c6dd88010886 0x10840fd87651356 0x1e7c0778aeb0036 0x10ec19e433f8c7a)))) (q (q (q (w 0x2bac6ac833f0f56 0x1df400d863d01de 0xdd44bc8662867b 0x33ac2528ddb0fea) (w 0xcfe0fd87651cba 0xc343fa82e919a9 0x6c14d87651402 0x36d4388842103f6)) (q (w 0xd063a287ab0d0a 0x216435281a30385 0x10843d587450682 0xd0611e87448387) (w 0x1e3a1a5c3b305e1 0xd4e2ca8057091e 0x31a1abc3450f1d 0x6c1a243598d7e))) (q (q (w 0x163c221848e868b 0x64c1ab435b8bd2 0x39746f180c31406 0x6c38888650012) (w 0x378c2ca856486bb 0xd841d7435f8036 0x1df4061879f083e 0x55c03b835f0f1e)) (q (w 0x21940048e5d01c6 0xd761ae87ab0e22 0x1e7c1afca030921 0xd4e2c7835286d3) (w 0x24600d80910f3d 0xda42ca82a70f1d 0xb6c4d943698e22 0x24c388858f1b76))))))) (q (q (q (q (q (q (w 0x1e7c2e38a0301da 0x171c50183570036 0xd5e00d87110f3e 0x1eac6ed83530121) (w 0xd741b4871106ae 0x356404940919406 0x1c42049c01b1406 0x1cb430c878f0b2a)) (q (w 0x1c42048c0930122 0x6c1034093868a 0x81600d8204840f 0xa42194c01b0651) (w 0x6c18642918036 0xa4e00d8292861b 0x23021a9c01b1355 0x6c20d43578036))) (q (q (w 0xde600d847e86d3 0x189a097c01b025d 0x23c308437b811e 0xe0e00d8476811f) (w 0x158a1c2c01b07f5 0x6c22b43898036 0xe4e00d84a68717 0x25aa1cdc01b0995)) (q (w 0x6c68b439d8036 0x5d600d81748743 0x14721d2c01b0a29 0x6c19543ab8036) (w 0xebe00d85d48657 0x15021dac01b0aad 0x6c10443bb8036 0xe3e00d838e8413)))) (q (q (q (w 0x3321e1c01b09c1 0x6c21a40cd8036 0x4e600d8138878b 0x16f21e6c01b0ad9) (w 0x6c05f43d78036 0x74600d81d0817f 0x8ea1edc01b0ad5 0x3564063401b8036)) (q (w 0x15e406982908477 0x1eaa1eec8470e22 0x1d94370433f867e 0x8ea1f4ce5d03f6) (w 0xe721f8c481116a 0xf7406982950fe6 0x1c440fd88470d7e 0x10ec19f40d38af2))) (q (q (w 0xfa417f8d6f1966 0x12041f88dbb0efa 0x7ec72e850701d2 0xcfc24080d2867f) (w 0x39740a980d91cba 0x356424083aa81a7 0x34e069833d108e 0x54a19fc519018d)) (q (w 0x36ec063439d81de 0x10ec6ac83ab9406 0x31c0a38dba87bb 0x1df40018a030722) (w 0xd846ac879f0f92 0x36d20a3c3dd083a 0x1eac3a281a310b2 0x1eac6ac8a1e8347))))) (q (q (q (q (w 0xf543be87c90722 0xf763cf81470832 0x1e7c1ee84210da5 0x34c0a381a30f56) (w 0xf7650180c6828f 0x7ec11d8c61108d 0x10ec1d543e99406 0x70e6ac80d30386)) (q (w 0xfa42bc852d0475 0x33a418c423b8efa 0x24431583750cc6 0x118c07486850536) (w 0xcf41e887ab0346 0x15e40e1823b108e 0x34c3a2871107d2 0x34e3be81470f3e))) (q (q (w 0x141a0a3c1fb09e5 0x7ec28541a383f6 0x8ee243857e8387 0x180a18cc1fb18c1) (w 0xb84163433d8a5e 0xeae2c5844685c3 0x6aa1f4c58f09dd 0x163420641ab8366)) (q (w 0xe2e2c1838a8367 0x31a007c00f03c9 0x316c06341e58b1a 0x2cbc4e8810e87e3) (w 0x31a1f9c3f307f2 0x14b406343fb8ffe 0xf1626883c487ff 0xb92200ccc1018d)))) (q (q (q (w 0x48c5238301058a 0x197c0b48680858b 0x73e0e7801885cb 0x100e3c082a10ced) (w 0x26142a581c10579 0x31a0e0c531066e 0x7c34485891712 0x8fc0e04409835a)) (q (w 0x102e04286548383 0x8fc6ff89851941 0x147c17286630342 0x281c6e286550a52) (w 0xb960b480f3090e 0x1cd404183e302a9 0x146410e89851cd2 0x5ac25e4083810a))) (q (q (w 0x68458087c2843b 0x37fc31e41a1836a 0x20c10e81a1046e 0x14a4172816b0a32) (w 0x9041a040838a3e 0x68404186a28343 0x5ac0af85250a3e 0x4ec56c408385ca)) (q (w 0xbc35f80a5029e 0x8f404281a5004a 0x6d413a82bc804b 0x940f58337130a) (w 0x1cdc0428519047a 0x3cc17280831ba6 0x146c4c9402582d6 0x21410f823d0342)))))) (q (q (q (q (q (w 0x5a432a402f8a32 0x121c0b58025005e 0x1494330408381e6 0x121c012802f0106) (w 0x960b5816901e6 0xaf2017c2b1057d 0x2c044c2802f035e 0x22d4079824f1bfe)) (q (w 0x15e4295852d0ef2 0x15cc0af86a3005f 0x15cc0798993004a 0x15cc3308487004a) (w 0x2fca012c169004a 0x80411f8dff130a 0x147c2bc86810d0a 0x20e33b852d0a52))) (q (q (w 0x14b45f58d5102ad 0x280a052caab0af2 0x20e04180a50266 0x29635e851f0c55) (w 0x4cc043808919be 0x2dd41348c3a810f 0x15e42968d311bfe 0x940418c45010e)) (q (w 0x149420589308107 0x21e28c86610ae6 0x58c35185250d2d 0x9a41548107010e) (w 0x1982043c0831b8a 0x15cc296869702c6 0x20c04389ed0af2 0x198c28d8660810f)))) (q (q (q (w 0x2a8435240f3810e 0x20c04380f302c6 0x2ffc66f80188107 0x1952043c7690192) (w 0x72404385790a5a 0x21e2438083004a 0x227c0648bff114d 0x32444f40f38ed2)) (q (w 0x3cc07380e30d6e 0x7243b4808702da 0x21e01284870106 0x17b4073c595025d) (w 0x1af413b85810b4a 0x18ec362818d04d6 0x12342fc8d4903be 0xd441a3884d02fa))) (q (q (w 0xb3449040f382f2 0x163c0e281950526 0xd0c26c413b84c2 0x14040be813b0a66) (w 0x20ec42680f302f2 0x3cc10a88a081e7 0x3ce0f081790a66 0x135209dc3ff0d79)) (q (w 0x7740c381a7072a 0xa320a7c5330a5e 0x352426c81d5036e 0x1d320d0c3431776) (w 0x67405c41a58a4a 0x163c097419d83f6 0x68431d86bd033a 0x3cc0bc834702fa))))) (q (q (q (q (w 0xe0a079c6c5109a 0x67631d884d0b1e 0x16942f680e70d89 0x69c26a819d04ce) (w 0x53c0ee862b030e 0x14cc29786bd0c76 0x5f442680f30bf2 0x5e41a18347069a)) (q (w 0x15e429583c481cf 0x782079c0e70c46 0xb5c05c414f83f6 0x7841a3807702aa) (w 0x5e4079814f02fa 0x188c2bc884d1236 0x5e205cc1c501ce 0x164c37f40f38e9a))) (q (q (w 0x14a40638623029f 0x28d4073862301e6 0x3ce00b80e782f2 0x6763d78191144d) (w 0x17a40d0c025018d 0x93c1b741a7803e 0x2a9c23186c4835f 0x6d61538d3b19d2)) (q (w 0x1ffc2dc82c50d35 0x69e0af81a70b66 0x1a446d986571b8d 0x48c0df41b79b9e) (w 0xa9c5bb8245182e 0x373c0af81b71a22 0x163c1e641b7834e 0x35bc47e863a837f)))) (q (q (q (w 0xba40da80c705de 0xb043ff81551c0a 0x33a46888dcf16ee 0x24720eacaa7054e) (w 0x77e15386c5036a 0x33a461d81d5022e 0x9400f8d1116ee 0x6dc6e78aa702d2)) (q (w 0x1ffc0d041e1834e 0x1b3a0d0c1b70582 0x7ae076815700ee 0x8f42bc80310d85) (w 0x5540288dfb0446 0xe440f5863300fe 0x68417786a50d46 0x6dc0f08dd50d36))) (q (q (w 0x57c00f8aa71b9e 0x2fac5ab4031834e 0x92c15f41a182ae 0x2bec331830f1bfe) (w 0x251c32c86610722 0x32820dbcd110b1e 0xde20f0cdff1912 0x78433186551b5e)) (q (w 0x68403b81b71a22 0x69c0188dc50caa 0x3712018c01f02d2 0x7a0b4c487077a) (w 0x14c00741a7837e 0xb45f981cf0612 0x124c0d082a7127a 0x68601881691a22)))))))) (q (q (q (q (q (q (q (w 0x6842108dd905e1 0x124c32186770772 0x19dc204803102d2 0xe8c33e40318062) (w 0x686153858482d3 0x1ea41098e070f55 0x2242bc81b78e46 0x48c09086c701f6)) (q (w 0x1dcc0d0865b054e 0x6dc32d40fb8062 0x40406485790342 0xc43b980fb02a6) (w 0xc0413c8c02839f 0x40402a804f039e 0xa9c07d815302aa 0x25e436340fb8062))) (q (q (w 0x2a9c16086191896 0x1a7436587a8839f 0x15e40e78723016a 0x1a740ad865b003a) (w 0x2d6018816901f6 0x154c04784b10c29 0x5c413081c70396 0x3ee1b48730811f)) (q (w 0x71c0e58bd5011d 0x81c0cc819701f6 0x125c1388003040a 0x90c0508d31002a) (w 0x1ffc111824f0492 0x30c4d985e906de 0x4b403b814d015e 0x5d4506408f809a)))) (q (q (q (w 0x14b412f8003092a 0x29dc41e8e610d7a 0x2d400f808f054e 0x28419b408f954e) (w 0x125c208843b08fa 0x2861ed8003092a 0x1dd4553817d1cc2 0x3b435e852d01da)) (q (w 0x7c047815302aa 0x105a047caa7016a 0x20c42748c630876 0x152413740af86a2) (w 0x1f6c05781fb05a2 0x14b405081530c32 0x54c0aa86bd0b72 0x7f405c86c502fa))) (q (q (w 0x1b12050caa70c32 0x45c30c80af827a 0x23c55380a11cb6 0xa047c0b5003e) (w 0x34c40bb849507b6 0x1b5c48c83cb0782 0x25e409580510ffe 0x7c047801319d2)) (q (w 0x56c348408f816a 0x56c34b40a18c9a 0x2e6090852d0caa 0x1254063843b0bd1) (w 0x4f62f480c681f7 0x171c1ed800301f5 0x48408180a10172 0x23c0188169003e))))) (q (q (q (q (w 0x384c07d40b9816a 0x56c05a801f0006 0x3ee0188169011e 0x56c07d8e1107b5) (w 0x23c0188169003e 0x2841af869a81f7 0x10cc21d82f70bd2 0x12544ca849703ae)) (q (w 0x4c01881690006 0x2d404780b901f6 0x19c05040fb803e 0x2a2a033c01f0b1e) (w 0x94a0a6c43304a2 0x53424a8499075a 0xc40b480fb00ce 0x13c05a8013011e))) (q (q (w 0x19e66080b902aa 0x2e6331815b0d49 0x13404580370739 0xde033808f03fa) (w 0x136329815b0d29 0xda423e825b04ed 0xd3c742843b141a 0x1dd41a4834706a2)) (q (w 0xfea033c0b5054e 0x5c621d80fb8bd2 0x11bc001817f05e5 0x19c0b884950932) (w 0x2d400f8cc1006e 0x16240b94037811e 0x2e40818521003e 0x7f42cb81d30602)))) (q (q (q (w 0xc40b4808f006e 0x5ce268840082e3 0x162400981d70006 0x22c0aa4197803e) (w 0x12140454199873a 0x56c72d41c783fa 0x71c0ab80ef0032 0xc30c81fd0332)) (q (w 0x664091804d03ae 0xc40b48171032e 0x2d401b808f03fa 0x1aa40ad866682e3) (w 0x1bac16e83ce832f 0x10ec24a80db0932 0xc40b48405032e 0x5c60b880b5011e))) (q (q (w 0x22c02a8adf001d 0x48c18082c90666 0x23c0fe817116d2 0x28342f64037806e) (w 0xdf2047c34f080a 0x39c4c6823d010a 0x5c60098017001a 0x146429481d10eb9)) (q (w 0x3640b8804d00ce 0x7c1a1874d10e2 0x15e4240803102d2 0xe245fe404d806e) (w 0x18ac35e81850302 0x5dc2f481f70c72 0x214406482a70876 0x18e405280c680cf)))))) (q (q (q (q (q (w 0x11bc0bf84d10b1e 0x19c24a84990006 0xbca033c2a70192 0x5c620283a705ba) (w 0x8fc05c807b075d 0xc0b8819706de 0x7c02680670142 0x5a401b85790902)) (q (w 0x125423084990062 0x2d1c1d74171816a 0x70405c80030206 0x65c24080a1092e) (w 0x5a400f80670876 0x15e402681710062 0xf72018c0b5006e 0x17a424080678ffe))) (q (q (w 0xdc2bc801f0876 0x5c40bb8031077e 0xdf2018c0b5009a 0x21407e88df03d2) (w 0x2a9c4c68cc3047a 0x15e4240804d0062 0x31a018c0b5006e 0x34c406340378f0e)) (q (w 0x94c1d68002809b 0x2d621e83d08143 0xabc08581bb065d 0x5a60ba801e8207) (w 0x545b782af0c49 0x77c0964171816e 0x65e553808d022e 0x17a43118c8d0139)))) (q (q (q (w 0x2fe42dc80c70b26 0x14c0b8817d0302 0x33044388aa71052 0x3a407a8579104e) (w 0x60c1ad83fa8333 0x14c66081991b66 0x209c55388711052 0x66607480f50af2)) (q (w 0x2242bc8cc1006d 0x209c01684430bd2 0xccc09b88f68383 0x71c6cb80c6838f) (w 0x2fe404181070b72 0x14c0b881810d8e 0x66405a8829104e 0xc40e080e910e2))) (q (q (w 0x2a6c19a41cb803e 0x133c266808b0462 0x110c1fe847d01e2 0x304247883f083e) (w 0x60c30c8cdf05b6 0x7c0cc81c10396 0x21c4414882700a6 0x2cc2060c03101d2)) (q (w 0x43c085844115a2 0x209c4c283330506 0xc4154818901d2 0x40a060c0c101e3) (w 0x186466f80b70622 0x14c07481870302 0x27205bc829104e 0x208c3118e63057e))))) (q (q (q (q (w 0x21b42bc84691246 0x20a431983110902 0x4dc479410385d2 0x21c405b8103038e) (w 0x88c413805300ee 0xccc19b81ef02e2 0x13205bc82901d2 0x15e404583c904ca)) (q (w 0x348c0868c4a8207 0xcb40fa8103033e 0x45c413805305d2 0x5430c84d10b1e) (w 0x30407880b7055e 0x21c44558419003e 0x20a4061819301d2 0x22a081c03119be))) (q (q (w 0x40c19a8ccb0462 0x20a44138053002a 0x30407880b7055e 0x2ba081c031003e) (w 0x3da057c633022e 0x21c407e819304fe 0x372c04140f781d2 0x106421083690a72)) (q (w 0x1b1c231845b07aa 0xcd405786c501ee 0xacc31a84d1022e 0x7c06080f1016e) (w 0x20a441380530206 0x1b1a041c03101d2 0x1af2057c19311fe 0x3d41a985790a5a)))) (q (q (q (w 0x12541aa83f30d8e 0x2bc27583ed059e 0x15c402980e90d8a 0x40c31a808305d2) (w 0x209c02980b70566 0x3042c780311052 0x502041c0f1003e 0x121441340af887a)) (q (w 0xc601880c10106 0xf544bb811b08b5 0x8a464087a88107 0x20c391865b0e7a) (w 0x54c08b80771582 0x3bc02d8bff0af2 0xc4040876910b2 0x2564296813c8107))) (q (q (w 0x7c018805b0af2 0x2de221802c80b7 0x2bc3b4885900b5 0x840408bff0062) (w 0x16e0778153016e 0x16c089843d0105 0x107a010c02101de 0xa2a02dc41d09d6)) (q (w 0x5b43d340838446 0x31a057c7410cbe 0x840ab40b7817a 0x35405c402181de) (w 0x48c1d181d71392 0x55c0a98a070006 0x340048031154e 0x205205cc02101de))))))) (q (q (q (q (q (q (w 0x1982060c7d500ee 0x59c32686550d86 0x75c2bc87d50182 0xc03b80890746) (w 0xc45538157140e 0x2e401080ef001a 0x2266c483cc8043 0x37c327815b0d25)) (q (w 0x862e480208173 0x4fa060c4d107b9 0x107c1b083b10722 0x15e403b817b0a5a) (w 0x254074876901ea 0xc44ef812d0186 0xc404a80e902ae 0xbac08b89da81e3))) (q (q (w 0x1bc078873d0d3a 0x3a43b480f50af2 0x3a40a98031012a 0x55a037c031012a) (w 0x3a43b4806f00fe 0x684037c031012a 0x3a411d87ba81e3 0xf9409d40f78062)) (q (w 0x10dc2bc858f14da 0x7c01080f50a76 0x8ec06e410381ee 0x1bc01881030217) (w 0x3c60378ce901e2 0x29c05481bb0089 0x29e09084aa808b 0x11cc4c783990089)))) (q (q (q (w 0x3dc03f8061014e 0x42a030c02101d2 0x1a9a053c06f0062 0x73431d40f7823e) (w 0xc435b82ed0596 0x3dc07a85790042 0x3dc41d89d900da 0x2c7c01089d900da)) (q (w 0xbb4572863a80db 0xa9c35b883b04c2 0x3d42bc806d0006 0x7c0108031014e) (w 0x1bc078806113b2 0x5441b680b680db 0x15e429688710422 0x1adc35e823b01ea))) (q (q (w 0x7c0108031054e 0x1bc078806113b2 0x18603781a100da 0xc401082a703e1) (w 0xc450380e91c02 0x1252030c06f00c2 0x2f1a036c1770142 0x194c438819302ce)) (q (w 0x10141a380130e6a 0x542037c0210062 0x3a40c9881907ea 0x29e05c83a28143) (w 0x1254018806d0142 0x532050c06f02ee 0x1a621e812100d2 0x8b403485750d6d))))) (q (q (q (q (w 0x11c4153849b087a 0x8b2034c0210062 0x3c6018843d0172 0x1262053c031014d) (w 0x1a414040f181e2 0x502034c06f01e2 0x10f44148827013e 0x6040b382871726)) (q (w 0xc435b8019030a 0x27e153806f0042 0x3c641481d709e9 0x13c07884710141) (w 0x1a404f812117d6 0x30c0c9406980de 0x209c0a98053025a 0x18403480a701d2))) (q (q (w 0x1040c282b880d3 0xfe459783e5021e 0x84018821b14da 0x3a421e88d51066) (w 0x15e2020c43d0932 0x14b4052809f96ba 0x125a050c6bd01ce 0x1ec3a440f78006)) (q (w 0x1aa203dc7170d26 0x17c03d815d1046 0x5c24b846104a2 0xda203dc43b0062) (w 0x3dc03d86350142 0xe8c01084990876 0x13c41c1407b8082 0x5746b682b50c76)))) (q (q (q (w 0x60c0c0862b003e 0x8401886b7030a 0x2ff207bc8cd0796 0x604315822b1902) (w 0x1adc41d81850306 0x1dc042857906d6 0x84018821b01ee 0x3de1d18e850796)) (q (w 0x26a4236851f02d1 0xf1c07b8433141a 0x10403d83cb0782 0x16203dc06900c2) (w 0x7c0188323019a 0x4c1e08177078e 0x1a8c11583b480b3 0x8340ae88430d4a))) (q (q (w 0x33a41d183cb003e 0x1ec02c85790062 0x15e4698806100d2 0x1a41e5807b00b2) (w 0x1aec536405980c2 0xf0410d817700b2 0x1a403d801300c2 0x5dc032804480b3)) (q (w 0x843fd84990872 0x1ec02c807f0026 0x5ba022c06100d2 0x45c08e405981ca) (w 0x196120857880c3 0x3c2022c7870089 0x17a42c78b4b0006 0x29c0aa804f0026)))))) (q (q (q (q (q (w 0x54c00f897901d2 0x34c401b80450256 0x13e02284810af2 0x60c0b3882717e5) (w 0x6404581850302 0x186435b848100de 0x1a60108031008a 0x1adc02080fd1391)) (q (w 0x8401880450c32 0x1ee0ba808e80df 0x8430c884d00de 0x16e45dc406f808a) (w 0x1044e48bdf00de 0x34c402786b700d2 0x15e430c80210062 0x18d2020c0450902))) (q (q (w 0x2c45a5800306d2 0x1af4034852d0796 0x12042bc86190042 0xa02027c041008a) (w 0x29c034c1f700da 0x4ac4bc815301d2 0x114020804f0026 0x73c73781528083)) (q (w 0xc404a876901d2 0x8602080450042 0x281c0d0816b01b9 0x10401088590392) (w 0x188a010c031008a 0x18ac2c9858f051e 0x6d42dc8b03018e 0x213430c80210d8a)))) (q (q (q (w 0x186404680a10d7a 0x73c6748bdf01de 0x10bc0da88008063 0x338401781d50c6a) (w 0x20ec426808d0042 0x2e4c0748aa7054e 0xa9c0cb402f99d2 0x2a9c15386bd19d2)) (q (w 0x1af2017c02f19d2 0x33a40178153032e 0xa42017caa7054e 0x8ac41b40418536) (w 0x213401082ef0c56 0x2842bc80c71076 0x33a4730802f01ba 0x862022caa7054e))) (q (q (w 0x28dc06c82910446 0x1c424981570536 0x374022819f010a 0x213441d80e7005e) (w 0x2a9c15381a119d2 0x31a018c0310042 0x15c38040459b42 0x38c5a2404f8e3a)) (q (w 0x47c31d406d82a6 0x1b663a806d0242 0x264c25081650d46 0x1f22037c4870e86) (w 0x994046c77b06f2 0xc245b88bfc811f 0x2ff2050c06f060e 0x2844fa806b16ea))))) (q (q (q (q (w 0x93c046406b80de 0x843c28787065e 0x422053c06f0142 0x14c31d40cd8406) (w 0x3341a580a900ea 0x1d840a1814b08c2 0xacc3e6842300d6 0x2ff41218021007e)) (q (w 0x2844fa80a70552 0x23c056407580de 0x90c03a80d1020a 0x1d8405382a917fa) (w 0x27d401087850f0e 0x1d6035806f0142 0x1ac03a80cb0861 0x1e14063406b8142))) (q (q (w 0x1a0c0108787004a 0x21c063406b80d6 0x1e143c3806b00eb 0x1e1c046406b8042) (w 0x1444c380210f0a 0x1bc03f815502ae 0x57c34181630cc2 0xd12028c06b0d46)) (q (w 0x38c07a85791982 0xfc63a80510c76 0x1a0c010870f0f0e 0x1a8c0b1866102be) (w 0x33042bc405180d6 0x25c071812c80d7 0x338411e80f504f6 0x18ea035c51900d6)))) (q (q (q (w 0x1be63a88670bce 0x1ae036806b006d 0x1e1442f893d0139 0x1084035807105de) (w 0x1bc395870f00a2 0x1b435184651002 0x2002035c0510f3a 0x1dea036c0511aea)) (q (w 0xa145fe406f8b6e 0x23619985af127a 0x14e02980c30c75 0x2c3419981ef0119) (w 0xb4029408d8566 0x1e344138a6d1052 0x108404687cd0846 0x1ac330805100de))) (q (q (w 0x151c0f6802a805b 0xc14113830f095a 0x8fc6238c790442 0x1dea015c7cd0a62) (w 0x1f243ce80511bca 0x301c341842f0056 0x121c0368421005a 0xbbc147872a8057)) (q (w 0xb618d870f0b1e 0x1f241db8d7505c5 0xb63bd8051005a 0x3e07c8121001d) (w 0x15e4660802d018d 0x9b2015c7870056 0x8d42bc402d849a 0x1ae1eb804a80a7))))))))) (q (q (q (q (q (q (q (q (w 0xa42036c53d0e81 0x794025406f832a 0x1dcc0978794811b 0x25e23d864a811f) (w 0xfa050ca57018d 0x118c2cc40a7868a 0x21f438a82ed10fe 0x669880008153)) (q (w 0x1d12056c5330af1 0x30e38b87430aee 0x15e2065c5310af1 0xeac3d140cd98f2) (w 0xab42d640d18f8e 0xb0c39040dd83c6 0x39e13980c681cb 0x1062078c84f018d))) (q (q (w 0x1ebc0ce81910986 0x16c40d88a2481eb 0x3e6120829881ef 0x1ac2081c01d0af1) (w 0x1ecc3e6410583d2 0x42e26e87808213 0x22ea053c021014d 0x1ea2086c57300a2)) (q (w 0x43e1dd805180a2 0xdba089c02b0f51 0x1840a9411b847e 0xa4c14a80d90666) (w 0x2d3a030c261193e 0xee4161411d810a 0x48611f82d4823f 0xd8a096c1e70ee1)))) (q (q (q (w 0x138c6c182bf0556 0x163c1ee41379912 0x394109413b89a2 0xea4041854c81cb) (w 0x1f8426d80e50766 0x141447085790af6 0xe4427384fd038a 0x163c26881130e42)) (q (w 0x2c5c394871d1c72 0x238408283348107 0x15e40ca823f0a62 0x44c04183e900c2) (w 0xc2a030c58f09a2 0x2d1c4064083847e 0xa9411f831f0d2e 0x6fc12b85250ae6))) (q (q (w 0x44c030852f026e 0x17a403340618276 0x3a40e081c681cb 0x18a082c2b31052) (w 0x1af423d86550486 0x123c4f88c3b013a 0x13c03884ad127a 0x2f438e877d0ee2)) (q (w 0x412027c595000a 0x62031c443127a 0x266402b8e0713e2 0x662ca8005017a) (w 0x642bc807103f1 0x15c4cc400f801e 0x344405e800f1966 0x165400282a7005e))))) (q (q (q (q (w 0x1e7c08f8662801f 0x140178063001e 0x1834352400f8b2a 0x373439680198f3e) (w 0x394033804f001e 0x12007c11300c2 0x196c09c89330342 0x743b98579036e)) (q (w 0x44045400f801e 0x209c5ba81c10266 0x37fc017845504d2 0x20a46fc8826803b) (w 0xbc0d78454805f 0x30e44008421091e 0x1494096401d803a 0x17a400e8005018e))) (q (q (w 0x1610987ff0226 0x7628c81371c71 0x2dc017c52f026d 0x3c3ff8005003a) (w 0xb0c382400580c2 0x1c446f28704801f 0x11200ec7010e0e 0xd2022c005116e)) (q (w 0x1834347404f8b36 0x1be4404804f809e 0x1c1423181130e02 0x13c52b40618e0e) (w 0x1c142318061005e 0x1c04089801d008a 0x1600286f90e0e 0x7622780430929)))) (q (q (q (w 0x1262017c23d0af1 0xf42021c0db079e 0x14c404140458876 0x1ffc05e82d2809f) (w 0x18e0fe808a80c3 0x772041c23f0af1 0x2142bc408b83fa 0x2760fe8534810b)) (q (w 0x15e205bc1fd04a9 0x7f45dd40bd976e 0x3965ff857881b7 0x15e2082ca9f0af1) (w 0x7f44e2411f98c2 0x4ce0fe89e0825b 0x15e209bc1fd0949 0xc642bc41398ece))) (q (q (w 0x4f649885788277 0x15e209fc1fd0355 0x2c742bc407180e2 0x32606485788283) (w 0x33a0a1c1fd0a25 0xcc2bc40cf83fa 0x26e04d85788067 0x15e20a5c20b0af1)) (q (w 0x12042bc414d83b6 0x4d609a857882a3 0x15e20adcbb10af1 0x7f4086411b8236) (w 0x47608e8578821b 0x15e207cc0f90af1 0x13c2bc41218242 0x3400980f2809f)))))) (q (q (q (q (q (w 0xfe010803e81e7 0xfea0aecc97080d 0x1401f85951c72 0x261409e828c82cb) (w 0x26c0178085023a 0x1e1c0818075015a 0x594002803f0b2a 0x1d62908344805f)) (q (w 0x43401f859507f5 0x29ca017c005005e 0x11945ca409b8042 0xbc00f80048207) (w 0xbe1a2804a800b 0x75a08ec2b31971 0x25840c1413d8006 0x20c52981390166))) (q (q (w 0xb642978121009e 0x37fc08d4083800a 0x1ffc1ed404f809e 0x2cc022802e8167) (w 0x1408dc0fb0ffe 0x112426482be8243 0xaec163416589c6 0x286c272816502d3)) (q (w 0x5be1a2875082cb 0x13a0b8ca030241 0x38e450d8cc10106 0x182027c1710242) (w 0x140b8804f02ca 0x20e0d28760809f 0x1c12027c121009e 0x1a3c37c82f511a6)))) (q (q (q (w 0x4863878711007a 0x1a3c37c82630e1d 0x140278165807a 0x337c09a80bc800b) (w 0xc840a080e51aaa 0xc432f404f82d6 0x3cc04f8330817b 0x337c3b4404f809e)) (q (w 0x3940a086c7013f 0x58432a40f38eae 0xc4327416b8d2e 0x20a4072883c82e3) (w 0x5d64ea869a81cb 0xd620bbc4630629 0x1a020c0cc910b1e 0x27c50341898536))) (q (q (w 0x1d0a042c085026a 0x47a04fc7450a36 0x32440268181060a 0x26b4390404d8b1e) (w 0x8bc14d832a823f 0xc4072864d0ce2 0x1c5c391811f00be 0x12c395872d000a)) (q (w 0x12c02282090b2a 0x13410485951b5a 0x3962108e5280bf 0x1cb43918ab30e39) (w 0x1654022804a823f 0x1ffc6668731074a 0x1c5c026805f023e 0x82202fc72d000a))))) (q (q (q (q (w 0x56a08fc03f0b2a 0x17a037c0d900de 0x280c053405f823e 0x55c0378154823f) (w 0x30a037c005010a 0x21602f8071000a 0x30e010884b018d 0x1404f87ff010a)) (q (w 0x381c0b880c4810b 0x31c42587371596 0x1d0c3a287ff00be 0x214002873d013e) (w 0x1ffc002809f0186 0x17c0388066810b 0x19c69883fa80cf 0x214694805e80e3))) (q (q (w 0xc400c409f80ce 0x31c2ca804b0efa 0x27c3e483b51282 0x34c404287ff00be) (w 0x1ffc08f401980ce 0xf4402540198032 0x134038859500ae 0x1a8a00cc01900be)) (q (w 0x1952026c66102c2 0x1a8202bc65f1112 0x15c0b086971112 0x29c00c4057807e) (w 0x12200cca030ffe 0xa7448789290282 0x19422c404980de 0x5d202fc0cb0796)))) (q (q (q (w 0x14024405780ae 0x6402380610a5e 0x1419c8716808f 0xca024c7ff0032) (w 0x12c391830f01ca 0x1841fd859505de 0xce059801901f6 0x1da4064804f01e5)) (q (w 0x2cc01980f912f6 0x64030852f000a 0xada019c04901f6 0x122c0dc829f14da) (w 0x3941878d47144e 0x1654177804b0e46 0x4b414b800507f6 0x3ec03080190066))) (q (q (w 0x1934123829880cb 0x1c8c547816d01ba 0xa5c02484e3000a 0x18400c8033025a) (w 0xed2033c06501f6 0x2ca428288770446 0x1274032805100ce 0x1ffc00c8033025a)) (q (w 0x46c02480fb00c2 0x21c0a086728067 0x11c39a873d004a 0x12f40194025821a) (w 0x95c0194047800a 0x12468582a48093 0x94023c033008e 0x9600280330032))))))) (q (q (q (q (q (q (w 0x126026852502d5 0x19633081670d05 0x149432a81670ced 0x12f4024827f00ca) (w 0x20c002801900be 0x33040238033004a 0x5dc40640258066 0x1425e89cd04ae)) (q (w 0x6403080250066 0x5ec064804e808f 0x14429284bd139a 0x1842978005008e) (w 0x1e72023c0330032 0x4343a1872b02ee 0x1402385271172 0x18400c80250066))) (q (q (w 0x11e0c784968067 0x139429b882f02d1 0xddc0bf80468093 0x9441780330092) (w 0x6600c853700c2 0x1c1c38781490e09 0x1437d86f90e22 0x6409040258032)) (q (w 0x2a43824025804a 0x1dc408584668067 0x3447168630808f 0x11e0d9804706ca) (w 0x12636283ab0d79 0x13e06f80b90ce5 0x892028c00300b9 0x6445b405f86f6)))) (q (q (q (w 0x1be401983fb00c3 0x592019c019000a 0x6400f80330032 0xc41ba864a8067) (w 0x31c0bb846314ae 0x1bec01980250ffe 0x1c0400f86f9000a 0x64382870700c2)) (q (w 0x119408c86e4800b 0x1c1c002868f0e0a 0x1600c87010df2 0x1a3c37c87ff0701) (w 0x1c14387839105c2 0xcc00280190e02 0x1600c86ff004a 0xbf400240198582))) (q (q (w 0xce1448004804b 0x12030c12b0009 0x4a400240658246 0x1be180800480cf) (w 0x12038c2e70009 0x7ec002408385be 0x27e17f8004810b 0x12053c1d90009)) (q (w 0x21b400240a990ce 0x2e64ee80048167 0x12061cb6d0009 0xa3c00240c596d2) (w 0x32e1f080048193 0x1200cc0191895 0x28bc00240dd985a 0x396601800481bf))))) (q (q (q (q (w 0x12079c6190009 0x396c00240f99b66 0x42e72e800481f7 0x1208cc8590009) (w 0x4cc002411b858a 0x48609b8004823f 0x12091c8d90009 0x4ec00240ab8156)) (q (w 0x4ae27480048253 0x12099c1470009 0x70c00241358346 0x4ee32b8004826f) (w 0x12092c1250009 0xe4002414182a2 0x34e06980048073 0x1a3a002c1cf0009))) (q (q (w 0x1f1a0a3c71507a6 0x2e3400741499146 0x54604280cc801f 0x3ec05983df0d79) (w 0x56e0338061022e 0x1e0c3b781030d31 0xe4c3b841038f1a 0x126024862282c3)) (q (w 0x5960a08a5705a5 0xee433d8c750cb1 0x5963c3816482cf 0xca20b4c02516e5) (w 0x1bec01e868f05f2 0x1c3c1c7871082d7 0xfdc0c5416d8e2a 0x10ec1d682fb00e6)))) (q (q (q (w 0xf9c1bf836680e7 0x1cc5468a1906aa 0x295c01b40738876 0x5d6097873a82e3) (w 0x5de012809f0519 0x4120a3c1470e0d 0xcf407a80df0176 0x7cc4968053074e)) (q (w 0x52c09180ad057e 0x5940668151052e 0x12c2c680c080a7 0x2b60b281290282) (w 0x15c41c380a91889 0x494025806b116e 0x14c0a681830282 0xe40c681870272))) (q (q (w 0x324056814102ca 0x16b201cc165015a 0x944cf4053887e 0x942a4808280d7) (w 0x2b61c2804a804b 0x18aa05dc1ff0071 0xa403140918122 0x16a060c15502a6)) (q (w 0x2742fd405b86e2 0x11ac4d740cd8072 0x1bec34787110e1e 0xc41e6858f0e0e) (w 0x22a07ac3d70096 0x47c095826f031a 0x5642b38100820b 0x1c12080c03900c6)))))) (q (q (q (q (q (w 0x1c1c388864b08f6 0x3d426880c70b1e 0x18ac6f286c681eb 0x1ea2091c6c50d7a) (w 0x3543a241259aee 0xe469880f481ab 0x3d408681a701eb 0x28c26040f58072)) (q (w 0x28e26886fb12da 0x224094c12d0071 0x1e9a044c0f5052e 0x3d63b98707024a) (w 0x6a092c52f01b5 0x4fc18e401b8112 0x2d8c08a40898a5e 0x19c02d41158096))) (q (q (w 0x10940b3405b81de 0x2004081839302c2 0x6a077c55b05c6 0x4aa00dc0391982) (w 0x1ac122410380aa 0x1af2095c427016e 0x1ab403f862b1606 0x4b6018800502aa)) (q (w 0x42095c0a70255 0x54c09d80df013e 0x63404f80e48273 0x2dc0358010813f) (w 0xf0c213812b013e 0x134409681310202 0x1ae00d80391982 0xec205bc24f1991)))) (q (q (q (w 0x1dcc32d8c8500fa 0xd8450d80b708aa 0xa5c03581250252 0x20a408980391982) (w 0x6f4029406b8036 0x4e4107893d0562 0x14e0aa813b00aa 0x3fc03f8bcd0521)) (q (w 0x54c0aa829501b2 0xe203fc24f066e 0x3966c480b782e6 0x1fa035c0f300d6) (w 0x12c2c682970112 0x15409c407f8072 0x2b2044c1551912 0x44c01c8cc100d6))) (q (q (w 0x2040aa406b8036 0x1ac00380c1015b 0x56c015406b8072 0x66035801b0032) (w 0x64035805b01c9 0x1ab466080ee8057 0x45c03280190056 0x44a00cc03900d6)) (q (w 0x3e400a402b8776 0x454060813b1b9e 0x54c010809b17ba 0x1ae0818104802b) (w 0x33c0bb8b3516dd 0x33e0a981550052 0x14c21180d10f01 0x339c07a8049126e))))) (q (q (q (q (w 0x38c03585f9019e 0x8401c8297002a 0xa406c803f0b1a 0x6400d815302aa) (w 0x1a6c0b18658802b 0x6e01f80870726 0x6c0af8c750cf5 0xe4c05987950d36)) (q (w 0xfc00a8065021a 0x1c200ac0390032 0xc4c06f401982f2 0x54c0c18179030a) (w 0x2f3c50c401b92f2 0x12621d83e7064a 0x1c143878c0f1005 0x10042c786fb0d1e))) (q (q (w 0xe403984bb0092 0xc32024c4d1002a 0xa54039c45312aa 0xf540d880a3010f) (w 0x2c145468a15077e 0x10ec024813f1166 0x6c01c8297002a 0xe466084d10786)) (q (w 0xe9407e86628037 0x3542c7829b08a6 0x6c062803d00d2 0xe42688015050e) (w 0x5ac49181888037 0x1ce40398b070452 0x6e00d86f08093 0x318c24a83cb024d)))) (q (q (q (w 0x11c49b84210932 0x163436b837301b6 0x3cc04640478096 0xe466084d10036) (w 0x1c06080388037 0x1ce2003c01b015a 0x1634200401b80e6 0x54c26880e90096)) (q (w 0x18ca003c0070072 0x3b45dc863b11a6 0x1bc12e80470122 0x47c04185f905d2) (w 0x25e407c8baf0116 0x55401480d90072 0x11e14b801502a6 0x85c148838b194d))) (q (q (w 0x5244fd87d080d3 0xa8408484030f46 0x10c49f80db00d2 0x134414b80d902da) (w 0x1bc36b81451982 0x27c012886b0022 0xa4031805300aa 0x3b403585f90746)) (q (w 0x5401c815502a6 0xe40238143008e 0x105462b8090804b 0x2dc403f84610c76) (w 0x5a411c897901f2 0xa4054811d09a2 0x20a400a815502a6 0x2a8c0084043804a)))))))) (q (q (q (q (q (q (w 0x15449b809f0842 0xa5c0b4806319ce 0x12c2c6806b0bf2 0x2a441480cf0086) (w 0x55406c8029004a 0x5600a803902a6 0x1c01f858d016d 0x16c0614007802a)) (q (w 0x16346c4858f0096 0x960ad863a802b 0x1c2688015018d 0x42a003c0391982) (w 0x3ec06e863b181e 0x5603380610166 0x9603380610049 0x10e33b829b0e01))) (q (q (w 0x31a023cb9b01a5 0x8454c4053835a 0x1d042c9817480b7 0x1c3a1805b0192) (w 0x16e39e86fb0e6e 0x1a633984c70e79 0x25e404d80090241 0xe404a8a0700ca)) (q (w 0x3240364009800e 0x1c00480691596 0x12c21284bf0e6e 0x16e339873d00b6) (w 0x25e41d98d390f15 0x37435b8a190722 0x2744f880030e76 0x17ec39b80390e8a)))) (q (q (q (w 0x10ec2478743010a 0x1bac02e4069800e 0x1a417080c904fa 0x1c04285fb0876) (w 0x1d0c1cd803880bb 0x16c02e884b00d3 0x35406e815480b7 0x16c43e806880bb)) (q (w 0x19f45cd870680b7 0x1ae0108bd280d3 0x3e010829b001d 0x1ac0078de50cf5) (w 0x1c06980210072 0x34c010803900d2 0x8455a805b000e 0xe402d800701a6))) (q (q (w 0x19bc0d68344801f 0x27e41a240698e5e 0x33e41a2406b8e0e 0x1a603580690e02) (w 0x1a46988d590125 0x12c01c8d310012 0x2f459c4009801e 0xa6c2318375061a)) (q (w 0xdc6de88a50b26 0x841ab400f8042 0xe5c02f83a080d3 0x1084214842d01ee) (w 0xa5415188010042 0xc434782f900d2 0x1c1423183750c96 0x3c35787090cde))))) (q (q (q (q (w 0x32401080391982 0x1e1c07880e7000e 0x1c06480391982 0x31c0d487ec801f) (w 0xe466080531982 0x12c01c8cc107de 0x32402d800f14ae 0x102018c009000e)) (q (w 0x19f43838ae701c2 0x3c0258a570062 0x16c00380390192 0x1c064400f8012) (w 0x202c01b40098012 0x10601c8cc10063 0xa1a004c00f0012 0x240038039008e))) (q (q (w 0x33043c3802f00b6 0x165401b400f8072 0xe4660800f007e 0x1c446078704801f) (w 0x3c387803d0d1e 0xb2007c00900b6 0xe7c2d2854d1656 0xe3403c849907b2)) (q (w 0x317c05883cb027a 0x1c04285fb0156 0x1c21d8050805b 0x10c03e8b06808f) (w 0x11c027804900e6 0x3c17080c9005a 0x2402d80070072 0x10e40480368013)))) (q (q (q (w 0x1c06480090081 0x9641494009801e 0x2b41ba865e801f 0x1de4350862308d6) (w 0x44053809e8083 0xe465989f10242 0x16d4003813501e6 0x1c042811b0d5a)) (q (w 0x48c55388108023 0x44030806705c6 0x21408d86ad0192 0x1f44784011800e) (w 0x14098865b008f 0x34c00887730f2a 0x1c06481130072 0x240898527005e))) (q (q (w 0x1962002c7870072 0x44a008c3b9025e 0x12601c80090736 0x1242c980890081) (w 0x27408d86410266 0x1c04280090bf6 0x1dc2020c039000a 0x28141ea801108b6)) (q (w 0x20040128421154e 0x251a008c11705c6 0x164c3118aa706ea 0x104030801104e6) (w 0x1ab409981130f0e 0x21408d80050c82 0x23a008c0070012 0x140898011109e)))))) (q (q (q (q (q (w 0x1e1c00280a10012 0xe400481130a4e 0xe40158008800b 0x163c380050bd2) (w 0x482008c0070089 0x54c0aa8bdd0052 0xba014c0070072 0x2142fd85190022)) (q (w 0xcfc2fd4011800e 0x442f48007010a 0xe409e809c8057 0x10600380850bf6) (w 0x8c136824918a1 0x2040458157026e 0x9436b8e1b01f2 0xe4064802900c2))) (q (q (w 0x2400380850236 0x1e1c01580048047 0x3245c682e2800b 0x1a3c383870508ca) (w 0xae00380850236 0x11607c8dcf16b1 0x32c02285690c95 0x1a3c383870508ca)) (q (w 0x11600380850236 0x190402283170e29 0x19bc38284650056 0x1c042811b0d1e) (w 0xae00280090e0e 0x125c32583b3008d 0xe438280030676 0x1c0438780c90e22)))) (q (q (q (w 0x11600280070056 0xa408b83df0e09 0x1a3c3878701008a 0x1c042811b000a) (w 0x10401540098012 0x14ac1f740298012 0x295c01c80050e1a 0xe2002c0090052)) (q (w 0x7c01f8595021e 0xfc2004c787000a 0x1e1c00480110046 0x8401f801f0b2a) (w 0x172002c039000a 0x11ec3278c750152 0x1439e87450e76 0x3ac00a81528013))) (q (q (w 0x4600280e90886 0x165406180ff02a9 0x140548c750176 0x165404b8bec802b) (w 0x12c03580150176 0x2469887870022 0x25e431540098072 0x461ae8c750216)) (q (w 0x2438880d3005d 0x1e1c00380391a62 0x34c43c382328013 0x2011c0390012) (w 0x17a443f8715171a 0x1c01c80d3074a 0x8c05f80090f0e 0xe40048d310f0e))))) (q (q (q (q (w 0x482000c0070192 0x43401b400992f2 0x401f801f0b2a 0x5f41f540018072) (w 0x1c04280610066 0x4600880048047 0x2200cc0330031 0x31d40038039004a)) (q (w 0xc0c0394009800a 0x4440138e8e804b 0x35c04c80870b62 0x134c02c86ad083a) (w 0x1407481190886 0x1c06580390012 0x316c0b880010c82 0x316c01880010072))) (q (q (w 0x1c2013c0010072 0x55406c8055001e 0x1940cd81530182 0x1da401f801f0b22) (w 0x40048027015e 0x600380850072 0x2a402e80d50fed 0x1400380b4801f)) (q (w 0x4600a8010804f 0x31c63185950079 0x12c3c38011179e 0x12645358003001e) (w 0x4042844f092a 0x1c01c8cc1000a 0x100401388088007 0xc00080390f0e)))) (q (q (w 0x1c04280cc8007 0xa5400d400f8006 0x9fc01c8cb9005a 0x460028007027a) (w 0x2ce444e84fb02d5 0x1314481822900fa 0x1ce40048073004a 0x9fc09e804b0022)) (w 0x1c01c8003001e 0x1c0050002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,15033974976),(1,13020692512),(2,1589400),(3,1589363),(4,1589393),(5,98967590600839),(7,16107716800),(12,75565021756249538951168114),(14,1121520015226642576),(15,442401),(16,1761313),(17,963876983288250502),(26,1008885487542648864),(27,966766),(28,1589294),(29,9150287701273154871328),(31,704545),(33,16644751470),(37,1753174),(38,702640713821069345),(43,69518990660569350508388385),(48,1269899),(49,648596970684858415),(50,1286299),(58,549501282785091631),(61,8302003214299754774583),(66,2056306),(82,1080944184179867759),(84,1253523),(85,132507191648370),(90,123709487784050),(92,16174817453),(99,8188248174),(100,16175128690),(131,54408008319310177917214753),(141,16778797213),(145,8855446041970726715424),(146,8892371099300029055023),(151,64878367432783),(152,131956428898385),(155,106115020177522),(157,16711688373),(160,1761326),(163,9150593952644214472736),(167,13087203431),(174,4543646032641115534457687912300570),(180,12953493657),(183,963877530829176887),(308,132504104542361),(310,9224335906142623694962),(319,1085491218274820249),(403,9224489053821406429298),(418,67077591982135),(686,1008856899434840090),(789,1080944184179867760),(800,1884387),(854,15033663581),(924,126458200064064),(963,123),(1043,14429659278),(1044,14429667481),(1165,463901001343385614),(1212,10335953035),(1314,15101239504),(1333,16779190503),(1458,119311374639250),(1544,4169446099150908809230),(1594,10268844167),(1612,1008905284121591904),(1632,909359),(1688,16107036719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2576960 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x31d401189790031 0x140548007010a 0x34c401b40118042 0x7c01f85950072) (w 0x113c5b28326802b 0x15c1d98499148a 0x29ac39c8641009a 0x214008800f04fe)) (q (w 0x1400080a9000e 0x25e2000c0030042 0x2a463a812300c2 0x1ab42ae4003800a) (w 0x4c400380850236 0x40018829022e 0x165401a400f800a 0xe46988787018e))) (q (q (w 0x1c042811b0d5a 0x4007804b0006 0x2c0314003802a 0x209c2fd80610156) (w 0x1c04280391052 0x400280b904d2 0x21409d826c8017 0x4da007c001000e)) (q (w 0x326403e891b038a 0xec32d87a70ee6 0xe4042811b028e 0x3c00380c90096) (w 0x9a405c80090016 0x2e00080050006 0x3e00081690009 0x2c00781071931)))) (q (q (q (w 0xc13480b90012 0x1400380850236 0x2d402140038002 0xc004801d000e) (w 0xe46608001000a 0x2001c3490003 0xd0c0004005801a 0x260098000800f)) (q (w 0x1d82005c0170001 0x1d42006c0011822 0x3e000878700f6 0x18ac3c380a500ea) (w 0x1d5c00480050016 0x1d543a6862b001a 0x2400080050016 0x572006c0010dfe))) (q (q (w 0x1e1c0aa811700ca 0x1d543a687610722 0x14004800d00ee 0x3a006c0010016) (w 0x1e1c052800d068a 0x1bfc004800b000a 0x5bc37f400d8002 0x2943c3800d0282)) (q (w 0x2c00480050002 0x2e0a780008013 0x3600085950dfd 0x1d343b0812f0ea9) (w 0x4943ae400f8002 0xc00280090016 0xe0078001000e 0x5043a8800d001d))))) (w 0x10006 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h62 h79 h80 h91 h95 h103 h109 h111 h117 h123 h126 h128 h184
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2576960 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1141,(R u98 Z2160 98),(R u63 (R u62 Z3267 62) 63)⟩,⟨(R u79 Z331 79),(R u82 Z1329 82),(R u63 Z2394 63),Z3934⟩,⟨Z600,Z1529,(R Z2724 u181 181),(R (R Z4038 u91 91) u103 103)⟩,⟨(R u82 Z901 82),(R u98 Z1836 98),(R Z3017 u126 126),(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1181 u95 95),Z2223,Z3525⟩,⟨Z389,Z1404,Z2511,Z3955⟩,⟨(R u79 Z646 79),Z1606,(R u63 Z2815 63),(R Z4055 u109 109)⟩,⟨Z950,(R u98 Z1949 98),(R Z3094 u188 188),(R Z4130 u109 109)⟩⟩,⟨⟨Z184,Z1218,Z2258,Z3868⟩,⟨(R u65 Z449 65),Z1447,(R Z2616 u179 179),Z3996⟩,⟨Z717,(R u34 (R u1 Z1669 1) 34),Z2897,Z4073⟩,⟨(R u82 Z1011 82),Z2052,(R u63 Z3137 63),(R Z4153 u117 117)⟩⟩,⟨⟨Z275,Z1248,Z2329,(R Z3913 u117 117)⟩,⟨Z522,(R Z1495 u95 95),Z2665,Z4021⟩,⟨Z791,Z1746,Z2955,(R Z4094 u117 117)⟩,⟨(R Z1075 u117 117),Z2088,(R u63 Z3236 63),(R Z1075 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1155 u151 151),(R Z2193 u171 171),(R u63 Z3271 63)⟩,⟨(R u79 Z343 79),Z1350,(R Z2456 u176 176),Z3938⟩,⟨Z611,Z1540,(R u62 Z2761 62),(R Z4042 u91 91)⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),(R u63 Z3025 63),Z4117⟩⟩,⟨⟨(R u65 Z125 65),Z1190,Z2236,Z3637⟩,⟨(R Z403 u80 80),Z1432,(R Z2539 u117 117),Z3959⟩,⟨(R u79 Z656 79),(R Z1630 u160 160),(R u63 Z2823 63),Z4059⟩,⟨(R Z967 u91 91),Z1965,Z3117,(R Z4136 u117 117)⟩⟩,⟨⟨Z194,Z1225,Z2265,Z3900⟩,⟨Z472,(R Z1470 u157 157),Z2623,Z4004⟩,⟨(R Z721 u80 80),(R u98 (R u65 Z1695 65) 98),(R Z2909 u128 128),Z4077⟩,⟨Z1027,Z2056,(R u127 Z3163 127),(R Z4158 u117 117)⟩⟩,⟨⟨Z282,Z1280,(R u62 Z2339 62),Z3918⟩,⟨(R u79 Z545 79),Z1500,Z2681,Z4025⟩,⟨Z795,Z1766,(R Z2961 u123 123),Z4098⟩,⟨(R u82 Z1107 82),(R Z2111 u109 109),(R u63 Z3240 63),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1161,Z2200,Z3317⟩,⟨Z362,(R Z1366 u155 155),Z2472,Z3945⟩,⟨Z615,(R Z1551 u126 126),Z2795,(R Z4046 u91 91)⟩,⟨(R u82 Z914 82),Z1866,(R u63 Z3035 63),Z4121⟩⟩,⟨⟨(R u65 Z129 65),Z1210,Z2243,Z3703⟩,⟨(R u1 Z417 1),Z1438,(R u34 (R u18 Z2561 18) 34),(R Z3984 u91 91)⟩,⟨(R Z692 u142 142),(R (R Z1654 u95 95) u128 128),(R u127 Z2841 127),Z4063⟩,⟨(R u18 Z985 18),(R Z1984 u167 167),(R (R Z3122 u123 123) u128 128),Z4142⟩⟩,⟨⟨(R u65 Z225 65),Z1229,Z2269,Z3904⟩,⟨Z498,Z1480,(R Z2641 u123 123),Z4009⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1732 98),(R Z2933 u185 185),Z4082⟩,⟨Z1043,(R Z2061 u103 103),(R (R u62 Z3199 62) u190 190),Z4163⟩⟩,⟨⟨Z293,Z1288,Z2370,Z3924⟩,⟨(R Z562 u91 91),Z1508,Z2696,(R Z4029 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1792,(R u62 Z2966 62),(R (R Z4104 u103 103) u109 109)⟩,⟨(R u82 Z1114 82),(R u34 Z2131 34),(R u63 Z3244 63),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1176 u95 95),(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z382,Z1398,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3950⟩,⟨Z628,(R u63 Z1562 63),Z2806,Z4051⟩,⟨Z934,(R u98 Z1942 98),Z3075,(R Z4126 u109 109)⟩⟩,⟨⟨Z158,Z1214,Z2254,Z3774⟩,⟨(R u65 Z440 65),(R Z1442 u91 91),(R u98 (R u82 Z2587 82) 98),Z3992⟩,⟨Z704,(R (R Z1658 u80 80) u128 128),Z2862,Z4068⟩,⟨(R u82 Z1007 82),Z2020,(R u63 (R u62 Z3127 62) 63),Z4146⟩⟩,⟨⟨(R u65 Z237 65),Z1235,(R Z2297 u173 173),(R Z3908 u109 109)⟩,⟨Z512,Z1491,(R Z2646 u123 123),(R Z4017 u91 91)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1739 98),Z2944,Z4090⟩,⟨Z1057,Z2070,(R u63 Z3232 63),Z1057⟩⟩,⟨⟨Z304,(R u82 Z1322 82),(R (R Z2380 u109 109) u126 126),Z3929⟩,⟨(R Z590 u140 140),(R u62 Z1516 62),Z2710,(R Z4034 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1824 u164 164),Z2994,(R Z4108 u103 103)⟩,⟨(R u82 Z1121 82),(R u98 Z2152 98),(R u127 Z3254 127),(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z1151 u151 151),(R u98 Z2161 98),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z332,(R u82 Z1331 82),(R u63 Z2396 63),(R Z3935 u117 117)⟩,⟨Z601,Z1532,(R Z2726 u181 181),(R Z4039 u91 91)⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),(R u63 Z3019 63),(R Z4114 u109 109)⟩⟩,⟨⟨(R u65 Z116 65),Z1182,Z2229,Z3613⟩,⟨Z395,Z1406,Z2512,(R Z3956 u117 117)⟩,⟨(R u79 Z647 79),(R Z1627 u160 160),(R u63 Z2817 63),Z4056⟩,⟨Z953,Z1955,(R Z3096 u188 188),(R Z4131 u109 109)⟩⟩,⟨⟨(R Z190 u66 66),Z1222,Z2259,Z3895⟩,⟨(R u65 Z450 65),Z1455,(R Z2619 u179 179),(R Z3997 u109 109)⟩,⟨(R Z718 u80 80),(R u98 (R u65 Z1689 65) 98),Z2904,(R Z4074 u117 117)⟩,⟨(R u82 Z1012 82),Z2053,(R u63 Z3138 63),Z4154⟩⟩,⟨⟨Z276,Z1251,(R u62 Z2332 62),Z3914⟩,⟨(R u79 Z539 79),(R Z1496 u95 95),Z2678,(R Z4022 u103 103)⟩,⟨Z792,Z1751,Z2958,Z4095⟩,⟨Z1076,Z2093,(R u63 Z3237 63),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1156,(R Z2195 u171 171),(R u63 Z3272 63)⟩,⟨(R Z349 u103 103),Z1356,(R Z2458 u176 176),Z3942⟩,⟨(R Z612 u80 80),(R Z1548 u126 126),(R u62 Z2762 62),(R Z4043 u91 91)⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),(R u63 Z3029 63),Z4118⟩⟩,⟨⟨(R u65 Z126 65),Z1191,Z2239,Z3639⟩,⟨(R Z404 u80 80),Z1433,(R u34 (R u18 Z2551 18) 34),Z3981⟩,⟨(R u79 Z658 79),(R Z1631 u160 160),(R u63 Z2824 63),(R Z4060 u117 117)⟩,⟨(R Z969 u91 91),(R Z1979 u167 167),(R (R Z3118 u123 123) u128 128),Z4137⟩⟩,⟨⟨(R u1 Z207 1),Z1226,Z2266,(R Z3901 u91 91)⟩,⟨Z486,(R Z1471 u157 157),Z2630,Z4006⟩,⟨(R Z723 u80 80),(R u34 (R Z1729 u2 2) 34),(R Z2910 u128 128),(R Z4079 u103 103)⟩,⟨Z1037,Z2057,(R (R (R Z3175 u109 109) u117 117) u126 126),(R Z4159 u117 117)⟩⟩,⟨⟨Z287,(R Z1282 u91 91),(R u62 Z2345 62),Z3921⟩,⟨Z547,Z1503,Z2682,Z4026⟩,⟨Z796,Z1770,(R Z2962 u123 123),Z4099⟩,⟨(R u82 Z1108 82),(R Z2112 u109 109),(R u63 Z3241 63),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1165,Z2205,Z3318⟩,⟨(R Z377 u136 136),(R Z1367 u155 155),(R (R Z2482 u111 111) u128 128),Z3946⟩,⟨(R Z616 u80 80),(R Z1552 u126 126),(R (R Z2800 u117 117) u126 126),(R Z4047 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1867,(R u63 Z3036 63),Z4122⟩⟩,⟨⟨(R u65 Z130 65),Z1211,Z2250,Z3756⟩,⟨(R u1 Z424 1),Z1439,(R u98 (R u82 Z2577 82) 98),Z3985⟩,⟨(R Z695 u142 142),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u127 Z2850 127),Z4065⟩,⟨(R u82 Z997 82),Z2011,Z3124,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),Z1230,Z2271,Z3905⟩,⟨(R Z507 u66 66),Z1481,(R Z2642 u123 123),Z4010⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1735 98),(R Z2934 u185 185),(R Z4083 u109 109)⟩,⟨Z1044,(R Z2062 u103 103),(R (R u62 Z3200 62) u190 190),Z4165⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1303 18),(R (R Z2376 u109 109) u126 126),Z3925⟩,⟨Z565,(R u62 Z1509 62),Z2697,Z4030⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1794 u103 103),(R u62 Z2977 62),(R Z4105 u103 103)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),(R u63 Z3245 63),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1177 u95 95),(R Z2220 u123 123),Z3495⟩,⟨Z383,Z1400,(R (R Z2487 u80 80) u128 128),(R Z3951 u109 109)⟩,⟨Z637,(R u63 Z1566 63),(R u63 Z2808 63),Z4052⟩,⟨Z935,(R u98 Z1943 98),Z3081,(R Z4127 u109 109)⟩⟩,⟨⟨Z159,Z1215,Z2255,Z3823⟩,⟨(R u65 Z443 65),(R Z1443 u91 91),Z2594,(R Z3993 u103 103)⟩,⟨Z705,(R u34 (R u1 Z1663 1) 34),Z2891,(R Z4069 u109 109)⟩,⟨(R u82 Z1008 82),Z2021,(R u63 (R u62 Z3128 62) 63),Z4147⟩⟩,⟨⟨Z249,Z1236,(R Z2299 u173 173),Z3909⟩,⟨Z515,Z1492,Z2647,Z4018⟩,⟨Z788,(R u98 Z1740 98),Z2946,Z4091⟩,⟨Z1063,Z2076,(R u63 Z3233 63),Z1063⟩⟩,⟨⟨Z307,(R u82 Z1323 82),(R u63 Z2385 63),(R Z3930 u109 109)⟩,⟨Z594,(R u62 Z1520 62),Z2719,(R Z4035 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),Z2995,(R (R Z4109 u103 103) u117 117)⟩,⟨Z1126,(R u98 Z2154 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1153 u151 151),Z2170,(R u63 Z3269 63)⟩,⟨(R u79 Z334 79),(R u82 Z1332 82),(R u63 Z2399 63),Z3936⟩,⟨Z605,Z1534,Z2753,(R (R Z4040 u91 91) u109 109)⟩,⟨(R u82 Z903 82),(R u98 Z1838 98),(R u63 Z3023 63),Z4115⟩⟩,⟨⟨(R u65 Z117 65),Z1184,Z2230,Z3632⟩,⟨(R Z400 u80 80),Z1413,(R Z2537 u117 117),Z3957⟩,⟨Z650,(R Z1628 u160 160),(R u63 Z2820 63),Z4057⟩,⟨Z962,Z1959,Z3111,Z4134⟩⟩,⟨⟨(R Z191 u66 66),Z1223,Z2261,Z3896⟩,⟨(R u65 Z452 65),Z1459,(R Z2620 u179 179),(R Z3998 u109 109)⟩,⟨(R Z719 u80 80),(R u98 (R u65 Z1692 65) 98),(R Z2906 u128 128),Z4075⟩,⟨Z1023,Z2054,(R u63 Z3139 63),Z4155⟩⟩,⟨⟨Z277,Z1267,Z2333,Z3915⟩,⟨Z542,(R Z1497 u95 95),Z2679,Z4023⟩,⟨Z793,Z1763,(R Z2959 u123 123),Z4096⟩,⟨(R u18 Z1081 18),Z2094,(R u63 Z3238 63),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1158,(R Z2196 u171 171),(R u63 Z3273 63)⟩,⟨Z353,(R Z1363 u155 155),(R Z2459 u176 176),Z3943⟩,⟨(R Z613 u80 80),(R Z1549 u126 126),(R u62 Z2767 62),(R Z4044 u91 91)⟩,⟨(R u82 Z910 82),Z1854,(R u63 Z3030 63),(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z127 65),Z1192,Z2241,Z3641⟩,⟨(R Z405 u80 80),Z1436,(R u34 (R u18 Z2557 18) 34),Z3982⟩,⟨(R Z669 u109 109),Z1643,(R u63 Z2826 63),Z4061⟩,⟨Z970,(R Z1982 u167 167),(R (R Z3119 u123 123) u128 128),Z4138⟩⟩,⟨⟨(R u1 Z212 1),Z1227,Z2267,Z3902⟩,⟨Z491,(R Z1473 u157 157),Z2632,(R Z4007 u117 117)⟩,⟨(R u79 Z761 79),(R u98 Z1730 98),(R Z2911 u128 128),(R Z4080 u103 103)⟩,⟨Z1038,(R Z2059 u103 103),(R u62 Z3191 62),(R Z4160 u117 117)⟩⟩,⟨⟨Z288,(R Z1283 u91 91),(R u62 Z2348 62),Z3922⟩,⟨(R u79 Z551 79),(R u62 Z1504 62),Z2690,Z4027⟩,⟨Z797,Z1780,(R Z2964 u123 123),Z4100⟩,⟨(R u82 Z1109 82),(R Z2115 u109 109),(R u63 Z3242 63),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1167,(R (R Z2217 u111 111) u123 123),Z3327⟩,⟨(R Z378 u136 136),Z1394,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3948⟩,⟨(R Z617 u80 80),(R u63 Z1557 63),(R (R Z2801 u117 117) u126 126),(R Z4048 u91 91)⟩,⟨Z917,(R (R (R Z1904 u103 103) u109 109) u117 117),(R u63 Z3037 63),(R Z4124 u109 109)⟩⟩,⟨⟨Z139,Z1212,Z2252,Z3765⟩,⟨(R u65 Z434 65),Z1440,(R u98 (R u82 Z2583 82) 98),Z3986⟩,⟨Z702,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2855 u103 103) u117 117),Z4066⟩,⟨(R u82 Z998 82),Z2018,(R u63 (R u62 Z3125 62) 63),(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1231,Z2273,(R Z3906 u103 103)⟩,⟨(R Z509 u66 66),Z1482,(R Z2644 u123 123),Z4012⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1736 98),(R Z2935 u185 185),(R Z4084 u109 109)⟩,⟨Z1051,Z2064,(R (R u62 Z3201 62) u190 190),Z1051⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1316 82),(R (R Z2378 u109 109) u126 126),Z3927⟩,⟨(R Z587 u140 140),(R u62 Z1510 62),Z2699,Z4031⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u103 103),(R u62 Z2978 62),(R Z4106 u103 103)⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),(R u63 Z3246 63),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1179 u95 95),(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨Z385,Z1401,Z2488,Z3952⟩,⟨Z638,(R u63 Z1568 63),(R u63 Z2811 63),(R Z4053 u103 103)⟩,⟨Z937,(R u98 Z1944 98),(R Z3092 u188 188),(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨Z172,Z1216,Z2256,Z3849⟩,⟨(R u65 Z446 65),(R Z1444 u91 91),Z2609,(R Z3994 u103 103)⟩,⟨Z707,(R u34 (R u1 Z1666 1) 34),Z2892,Z4070⟩,⟨(R u82 Z1009 82),Z2031,(R u63 Z3135 63),Z4148⟩⟩,⟨⟨Z261,Z1239,(R Z2300 u173 173),Z3911⟩,⟨Z516,Z1493,Z2652,Z4019⟩,⟨Z789,(R u98 Z1742 98),Z2947,Z4092⟩,⟨(R Z1072 u117 117),Z2077,(R u63 Z3234 63),(R Z1072 u117 117)⟩⟩,⟨⟨Z310,(R u82 Z1325 82),(R u63 Z2388 63),Z3931⟩,⟨Z595,Z1527,(R Z2721 u181 181),(R Z4036 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),Z3007,(R Z4110 u103 103)⟩,⟨Z1129,(R u98 Z2157 98),(R u63 (R u62 Z3265 62) 63),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1154 u151 151),(R Z2191 u171 171),(R u63 Z3270 63)⟩,⟨(R u79 Z340 79),Z1337,Z2435,Z3937⟩,⟨Z607,Z1538,(R u62 Z2755 62),(R Z4041 u91 91)⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),(R u63 Z3024 63),Z4116⟩⟩,⟨⟨(R u65 Z118 65),Z1187,Z2233,Z3633⟩,⟨(R Z401 u80 80),Z1414,Z2538,Z3958⟩,⟨Z652,(R Z1629 u160 160),(R u63 Z2821 63),Z4058⟩,⟨(R Z964 u91 91),Z1962,Z3113,Z4135⟩⟩,⟨⟨(R Z193 u66 66),Z1224,Z2262,Z3899⟩,⟨Z460,(R Z1469 u157 157),Z2621,Z4000⟩,⟨(R Z720 u80 80),(R u98 (R u65 Z1694 65) 98),(R Z2907 u128 128),Z4076⟩,⟨Z1025,Z2055,(R u63 Z3140 63),Z4156⟩⟩,⟨⟨Z281,Z1268,Z2336,Z3916⟩,⟨(R u79 Z543 79),(R Z1499 u95 95),Z2680,(R Z4024 u109 109)⟩,⟨Z794,Z1764,(R Z2960 u123 123),Z4097⟩,⟨(R u82 Z1103 82),Z2106,(R u63 Z3239 63),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1159,Z2198,(R u63 Z3274 63)⟩,⟨Z354,(R Z1364 u155 155),(R Z2460 u176 176),(R Z3944 u91 91)⟩,⟨(R Z614 u80 80),(R Z1550 u126 126),(R u62 Z2768 62),(R (R Z4045 u91 91) u117 117)⟩,⟨(R u82 Z912 82),Z1860,(R u63 Z3031 63),Z4120⟩⟩,⟨⟨(R u65 Z128 65),Z1202,Z2242,Z3644⟩,⟨Z406,Z1437,(R u34 (R u18 Z2560 18) 34),(R Z3983 u91 91)⟩,⟨Z671,(R (R Z1653 u80 80) u95 95),(R u127 Z2837 127),Z4062⟩,⟨(R u18 Z981 18),(R Z1983 u167 167),(R (R Z3120 u123 123) u128 128),Z4139⟩⟩,⟨⟨(R u65 Z221 65),Z1228,Z2268,Z3903⟩,⟨Z497,Z1479,Z2636,(R Z4008 u117 117)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1731 98),Z2912,Z4081⟩,⟨Z1039,(R Z2060 u103 103),(R (R u62 Z3198 62) u190 190),Z4162⟩⟩,⟨⟨Z289,(R Z1285 u91 91),Z2368,(R Z3923 u91 91)⟩,⟨(R u79 Z556 79),(R u62 Z1507 62),Z2691,Z4028⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,Z2965,(R Z4103 u103 103)⟩,⟨(R u82 Z1113 82),Z2117,(R u63 Z3243 63),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1171,(R Z2218 u111 111),Z3328⟩,⟨(R Z379 u136 136),Z1397,(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3949 u103 103)⟩,⟨Z618,(R u63 Z1560 63),(R (R Z2804 u117 117) u126 126),Z4050⟩,⟨Z922,Z1905,Z3071,(R Z4125 u109 109)⟩⟩,⟨⟨Z146,Z1213,Z2253,Z3773⟩,⟨(R u65 Z437 65),(R Z1441 u91 91),(R u98 (R u82 Z2586 82) 98),Z3988⟩,⟨Z703,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2859,(R Z4067 u103 103)⟩,⟨(R u82 Z1000 82),Z2019,(R u63 (R u62 Z3126 62) 63),Z4145⟩⟩,⟨⟨(R u65 Z233 65),Z1234,Z2275,Z3907⟩,⟨(R Z510 u66 66),Z1490,(R Z2645 u123 123),Z4014⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1737 98),Z2943,Z4086⟩,⟨Z1052,Z2065,(R (R u62 Z3202 62) u190 190),Z1052⟩⟩,⟨⟨Z300,(R u82 Z1319 82),(R (R Z2379 u109 109) u126 126),(R Z3928 u103 103)⟩,⟨(R Z588 u140 140),(R u62 Z1513 62),Z2701,Z4032⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z2989,(R Z4107 u103 103)⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),(R (R u63 Z3247 63) u191 191),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1180 u95 95),(R (R Z2222 u111 111) u123 123),Z3498⟩,⟨Z386,Z1402,Z2499,Z3954⟩,⟨(R u79 Z645 79),(R u63 Z1571 63),(R u63 Z2814 63),Z4054⟩,⟨Z940,(R u98 Z1948 98),(R Z3093 u188 188),(R Z4129 u109 109)⟩⟩,⟨⟨Z175,Z1217,Z2257,Z3866⟩,⟨(R u65 Z447 65),(R Z1445 u91 91),(R Z2615 u179 179),Z3995⟩,⟨Z716,(R u34 (R u1 Z1668 1) 34),Z2895,Z4072⟩,⟨(R u82 Z1010 82),Z2051,(R u63 Z3136 63),Z4150⟩⟩,⟨⟨Z262,Z1247,(R Z2302 u173 173),Z3912⟩,⟨Z520,(R Z1494 u95 95),Z2664,Z4020⟩,⟨Z790,(R u98 (R Z1745 u66 66) 98),Z2948,(R Z4093 u117 117)⟩,⟨(R Z1074 u117 117),Z2083,(R u63 Z3235 63),(R Z1074 u117 117)⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1328 82),(R u63 Z2390 63),Z3933⟩,⟨Z599,Z1528,(R Z2722 u181 181),(R Z4037 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R Z3016 u126 126),(R Z4111 u103 103)⟩,⟨Z1130,(R u98 Z2158 98),(R u63 (R u62 Z3266 62) 63),Z1130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
