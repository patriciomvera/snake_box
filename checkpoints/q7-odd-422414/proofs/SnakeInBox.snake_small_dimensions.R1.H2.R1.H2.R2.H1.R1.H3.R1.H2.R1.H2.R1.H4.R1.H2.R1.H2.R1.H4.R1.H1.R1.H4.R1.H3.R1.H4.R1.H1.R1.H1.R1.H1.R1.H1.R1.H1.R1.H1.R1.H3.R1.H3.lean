import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1968144 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136901614297241) (lf 1666395641519816786) (lf 141838208024582)) (node (lf 3691175943) (lf 7047159881) (lf 3293443) (lf 3691175943)) (node (lf 127005338427527) (lf 1728663) (lf 3490145) (lf 127005338427527)) (node (lf 132504104607919) (lf 127558852591782) (lf 131951865233436) (lf 132504104607919))) (node (node (lf 13356032135) (lf 172627285327898) (lf 139104933028083) (lf 13356032135)) (node (lf 7969822190145161560200) (lf 13691871370) (lf 3195173) (lf 7969822190145161560200)) (node (lf 15637881001) (lf 136903761928345) (lf 3506545) (lf 15637881001)) (node (lf 133603213631667) (lf 136904835670185) (lf 126456320278586) (lf 133603213631667))) (node (node (lf 112711552966797) (lf 16980123821) (lf 13872528070710125068344) (lf 112711552966797)) (node (lf 1812127759) (lf 1712209) (lf 3522875) (lf 1812127759)) (node (lf 129204361715851) (lf 139103053652125) (lf 3383707) (lf 129204361715851)) (node (lf 2007221) (lf 1062978719843958954) (lf 131957099724906) (lf 2007221))) (node (node (lf 5570256915) (lf 1679561) (lf 16980484317) (lf 5570256915)) (node (lf 434221) (lf 6241853525) (lf 3408207) (lf 434221)) (node (lf 1360113478899417102) (lf 133606435250403) (lf 2031736) (lf 1360113478899417102)) (node (lf 1515577) (lf 1080994218401956012) (lf 1515577) (lf 1515577)))) (node (node (node (lf 9799024774) (lf 106115288604825) (lf 134706483716275) (lf 9799024774)) (node (lf 10268893319) (lf 13490512009) (lf 3482023) (lf 10268893319)) (node (lf 1035923583082487942) (lf 8120901717) (lf 3424615) (lf 1035923583082487942)) (node (lf 1080961229026328744) (lf 66527500755017) (lf 100067235512366) (lf 1080961229026328744))) (node (node (lf 92369178402950) (lf 12953542837) (lf 139104664576181) (lf 92369178402950)) (node (lf 3959660571) (lf 14027432139) (lf 3359023) (lf 3959660571)) (node (lf 58827026571307) (lf 190221686292554) (lf 3309941) (lf 58827026571307)) (node (lf 1089973376486105234) (lf 1117024664621220008) (lf 136351925076026) (lf 1089973376486105234))) (node (node (lf 3154239499) (lf 1135012671697354924) (lf 136905641107641) (lf 3154239499)) (node (lf 1318945) (lf 14027423944) (lf 3440961) (lf 1318945)) (node (lf 1417261) (lf 138553297830044) (lf 3506559) (lf 1417261)) (node (lf 1396146674501828646) (lf 68726792478797) (lf 133057014022256) (lf 1396146674501828646))) (node (node (lf 12013723795) (lf 1630279) (lf 8658067569) (lf 12013723795)) (node (lf 1482925) (lf 16443416787) (lf 3162451) (lf 1482925)) (node (lf 96768768688294) (lf 1892455) (lf 102264782405656) (lf 96768768688294)) (node (lf 66524279136297) (lf 62129722695729) (lf 66524279136297) (lf 66524279136297)))) (node (node (node (lf 4764917767) (lf 7084382990303170461848) (lf 134156727894194) (lf 4764917767)) (node (lf 819738705199775878) (lf 15638143177) (lf 3211543) (lf 819738705199775878)) (node (lf 7046832169) (lf 8120901657) (lf 3359083) (lf 7046832169)) (node (lf 63225610018867) (lf 136905372803303) (lf 105565330604086) (lf 63225610018867))) (node (node (lf 10403045515) (lf 12550840477) (lf 1135041812513849524) (lf 10403045515)) (node (lf 102814874558611) (lf 15906513101) (lf 3522863) (lf 102814874558611)) (node (lf 102816082665643) (lf 1810525) (lf 3424633) (lf 102816082665643)) (node (lf 12416622771) (lf 1630362445917274154) (lf 131954281152576) (lf 12416622771))) (node (node (lf 385039) (lf 1441222253865271344) (lf 136904768684216) (lf 385039)) (node (lf 270361) (lf 7718215763) (lf 3547567) (lf 270361)) (node (lf 11611234445) (lf 1585337443753328720) (lf 1425454) (lf 11611234445)) (node (lf 101717107957927) (lf 132507057873069) (lf 138555109113976) (lf 101717107957927))) (node (node (lf 14161436819) (lf 15503794375) (lf 1056889) (lf 14161436819)) (node (lf 10847144912192706764806) (lf 14564368533) (lf 3473755) (lf 10847144912192706764806)) (node (lf 1450033) (lf 1612345848116068390) (lf 131951596797976) (lf 1450033)) (node (lf 106115288719541) (lf 132507057856689) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 10134610055) (lf 9150449853405299277976) (lf 68727597867123) (lf 10134610055)) (node (lf 7969714099905612644488) (lf 1663051) (lf 3473695) (lf 7969714099905612644488)) (node (lf 15637749927) (lf 16711885001) (lf 3244397) (lf 15637749927)) (node (lf 102816619602099) (lf 136904835915945) (lf 133053121708086) (lf 102816619602099))) (node (node (lf 13624369291) (lf 16980074653) (lf 66528305946681) (lf 13624369291)) (node (lf 10805813397) (lf 183623811153990) (lf 3522871) (lf 10805813397)) (node (lf 129205167038635) (lf 761885) (lf 3375485) (lf 129205167038635)) (node (lf 1515701) (lf 129207851638955) (lf 131956831289446) (lf 1515701))) (node (node (lf 1204243) (lf 12953460897) (lf 1711438235534458972) (lf 1204243)) (node (lf 106113677893785) (lf 16309182611) (lf 3293509) (lf 106113677893785)) (node (lf 1417357) (lf 1585337443484827680) (lf 1884262) (lf 1417357)) (node (lf 101167352135846) (lf 139104396091597) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1677910035) (lf 1646665) (lf 1056833) (lf 1677910035)) (node (lf 100616656707719) (lf 14564352151) (lf 3375457) (lf 100616656707719)) (node (lf 106114751783085) (lf 128108608413863) (lf 102265050841116) (lf 106114751783085)) (node (lf 106115288719513) (lf 132506990543024) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 1138823) (lf 106115288703129) (lf 1666395641519816754) (lf 1138823)) (node (lf 10256632912558071889926) (lf 14027399367) (lf 3326211) (lf 10256632912558071889926)) (node (lf 127005875298439) (lf 1630359) (lf 3514795) (lf 127005875298439)) (node (lf 132504104607917) (lf 127008761233574) (lf 133051376877596) (lf 132504104607917))) (node (node (lf 7305658333200028598407) (lf 1414162721943142426) (lf 136905641320661) (lf 7305658333200028598407)) (node (lf 1269787) (lf 15705137290) (lf 3309861) (lf 1269787)) (node (lf 15637749897) (lf 1117012018828214424) (lf 3539313) (lf 15637749897)) (node (lf 133602945163411) (lf 1117024664621465768) (lf 128655343566906) (lf 133602945163411))) (node (node (lf 94568470126730) (lf 16980123805) (lf 13872528070709319761976) (lf 94568470126730)) (node (lf 157232310468630) (lf 663629) (lf 3350935) (lf 157232310468630)) (node (lf 129205167022219) (lf 138553297895628) (lf 3408255) (lf 129205167022219)) (node (lf 16443154581) (lf 129207784521898) (lf 133056611369066) (lf 16443154581))) (node (node (lf 10134659219) (lf 1745097) (lf 139104597410012) (lf 10134659219)) (node (lf 160532187676712) (lf 7852466261) (lf 3457359) (lf 160532187676712)) (node (lf 1360113478899384334) (lf 15705358563) (lf 2064508) (lf 1360113478899384334)) (node (lf 66524279136309) (lf 1135037413930401964) (lf 66524279136309) (lf 66524279136309)))) (node (node (node (lf 1543626759) (lf 136902151184553) (lf 134706483585203) (lf 1543626759)) (node (lf 12282175639) (lf 14564335817) (lf 3514795) (lf 12282175639)) (node (lf 1035927981128999046) (lf 5973385241) (lf 3457383) (lf 1035927981128999046)) (node (lf 1080969475564863656) (lf 66527500754985) (lf 131953073193006) (lf 1080969475564863656))) (node (node (lf 109962438189190) (lf 12953542829) (lf 139104933028021) (lf 109962438189190)) (node (lf 221203) (lf 14832738507) (lf 3408175) (lf 221203)) (node (lf 58827831877675) (lf 190221686292506) (lf 3342709) (lf 58827831877675)) (node (lf 1482805) (lf 59930564976683) (lf 138550948364346) (lf 1482805))) (node (node (lf 122891) (lf 1135009372759752860) (lf 136905574121688) (lf 122891)) (node (lf 2214830105) (lf 16107839692) (lf 3473729) (lf 2214830105)) (node (lf 7315267629) (lf 6241853521) (lf 3539327) (lf 7315267629)) (node (lf 1396146674501828630) (lf 13429788191944845393964) (lf 136355548954736) (lf 1396146674501828630))) (node (node (lf 14161207443) (lf 6912811079) (lf 1056893) (lf 14161207443)) (node (lf 12081004712) (lf 14295916693) (lf 3211609) (lf 12081004712)) (node (lf 96768768688270) (lf 57731273252903) (lf 105563317338136) (lf 96768768688270)) (node (lf 66524279136281) (lf 13577380161132188991568) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 9597689991) (lf 9150449853405433594024) (lf 134156727763122) (lf 9597689991)) (node (lf 1253401) (lf 14564270217) (lf 3359007) (lf 1253401)) (node (lf 11879653543) (lf 12691900403601361141784) (lf 3391851) (lf 11879653543)) (node (lf 32439284424723) (lf 132506789404873) (lf 126456051843126) (lf 32439284424723))) (node (node (lf 11476787339) (lf 16980074677) (lf 1135043461982617780) (lf 11476787339)) (node (lf 102814874558603) (lf 15906611405) (lf 3359031) (lf 102814874558603)) (node (lf 96218878664843) (lf 761941) (lf 3449251) (lf 96218878664843)) (node (lf 1482931) (lf 1630361895557480490) (lf 136352327729216) (lf 1482931))) (node (node (lf 9597698182) (lf 1441222253865271328) (lf 2072701) (lf 9597698182)) (node (lf 532513) (lf 7718199315) (lf 3178821) (lf 532513)) (node (lf 15906218155) (lf 1585317652275527712) (lf 1490998) (lf 15906218155)) (node (lf 101717107957911) (lf 139104127639757) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 954862087250813074) (lf 13490512007) (lf 8658034753) (lf 954862087250813074)) (node (lf 100617059377319) (lf 16443482325) (lf 3490139) (lf 100617059377319)) (node (lf 62126769446959) (lf 1612345298024710182) (lf 136349643374616) (lf 62126769446959)) (node (lf 101717107974297) (lf 132506789224625) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 11208351879) (lf 1531963) (lf 68727597867061) (lf 11208351879)) (node (lf 7969822190145161576596) (lf 876619) (lf 3490079) (lf 7969822190145161576596)) (node (lf 12416589993) (lf 14564270233) (lf 3375473) (lf 12416589993)) (node (lf 133602945179827) (lf 136905372803273) (lf 136351656640566) (lf 133602945179827))) (node (node (lf 13624500363) (lf 12953493661) (lf 66527500640313) (lf 13624500363)) (node (lf 14832378013) (lf 183623811153934) (lf 3359035) (lf 14832378013)) (node (lf 129204227498123) (lf 8389369885) (lf 3391869) (lf 129204227498123)) (node (lf 12416622741) (lf 129758144512202) (lf 133056342933606) (lf 12416622741))) (node (node (lf 1812127763) (lf 106115288670369) (lf 139104664527069) (lf 1812127763)) (node (lf 10805805208) (lf 133055135768722) (lf 3342661) (lf 10805805208)) (node (lf 1941677) (lf 1859683) (lf 1917034) (lf 1941677)) (node (lf 101167352135830) (lf 139104396091565) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1677910023) (lf 5973286983) (lf 3162371) (lf 1677910023)) (node (lf 127005875314855) (lf 1777863) (lf 3408225) (lf 127005875314855)) (node (lf 132503030849709) (lf 127008828350631) (lf 105563585773596) (lf 132503030849709)) (node (lf 136902151184567) (lf 132506722107568) (lf 136902151184567) (lf 136902151184567))))) (node (node (node (node (lf 1204359) (lf 136902151184565) (lf 1666395090623021106) (lf 1204359)) (node (lf 10268893331) (lf 14564270279) (lf 3350935) (lf 10268893331)) (node (lf 819750800968704134) (lf 118761350283414) (lf 3539297) (lf 819750800968704134)) (node (lf 132504104607913) (lf 1908841) (lf 136349911810076) (lf 132504104607913))) (node (node (lf 92919001325703) (lf 12550824107) (lf 136905641320629) (lf 92919001325703)) (node (lf 3959660571) (lf 5436448843) (lf 3326245) (lf 3959660571)) (node (lf 8560118009301034123400) (lf 6241804363) (lf 3391859) (lf 8560118009301034123400)) (node (lf 133603213598867) (lf 1080992019110232232) (lf 131953878499386) (lf 133603213598867))) (node (node (lf 112161729912970) (lf 16980025501) (lf 136905641238745) (lf 112161729912970)) (node (lf 157232310468622) (lf 663625) (lf 3375425) (lf 157232310468622)) (node (lf 837765199746654346) (lf 121510263619740) (lf 3441023) (lf 837765199746654346)) (node (lf 1499191) (lf 1941613) (lf 136355146301546) (lf 1499191))) (node (node (lf 12013707411) (lf 1745101) (lf 3129472) (lf 12013707411)) (node (lf 1417385) (lf 14564368595) (lf 3490127) (lf 1417385)) (node (lf 1360112928808026126) (lf 16242229475) (lf 85772107743256) (lf 1360112928808026126)) (node (lf 35737953558553) (lf 1135039063399170220) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 4764852231) (lf 136902151184537) (lf 133605898215603) (lf 4764852231)) (node (lf 12282159251) (lf 15638077641) (lf 3547567) (lf 12282159251)) (node (lf 1384489) (lf 8120901705) (lf 3506535) (lf 1384489)) (node (lf 1466419) (lf 66528037642281) (lf 136351119769646) (lf 1466419))) (node (node (lf 1138699) (lf 12953542813) (lf 136905641074869) (lf 1138699)) (node (lf 221195) (lf 15906480331) (lf 3457327) (lf 221195)) (node (lf 58827831894059) (lf 190221686226970) (lf 3252619) (lf 58827831894059)) (node (lf 7852171315) (lf 58830516477995) (lf 126456722931776) (lf 7852171315))) (node (node (lf 3154239495) (lf 1135012671294636188) (lf 136905574121656) (lf 3154239495)) (node (lf 270365) (lf 16107839688) (lf 3506497) (lf 270365)) (node (lf 11879686315) (lf 6241853473) (lf 1245208) (lf 11879686315)) (node (lf 1396146674501730326) (lf 139104396091627) (lf 138554572243056) (lf 1396146674501730326))) (node (node (lf 12013756563) (lf 6912794631) (lf 8658067521) (lf 12013756563)) (node (lf 1368103) (lf 14832836821) (lf 3359067) (lf 1368103)) (node (lf 96768768655502) (lf 1612345848116297798) (lf 126454038577176) (lf 96768768655502)) (node (lf 35737953542169) (lf 13577380161132188794928) (lf 35737953542169) (lf 35737953542169)))) (node (node (node (lf 11208302727) (lf 9150449853405433594008) (lf 133605831098546) (lf 11208302727)) (node (lf 119307817394327) (lf 15638012041) (lf 3408159) (lf 119307817394327)) (node (lf 12416524455) (lf 16711885013) (lf 3457387) (lf 12416524455)) (node (lf 63225878470707) (lf 132506789404841) (lf 128655075131446) (lf 63225878470707))) (node (node (lf 13624270987) (lf 12550774941) (lf 2039929) (lf 13624270987)) (node (lf 85772310036618) (lf 8707854109071898132620) (lf 3424567) (lf 85772310036618)) (node (lf 129204361732267) (lf 761933) (lf 3187075) (lf 129204361732267)) (node (lf 12148170901) (lf 130307900334283) (lf 138551351017536) (lf 12148170901))) (node (node (lf 11678113930) (lf 1441222253865205792) (lf 14020102025498824900700) (lf 11678113930)) (node (lf 4362346525) (lf 1522279351851835410) (lf 3195205) (lf 4362346525)) (node (lf 1450157) (lf 1585337443753328672) (lf 1523770) (lf 1450157)) (node (lf 100617327796375) (lf 139104127639725) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 954862087519248530) (lf 15503777927) (lf 1056881) (lf 954862087519248530)) (node (lf 96218610196615) (lf 16443416725) (lf 3539291) (lf 96218610196615)) (node (lf 62126769446957) (lf 128108608643271) (lf 138548666662936) (lf 62126769446957)) (node (lf 136901614297269) (lf 132506990739664) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 13355835527) (lf 172627285393450) (lf 13724918087124272185396) (lf 13355835527)) (node (lf 7969822186296669536392) (lf 614411) (lf 3522847) (lf 7969822186296669536392)) (node (lf 11879653513) (lf 16711884953) (lf 3457393) (lf 11879653513)) (node (lf 133603213615283) (lf 136905372803241) (lf 138550679928886) (lf 133603213615283))) (node (node (lf 95118293049483) (lf 16980123829) (lf 13872528070710125199448) (lf 95118293049483)) (node (lf 8117288054694580748428) (lf 183623811121166) (lf 3391803) (lf 8117288054694580748428)) (node (lf 102816082649227) (lf 8389369885) (lf 3416479) (lf 102816082649227)) (node (lf 16443187381) (lf 129758144512170) (lf 136354877866086) (lf 16443187381))) (node (node (lf 3422740499) (lf 106115221553312) (lf 16980549869) (lf 3422740499)) (node (lf 12886220956) (lf 5973385299) (lf 3342663) (lf 12886220956)) (node (lf 1433647) (lf 63229100089443) (lf 1966192) (lf 1433647)) (node (lf 101167352037526) (lf 132507057627309) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 3691192343) (lf 7047028807) (lf 3187075) (lf 3691192343)) (node (lf 100617059360903) (lf 1777815) (lf 3440993) (lf 100617059360903)) (node (lf 106114751783081) (lf 127558852821190) (lf 126454307012636) (lf 106114751783081)) (node (lf 101717107875993) (lf 1085497268139327664) (lf 101717107875993) (lf 101717107875993))))) (node (node (node (node (lf 1204363) (lf 136901614280857) (lf 134706483716307) (lf 1204363)) (node (lf 100615582834823) (lf 15638012103) (lf 3449251) (lf 100615582834823)) (node (lf 1035927981531660455) (lf 1777753) (lf 3342691) (lf 1035927981531660455)) (node (lf 864788446912544936) (lf 66528037642343) (lf 138548935098396) (lf 864788446912544936))) (node (node (lf 110512261111943) (lf 102816283967642) (lf 139104664576213) (lf 110512261111943)) (node (lf 237595) (lf 7315628109) (lf 3211559) (lf 237595)) (node (lf 1400875) (lf 6241738779) (lf 3424627) (lf 1400875)) (node (lf 837769598330101906) (lf 1117020816129196200) (lf 133053390143546) (lf 837769598330101906))) (node (node (lf 1171471) (lf 16979959965) (lf 136905641238713) (lf 1171471)) (node (lf 157232310435854) (lf 925777) (lf 3408193) (lf 157232310435854)) (node (lf 1053944578930204810) (lf 138553297895580) (lf 3473791) (lf 1053944578930204810)) (node (lf 31339772698647) (lf 68727060930667) (lf 138554169589866) (lf 31339772698647))) (node (node (lf 10403111059) (lf 14228750536) (lf 8658067577) (lf 10403111059)) (node (lf 1482921) (lf 14832804051) (lf 3539279) (lf 1482921)) (node (lf 792729753094504590) (lf 16242262243) (lf 100065759117336) (lf 792729753094504590)) (node (lf 66524816023607) (lf 1974385) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 2617434119) (lf 136901614182553) (lf 134156727894226) (lf 2617434119)) (node (lf 12282159239) (lf 14027399305) (lf 3383707) (lf 12282159239)) (node (lf 3825606697) (lf 5973286937) (lf 3211625) (lf 3825606697)) (node (lf 32439284441139) (lf 13282160193960348811304) (lf 102266795671606) (lf 32439284441139))) (node (node (lf 2885804043) (lf 16980123835) (lf 1117027414004367540) (lf 2885804043)) (node (lf 483355) (lf 14832771277) (lf 3506479) (lf 483355)) (node (lf 58827026554891) (lf 190221015138330) (lf 3375481) (lf 58827026554891)) (node (lf 7852204085) (lf 1630362445917470794) (lf 128655746220096) (lf 7852204085))) (node (node (lf 122887) (lf 1581121) (lf 136905573990584) (lf 122887)) (node (lf 4362346521) (lf 1728595) (lf 3522881) (lf 4362346521)) (node (lf 1417387) (lf 8657805393) (lf 1277980) (lf 1417387)) (node (lf 1396146124410372118) (lf 132507057873101) (lf 138554706460786) (lf 1396146124410372118))) (node (node (lf 14161240211) (lf 1468229558448218118) (lf 8658034801) (lf 14161240211)) (node (lf 56628540203047) (lf 16443449557) (lf 3391835) (lf 56628540203047)) (node (lf 96218677297294) (lf 1612345848116297766) (lf 128653061865496) (lf 96218677297294)) (node (lf 66524816023577) (lf 13577380161131920359472) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 13355786375) (lf 9150449853405433495704) (lf 2007157) (lf 13355786375)) (node (lf 6789122479188201341064) (lf 8560262142083443769480) (lf 3440927) (lf 6789122479188201341064)) (node (lf 11342766217) (lf 14564368537) (lf 3539307) (lf 11342766217)) (node (lf 63225610002451) (lf 136904835915977) (lf 131953610063926) (lf 63225610002451))) (node (node (lf 11476885643) (lf 16980074669) (lf 66528306077785) (lf 11476885643)) (node (lf 102264984453258) (lf 5436432399) (lf 3506487) (lf 102264984453258)) (node (lf 102815948431499) (lf 1024093) (lf 3219847) (lf 102815948431499)) (node (lf 16443154611) (lf 130307900334251) (lf 128658296356966) (lf 16443154611))) (node (node (lf 11678113926) (lf 11806492703664302850080) (lf 1711438235534524508) (lf 11678113926)) (node (lf 4362346521) (lf 16309199059) (lf 3227973) (lf 4362346521)) (node (lf 15906250925) (lf 1585337443753263136) (lf 1572928) (lf 15906250925)) (node (lf 828762948696850582) (lf 130307900154029) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1237015) (lf 126457260597382) (lf 8657969217) (lf 1237015)) (node (lf 127005338443943) (lf 1777875) (lf 3318163) (lf 127005338443943)) (node (lf 62126769446953) (lf 128108608643239) (lf 100066027552796) (lf 62126769446953)) (node (lf 106115288719529) (lf 132506990739632) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 11208417415) (lf 172627285393434) (lf 13724936103172250435636) (lf 11208417415)) (node (lf 7969822190145161576584) (lf 129206375243915) (lf 3178789) (lf 7969822190145161576584)) (node (lf 15637815465) (lf 136903762026649) (lf 3482023) (lf 15637815465)) (node (lf 102816619585683) (lf 132506789159081) (lf 105565599039546) (lf 102816619585683))) (node (node (lf 112711552835723) (lf 12953428125) (lf 13872528070710125199416) (lf 112711552835723)) (node (lf 2214813711) (lf 183623408467982) (lf 3506491) (lf 2214813711)) (node (lf 129205167055019) (lf 139103053717661) (lf 3359103) (lf 129205167055019)) (node (lf 1482901) (lf 129758144315562) (lf 138553901154406) (lf 1482901))) (node (node (lf 5570224147) (lf 178126521466952) (lf 16980549853) (lf 5570224147)) (node (lf 12886220952) (lf 6241820755) (lf 3359055) (lf 12886220952)) (node (lf 26941189316623) (lf 194620672491619) (lf 1982578) (lf 26941189316623)) (node (lf 100617260679318) (lf 139104127393965) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 3691175955) (lf 5973352521) (lf 3195139) (lf 3691175955)) (node (lf 127005875364007) (lf 1728711) (lf 3473761) (lf 127005875364007)) (node (lf 132503030849705) (lf 127558852821158) (lf 128653330300956) (lf 132503030849705)) (node (lf 136901614297257) (lf 1990771) (lf 136901614297257) (lf 136901614297257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15442e9c1730aad 0x175e16382b88bab 0x124a2ecc28b04cd 0x177626285db8a82) (w 0xe1c2efc3110ad9 0x178e2a084c48bc3 0x17962e583110ae1 0x34c2f3c0af0185)) (q (w 0x50c00445e98b52 0x133e24684ce8bd7 0x16f22f6c3110a99 0x122c26645df8bbe) (w 0x14c22f7c49b04ae 0x17b42b045f18a66 0x17d614583228be7 0x12a218dc31b04cd))) (q (q (w 0x14cc27e45f78a82 0x14c61ac84fd8a62 0xe1c21e45f98882 0x17f62ed84f88bf7) (w 0x14fc23245ff818e 0x1806297848f891e 0x13e2301c5410a5d 0x150429f46058a82)) (q (w 0x1826232860789f2 0x150425d460b86b2 0xdcc244850a8977 0x183608a81da8a17) (w 0x18042fd460f83be 0x12a62f184a88bf7 0x76a301c6030965 0x4641d4461183c2)))) (q (q (q (w 0x185615485d88c27 0x14fc30bc5410a35 0x186e15a82668c33 0x146224ec48d0939) (w 0x97c1e584d70a5a 0x135e09f816e8797 0x146604380fd03b9 0x146a296c4070775)) (q (w 0x5cc12b45f78bee 0x187e19c85808c3b 0x1192310c6010881 0x126c24586238a92) (w 0x12b428f84988c4b 0x18a605780c48c4f 0x4b40b0462b81a6 0x18be0d280088c5b))) (q (q (w 0x10ca318c1e70391 0xa0c13b4633837a 0x5ac01a83be8c6b 0x4d40bd83d10c6f) (w 0x18ee31380c48c73 0x18f6068807d018d 0x131231fc1b1034d 0xf341fa46418976)) (q (w 0x191618e84508c87 0x31a323c4210825 0x16aa2eec2550bba 0x3aa324c5b5045a) (w 0x8e42cf464b8406 0x13ea324c6490486 0x112a326c53b0a7a 0x140c280464f8736))))) (q (q (q (q (w 0xd5c329c4cd0ca3 0x138e28f84e28cab 0x139232bc18504b9 0x8f407544e58a06) (w 0x9740aa81850cb3 0x121e24384b48cb7 0x2225ac5fd06ad 0x13b2058c0b10166)) (q (w 0x13b627c80b38a82 0x12f232ec48b097d 0x198624a865f8a7a 0x14e232ec65d09e5) (w 0x121426d46638166 0x1192332c4a504be 0x82432545458a8a 0xc5e18b831a8c97))) (q (q (w 0x12b218dc0ff02d1 0x132c0b186678912 0x12ce2a084b28cd3 0x1312301c6030399) (w 0x63410f466b8966 0x124e30b84928cdb 0x151a30bc487092d 0x19be23284ad0a3e)) (q (w 0x1234258467182c6 0x19ce07f81de8963 0x126a33ac53d0a75 0xc74227448b8916) (w 0x19e608c80ea8cef 0x3aa325c22b0c95 0x134c12f467b82f2 0x19fe10480ea8cfb)))) (q (q (q (w 0x121607184850949 0x19ea252c421089d 0x109433c467b82fa 0x5a233cc44f08a2) (w 0x4fc1df4681827e 0x1a1621084108d07 0x5b2343c3610779 0x150426f468981fe)) (q (w 0xaf4345c4f909bf 0x14f4277468d86ae 0x11b423385b28d1f 0x16fc1c885cc8d23) (w 0x1a5627184988d27 0x1a5e23c84710b65 0x1a6607b83950701 0x3aa34dc4710b35))) (q (q (w 0x1264063469d823e 0x14fa256c4ad0912 0x178e23282550bc6 0x1d22f7c5ef018d) (w 0x11c42de469f836a 0x12b625681628d43 0xe9a31ac63507f5 0x1a8e1fc83f7051a)) (q (w 0x126e24d85030a91 0x172a2a4c625018d 0xfea352c47508e2 0x1472353c28b0522) (w 0x56c1df46a98912 0x150428846ab829e 0x150609682208a23 0x85610b80e70429)))))) (q (q (q (q (q (w 0xf8a10bc5330a4d 0xac61fd83f70562 0x41a293c3a707f5 0x14bc22146ad822a) (w 0x1ac60a680ea8d5f 0x87a359c4c504a5 0x46c07546418c82 0x1ad60b6816f0262)) (q (w 0x424f853508f5 0x4a4097849f81c6 0x110618884408253 0x592292c53d0a49) (w 0xbc403a46b7825a 0xa4e149802a85e3 0x1ae60b084a904a9 0x11ee23e847b0001))) (q (q (w 0x12aa23ec14d028d 0x3aa255c4bd0a7a 0x11f40b644bd82fe 0x8c4075447d82de) (w 0x7940f385728d77 0x394073824a8d7b 0x16a4096858c8d7f 0x123624684c08b1b)) (q (w 0x1102260c41908ad 0xe41e1444183d6 0xd41e14037806e 0xf341de46c18066) (w 0x122624484ca8d87 0x1472265c13f02d5 0xf3423144898912 0x10be177842e8a3b)))) (q (q (q (w 0x1452335c66b0395 0x5540b546c58a3e 0x65410f46c7829e 0x144e29e85128d93) (w 0x582365c48d0439 0x3bc0e445f78bee 0x134c29a84e88d9b 0x13a612080ea89a7)) (q (w 0x14d614482870249 0x1042367c1730ab9 0x7ac2d946d18866 0x1b561e383ec8da7) (w 0x10fa284c5330a11 0xbb413345338c06 0xfe408f83a68c07 0x39410c43a787ea))) (q (q (w 0x1b6617382668daf 0x1b6e0f0838508a1 0x112c22781210749 0xec636283b08dbb) (w 0xf86231815b07c1 0x1b160ed81150211 0x116236fc1b904b9 0x64c24f46e18a72)) (q (w 0x704219418f831e 0xd6c208419388be 0x1b960d081de8dc7 0x38a373c1a1044d) (w 0xbbc23146658cca 0x11ac23c85b48dd3 0xd1c13283488dd7 0xd262818520868f))))) (q (q (q (q (w 0x103a290c11501d5 0x6c00446ed85e6 0x190412a46ef8062 0xe8418c844a8c83) (w 0x112c090844e8743 0x23404780088de3 0x1bd617784328de7 0x17f606185fd06a9)) (q (w 0x125237bc1a10829 0x198406246f98a7a 0x1bf630483548df7 0xca437fc68f0a85) (w 0x11ac19b870188ca 0x198633082208e07 0x72c30bc617018d 0x1c1e0ad80ea8e0b))) (q (q (w 0xf8a384c46d04a5 0x6141fb470b8566 0x1c3e1e383ae8e1b 0x13ba388c39107f5) (w 0xcb42f384ef8df2 0x29c19646f9815e 0x55c38547138536 0x13c2385c3fb07ea)) (q (w 0x3aa278c5150a3e 0x147e00485158266 0x110a38ac10101ee 0x110e1c383110a62) (w 0x312298c3370659 0x140224dc4650936 0x68420843498692 0xd6434582b88a03)))) (q (q (q (w 0x1c6610580ea8e2f 0x1b9a38dc2c707d5 0xb141ac471d8286 0x1c862a184648e3f) (w 0x1bf2391c2770609 0x14f42a14725866e 0x115429dc4650a76 0x136e26d825e8a7b)) (q (w 0x14fe29f860506a1 0x5122a1c1430c5d 0x152a302c1a7000e 0x11941118727891a) (w 0x152c26884b88447 0x1bf225cc4650396 0xb1c1f644d181ae 0x1cae00f81088e53))) (q (q (w 0x1caa396c1d903b6 0x10cc0ec81db01ce 0x1864232472b8c66 0x1cbe0ff80ea8c33) (w 0x76a398c11b03b9 0x454228406b80d6 0xe0a399c39906fe 0x69a309c37d0c26)) (q (w 0x10842314735844a 0x1ce622481da8e6f 0xe9239dc11f0749 0x105c22b473d8232) (w 0x10940cd84128e7f 0x1d0e057832c8e83 0x103a26cc4d904bd 0x6dc219474586b6))))))) (q (q (q (q (q (q (w 0x10f23a3c40f082a 0x14a420e44fd89fa 0x14a629f8464883b 0x97a29fc39d01d5) (w 0x140c27944d389a6 0x140e393846489e7 0xef41dd803b0541 0x140e281821e8e4f)) (q (w 0x181e232860706ad 0x1bfc1954749866e 0x53c0a246ff88ca 0x1a4004474b844a) (w 0x1d3e1c883f48e9b 0x7623a8c1e504ad 0x113a3a9c1db003e 0x19434f475583f6))) (q (q (w 0x64e17981928d3f 0x110a220c4710881 0x1204000444388e2 0x120e24180008903) (w 0x38a000c47f0001 0x128c071447f8942 0x97e26a825e81c7 0x1192250c54b08c9)) (q (w 0x14dc00044658a8e 0x11fe29b847e8003 0x120212fc53704bd 0x13dc26c448189ee) (w 0x120e26184828947 0x1d22261c46b0e49 0x1a3c27044d588d6 0x55c072852689b3)))) (q (q (q (w 0x18fa1f1c3a707c6 0x7413b44e183a6 0x149e0aa80ea89ef 0x199229bc2b307f1) (w 0x13121c4c3890716 0x18641f64547891e 0x199624483ec8a97 0x312392c18501d5)) (q (w 0x60c392474989de 0x1bb617386ec8eaf 0x1d6620882e90829 0x2a422c86630659) (w 0xcec389475b8676 0x1d1616787448ebb 0x95a332c66504a9 0xb3c209475f8a8e))) (q (q (w 0x1b8a3b1c18d0ec3 0xe4438546e3831a 0x18460c686108e17 0x7622a5c3c70a95) (w 0x122c06147658226 0x14e422b47678c46 0x1c6610287188ed3 0xfe22a3c54704a5)) (q (w 0xeea3b5c459078a 0xf34393476d878a 0x11fc287838e8edf 0x11fe015809c871f) (w 0x614287c23b01d5 0x5540c447718306 0x18641f5418984ba 0xfae1e383ea8c33))))) (q (q (q (q (w 0x1dce12b848907dd 0x1c0216ac4d305a9 0x3413744d38536 0x14a6163852884df) (w 0xcfe19f834104cd 0x1c5a380c67f04b9 0xbb437447178536 0x1dd606b82528dd3)) (q (w 0x1dde138839306f9 0xdf23bcc04f0905 0xa341fb477b84e2 0x9bc15c428d87f2) (w 0xd841dd426f8576 0x109c16b840e8efb 0x1e0607d81dc8eff 0xd523c1c15507ed))) (q (q (w 0xd52326c4570c9a 0x2723c2c2530ca6 0xa1c1bf47878d3e 0x14b428e47898706) (w 0xaac393452d879a 0x190a3bec3610efa 0x223c5c28b0522 0x115a3c6c089010a)) (q (w 0x6e429044398872 0x1e3e0d081d88a43 0x27c050806300e9 0x1e4611b80ea80c7) (w 0xb1c30347938466 0xdf401081048f2b 0x6c40d4479786fe 0x113a3ccc1df03ba)))) (q (q (q (w 0x1bf40f0879b860e 0xe6c133479d84a6 0xc6418a82668f3f 0x1dee1cb877a8f43) (w 0x1e8e190831f04cd 0x17623d2c20d04b9 0x3aa2ecc2ed055e 0xf4c13347a7841e)) (q (w 0x1eae10684508f53 0x113a3b6c2990ed9 0xb3c18247ad83ea 0x1ec60e084308f5f) (w 0xe643d9c1ff08a1 0x1ede12380ea8f6b 0x3aa3dcc19f0011 0x1ef607d87bb8332))) (q (q (w 0xdf2276c4ed0659 0x1ce420847bf85f6 0x1eb621287ac8e73 0x1e5a3e0c6f101d5) (w 0x1f406147978e66 0x143e11f850e8f87 0x104a1f5c2c707d5 0x1cda3e2c425033a)) (q (w 0x99a3e3c26707b2 0xe4408447c9879e 0x6b420f47cb873a 0x1e5a0d6c401080a) (w 0x972200c4510402 0x90432c440581b6 0x1e5e1318344883f 0x5d60ba81770909)))))) (q (q (q (q (q (w 0x10720bbc26906d9 0xaac301436d8946 0x128e24e85e6883b 0x180e16b8423081d) (w 0x99a3e6c2dd05a9 0x1ba61e6878b0dd2 0x1b623c5c3950e19 0xe4420046d98556)) (q (w 0x1f3e0c684108803 0x184a3e8c2e505b5 0xd623e9c37d0522 0xd241f744fd89fa) (w 0x2f40ac80448693 0x197632e8220808b 0x1d72382c07d0e09 0x123411047498e92))) (q (q (w 0x1f5e10584508fab 0x10c23ecc22901d5 0x1f7622687db85de 0x15da3efc0a90655) (w 0xcdc19c859d0472 0x1f8e0f7859a8fc3 0x89a3f2c3110acd 0x195412a47e7827e)) (q (w 0x132c2c44655866e 0x1626188859a8997 0x1e1618881ef0f09 0x1aea254c4a902c1) (w 0x6bc22b47e9846a 0x2b424041af84a6 0x7b412944818156 0xbbc172840e83db)))) (q (q (q (w 0x1fae06e809685cb 0x3aa3f6c17b02d5 0x3dc1bf47ef81ee 0xef415682a08fe3) (w 0x1a2c15d47f38786 0x1fd623c86228d17 0x10423fbc1190215 0x1c3a3fcc19d084a)) (q (w 0x3dc0b447458e8a 0x1ff611587d88ff7 0xe9a3ffc15507f1 0x2a42a048018566) (w 0x201605380c49007 0x58a403c2550aad 0x14241b7480981da 0x202625888089017))) (q (q (w 0x2036072817b0d45 0x17de36a812d0bed 0x93236ac2a90591 0x69a407c1550366) (w 0x204620a840f036e 0x772409c15301d5 0x464082481581fe 0x9c440bc37d0706)) (q (w 0x12ae255821c9033 0x1d4240dc1950391 0x56c1f2475182e6 0x12ae2558164903b) (w 0x1f2240fc39106fd 0x129c07848218d4e 0xd7420140f18002 0x6cc39a83c0894f))))) (q (q (q (q (w 0x1e841e984630556 0x1084208840f00e2 0x18fc0d887908783 0x1c41e0844f0de2) (w 0xf062108411081e 0xab61de82ad0785 0x59239ac07d0a91 0x1442a4466f8cde)) (q (w 0xb1c34583589047 0x11dc3a8482588ea 0x209e06985568ea3 0x1602414c2f7081d) (w 0xef2415c5a5014a 0x11dc2e6482d87a2 0x20c60ad83bc905f 0x6c4075863f0272))) (q (q (w 0x1c441486f1089e 0xaea414c411081e 0x12740624833858e 0x1c6e23a871a906b) (w 0x20de156881d0779 0xaea365c6cb0941 0x1bbc0b444d989b2 0x8ac07546ef82d6)) (q (w 0x10443ac86329073 0x20ee0a782268c67 0x4540d881d10425 0x20fe1b0837e907b) (w 0x210608d811502d1 0x11f2421c15b08c5 0xef2422c16f026a 0x212609a884787aa)))) (q (q (q (w 0x212e19b83390b0d 0x21360fe81f301d5 0x213e2c283110ac9 0xfda428c3390af1) (w 0xa6c15c4853879a 0x215e14d82ba90ab 0x77a42cc23501d5 0x814075485b81fa)) (q (w 0x217e08d86b090bb 0xbc604f82f1012d 0x5b2430c13f0fe5 0x105c3b048638cf6) (w 0x2196105825c8ec3 0x219e00c801f02d9 0x7740ec874d8e9a 0x21ae0bd80ea90d3))) (q (q (w 0x4d4416486d82fe 0x113c148873c90df 0x1cf42284871889a 0x21c421882ef04c6) (w 0xb2c13082cc8e7b 0xb3613282c88597 0x21ce0a9815702d1 0x51a43ac2c706ad)) (q (w 0x210443bc16d0066 0x21e608d811501ca 0xfda43dc40906c9 0x139415d487d8722) (w 0x220614d887f8c46 0xff2268c47909a1 0xbf40ee43fd8236 0x221606d88649107)))))))) (q (q (q (q (q (q (q (w 0x1862443c29b0659 0x97230cc469078e 0x11c42e848898192 0x142c232488b88d6) (w 0x7ec228450b86ba 0x5f40fb825c911b 0x102c03881a8911f 0xa6c2e34891836e)) (q (w 0x22560db81d89127 0x5a244bc08d0011 0x1a40d440338066 0x3aa44cc1dd03b2) (w 0x22404f489b81e6 0x50431b489d804a 0xce019816c8c6f 0xac422682ef1041))) (q (q (w 0x4640b642ef88a2 0xe741584821823e 0x32e06587c2913f 0x120a3e1c7ef06c5) (w 0x9523f7c4db0092 0x119c26048a188da 0x216e047885a8983 0x1dd243ac47510e9)) (q (w 0x11d41f548a388f2 0x227e072889e87d7 0x14a22fdc46f0bf5 0x11c43c2452988ea) (w 0x6be23681ae8f0b 0x15a27ec47109f9 0x195202ac0550006 0x35c3c2405788f2)))) (q (q (q (w 0x17de23485f68cab 0x1b423c2c0cd0b0d 0x3f43cc46d18eb2 0x229641080ea8f33) (w 0x1fda453c35d06dd 0x51a454c02106f2 0x54e0b4803302a6 0xa823adc29b0eb5)) (q (w 0x54c1fb48ab8552 0x22be0198052915b 0x22397c1f50e5d 0x68c28f48b18266) (w 0xb1c38b451f8336 0xdfc3c483a88e2f 0xeec01d81448753 0x3f4004403b877a))) (q (q (w 0xef415683e49167 0x22d614d832e87cb 0xf8a45bc29b0765 0x19c05a43e38582) (w 0x22e604581da80cf 0x18ca45dc3b707ed 0x13c41d946338342 0x22f61c3843e89e3)) (q (w 0x113a45fc07b0905 0x7c0ed473f8e7e 0x136a460c1a10f1e 0x216c44b417582ea) (w 0xd8c13a8380912f 0x6840cc84309187 0x89c01886c68863 0x231e0aa8032918b))))) (q (q (q (q (w 0x23261f281570779 0x76a465c3c5074d 0x1ef40ee408d811a 0x14ec26047bd83b6) (w 0x1d8422b44c188ce 0x13cc29c87618656 0x2232466c623091e 0x233e1ce87dd8fba)) (q (w 0x1da2071c41b01c5 0x1f6c228441b891e 0x82c1cc8769889a 0x234e105844c91a3) (w 0x113a42ec44d10ba 0x19a412848d58422 0x7f407981dc84a3 0x77c29081da91af))) (q (q (w 0x61407a816891b3 0xfec1ec82c891b7 0x2942bf48dd87ee 0x197c10e821f025a) (w 0x36a46fc629092a 0x21941218451063a 0x238620f8185073a 0x156a471c4210899)) (q (w 0xa6c37c48e5825a 0x90438c88e08df3 0x239e238860a8e33 0x15b2474c0a70af1) (w 0x1652475c0ef00fa 0x1a3c38948ed90ae 0x23c6077881a91df 0x16f2479c0ef0959)))) (q (q (q (w 0x17fa47ac59b01de 0x11922ffc87500a2 0x44c0b748f788d2 0xdbc20b86e291f3) (w 0x121c284843f0c62 0x4e442346e38be2 0x23ee0b98254908f 0x7623bac1e50ee9)) (q (w 0xe643eb48fd83f6 0x23fe02884ac8faf 0x175636785d50b61 0x18b42ca80ef0b6d) (w 0x1c0d346cf82c6 0x240e0f3875e9203 0x104a3d3c2070f4d 0x19ac3a849058342))) (q (q (w 0x3a436b466b83ca 0x197632e832c81d3 0x228a36bc0ff10e5 0x105c3e7475183de) (w 0x1c7e186871e8f9f 0x21ce081808703b9 0x1212451c3ff1131 0x23120f1c1e903c6)) (q (w 0x1e2413341e9827a 0xf2e15383ca890b 0x1db638d876d1065 0x123c29c84390df9) (w 0x113221cc48f0d66 0x1dc2a446b38722 0x1f563ea84a0918b 0x3aa483c0d30a8d)))))) (q (q (q (q (q (w 0x1a3c3b046df8dbe 0x8fc33f47618cea 0x5b2484c25d0cff 0x8ec484490b808e) (w 0x243643b87fa9213 0x113a487c4f910e9 0x11ea102c425040a 0xa3c1fd49118102)) (q (w 0x54149428f852a 0x6e40df809b012e 0x244e27787128527 0x1f7a48ac01b0fed) (w 0x197c36449178672 0x1284267879c9233 0x1a9c15982668f3b 0x1fc488491b87f2))) (q (q (w 0x247619b84569223 0x69a365c12d0d95 0xf341fc491f80e2 0xd8421384849243) (w 0x246e176891a890b 0x19b419b80af0ec1 0xa6c3a1466d815e 0x97c27583128ec3)) (q (w 0x5340ab83be84bf 0xfec1ee879e829b 0x1984062431387f2 0x13ae096821c87bb) (w 0x1d3228ac51502d5 0x3fc40a81d90066 0x21c40db873c8cc3 0x1cf60198868836f)))) (q (q (q (w 0x129447182910e75 0x1d3616383ee8e77 0x762242c3d30909 0xfda3cfc1b30372) (w 0x14431448698242 0x3b403b81dc9247 0xa4c0eb4925818e 0xfda0ebc1b301ce)) (q (w 0x10642c3429385de 0xcdc2e842ef8b06 0x31c3138164924f 0x115c20b879c8c4f) (w 0x122c3fa453b8a76 0x57c0b685508f3b 0x57e0b8804701da 0xefa494c3610559))) (q (q (w 0xe7414943d787ae 0x102c20688289257 0x56c0aa887c925b 0x24c64258606925f) (w 0x158a1ebc13907ad 0xc1c37e493388d6 0x24ae0c2892a926b 0x77249bc2c70ab9)) (q (w 0x29c2fe49398232 0x24ee1cc83808bfb 0x159a20dc3370835 0x15aa3f1c6bd0fc6) (w 0x31a35ec6bd0da6 0x1cc40b646d380a2 0x5cc2f1493d81e6 0x10ac103844e927f))))) (q (q (q (q (w 0x1f0621087c09283 0x155a4a1c0750139 0x3bc338494588f2 0x251e488867c8ce3) (w 0x201416e82a50092 0x9fc24e832b065a 0x181c25086fd0d1e 0x29c19c87670e42)) (q (w 0xa9402687ee8093 0xcb440282d305ba 0x1a3c13f849d0656 0x1c8430384a10dfa) (w 0x1242026c0a70672 0x1712000c0830002 0x156a041c5cb079a 0x15fa169c55d079a))) (q (q (w 0x76a026c5c3009a 0xce42fe4491909a 0x1fbe1e987a28bfb 0x181a426c9370c15) (w 0x1e8c3784949926e 0x10841df80eb0556 0x79c2a947a38e6e 0x5cc394494b8ac2)) (q (w 0x141426788068e53 0x98c3538942900f 0x13542da494391ba 0xb1c1a48874929b) (w 0x253e19b85628693 0x8d406e495186ae 0x25560b9834892a7 0x3124abc2f50d3d)))) (q (q (q (w 0x29c2c049598bb6 0x21d4329861c92b7 0x24dc26a85cc8ca7 0x15441c289550a7e) (w 0x324322894f0462 0x254c37587a70aae 0x79c48347a781ba 0x255611c80dc92a7)) (q (w 0x14406283391225 0x25762c0895b0b82 0xce4489c9131009 0x2586184867c92bf) (w 0x7723d3c9550f4d 0x10e42b148099012 0x258e076816492ab 0x8e42b0894f12a9))) (q (q (w 0x3743d386970192 0x127440247a78aae 0x12463dd849092ab 0x20224b2c0af0ecd) (w 0x20262a484a100ee 0x140a4b3c94f06a9 0x47c0c34969831a 0x25ae08983f6830f)) (q (w 0x1d4c04a87cb08a1 0x25610081db03b2 0xefc490828d0da9 0x1e744914753879a) (w 0x15524b6c5510f3b 0x1e9c2a880c90f3a 0xe44228479d8aae 0x1a3c152832c8f4f))))))) (q (q (q (q (q (q (w 0xa9619a87210c0e 0x2d24b7c7bb0e59 0x16e24b8c003000a 0x3bc0928399073a) (w 0x1b541fc412581da 0x1405b4973851a 0x2bc2aa49758006 0x25e61ce845092ef)) (q (w 0x61e1fc818707e9 0x114425281191131 0x34c23c853a92f7 0x21642c3453b866e) (w 0x27c0e081230f26 0x241c0f08645089e 0x15242458077100a 0xc7406984790fea))) (q (q (w 0x1e7429d855100a2 0xc1400182768a77 0x14ec2b0479d8542 0x254e23c89528a77) (w 0x25f623c83370871 0x20142b182390a9d 0x25f402887f50916 0x14ee29d855101a6)) (q (w 0x14ec069896d0aa9 0x7cc0cd88b88a77 0x1e060fe878092db 0x113a4bfc477127d) (w 0x543e544318862 0x48408a837e8f97 0x260e0ca85029303 0x15422a5c2c70a95)))) (q (q (q (w 0x3542a7498580a2 0x83e1078978930f 0x178a4bcc12d116d 0x21c206ac47901aa) (w 0xcdc2e3498990f6 0x9240ac80bc9317 0xef40a7803a82b3 0x1044038863e931b)) (q (w 0x247c208498f881e 0x1094359491f881e 0x14ee29d85569323 0x73a4c9c6490af5) (w 0x150c1564995831a 0x100618e84008a87 0x15ea4cbc4090899 0xce42bd4999819a))) (q (q (w 0x1e0e1ed87829337 0x1d0a4cec3390e25 0x14c2278c12d09e2 0x198c22a453189e6) (w 0x1ac608f86b08cc7 0x1ada4cfc19509d5 0x16ec2e1805101de 0x16822ccc5a70b32)) (q (w 0x14447686cf0ce2 0x169e0b88185126e 0x248c2d1899d0af1 0x1ade12e80c901b2) (w 0x1a3c35b85a7083d 0x128424e84b10e42 0x14ec117846509c6 0x123427545a78aa2))))) (q (q (q (q (w 0xa6c1d9851711db 0x26860ca812d06ba 0x11d42d284750b2e 0x17242dc85c1045e) (w 0x11c42b084750e32 0x169e2d385510a76 0x168c2ca88f10b6d 0xa6c09483b291e3)) (q (w 0x6442d480110716 0x206c0e6836f032e 0x121c077850b0392 0x1c8428985450a12) (w 0x25e42c7401186ba 0x1c84289835d0022 0x16844cf85928023 0x121c2cc88f10022))) (q (q (w 0x12c4390865f0a8a 0x80c27440118942 0x14ec2d381298412 0x5c402886708323) (w 0x1274390868f0d6e 0xd7445b41978942 0x65c2c78595025a 0x12c42cc87210a26)) (q (w 0x65436541978942 0x16842c985b70b76 0x3340264197832e 0xc7c3d8404d8afe) (w 0x1320e6c7ab089a 0x151428480ef114e 0x16743ae8576863f 0x1c84347831f0b2a)))) (q (q (q (w 0x16fc3ae857c863f 0x1a3c18f85b70b33 0x1a3c3ae431f8e42 0x170c2e785830e42) (w 0x8b40e68385063e 0x26742c345a78aa2 0x4bc24184db0792 0xecc1d7806105a2)) (q (w 0x9b414d84d3065a 0xd7439085130d1e 0x3bc285822d1096 0x4be077850b04fa) (w 0x15dc20c833d08ad 0x169c097859b0b3a 0x1342478539063e 0x14ec0c88197045a))) (q (q (w 0x1a3c02685990aa2 0x6440cb822d0e42 0x160a026c53b0aa2 0x1c84347822d0eba) (w 0x65c02685c30b9e 0x1360c885510a76 0x82410188390021 0x154402681e1041a)) (q (w 0x26842d540118a76 0x13cc4ce404d8b3a 0x161c1c2836f0a1a 0xd74026822d039a) (w 0x16fc2e785c701de 0x222c106846b0b3a 0x154429d81910022 0x26744cf85788023)))))) (q (q (q (q (q (w 0x197c2a8853b0486 0x1362ad87210d1e 0x134121899d0aed 0x14ec2ad87210d1e) (w 0x4be05280c4809b 0x267c2a84191819a 0x65e390865f0aaa 0x167414d83370e85)) (q (w 0x1a3c2ad81970b1e 0x153a026c04d0e42 0x8bc29d4197933a 0x1712136c04d039b) (w 0x8ac26080eb11a2 0x171c19b85c70452 0x14ec116819684fb 0x9b413e87210d1e))) (q (q (w 0x13629d8011009a 0x157a0cbc64b04b9 0x1c642e2404d809a 0x1972136c5c70b82) (w 0x187c2d280a9025a 0xce432e427d8b02 0x16a42c2858d0152 0x90c2a8827d0e32)) (q (w 0x11c4235826d0536 0x9f6026853b08ea 0x222c349820d0c89 0x11ac008836904fa) (w 0x9f629d804d08ea 0x11d444584010b99 0x9f4026822f08d6 0x4629d83670022)))) (q (q (q (w 0xc8448f80e70749 0x1c64252842111c6 0x4a432d404d841a 0x1444af854e8253) (w 0x4a4064855b04fb 0x1440c842d18486 0x171218fc5a30afe 0xc862db85c1117a)) (q (w 0x16842d288bd0b51 0x26744198580867b 0x1221d7c29b00a2 0x1a3c1d74049819a) (w 0xc7c23284e30e42 0x128424e8243075f 0xb4629d855105a2 0x122c12181910b09))) (q (q (w 0x16340288165095e 0x1a6c07785a90b8a 0x13416886a108e2 0x442a8853b06c6) (w 0x238c1cc841e809b 0x9f418f4191841a 0x36413ec4a1093a 0x12d440243b38192)) (q (w 0x23942aa43c98672 0x12be066854e8803 0x158225ac4710ac1 0x13416884710322) (w 0x14ec11780110a76 0x10940d98410809b 0x264407541918eae 0x6140c1819106c6))))) (q (q (q (q (w 0x16120c8c20d0f4a 0x142e2d485c51006 0x143618082f70135 0x8ec2a884af04f9) (w 0x9740aa818501d6 0x10fc285427d8a76 0x123c390852f0cbe 0x15444c784170a17)) (q (w 0x21431f458d83c2 0x134a042c413060a 0xc1c0428599859e 0x127420b8351063e) (w 0x123c250850b09f2 0x16341ba884b03c2 0xfe41fb82c1070a 0x60c11f815b0d46))) (q (q (w 0x9f4104820301d6 0x442a8853b0322 0x154429d83b3009a 0x1732008c04d1266) (w 0x1702042c47508d6 0x16da0c8c5a5025a 0xeac1c2836b0702 0x9a40c883ed07de)) (q (w 0x58407682bb057a 0x146c25884e302c6 0x9f624784a108ca 0x156c2b185f70ab9) (w 0x24dc1b5c0510aaa 0xeba1d5c90902e2 0x14ec1d584a1093a 0x13400880850aa2)))) (q (q (q (w 0xebe31485aa8757 0x4404283b30755 0x4602685510a76 0x8ac11487250e01) (w 0x227c41c43ab8a76 0x158c46584588767 0x123c30385390582 0xe541cf884b0a17)) (q (w 0x163644582b101d6 0x181c160815b07f1 0xecc445858d1096 0x8a43ab80d90192) (w 0x44026853b0756 0x158c2a5855c8757 0x65c0b880850ab6 0x1341d580110a76))) (q (q (w 0x36449b89308023 0xeac04280110192 0x196a008c53b009a 0x1a9413e404d83f2) (w 0x24dc44c88e300a2 0x13420f811f0226 0x7e412e823d02e2 0x22c3c388b8809b)) (q (w 0x237413186a7032f 0x90c44c8119022e 0x7e4120823d01d6 0x250a13ec0110a76) (w 0x7740d18119022e 0x90c13e808b1172 0x7e4120823d01d6 0x154213ec0110a76))))))))) (q (q (q (q (q (q (q (q (w 0x29431d43ab9012 0x11c42d485850c5a 0x156c13e81710756 0x3240fc82430e32) (w 0x1544008804d00a2 0x23b4282427d8a76 0xf721d5c3590aaa 0x11d42d281911056)) (q (w 0x32413e805105a2 0x14ec0088243009a 0x1f2c04e404d8aa2 0x1a7c045831d03ba) (w 0xfdc14682c904ca 0x6cc075815b07f2 0x97406c8095113e 0x13429d801103f2))) (q (q (w 0x99418381968323 0xb04164802b0756 0x1a8c1fc828d10e6 0x6cc12580e502b6) (w 0x156c0c888b9031a 0x97406c80c9009a 0x154429d801103f2 0x63437d821c8323)) (q (w 0x161c04a812d014a 0x11ac445826d0b56 0x364028819108e2 0x1342a8825d0192) (w 0x14ec00881f907ce 0x14425784ac8323 0x1e7c0eb80ed00ee 0x8ec0b8855104b2)))) (q (q (q (w 0x6440c2818301d6 0x64629d801103f2 0x36412e817106d5 0x75e49b81f90aa2) (w 0x3b42aa812d0955 0x23140ed81dd031a 0x12bc2ad808500a2 0x1544026819103ae)) (q (w 0x13629d801103f2 0x3ac08c808b03b9 0x7e411582b10452 0x60c0c287d88323) (w 0x44117819103af 0x132008c04d0a76 0x2144984191839a 0x64411684af126e))) (q (q (w 0x4629d804d0022 0x1284026c9550a9d 0x12bc0e6c0510323 0x14ec12e85510ee2) (w 0x87629d81291266 0x12bc13ec6250c51 0x15e2168c24300a2 0x24dc168836b8792)) (q (w 0xb460288243095e 0x3142e489190929 0x16942cb882b11c6 0x47c16884750d4a) (w 0x9740c484af00a2 0x14ec1218551043a 0x16744c185ce8313 0xa641df83c508b2))))) (q (q (q (q (w 0x2bc3ea832d024e 0x123c29c862309e6 0x163c024857885a3 0x212c286841305a2) (w 0x8ec0e081b3037e 0x19c42dc4049810a 0xefc1e283ed0b2e 0xa6413481270702)) (q (w 0x1aa415d82bd02c2 0x128423284e50962 0x44c49b80510c46 0x4402480eb023e) (w 0x154412e817102aa 0x62410e80850a76 0x62605787d48093 0xb0425a805106d6))) (q (q (w 0x1c643a98921024e 0x8762a880c904b2 0x9661e889730d55 0x732168c8050a9d) (w 0x12406c85510192 0x87449981cd8a76 0x14ec02480d90022 0x122c3148850843b)) (q (w 0x15e21b5c6230c0e 0x1fbc3d143ab900a 0x8842e48127094a 0x31424a865f0d92) (w 0x1a942d285971056 0x90411e81cd08ea 0x14406c80c90022 0x87429d85510092)))) (q (q (q (w 0xece23a855c839b 0x212c1ab804d0a09 0x734042893700a2 0x12406c80c9043a) (w 0x1d4a024c53b0aa2 0x4a412d80eb029e 0x3aa026c2030412 0x80c33f412984b2)) (q (w 0x876028887e839b 0x80c12c81cd0495 0x14ec0088049009a 0x14ec02482030eae) (w 0x1a9449b821c809b 0x154407586ab0532 0x13410182090022 0x12629d8049041a))) (q (q (w 0x136146878b0a15 0xf1424786e10ac5 0x324445884b009a 0x8b411480eb1256) (w 0x192c117822b04ba 0x18ec0b0404d83ae 0x14ec0268048839b 0x2142578190809b)) (q (w 0x1341178051045a 0x126024853b0aa2 0x1360d985270251 0x32404a888b1045) (w 0x1dc20f855104ba 0x1240fc804d03b6 0x12ba04ac53b0022 0x14425681298a1e)))))) (q (q (q (q (q (w 0x1dc076809502e2 0x7e402681db03b2 0x14ec00880490aa2 0x58c33388f6809b) (w 0x1e14066858100a2 0x154447f81710aa2 0x3b40ed807702e2 0x3ac11d879f0366)) (q (w 0x14ec02481f90cb2 0xaea04ac155009a 0xd5a0c8c83509ce 0x32449b80850d16) (w 0x90414c884b00a2 0x22e40d980eb0d56 0x13404a825d01b2 0x44024855103f2))) (q (q (w 0x24dc1b5404d8a76 0x92c42986a500a2 0x97432280c901b2 0x22c0ee81130232) (w 0x39407381f90022 0x14ec0248551009a 0x1b541318196812b 0xf0c15683fb062e)) (q (w 0xd94117822507ca 0x6840898119022e 0x22c45c81dd0f02 0x2540fc822d01ca) (w 0x14ec0088049009a 0x15c406b85b08023 0x34c068856a8093 0x2564918568809b)))) (q (q (q (w 0x15320ebc7bf0e65 0x238c44c41f981a2 0x1612101c0fb0732 0x3342b2421d8bfa) (w 0xa6c18f425981a2 0x20941ac8505093a 0x13a212dc95d058e 0x103a18fc1f103ee)) (q (w 0x77444c83630602 0x248422e8119072a 0x187c0c283f907f6 0xd541ac82c1058e) (w 0x14416885db09f2 0xc7c20f823d045e 0x20c188856e85a3 0x17940c283f91242))) (q (q (w 0x257c1e482c1058e 0x107c168884f00a2 0x96a168c15d0022 0x117443d898d00a2) (w 0xbf40ed81dd10e2 0x107c4bd8203060e 0x7ec470822f047a 0x4412c815d05a2)) (q (w 0x2bc2d4425b82ba 0xc7e18885a885a3 0x12c424e892502c5 0xdae2f9835482c7) (w 0x96e2ab824304b5 0x12ae2ba83110ba1 0x139e282849d1245 0x139c24e80510755))))) (q (q (q (q (w 0xc7c2b444e78a0a 0x44273836a863f 0x58a273c84b02ba 0x259c0b1c50500a2) (w 0x58c19b836a8a17 0x574008850b0956 0xdac19b84aa82c7 0xbf43aa450b92ce)) (q (w 0x14ee0d981c103b6 0x8fc0ae80110809 0x14ee29d80eb02aa 0x10122a5c23b09cd) (w 0x152c075823f02aa 0x1ff40ae80110a76 0x20e428784e68a77 0x139e29d81f103f6))) (q (q (w 0x44273850f04b1 0xbf449c44e782ba 0x143e0fb8755089a 0x127433a891d075d) (w 0x254229dc50509f6 0xc1c446839d126e 0x143c20b853b12ce 0x143e11684e700a2)) (q (w 0x1ec2d4848101c5 0x52c06380c50c52 0xebc04a833708b2 0x13ec29d849d0cea) (w 0x1440b1850b0a0a 0x4340ae80110a1e 0x1ee27381f7045a 0x44c08f878f0fb9)))) (q (q (q (w 0x201204ac1f701ce 0x58e2c380e380a2 0x57400880951109 0x394073807b0496) (w 0xb043b5448189ce 0x13e41aa83570956 0x143e24a85db0cea 0x1dc10e85fd05dd)) (q (w 0x1c3408c81dd0f1e 0x7dc22b8459078a 0x212c1aa84fb0cea 0x394073824b02c6) (w 0x212c27381850a1e 0x574008848100f6 0x874071884e843b 0x57400881850a1e))) (q (q (w 0x1ec425848109ce 0xd5c16385e481c7 0x92e304821d86aa 0x574008884b01c6) (w 0x440fc848100f6 0x7dc32b407b82ba 0x96c03d855681c7 0x96e11680da80f7)) (q (w 0x16aa177c2c70c15 0xabc1a14459815e 0x139e0d981da8903 0x171a287c0511049) (w 0x25ba29dc5ab025a 0x1eea2a5c1fb0456 0x7c441c45658456 0x7dc07388ce8b1b))))))) (q (q (q (q (q (q (w 0x16de127807a8b4f 0x143a2ddc48f0d5d 0x90c06d450f8536 0x16ea2e4c25d0b87) (w 0xe5415845cf870e 0x18b607281850be7 0x96231fc3c70a79 0x254075464b845a)) (q (w 0x175204ac2290456 0xe640eb45d582ba 0x187623b861c83af 0x23622d3c7190b4d) (w 0x7fc4bd4657829e 0x80e0ff82028cb3 0x241a2fcc4710bf1 0x11ac20d465b88f2))) (q (q (w 0x194e23c86528837 0x103a32ec7191255 0x11c438f466786c2 0x1a2e235891c8cff) (w 0x1ca21a4c4750691 0x39c32c46af88ee 0x80e07382028cb3 0x17f235bc4731205)) (q (w 0x3341e445fd819a 0x19b6235866c8793 0x15f2166c2630599 0x3fc1d446c98152) (w 0xa3e147802a8d97 0x38c2a881810dbd 0x1b862db85508dbf 0x1f7a37dc13502d5)))) (q (q (q (w 0x12ec059821f0ec6 0x7dc0be86608977 0x125432f85408e03 0x1d943964541815e) (w 0x1c7e0c684ea8e1b 0x972392c87702d1 0x1504491472982fa 0x67e0cf808c8a83)) (q (w 0x1b92046c1a30119 0x15c2362c1a10d8a 0xcdc32647338ea2 0x89c09386b88ea3) (w 0x1d9616b84128d73 0x16b23b5c0d31331 0x17c16a477181a6 0x37404c405f85ba))) (q (q (w 0x1e164b2859e85bb 0x5fc3c3c0f302d1 0x1e8e1e8880c8f3f 0x272035c07100d5) (w 0x1052142c2850512 0x1532036c06d00de 0x1bb41a1406f81ae 0xa2632f866c81af)) (q (w 0x12fc1298611043d 0x46c0c544cd899a 0x184621387648317 0x105228ac67b0a29) (w 0x1d960d1866d85b2 0x9da0cbc201032d 0x5cc33447a5850e 0x3bc31846698c3a))))) (q (q (q (q (w 0xa23d8c5970b72 0xa61fd8297023a 0x16422c5c7b10b15 0x221c2e347b18d7a) (w 0x1f2e347832a8f7f 0x16423eac05308f9 0x1f6602885ad11e6 0x16d41e384690eb5)) (q (w 0x1d6e2d8857b0b5e 0x12023eec0af0655 0x18241b54481859a 0x1f7e03e86f886d7) (w 0x23323f7c0d30b5d 0x133c12947fd92d2 0x201625081e71007 0x202613082630685))) (q (q (w 0x19ba406c4ef110d 0xacc06b466f81de 0xdb206bc77d06c2 0xb8c16182c5035e) (w 0x130c30384cf0cea 0x6be25087210836 0x1cfa171c26b05a9 0xabc29b436d83c2)) (q (w 0x1b7e2db86de8a6f 0x1ff239fc2af1001 0x14da3fec0af0662 0x1ff2400c2ab029a) (w 0x1a439147fd88d6 0xe743d9481b800a 0x1ff63fe85628f67 0x1f3e10f87cf08ad)))) (q (q (q (w 0x14a431f84370c31 0x1a42704437858e 0xf1c331888689c3 0x186610088b8878f) (w 0x11b6234846d0b61 0x103a331c2890929 0x1042412c44b06ea 0x13d41ad848d0e3e)) (q (w 0x2bc14d888709e2 0x34403e85fe89e3 0x17fe24e862889eb 0x1bf429480d10ae1) (w 0x1ca610487288e3f 0x36411d823f01d6 0x1d863b085c09057 0x76a387c29b0e1d))) (q (q (w 0x20d60fd81dd1312 0x18a22ccc5990e8d 0x19441968357056e 0x1c84311868f0916) (w 0x21ce1988839815e 0xd1243bc8270d2e 0x1df41b082b30efe 0x1e5e13087968efb)) (q (w 0x13cc03b87af0fb9 0x1d0a3d7c62312ca 0x11e42d842b7856e 0x1384323487b88ea) (w 0x209418244e18602 0x13e405987dc904b 0x2094167893706ae 0x112c198839110f6)))))) (q (q (q (q (q (w 0x86c25284e10842 0x55429b48258ed6 0x10441a281b101d6 0x20941b186dd0efe) (w 0x108437884a50f2e 0x10440d887b6904b 0x209419f839706c6 0x108422584a50de2)) (q (w 0x1e721cbc7fd10ee 0x3ac35582ab0db2 0x12943cb877d0372 0x243a36cc4210de2) (w 0x200c282479d8166 0x13443d87ae8f6f 0xa1c12387c11282 0xe5c36c833f0736))) (q (q (w 0x1084252844b09c2 0x1ff410d833110ee 0x11c4278826c850f 0x171423785c084db) (w 0x11be3ab8536872f 0x22b2270c07d0c4d 0x1a4182837506f6 0x1bb430881b3034e)) (q (w 0xdd60c08537068a 0xd12278c2591071 0x11be213842908de 0x44237826d09e1) (w 0x114c19883750aa2 0x10521bac21b07ce 0xdd41b188111036 0x9b21bac7970436)))) (q (q (q (w 0x1544008836b08de 0xd1429b8181095e 0x114c198837505ce 0xdd61f387fd050e) (w 0x184411e881b034d 0x1df439f834505ce 0x1ff4143821b06ea 0x96443943758f2e)) (q (w 0x1a94257887288df 0x1ff4143824306ea 0x1a940fc821c86eb 0x1c0420f44f18c12) (w 0x14dc1a286ed06c6 0x9b42db46278302 0xcc431385510326 0x189e1f387fd08a6))) (q (q (w 0xd1236cc0af043d 0xf341d3c3a7059a 0x1ff4313877d0e7e 0x235c27446278f2e) (w 0x1a94237808b12da 0x1ff414383750c4e 0x11bc03d855088df 0xdd431386a5049e)) (q (w 0x1ff41438243050e 0x1084378841e86eb 0xa1e3fe828706ea 0x1a5c183876b0df9) (w 0x1cfa1bac331050e 0x1bf2237c7970efa 0x1a5c18b8307009a 0xa1c3fe83410662))))) (q (q (q (q (w 0x1f43c2437586ea 0x60448d44e98ad6 0x1e5c19183750022 0xa1c1768345055e) (w 0x1c0629485808c4f 0x189c35286fd019a 0x189e14383070662 0x7e42a8826d0df9)) (q (w 0x1a9c1fa818108b6 0xc1c229833107ce 0xa441a083170bb2 0x189c3fe8375067e) (w 0x1a9438f426d850e 0xd0418b826d06eb 0xa1c18383310c4e 0xc5c1ba426d8ffa))) (q (q (w 0x9b431383410dd2 0xa1c18387fd0662 0xd44163804884db 0xcaa024c87b06aa) (w 0x123405786d90ec6 0xd0627c80b30a0a 0xd041b1874f0091 0xc7418382f7081e)) (q (w 0xbb41a282b3055e 0x1ff4143826d0842 0x2a425d43518662 0xd8c1cc885c8153) (w 0x90417b840f01d6 0x1ff42108351047a 0x1ff419f828704da 0xd46143826d0632)))) (q (q (q (w 0x3ac0d982f70825 0x1084321839d0d56 0xdd41a0804886eb 0x12618e8421060e) (w 0x1c021a0c93706a5 0x9641a040a98152 0x12438c80a909f2 0xaac18e8421060e)) (q (w 0xbb41988345055e 0xd44143826d0ffa 0xa1c1368319067e 0x11cc2da40498ffa) (w 0x1c82054c6910ba2 0x16bc2bd826d91de 0x144c20b8744850f 0xa6c390863f09a6))) (q (q (w 0xd060248554867f 0xd462c387130b8d 0x16142cd80a70195 0x256c3a440cb8ae6) (w 0x14433743538b82 0x16b4337859086eb 0x494270445b80a2 0x17ca092c5710b2e)) (q (w 0x2ac44344bb81ca 0xc3427982c305aa 0x1fd430384d30612 0x155c2ad85610986) (w 0x158c37583ff0662 0x6ba270c4810e16 0x209c27041af8872 0x17ce40680c489c3)))))))) (q (q (q (q (q (q (q (w 0x40c313c08f0dc9 0x202439f83428c7f 0x19be27083630dda 0x1fe41a1886d0a6d) (w 0x13841b186ed0682 0x1bac2f145378cde 0x19c42c8469182e2 0x5c434880510b5a)) (q (w 0xacc15786eb07f2 0x13841b186ed0686 0x14de41385370aa2 0x2162348c2f90e71) (w 0x68437b86910f66 0x19bc1a087f90a6e 0x13862708363068e 0x138429bc22d0681))) (q (q (w 0x1f8c12844e1868e 0x19be18086e484a3 0x24ea348c90501f6 0x4041c146a781ee) (w 0x4541c0410184ea 0x1bb640383568db3 0x15c4380c07d0da5 0xcc419f470b8b2e)) (q (w 0x16ac2d284690b46 0x11b441785b48e27 0x1fbc16384d488db 0xcfc2ae471f8b82) (w 0x34c3ca433f8e3e 0xcfc23685b50b9a 0x8b419884e108da 0x13841a380490e26)))) (q (q (q (w 0x11b631e8568867f 0x1a0a270c1e704a5 0xfea389c2b30556 0x5a407a87f70902) (w 0x12063d180eb02fe 0x16c42cb80d309c1 0x209c43a44e18b96 0x138405486230ca2)) (q (w 0x8b4054848f098a 0x2414209819d0902 0x1c4c1a182e705e6 0xd1c198813f01ae) (w 0x1b8a054c341067e 0x23ac0e4448183ce 0x7262a284870972 0x7242b3858909a1))) (q (q (w 0x1ec436641c98fc6 0x121c0e485ad0b22 0xbcc209818d0a8a 0x4439f834305ce) (w 0x202405483310aa2 0x8b419f80d71116 0x94a0e4c341068e 0x15aa243c7e3009a)) (q (w 0x121c2d8859109ea 0x44445848f098a 0x72405483310aa2 0x7261a38341045a) (w 0x121e17382f31209 0xacc1df83010cad 0x1cac48283430556 0x68419f80d7090e))))) (q (q (q (q (w 0x2a61a080a90392 0x7262dc83750b2d 0x16ac2cf80d3035d 0x1bc442c41af8dd6) (w 0x1e8417382f30f8a 0x23521bac7130686 0xb9c17987c50de2 0xfd41ce86ba89a3)) (q (w 0xacc15583d7055e 0x61a270c4d10686 0x1e842ec83d70566 0xdd400884e1083a) (w 0x2a40d78809068e 0xcc41ff8049067e 0x1e8417986dc830f 0xd221bac8090686))) (q (q (w 0x34c0b986530db6 0x1076375845b0392 0x107418385290391 0x1c4c1df8551024e) (w 0x61c1ba82b30556 0xffc19886eb035e 0xcfc06b80a90092 0x1a320c3c3470a6e)) (q (w 0x53402883f90582 0xc42282a10aa2 0xc141348277003a 0x113c20981d103a6) (w 0x20041a182e705e6 0x1eb43d980eb07a2 0x14fa0a6c8090662 0xacc40083f50e82)))) (q (q (q (w 0x5343d085d905ee 0xcfc06b80a901a6 0x1440b0414d830e 0x22cc0ee416182e6) (w 0x50439786f3011a 0x12c40b08551026a 0x49c06988750a0a 0xdd415982ab077e)) (q (w 0xcc42cf814d0b4a 0xcfc06b80a90092 0x17aa046c6eb030e 0xf5c39788c1033e) (w 0xd0c15982ab077e 0xcfc054808d090e 0x2ec36f408d830e 0x20d40a086f28177))) (q (q (w 0xacc15583bb077e 0x154411f80bb06ea 0x8b42d5846b0b6e 0x2a406b8187011a) (w 0x12619f83470092 0x2362c2826d0b89 0x120a054c07d0bf9 0x136c025804f00fe)) (q (w 0xcc4402808c8177 0x1dac1988697050e 0x35e019862e811b 0x94a046c08d0aa5) (w 0x1220a6c4810992 0x11bc1d341618efa 0x61e0248797079a 0x1dc26b84f70609)))))) (q (q (q (q (q (w 0x12cc31881cb01da 0x15840f38253098a 0xb9c30882ed031a 0x1e5c0248713068a) (w 0x17940548570833f 0x4435e86530b02 0x1a5c198819f0aa2 0x1440b884ca8153)) (q (w 0xe1c1e48349008e 0x15dc2c98597058e 0xcc40c380a90b36 0x1a5c04681610682) (w 0x1312046c557130e 0x8e41a040a992b2 0x92a046c049011a 0x8bc04641618d4a))) (q (q (w 0x1cea046c0490682 0xbb426841878236 0x96449b86ec833f 0x6be2a885d510f6) (w 0x3ac1ce83fd11c5 0xd8c35381ae8397 0x1bc417b82fb081e 0x8dc15780eb0396)) (q (w 0x67c1a284610466 0x1e420cfc4210662 0xc744a081af8de2 0x2342108341033e) (w 0xbdc323419f8092 0x3ac11286f10397 0x8cc11b82ab077e 0x9b6210834508c2)))) (q (q (q (w 0xb9c17687c5035d 0x10841a0819f04da 0xd041178049011a 0x1241a082390092) (w 0xa6c26c8328811b 0xd8c0c98500833f 0x1e4422f86908327 0xd0402481930466)) (q (w 0x3e43624193811a 0x50c07586f30dca 0xaac38983bf0466 0x121c3be83450566) (w 0x8e4024808d046e 0x64e02481930682 0x1cbc25282f903b5 0x10840d08905046e))) (q (q (w 0x12404681930682 0x23644b81de8093 0x1f1a0c9c1830625 0x1bc20d7c4210c9e) (w 0x244c2bc42338846 0x6c085426d8b46 0xcc029816c850f 0x24540b542ab8216)) (q (w 0x179c47442af82d2 0x49c0e642b38186 0xb9e07684ac839b 0xbb6185830f09b5) (w 0xf2a179c1bd0421 0x225422742f98666 0x14415e41f583ea 0xb0c19a8356861f))))) (q (q (q (q (w 0xca634a88328627 0x1c4219fc3db0ffd 0x1b1a1a0c74f02ae 0x7fc0ed434380a6) (w 0x76c0a78520868b 0xd1e0d086e50dce 0x264a0f9c1f303b5 0x113a1bac0af014e)) (q (w 0xf5e21583a78372 0x26a1fec4ef065d 0x1adc2b0441d81ba 0x1ec2215c5570847) (w 0xff4314445f8fc6 0x19c42c743fd815e 0x1d9a230c6cf0b42 0x196c4cd446f92ee))) (q (q (w 0x2514129899a890f 0xeec1548726895b 0x100c10b85448553 0x7fc079873c8807) (w 0x13460b987728997 0x104a26cc1730ebd 0x20c2270c1c10366 0xddc0b444ef826a)) (q (w 0xec423243f387e6 0xd5619b83548763 0x9b2232c39507f5 0x14406244f790a2) (w 0x112c17984508a43 0x187402884a885e7 0xa1c0b444a982e6 0xb1c1ac428782d6)))) (q (q (q (w 0x446088838e86b3 0x1e9a1c7c4e50c45 0xec2294c6b30fb6 0x10040b243b18536) (w 0x2c095849e82cb 0x1d9c0628221005e 0x1c8432f86230916 0xbe20c853c8017)) (q (w 0x151a095c3610fe5 0x7bc2d88945019e 0x251439044018b62 0x16a40f3859e8833) (w 0x14de05785a4893f 0x14f64a282411115 0x14fe07283db0d45 0x9720cac1950445))) (q (q (w 0x1aba04ac1fb012a 0x63c10f42238912 0x1d9c06280810096 0x2514250848d093a) (w 0x384005418f849e 0x1274061807f031e 0x2e12789450942 0x93c4a2810f04a5)) (q (w 0x38603e89648187 0x190a087c22311f5 0x17ba0c7c921023e 0x135a111c1e500fa) (w 0x122609f816b0226 0x110a26bc0351155 0x1f43354577858e 0xafe02882be8b13))))))) (q (q (q (q (q (q (w 0x25406480850a91 0x169c0238077045e 0x10c22b2c1a10aca 0x1da41d282630522) (w 0x5a2218c1990342 0x16860cc879f10d6 0x208a2a5c5a70a95 0x3442b645a7928a)) (q (w 0x17ae04787b88bb3 0x187633d822502cd 0x18c62a883b30b6d 0x100a321c0e50f25) (w 0x156c2af855906ba 0x105c38c835d928a 0x190c075839d089a 0x74c0cc81a1031a))) (q (q (w 0x168609e85a08807 0x6841b3881f0805 0x1ba43d3440383aa 0xf341df8365053e) (w 0x68420181430d86 0xd72201c1d30bd6 0x105c1b2882d0a96 0x4dc0c682fd089e)) (q (w 0x14a43b4839d01d6 0x16840d081990806 0x4de0ea85eb03a6 0x29c2c184a70afd) (w 0xd74053857c86bb 0x251420c87670a4a 0x100e04285b686bb 0x251431144a7845e)))) (q (q (q (w 0xc1c4a282ee8a4b 0x554075811f08a2 0x74c30e81370aba 0x17ac09e81670332) (w 0x25142a4416783aa 0x1dc0b380470aca 0xba416d416783f2 0x22c0b3855085d3)) (q (w 0x14a649a844e82cf 0x16d22a5c3030705 0x113a2b2c5cd02e6 0xd72174c7d105d2) (w 0x11743da8365077a 0xd7620b822f0f26 0x10c407284a70499 0xd740ea83670a96))) (q (q (w 0x574227801103f2 0x74c0b382250332 0x4dc0c681a100ee 0x1442ee807a86cf) (w 0x1ed4075822b0baa 0x2141b3883706ca 0x113c00881f906ba 0x5741128077031a)) (q (w 0x6640e9813702ce 0x169a09bc2fd0342 0x1dc09b822d104e 0x1a5415f413782ce) (w 0x50c41b41678da6 0x7fc1ce8768857f 0x6de3de81b686bb 0x7721b3c94500f5))))) (q (q (q (q (w 0x3ac0ff835d036e 0x6de09b81990342 0x664075817d0f0d 0x222c11582250dc2) (w 0x4fc1de4199845e 0x8bc0db819886bb 0x8a444d41998456 0x4412d8094836f)) (q (w 0x66447e822b036e 0x222c3704095845e 0x8ac04a81b7045e 0x163204ac19903b2) (w 0x1cf204ac09503ee 0x3ac0be80f303ee 0x6de120823d0333 0x239c25085ff063d))) (q (q (w 0x223c09441f788e2 0x22e2094c5510192 0x7ca12dc1f10366 0x17b437e41f38366) (w 0x96c0db85611116 0x253c2a881290332 0x155212dc551036e 0x11c13e4431812a)) (q (w 0x10c436381b71116 0x4a62a8812904b6 0x24da0dbc23f095d 0x14a12dc2c107f2) (w 0xb1c2e644318c6e 0x171a253c45706ae 0xaec3558221075a 0xb0436a80a506de)))) (q (q (q (w 0x16ac2c385bf070a 0x11ac14683f707f2 0x3b407f8625010a 0x56c3638169008e) (w 0x138c120823f029e 0x125c24c865f0a12 0x2960bc8095092a 0x15543638047025d)) (q (w 0x2540db823f0a9e 0x7c427340a5814a 0xbf43aa8128825f 0x4a6097815d0382) (w 0x29609480a50331 0x3ac2a8865d0805 0x2262094c1fb014a 0x4be1018113030e))) (q (q (w 0x974052801101b5 0x3ac38c812f0486 0x25609481fb012a 0x16dc23582410ac5) (w 0x2560528551012a 0x154404a86a50b6d 0x170c44540db814a 0x14f407580e30022)) (q (w 0x25405285510b6e 0x12d42db409581b6 0x16da06dc7190aa2 0x2942a880db1266) (w 0x25411e808481b7 0x1441a9409581b6 0x19a071c5cd0b02 0x1c92094c67303d2)))))) (q (q (q (q (q (w 0x772097c0eb01e6 0xfea09bc1d9026e 0x7fc09b415d873a 0x2544a2418781f2) (w 0x666210840e812b 0xd520f8c47711f5 0x25403d41fb88d6 0x80e23a835880f7)) (q (w 0x88a146c46b0ea1 0x56c1ae40cf819e 0xd4e105865c8447 0x65a1aac46b0c99) (w 0x1c440d4197863a 0x43e23c810e80e3 0x10e21acc47709a1 0x11c421b435d88f2))) (q (q (w 0xeb6239848086df 0x952201c4730a8d 0x176c262824f128a 0x3941a94437818e) (w 0xbe233802e86a7 0xbba190c3970641 0x11a41e3439788ea 0x10e64a2845a878f)) (q (w 0x116e004801d02d9 0x1e4a233c0dd0141 0xca406344698732 0x11a436c88e2818f) (w 0x16143ae85c48653 0x1bec2a844698ba2 0xb9a239c04700a2 0xb9e0ed81d900ee)))) (q (q (q (w 0x29606d80a50c61 0x87c25f848b0da5 0x4240ee80770aaa 0x37c05e80a312ea) (w 0x44037872d031a 0x1be2a880a500f6 0x1f3a06dc0df0089 0x88429d812d1316)) (q (w 0x31424a865f0cea 0x209c0288945015e 0x3c07844758aaa 0x31429b805b0cd2) (w 0x1332007c5db0da6 0x2bc314848b0de6 0xd9c04a884b04da 0x122c292405b814a))) (q (q (w 0x212c13680f18c52 0x15ba23bc0a50ed6 0x78425285c503de 0x88412982fd025a) (w 0x2941b38095099a 0x176c245865f098a 0x13dc0578629092a 0x154423b80a50ed6)) (q (w 0x10543308362825b 0x634180817103c2 0x87c266825504a6 0x155c052876b012a) (w 0x176c245865f098a 0x13dc0578629092a 0x87e09680a50ed6 0x125434782890f7d))))) (q (q (q (q (w 0x9b4057884b0c52 0x1bf212ac84b04b2 0x1b04244426d84b2 0x55c0d980ea88ef) (w 0x504360868702d6 0x4041c1800901ee 0xd8416c82ff0822 0x11dc43041578cce)) (q (w 0x3ac1ca87f088ef 0x2404368447990de 0x4d411188490256 0xd8423c80eb0d96) (w 0xfdc1db88408447 0xfe445583be88f3 0xf4409a863902f6 0x18bc30882668903))) (q (q (w 0x9d40a9803307b2 0x3dc1fb84bb04e2 0x12961ca817f0d32 0x12fe4508289098d) (w 0x2182268c6630c55 0x1ac41fa44e7857e 0xab41e782a907f2 0x44c16484648553)) (q (w 0xf440758395107e 0x2074132872704c6 0x160613287270efe 0x994393877f1039) (w 0x163600e83048b07 0x1dfc05281a10491 0x1c9c2c183d10eb2 0x1f42ce45a184ca)))) (q (q (q (w 0x24418245b78aea 0x8943f9800304ee 0x168440884770022 0x1c42c183d101d6) (w 0x99413187270b02 0x160616b875905ca 0x17442ba84410b39 0x8435a809c8b07)) (q (w 0x2241828017003a 0x19240f384b8802f 0x86c34585d10b3a 0x12e6445848f0a72) (w 0x12e4425845706a1 0x5c13b830500ee 0x123c29c818d0022 0xd46445862309e6))) (q (q (w 0x115e2c1888b1239 0x123c29783370b05 0xf8c10e44b99116 0xd4422b43e386ae) (w 0x2044247852f0a72 0xbd420b86031116 0x1dfc2c082d7081e 0xb94131875900e2)) (q (w 0x16d40f7862080e3 0x249c19b85750956 0x13424784f907c6 0xc23e43519116) (w 0xc1413b801d0042 0x6841a880110116 0x9941318071014a 0x105c3ac860305ca)))))))))) (q (q (q (q (w 0x1dfc2c082d7081e 0xcc43583a88043 0x22c07f80090f02 0x4408086030eca) (w 0x20f423f40718042 0x1c03487d501ee 0x4408080711022 0x180c3ac82e504c6)) (q (w 0x160416b840f05ea 0x182428540718042 0x1dfc301888b05eb 0x4b2038c071009a) (w 0x16aa1a8c55100a2 0x16a21f1c5c70a82 0x218a22bc56903de 0x14c12583fb1152))) (q (q (w 0x19ec05281f9059a 0x18b4278424b9116 0x14412a44f19116 0x13c4075823f0b07) (w 0x180c25c824b0aa2 0x842c0840f082e 0xc1400380050efe 0x1c4052881100d2)) (q (w 0x92e17282d70eb2 0x204c25cc3f71291 0x14c431816b06f2 0x4433d888b095e) (w 0x13c611f884b01ca 0x13c407581470ff5 0xc1412580110cf6 0x2044002800700d2)))) (q (q (q (w 0x1dfc1728071014a 0x160416b87590c06 0x254c32440218042 0x17442ce899d0b0e) (w 0x188c279841b0b8e 0x180c0d0821b1116 0x160416b840f082e 0x863bf87590042)) (q (w 0x15aa038c64b0099 0x86e2ba857306ba 0x158410d86550aad 0x3ac42c884b0456) (w 0xbfc1c1881701ee 0x68403880210e8e 0x1fc408f80d68437 0x92e3c880d781ee))) (q (w 0x3ac1ca896b06fd 0x584172c23707b2 0x92c40b827104ce 0x86c0d080710042) (w 0x497 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1992356458997280227334),(5,32341164017163529934340122),(7,4605430585475437648380049239355869600447315978),(8,1425561),(11,534853572476707074505929031815),(16,133605831123124),(20,596757224603021240072737587334),(23,563016481593196636),(25,96768768655499),(27,129207784136843),(29,8707921672960638042284),(34,66498447071048940483936394),(36,1990877),(38,12886147105),(42,1425551),(43,562993938248892448),(45,5111746632280409327852005760434190),(47,4206258514807447158807),(49,534854176828936409132123234440),(51,85772310077578),(53,116010826260627),(54,133605830647955),(55,38219767469498446667633506265225920652),(56,12550602785),(61,12281446447),(65,9335169524304802873450),(66,16913399937),(70,824256600089084042),(74,1499265),(82,1581239),(84,176473763954702),(88,102814874558598),(89,3383643),(93,3099395317540994605071),(97,1441187618175131680),(99,508947441970757646),(101,10552654602935479763064),(103,4722659247085215490062),(106,4362469405),(107,601708682897548151300885389446),(109,544755279586624541162086760586),(112,576493191587692569),(113,76171182126805100819505184),(116,1116998273120706712),(120,105557075951630),(128,127008761045127),(135,508966135883227168),(136,33853797224871843798065196),(146,22747295570864065900159205360663762297768324104206),(148,571984822184222738847559286939),(149,1094503917570834570),(150,601709588116155319227438530574),(151,70729023460508926341406892),(155,1121499123901980838),(166,40377896820009012431961455538274091040),(169,8744810635517526139046),(171,1099011915513651375),(172,5111711971772808855189187672096916),(174,1121528812326486185),(175,3288653839),(176,1117024659184517152),(177,10552672603038189740064),(178,11142887365091109683214),(179,333304858486767638),(186,34155253799430815851380785),(187,1612398074985767010),(195,1121499123834757255),(196,8590417962),(197,1080969476101775532),(199,1139543212648169641),(200,360328654267564046),(201,9187564032779745763501),(202,4722884429266077171738),(203,9187433412444143427720),(204,1139547611231699154),(207,481935743167102990),(214,921139219441970303187357958226),(215,76473745663681218024767700),(219,12953428001),(228,72544035498877165318299690),(229,1139547611231625394),(230,6309002671831451385870),(235,136904701657257),(241,1842038771873669164),(244,842270998598623371),(246,11806492703664101392409),(248,1441214007527989280),(249,100617461899414),(250,1121515066753458342),(251,74960263689516097967751182),(252,1245217),(253,193522435817504),(257,193521630511136),(258,1121529912375124149),(263,1121528812863299737),(266,1116998273120780440),(267,3449203),(269,41875712506515238508283213168059285638),(270,106394622792095409355063328),(271,73450877455585364908638222),(273,74962366992199749779972264),(281,1121529912375287977),(293,41210997066862688774477981519310798940),(296,5030488237823817948158127096774670),(298,76171292807286038704881678),(300,10470228001),(301,15839133777),(303,4427619444241717592088),(310,702645113344196696),(311,12323893270796965593160),(318,70372703862798),(322,7416487435122425118868),(323,8486322025807343861928),(324,229264482869307),(326,68727262085152),(327,1085464278494945414),(329,76171514199765411257778348),(338,70373911822362),(340,1085496717980836020),(341,8486322025807343845510),(342,129207784546474),(343,8597218666330316988586),(344,9298244509318241452204),(345,1288131758478589974),(347,1558296054041370639),(351,9298240006267967332491),(357,1966289),(358,1745105),(360,136351925075995),(361,139104126632042),(362,4206235996809310306322),(366,65289078511559944478818440),(369,34458186266644119179288594),(370,76473450461724595799417012),(371,55617340012271044837769230),(372,1121529362283692178),(374,224306345377817),(375,70376328200224),(376,455616342022563348727372857480),(377,75264192533143952200892568),(378,1135043455740805152),(380,4575283480919710171180),(391,183623811121199),(393,193522637053984),(395,14564294809),(397,1040432131049119914),(399,1116994972370542650),(400,931005871798913197877985361976),(404,76473745663675718989996201),(414,7626800101776549144912080545464376),(415,139104395853997),(416,1121528813870252205),(417,96218878394502),(418,1121496924475957398),(419,1094477526070411414),(420,508963938671919136),(424,73450877455585366116630680),(425,136905372475561),(426,563013731270459424),(428,34155991687204313848209440),(430,563016480049340448),(435,105565397712943),(437,1116976279062282272),(438,114857140314786375599358009),(439,563016481458970716),(442,105561438289947),(452,36573880323514957748928556),(455,2744448),(459,7584022560),(464,136905573867689),(467,136905573990581),(468,9150666051479267508390),(469,10552375365458353979406),(470,1042418959786412277015595376678),(471,10552672619530864033806),(472,70375992811562),(473,1966209),(480,9335174031210683580598),(483,4612208498113751253018),(484,70374113124366),(485,37480722275694266527842348),(491,139104932790453),(494,265735469906739214),(496,9335151511563212128460),(497,9298212957725321977888),(498,9298240006267967209642),(501,1657393389933256808),(505,72846377854976078946623658),(510,369335855334293518),(512,1080969471806275609),(513,66524816015392),(514,869295894964699288),(524,3408064),(526,65289078637662383513976980),(527,16980123816),(529,1116928445407166496),(533,1116998264395530272),(535,1117027414004408500),(536,8707921645472108896390),(539,292760366205812750),(540,8486367065094702358570),(544,1693419988129865753),(545,36574175471417936736157721),(555,9150422813657874776121),(556,138550948364315),(557,7342596871089227448458),(559,1116998272919207993),(560,6125867125761287662362824324538382),(562,1085494517749383337),(563,65289078637662383513960584),(564,12766281942468253679736),(566,10552375363259330912270),(567,102263171579926),(569,129204428840975),(570,76171292807308031353634863),(571,1058470169796796585),(572,596758131887767320998675079337),(573,213856219643910),(574,8633913992245169733770),(575,534850550051423518200377278598),(576,132506923163821),(577,224851335921670),(578,76473598089726430331855014),(579,105563586011192),(580,1058448728514699406),(581,3514655),(582,3547451),(583,3383424),(584,6899906536868456636566),(585,3023135),(589,70370891874318),(590,3547423),(591,9150449853946866901047),(592,3539072),(593,238048227098646),(594,8966203115991402406057),(595,940940824627255043727421046816),(596,4169256925423617785888),(597,1135043455740772441),(598,11806780984070716719136),(599,1277985),(600,3547439),(601,3383607),(602,2031745),(604,8707908134670072250400),(605,9298244509318174343337),(606,1085466478122492076),(607,8965680605514351116320),(608,68727597850716),(609,8389328928),(613,1121496924341788841),(614,1059731987519132603201649639450),(615,3547457),(616,1094443433290326030),(617,70375925579858),(618,8389263392),(619,14027415695),(620,4722875425365424463904),(621,224306009833544),(623,3383631),(624,16309174453),(625,3481935),(626,3514703),(627,9298240006267967332527),(628,58035302214915136739008544),(629,1414189110826254383),(630,194069976924186),(631,129207784300717),(633,3514715),(634,508957339119116313),(635,8633913981792560611342),(638,4464634540574997348384),(640,1099011914909311159),(641,70372704010266),(644,3449191),(645,12987642871347265142816),(646,950360687183601812),(647,508965587670917152),(648,3383659),(649,3416427),(650,7121253956603356496011),(652,828762948495417479),(654,1139544862318485724),(655,73448995856160252103032966),(656,157233317150746),(658,3506368),(659,12081045672),(660,9187577528180095549472),(662,76473524293741835720483018),(664,235853633372186),(665,316949224343213723158590046230),(666,7416487435123968778406),(667,131953878499355),(669,9298212957725321977899),(670,16644415617),(671,9335169526511208628397),(672,58827831894048),(673,73450914529229594131062918),(674,3440768),(675,70373106712608),(676,70370891841550),(677,127008760971415),(690,9298239982621621100591),(699,4464621029224211546137),(705,76171292807286038704881711),(708,34154552728568326877610009),(709,6288141257870824840332470433357874),(710,972892978300444807),(716,623996742166783315453441564764),(723,105556270645270),(731,1135007171857055767),(733,576527279736946744),(740,1139516820946288792),(743,4722911480553876947000),(745,105560699969583),(747,183626025746502),(748,126454038577185),(749,3383583),(751,1117019161626460249),(752,8486186887577791701081),(753,70373106647072),(754,1117024659184681049),(755,157234122457110),(756,10552654605132086386710),(759,38688024556625685391785998),(760,3449209),(761,481935739811217422),(762,1117012018828288152),(763,309519165923712734181814820878),(764,4464634531778367258656),(765,544999334170386520),(766,70374649995286),(768,3088512),(770,56221766037669437796352171),(771,70374918848544),(772,2891904),(773,70374650413088),(774,824256599686439062),(775,100617260703894),(776,139104530112690),(777,9150666051479267770566),(778,119311240405195),(779,170976205783054),(780,136901480038553),(781,71334740879533037279838348),(783,131951865233501),(784,576527280542253112),(785,3506304),(786,2351232),(787,1094477526070509703),(788,157234122457102),(791,1094477525801844870),(793,76171477315281164759933111),(794,8892375605098747134086),(795,1062978716488294539),(797,166578159304718),(798,157233853964302),(799,1094501715594895495),(800,38688024570137584859349018),(802,136904768422041),(804,86319984803898),(808,3514721),(812,9335174016363987919017),(813,532536),(815,3416379),(816,1040432681274704047),(818,38689795678261536532856864),(822,133605830836371),(823,1094490720478617766),(824,4722830383871055749134),(825,1040432131183337622),(826,3416445),(827,136905573728409),(828,9187573042176412975271),(829,106114953126063),(830,213310893555784),(831,193522167259168),(832,1058448728581857446),(833,1062978718233223343),(834,1139547611231699122),(835,1094504467595583658),(836,1040432131049119886),(839,3416411),(841,9298280537558256320614),(845,136351656714294),(846,128105185681580),(847,116560246309013),(848,136354877939814),(849,9150670557827942449320),(850,16644964481),(851,1121523314097250473),(852,3481969),(853,15772237997),(854,1035929631336022183),(855,1657386792527601711),(856,128105185681579),(858,6899915548466227757198),(859,544971292731113504),(860,3793251349085214679062460162637838),(863,138550948733084),(866,73450729886136376067539078),(867,11745468558),(868,1035913683047768091),(872,9298276039463032750258),(873,157233317150742),(875,1067480117562171565),(878,9187577558973267247304),(882,1094477526070509718),(883,1094477526070542490),(887,792729753094414482),(888,136905573990569),(889,12282159242),(890,1135043461982658740),(891,1094498968359362743),(892,481935741623205910),(894,70374918914080),(895,70374918864922),(896,1288059733152104473),(897,8389279818),(898,2066283061724913541134),(899,15906275496),(900,1441220604597829664),(901,86447051359340069157986336),(902,8486331036855090684078),(903,1630371792169033826),(904,1121528813870252208),(906,8523206506205483950226),(907,4722875448457316319264),(908,139104932995265),(909,202317723697256),(910,8966176068551893532811),(912,3408000),(913,8486475166888049688710),(915,129758144512204),(916,869290946692645017),(917,623996742240588306150480822446),(919,136901614297260),(920,824256049930616982),(921,11806997154655686754369),(922,576490991020875790),(923,1139547611231781084),(926,828762948562706598),(929,190221686227003),(931,9298276039463033012434),(933,98417969029258),(934,1657395039200673840),(937,1139543212647907498),(941,76171182126824894981734459),(943,576496490189815840),(944,12766227891567956033595),(946,133605830877331),(947,70370891874326),(949,12886179873),(950,111233498888057286883606542),(951,1139543212648317132),(952,126456722931745),(954,1441222253865263129),(955,132506655146185),(956,224851335962634),(957,136904701657289),(961,139104396050605),(964,127008761258150),(965,1085497268072095913),(966,10268893322),(967,1094477526137757862),(968,139100771745960),(969,16980074664),(972,73146875099735434166681735),(973,136905573728345),(974,190772851474464),(975,1085468127255675049),(976,16711885004),(978,128108541304966),(979,1121528813870317752),(980,1139541013624946888),(981,1121523865061171353),(985,1121528812863414441),(987,1589841041568497696),(989,842273747646120104),(991,12766281934764289785882),(993,8634098642579275219111),(995,76473745663681218024734920),(996,1085497818096500936),(997,229254349078554),(998,4206258514807447158802),(1001,9150666051479267909830),(1002,8633913992245169700998),(1003,1121523315305357481),(1004,569510453225519528251844984854),(1006,190221686292539),(1007,3948017595378846400537),(1008,102816551772214),(1010,819738703186042934),(1011,1058448728716075162),(1012,12550733981),(1013,58035228445966990077755528),(1014,1085463729074946190),(1015,128655746220065),(1016,1044962122311000233),(1017,129207784259722),(1021,1040428282691272873),(1029,1896072624640639014),(1031,1135012671227568284),(1032,8966135548799832473746),(1033,130304208887976),(1034,1040432681274695830),(1035,8523413684433464967302),(1036,8523413686082732408966),(1040,128104850071694),(1041,70371898556438),(1043,1572897),(1044,9187577560622870315190),(1045,106114617417881),(1048,129207784284330),(1049,183626025746446),(1051,1135039063265132714),(1053,102816283992218),(1054,1116998273120755879),(1056,101716571013289),(1057,139104597278893),(1059,1139539913509134509),(1061,16912711773),(1062,131949985988640),(1063,1116978479696125980),(1064,102265051127866),(1065,1139543212648366256),(1066,183625623142470),(1067,183625623142414),(1068,102816418168989),(1069,100617260753031),(1071,101716906614955),(1073,869293695874416782),(1074,1121502421899878560),(1075,96768768532615),(1076,1085497264984948905),(1080,9187577558973266985127),(1082,193521630543904),(1084,1053944579802652841),(1086,1121528814205984944),(1088,70375925481486),(1089,119309361143974),(1091,190222693007386),(1092,106115221553185),(1093,16913465473),(1096,134704335896755),(1097,138554169589835),(1102,7969822195093433688199),(1103,9298280541963685331113),(1105,6863017558368784269427),(1106,1049437680969285774),(1109,14027415690),(1111,792729752825880710),(1112,788225054022451334),(1114,190222692925466),(1115,199018786078762),(1116,101167352135833),(1117,8892389116999019921579),(1118,113643749955257346237980728),(1119,1841985993033531402),(1121,1053969871388590215),(1122,83021718093838),(1123,96218878623883),(1124,9298240006267967250602),(1129,1121530463204679849),(1131,824254950418882710),(1133,8892199934474763706503),(1135,70727916097346673060347918),(1137,1139547611231748280),(1139,66526359715872),(1141,8486186851289478258711),(1146,9150620988537844391975),(1148,797233352721899662),(1157,96768768655375),(1158,579425760714622238660811366566),(1160,213858702778378),(1163,190221015015453),(1167,9003105606937009897652),(1169,157234122580000),(1171,138555109081181),(1172,1094503917571121322),(1174,9187573052623585460403),(1175,136905372786861),(1177,2064513),(1179,1966161),(1180,1049439880529387670),(1182,824254950418858126),(1183,576522879072854048),(1184,1139547609419391129),(1186,1572993),(1187,3099395317540994605066),(1188,131949986021408),(1189,136351656190009),(1190,1135012664582864928),(1191,2064477),(1192,1585405615890104352),(1193,8120705079),(1195,134702188167317),(1200,1747463181846544456),(1201,1360178899841269774),(1202,70372703862806),(1205,1085497268139008167),(1208,10470252679),(1210,12483518599),(1211,1523739),(1214,68727597441056),(1215,62126769430560),(1216,127008761127081),(1218,1425423),(1221,138554169442397),(1222,1062978719843827886),(1226,1396214294466838550),(1227,9187573050975391776947),(1229,105563586011200),(1230,23220543517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968144,get4 s1968144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac13384771031 0x68401088470a86 0x9c43e983048837 0x1241f082670816) (w 0xf860f5862084e3 0xf842ca850f0b2d 0xa6c0b344f18622 0x13c42cd85c500fa)) (q (w 0xa6c1c785d682cf 0x165a278c56f0ae2 0xc441f085950e2e 0xce411c858487c3) (w 0x103c20b84f107c2 0x984309826905fe 0x68404886a504e2 0xb941334339834a))) (q (q (w 0x8420d83390eee 0x86e125821b00e2 0x92e20784450609 0x92c17b840b089d) (w 0x3ac1be822b0422 0x6940d0809103ae 0x212c2e9834885cb 0x8ac12c855101c6)) (q (w 0xe141c88379118e 0xce411582f28673 0xb9417d82ff0332 0x18bc13388590a86) (w 0x86c0eb877b01d6 0xb7210dc1a10042 0x21644ab82e58056 0x1dec1be87ab0606)))) (q (q (q (w 0x119a179c1d7063a 0x8ac42c89570056 0x103c179844701d6 0x86c0eb831d0ef6) (w 0x216434f82e48057 0x3ac01583010456 0x840eb877b063a 0x8dc3a3402b8436)) (q (w 0x1a7c06e883d0a1a 0x8442c88c70456 0x86c31780eb0022 0x86c00880d70056) (w 0x1fc408f87fa8057 0x122c028863c81af 0x3b403e8995096e 0x15340d085530706))) (q (q (w 0x404008855104ea 0x34c4a8402b8056 0x86e34985b5058e 0x13e410d83eb0ab9) (w 0xe1414d832f0166 0xcaa059c83b0146 0x262c3f785c10f3a 0x146c41d80a30166)) (q (w 0xb3c1158369091e 0xbfc1be8391010a 0x4aa059c237082a 0x10cc05980370272) (w 0x464075883b046e 0x104417f837d0706 0xae010802b082a 0x24dc2ab80570ac5))))) (q (q (q (q (w 0x5c4059c82700af 0xd601a851502d6 0xd4165815b0569 0x3ac001803f102e) (w 0xd61c1837d0232 0x1440fc863b02c9 0xcdc0cf85a2807f 0x14dc02882c7015e)) (q (w 0x1a141c8803f08b2 0x1c5401a8008807f 0x111c0ed86850202 0x1dec13383010822) (w 0xe0c1be83910042 0x12420a82d905fe 0x4401f8550806b 0xdf407682cf006a))) (q (q (w 0xac20a82ff0706 0xd40a78928806b 0x3ac010877b04ce 0xbfc1c1837d0232) (w 0x4410c4035882a 0xfe052867303b6 0x1c6a080c0af1169 0x4042e087dd05f2)) (q (w 0x123c28d87210d1e 0x9bc0f184dc82cb 0x169414d843f058e 0x5942d185a90b1e) (w 0x188c2a284e50be2 0xda413c83930d4a 0x117c2564165870a 0x1dac06e83570a1a)))) (q (q (q (w 0x194426782c10426 0x188c250833f0482 0x184c123853d00ea 0x3ac229814902ca) (w 0xbfc1c1837d0232 0xe0c08c803f059e 0xfe18082ff06fa 0xfc11183d51319)) (q (w 0x46407580350da2 0xbfc20b837d0706 0x8420a841105b2 0x56c34340358056) (w 0x15042d2403f8276 0xfc23a413b8b82 0x3ec07581030012 0x2941c180ff0aa2))) (q (q (w 0xd417f82d9034e 0x3ec07588430056 0xbfc44881a70706 0xd4015804905b2) (w 0xea40ea8270807f 0x3941ed83df07aa 0x52600883508207 0x53c0aa86870636)) (q (w 0x40e2108103048e 0xe0c223830303b9 0xde4228416586fe 0x92c1be419f85f6) (w 0x5940ea81d1033e 0x152c0ee4165881e 0x40c075898101f6 0xac01081650866)))))) (q (q (q (q (q (w 0x40e01f840f006a 0x59c064825d0099 0x51c06b855109e2 0x2bc1ee40d78d4a) (w 0xec029882082cb 0x48c04e80d7090a 0x105c0758395023e 0xe0c134837f0842)) (q (w 0x14446f84f68077 0x5543b581690aa2 0xea41548241029e 0x63401d80e5048e) (w 0xee3c482670842 0x48407582410425 0xdfc1c182fb0076 0x19400380050042))) (q (q (w 0xac081881100d2 0xfc2078421006a 0x1a61a181048077 0xe544b5410581d6) (w 0x1ddc13383d9020a 0x9a409580d682cf 0x3dc1be8011028a 0x3944c081190226)) (q (w 0x108401d8167020a 0x1420784170042 0xfc0818811000e 0x11c12a403b8056) (w 0xf1a06bc6c7047e 0x168c2d28579014e 0x8fc06f40a78b56 0x15442c18041017a)))) (q (q (q (w 0x2f602487d50022 0x1a405e814f0255 0x75c3bd80eb04ce 0x1b4032803b0e8e) (w 0x40c4088005000e 0x840158035007e 0x9840ad87268057 0x13201ac0e5074a)) (q (w 0x1db201dc0c910ca 0x13e427f84df0d52 0xec092803f90ea 0x48c08f8051129e) (w 0xd41f280eb024e 0xe1401580110aa2 0x31201ac829088e 0x1c6c291849d064e))) (q (q (w 0x1a614c83bb078a 0x1a40c8833708b1 0x3842b84069858e 0x1a4036c5970b4a) (w 0xfc0364069810a 0xa1a034c08500d2 0xec05ec0eb026a 0x139c0fc80688207)) (q (w 0x41635888c880d3 0x4964ab866d00e9 0x16c201fc94f007d 0x4ae2e685a509a2) (w 0x32409280d9007e 0x1a43c6809d013e 0x11c27388290042 0x46409188210066))))) (q (q (q (q (w 0x111c01a8105017a 0x20a40158385088a 0xfe42f88c8806b 0x209c22883071099) (w 0x1a6042867b007e 0x182c06cc2c700d9 0x114432283070206 0x922081c4e7010a)) (q (w 0x2f407281030416 0x1a601584e700d2 0x21421c84a90391 0x78401f820b0076) (w 0xfe07283e5024e 0xbdc20a82250c09 0x3941f2803f08a2 0x1a42a880110056))) (q (q (w 0x20c40a780ea807f 0xd601a803f01d6 0xafc273874b0fe5 0xd43688433123e) (w 0x61c07540358042 0x1fcc004872b0272 0xfe15f81a10a02 0xfc034c0a50491)) (q (w 0x8401580350eca 0xeaa01fc837029e 0x13bc12441038c52 0x29401f84e7020b) (w 0x2940824035806a 0x240c38432807f 0x1052091c7650a02 0x15401183010e96)))) (q (q (q (w 0x9c13984510d5a 0x48c01582670f42 0xe7401087f3028a 0xaa439383d101d6) (w 0x69420a4123806a 0x12c44b1413585b2 0x15402885050046 0x9cc18080710a16)) (q (w 0x99c3a3888b004e 0x49c09a80090246 0x3ac01087f3028a 0x44154872707a2) (w 0x922011c0350aa2 0x3ac48f843306a6 0xd4154872707a2 0x1a401181430042))) (q (q (w 0x1c9c1e880230286 0x922013c0350552 0xf4401b80a50e3a 0x8c01a82a90e4e) (w 0x137c27c850a80ab 0x7e4028888b0576 0x155405781908247 0xb04091892d044e)) (q (w 0xbfc02881f90052 0x4401b855105ee 0x3ac0108267073e 0xd4154872707a2) (w 0x15401383c30532 0x18d2013c0230006 0x1e8422883050236 0x15404880270e8e))))))) (q (q (q (q (q (q (w 0xc0038267073e 0xac01080110046 0xaa439383d101d6 0xd4c0824023806a) (w 0x11dc010891f0866 0x1c9c1e880eb0046 0xfa013c0350552 0x3ac011802708ee)) (q (w 0xd4154872707a2 0x1ecc08988828047 0x1cc2013c89f03fe 0x48449c40298226) (w 0x1d1c18080290562 0x1d32013c0e5004e 0x1aa4028812b02e6 0xec1c286d30932))) (q (q (w 0x15443a3807b08a2 0x1dc04582fd0602 0x2543c781dd025e 0x8c01380e5014a) (w 0x136409540358042 0x154403d804d00a2 0x7f40ff8633025e 0x394052809503c2)) (q (w 0x1bdc18086c4806f 0xac07c80f300d2 0x19bc37b403f81ca 0x114408f803480ab) (w 0xc0420a874703a6 0xd601f802105fa 0xd4014803703b9 0x8c0108027007e)))) (q (q (q (w 0x137c163830e804f 0x14409581f1098a 0x29403d826903f2 0x1544019845a806b) (w 0x11241008305006a 0x1d94010840f0e8e 0x87a01ac1dd00aa 0x5b405b804701b6)) (q (w 0xde05280490066 0x14409582c706b1 0x154403d80a503f2 0xe141308073006e) (w 0x8422586dd0402 0x7843b280230056 0xd444882f703ba 0x186a01bc1df00aa))) (q (q (w 0x54400982cb052e 0x54c1518009028e 0x44019816d02d2 0xbfc01b82190746) (w 0x84024803505ee 0x1d9405280230056 0xd60ee8055004e 0x86435181530021)) (q (w 0xfe0a78168806f 0x37c028815900b5 0x16e0528049104e 0x56405180a904a5) (w 0x209c06f8051025a 0x1cc01f855100f6 0xd407580370402 0x8c01580210092))))) (q (q (q (q (w 0x9c0528765012a 0xd60ee81e100aa 0xd201bc031016d 0x11201ac0270a4e) (w 0xf402080df016e 0x53c0b4806e807b 0xac024803d02aa 0x1d940398055014a)) (q (w 0x10540e9802701d6 0xd404580210602 0x11f4099816e807b 0xd4410f80470083) (w 0xd404580eb007a 0xd6013802300aa 0xf60ea83010829 0x2bc12b87cb098d))) (q (q (w 0x5ac05381710eb6 0x3f400481330fda 0x105c0f08351014a 0x10440ed80eb059e) (w 0x9c3b28095082a 0x1dac4258035007a 0x8c10f8047014a 0x2244227836a808b)) (q (w 0x1dac425809505ee 0x190202ac1d1014a 0x29c0b8875b015e 0x3f445887ed02d6) (w 0x3ac20b8985014a 0x1140c68055081e 0x254011821f008e 0x212c01a80270eca)))) (q (q (q (w 0x1c8a022c0a50ed6 0xc7432282950816 0x10cc10081970c32 0x3f401e802b0042) (w 0x107202ac0350022 0x104420781d105ee 0x8403a804500aa 0xd401e8765014a)) (q (w 0x3ac3f680b2808b 0xff202ac16b02e2 0x1a62d585c70536 0x16ba037c33709a5) (w 0x1bc053c5a309a2 0x154023882700d2 0x104420782cf0a3e 0x9c05280950046))) (q (q (w 0x15601a801101fa 0x191420587a50609 0x10cc1008619063a 0x8400880fd00aa) (w 0x15601a803d0056 0x37c0ac80370d8d 0x25d402d4037814a 0xdc2a881090006)) (q (w 0x8c015804901d6 0x1cc0228035004e 0xe3b2802100aa 0x2d44b881e90211) (w 0x6841a380eb10b2 0x9c01a803d0006 0x181a001c02b0eca 0xd649b8027929e)))))) (q (q (q (q (q (w 0xde1b8827b04bd 0x41c085801b0d8d 0x6e07280030056 0x11c02880410aa1) (w 0x19d427c84a68083 0xfa022c4950bb6 0x181a02ac01102f2 0x16e0fc808501b2)) (q (w 0x6c02a81f9004d 0x171c22c85f280d3 0x64c160806908d6 0x7e4011804100b6) (w 0xc48f843300aa 0x1064a7801b0042 0x16e002800700a5 0x5540ad825b004d))) (q (q (w 0x1060208945104e 0x203c12d89450c0d 0x8d442582590456 0x1a6020883b02b6) (w 0x1442a8813102dd 0x8ac026849b008e 0x1a405180410036 0x6c11589448037)) (q (w 0x554143401b8082 0x10400d80110262 0x6e001802b01ca 0x27404f80b90d3d) (w 0xc04075811b023a 0x84368874705ee 0x1eac0c540418036 0x10434e831d0c8a)))) (q (q (q (w 0x224c41940418036 0x215c2ad40698b9a 0x11c31184e5126e 0x8c042804102da) (w 0x2fc15d40418022 0x253c30388870536 0x188c27287210d1e 0x1662037c55b08d6)) (q (w 0x3ac4a7817f02ba 0x158c235806f0582 0x84020806f8ab6 0x106008801b0046) (w 0xb3c2b8889f0e8d 0x15bc14d87031066 0x18f4235862309ca 0x188c245867102e2))) (q (q (w 0x222a039c05108d6 0x2a64a2808506a6 0x15d4068807d1046 0x17642458700816f) (w 0x11ac03986230ada 0x21401a4073816e 0x154c039855100de 0xac01080eb03f2)) (q (w 0x10400d80030046 0xac40428948806b 0x8b442581130232 0x79c0f2825e8083) (w 0x2154199854704d6 0x16d41cb82c70626 0x262c19b85bf0b3a 0x21d4311865109ca))))) (q (q (q (q (w 0x1f32037c6230ca2 0x1c0c196827f00c2 0xc4c19b81fb09aa 0x1bc2e085cd0536) (w 0x1c84311868f0ca2 0x44c15880850082 0x10607583ff0232 0x3ac08c81130561)) (q (w 0xcdc1b785b280c3 0x1343f785b50c8a 0x464089811504ba 0x157407580d30192) (w 0xac01a804100c2 0xd600d80030046 0x44c08a86450075 0x209a01dc0eb0232))) (q (q (w 0x7e2020c0c910ca 0x10408f811b0c8a 0x18616380268083 0x2bc311829b0a61) (w 0x1842d285c10b9a 0x10604280eb0082 0x12c42a8805108c1 0x227c250817102fe)) (q (w 0x10cc02080eb0152 0xc00d8035123e 0xe01580210046 0x214412189530b3d) (w 0xcbc057858f0b52 0xa6c39084d30d1e 0xb8c42a401b896a 0xd3c199833509c6)))) (q (q (q (w 0x1f42f386f90932 0x16c0b5402381a2 0x8c2b98011006b 0x11c434d81850b52) (w 0x8e02c89450d42 0x16a201ac17f0069 0x13ac2b4858f0882 0x17c401a80110aa2)) (q (w 0x8c39085450cbe 0x20440c68007028e 0xffc00d82cf082a 0x259433f89468037) (w 0xa742bf82430fde 0xcbc48b8333066a 0x8e23880af0fba 0x204400381470069))) (q (q (w 0x15bc0088023059e 0x1a3c32885f10882 0x11c439086230a8a 0x6c2ca85a30b8a) (w 0xc48f842101d6 0x55429f40078056 0xac48f8421000e 0x1cdc35140078006)) (q (w 0x12407283db02aa 0x17a200dc0030056 0x122c0fc805103ee 0x154403d80110a4a) (w 0x77403b82c1014a 0xfdc35181190242 0x7dc2b0402387f2 0xfec0fc80510582)))))))) (q (q (q (q (q (q (q (w 0x4413380eb073e 0x4bc01183d90aa2 0xc010802b0036 0x1ea020c0070047) (w 0x22c2a881f90bc6 0x5c404a802902fe 0x1c00d804101d6 0x1f1c1d080ea800f)) (q (w 0x12400d80070842 0x8a003c0030042 0x6c0d780eb0052 0x103c48f82f70602) (w 0x840248007082e 0x1344bf40078006 0x6c39985ca8037 0x25403d84a1099e))) (q (q (w 0x179c2cf401b814a 0x1dc31185e30916 0x4bc0b8802903f2 0x29404a801b0aa2) (w 0x22c46b401b81ca 0x1c00d40238022 0xbdc32c401b8046 0xc00d81990083)) (q (w 0x18638387368037 0x40c057848b0999 0x11c01e84f70aae 0x1dac0a4816b02d2) (w 0x2541238155029e 0xb1c440403d814a 0x1894081406f8b4a 0x6c01e80ea80e7)))) (q (q (q (w 0x178421f401b8006 0xf62a285f10c42 0xf42cd80e10ae5 0x15142f8833d00da) (w 0x117c026803d8d4a 0x247c210802b082e 0x1b600d80070006 0x1d0a05bc0d30b65)) (q (w 0x167c14d85fb069a 0x2dc06987ef0b62 0x1a94390868f0ee2 0xb5402c8810816f) (w 0xf2c08082cf00b3 0x1c6c1f7814b054e 0x2fe1ff8875058e 0xaf42de815f006d))) (q (q (w 0xa9c05f827b0cfe 0x1c84347871b07de 0x146c2a2850909ca 0xe5c17082c7091e) (w 0xde311865110ea 0xa0405fc31304bd 0x127c2c740d38876 0xdc17080d281b3)) (q (w 0x188c3288875072e 0x16c40f385ca81a7 0x36e06c80d30b2e 0x14dc21f838b0015) (w 0x16e42cb85b10b96 0x37e2a285f1067a 0x16b407ec0af0015 0x17c445e838d0b26))))) (q (q (q (q (w 0xdc14080bf0a8a 0x15142f8833d0642 0x194443a839705c2 0x36c19080df0c46) (w 0x114c0368093016e 0xac2a285f1082e 0x6c48f84210d4a 0x179a036c0070006)) (q (w 0x164c18986290176 0x2bc1a68886816f 0x22f41868309016e 0x122c390868f0c42) (w 0x15142f886230ca2 0x9ac19a8058816f 0x215444382cf05be 0x2dc2de80af0202))) (q (q (w 0x1c8434783ff058e 0xcf42ae862309ca 0x1a942a285f10642 0x1d84121861e80b3) (w 0x32406940b78b4a 0x4412080eb0e52 0x16405b84530126 0x108435287210d1e)) (q (w 0x182a049c91f082e 0xfb421d81711112 0x784247851b0e36 0xdc42840bb858e) (w 0x10f4064831110ea 0x19440b883e904ba 0x1a942a285f10c46 0x182c066857c806f)))) (q (q (q (w 0xdc1f7843b070e 0x114c16382430176 0x784352848f0a36 0x1c843478059016e) (w 0xde20b84210d4a 0x16a404982430195 0x1b4311848b006e 0x247c21086a50056)) (q (w 0x1e00180070036 0x11741de81270311 0xc003891f0d4a 0xaa43b7401b8aaa) (w 0x11c03b893c806f 0x1dc49e898480b3 0x1b613e8965008e 0x167c22b831f0b9d))) (q (q (w 0x294352806d0b4a 0x16e42ef839680db 0x2de0f784428127 0x294026806d0125) (w 0x248c24986ae80db 0x7b418981748127 0x1aa426284f907da 0x2ee16384990bb6)) (q (w 0x2ec2f480590c51 0xbbc18580930aa2 0x172c2b9826704f2 0x13403685a90b66) (w 0xf141ea80eb0046 0x29401b86a50e4e 0x102c2c6893c80b3 0x8c42d808f0646)))))) (q (q (q (q (q (w 0x53c14f80eb0012 0xf4c23183bb131a 0x1d9402c8261055a 0xac01080490036) (w 0x6e0018007006e 0x6641e0804100c1 0xc02480070036 0x18417b86f0800f)) (q (w 0xc02484210332 0x16cc2c485728037 0x1c12020c59b0b96 0x1662c8856b00a2) (w 0x43c26284b30b15 0x117c020805904a6 0xdc23b80110aa2 0x6c2808411031a))) (q (q (w 0x251423183c50056 0x12411782390ed6 0x16201bc003000e 0x266c26940418cb6) (w 0x251422f865b0b5e 0x44420841c80b3 0x89403a803700b2 0x1044280822f0472)) (q (w 0x1c09a80030042 0xde18082cf0036 0x2d401888f90ddd 0x9416e4031844e) (w 0x494018813d0012 0xc0400381350042 0x8e400880370816 0xc11780070006)))) (q (q (q (w 0x11042b54059800e 0x131412985910b66 0x25142a2848f0be2 0x642030c76b08be) (w 0x8bc030406d858e 0x105c003800300c3 0x15dc2d8408f8036 0x2ee2d685b30ad6)) (q (w 0x11c40c8829b0105 0xf9c062848b0c46 0x16411c808e8107 0x16601b80070006) (w 0x102c02c860d0dc9 0xde0038301006e 0xfec1ec82830591 0x2104008405987ee))) (q (q (w 0x23e1178225042a 0x1bdc20a801b0006 0x18a05fc007006e 0x8bc08e806381ba) (w 0x32600880330472 0x33620a862f000d 0x45c11c822f00c5 0x8404480cd0192)) (q (w 0x2fc00380370006 0x8e43b5804080c7 0x117c2a88089831a 0x1054001822f02da) (w 0x24400c801f0036 0x4d401b86f700c6 0x117c04440c9800e 0x10540018551045e))))) (q (q (q (q (w 0x6c00380370dee 0x1d7c05d408980c6 0x5fc4a2845f03f2 0x3240b8808910c6) (w 0x18c048801f0032 0x1c01b86f7026a 0x18200cc02b0036 0x103c20b80030472)) (q (w 0xdc00d80070dee 0xa1400b8276803f 0x7c0088239024a 0x103c05f8019060a) (w 0xc0158021006e 0x45c3f54017800e 0x4743f5401982d2 0x49411782fd0032))) (q (q (w 0x23c11280210472 0xbdc20a86f7081e 0xc003801b002e 0xfd432d80ba8033) (w 0xc8c2fa845f0522 0x64008401f8ed6 0x8e4117845d003e 0x6c001802b0042)) (q (w 0xbdc00386f7081e 0xc0038791002e 0x253c27683568007 0x209c01340078536) (w 0x1e6c1364017928a 0x6e4a289488033 0x8d43b587931096 0x10200fc0eb0456)))) (q (q (q (w 0xfcc008855108be 0x7c43e83f907ee 0x8940d0818d06c6 0x1dac3c9815b101e) (w 0xc075822b046a 0x8743db80ba803f 0x864a286a308be 0xc6430a83f90749)) (q (w 0x84227844d062a 0x1aac05e80110422 0x212c3b5801f06c2 0x8ac11a880f02b6) (w 0x3ac20481a10f26 0x24dc0c8401f8006 0x76c05e855100a2 0x9dc21983050892))) (q (q (w 0xfe413082650826 0x22ac150806705b2 0x25c414c80390012 0x5540ad86ab0ed6) (w 0x8dc1b0822b046a 0x3ac00f883b0146 0x11429040218006 0x84400c8417128a)) (q (w 0x251405180110aa2 0x7c41d82371096 0x114062401981d6 0xb640238413082e) (w 0x640f480090d8e 0x8dc42589450146 0x3ac00f883b12e2 0xd8c075892f046a))))))) (q (q (q (q (q (q (w 0x3ac11580030042 0x9e11588268033 0xdec20986f50609 0x2d4033816905b2) (w 0x4c40f4823502aa 0xae41d82370006 0x222c015801105e9 0x7c11b80270032)) (q (w 0xc010836301d6 0xd041ae84688033 0xd5c43a82c101c6 0x176c34784f90f7e) (w 0x212c02880c5092a 0x1dac094855100f6 0x29404a863f0162 0x8dc41d80a30032))) (q (q (w 0x841b180eb003e 0x3ac06b80198006 0x8341bb8450803f 0x12e2010c31d00aa) (w 0x222c425817902b6 0xae0238072804f 0xd8c0108377004d 0x5b2013c00301d6)) (q (w 0x64013888b0056 0x3ac1b1802102f2 0x155200fc01f0006 0x154c2a6855b0fbe) (w 0x8fc00f4021929e 0xd8405e401f81d6 0x3ac0bc801f004f 0x8200fc0a50006)))) (q (q (q (w 0x11b42c74021814a 0xde311827d0916 0x202c24b4039814a 0x16fc2ce83af01de) (w 0x60c1fb838508d6 0x14401c808507a2 0x15440108361014a 0x3ac1ad801f0022)) (q (w 0x3ac0db80190006 0x1cda00fc0eb0482 0x1dac015402182b6 0x7c4a282470d8e) (w 0xae07580190022 0xe622c80070b8d 0x1060b8817b0165 0x168a003c977000d))) (q (q (w 0xd5c27d80070512 0x251401c8945066e 0x1c2201cc25b000f 0x1c3c095405583ce) (w 0x13942898069014e 0xddc1fb86230832 0x56c3638169008e 0xd8c0158041029e)) (q (w 0x6400180eb06b6 0xae008801f128a 0x440158155004d 0x3aa015c00301d6) (w 0x56c01c40618082 0x7e40758061004e 0x7e413e8554804f 0x9c2a880510073))))) (q (q (q (q (w 0xac4a280190006 0x224c0364027803e 0x1444387406188b2 0x168c19b887509f2) (w 0x1f4251851680c7 0x16ac2e38575116e 0xf2033c53b0b3a 0x118c0aa84170a7e)) (q (w 0x124010836307aa 0x15440288036807b 0xe143c185b0806f 0xc442dd84030406) (w 0x1a64a2848f09f2 0x1a42d480e10b35 0x13140614069928a 0x1adc057800b091e))) (q (q (w 0x15ac2b385690ae6 0xf41b080690ade 0x844a2804d08be 0xac013800301d6) (w 0x2e0248019003e 0x1dc026894508dd 0x3a4421840903b6 0x158a010c0490042)) (q (w 0x15a013c171097e 0x9c1b385510902 0x251413e847302e2 0x8402680278aaa) (w 0x1a242a8402b86c6 0x13440b8804700a2 0x242c2f9403d897e 0x154405780ff0082)))) (q (q (q (w 0xcdc01e83670b5e 0x173201ec3610aaa 0x5b443e804700c2 0x154436b80ff0082) (w 0xd8401e83e30ba2 0x15e0208660807b 0x5cc16385f700c5 0x18602880a70256)) (q (w 0x154403d897d07c5 0xf421a80e900ae 0x840158361009a 0x118c020803e8043) (w 0x1b5c07f86730812 0xae04580110092 0x84015802706c5 0x2c0758019003e))) (q (q (w 0x9e00f88270006 0x216c0aa84310d8d 0x9c42183d50812 0x84008802b06c6) (w 0x3ac00c801f0016 0xaba005c0030092 0x661fc83fb076e 0x1ea200fc3150465)) (q (w 0x108439b801f0742 0x532010c00b0092 0x15644a580ed070e 0x5c40b485530ac2) (w 0x155c4a2855d0cca 0xd8423183c5076e 0x252c30088bc804f 0x155c2b085590aba)))))) (q (q (q (q (q (w 0x9c20b8361128a 0x209c00180490042 0x47c4cb4017802e 0x39439784cb03b2) (w 0x2dc2a6402781e6 0xc1b085610ab2 0x1794473402b904e 0x24dc413802b0b96)) (q (w 0x5c01180270aae 0x5e001800b126e 0x1e7c39e83b710d1 0xeba013c17f01e6) (w 0x14b42a9892700aa 0x13142458307060a 0x123c311860b0c0e 0xae41389450092))) (q (q (w 0x155c433801d027e 0x5b41dc8053008e 0x73a01ec1690066 0x103418280770c2e) (w 0xc04015403f831a 0x154c01f87e70826 0xb2437780470516 0xed41e7803502d6)) (q (w 0x18d44a68433076e 0x46407a885307ee 0xb34413803d01da 0x5c0bf80270032) (w 0xae00183610016 0xe7401084790525 0x2c0bf80e50006 0xd4160802a806b)))) (q (q (q (w 0x5c0bf80270032 0x5e00183610016 0x9e30584d50955 0x44026802b928a) (w 0x16da01ec853006b 0x3bc1d6404189aa 0x13242a985610ab2 0x1f4299405584a6)) (q (w 0x16b42b585b301de 0x117c4a280550b22 0xd428e8417009a 0xd84024803d070a) (w 0x5c2a880110006 0x924204851c806b 0x464090878f03b2 0x3e4313403d81ca))) (q (q (w 0x9241db86e70162 0xf442983f7049a 0x2c07280030092 0x9a01ac035007b) (w 0x251438684090a3a 0x46c008804d06c2 0x253402085ee80ab 0x17e2020c04d128a)) (q (w 0x17bc47a88eb0fca 0x1f43ec405784a2 0x251402b85910ad6 0x147420b845f009a) (w 0x14402a845f0082 0x2c024803502e2 0x1544008800306c2 0x7341df4035802e))))) (q (q (q (q (w 0xfd435c86150146 0x10243d083cf0072 0x46c226845100a2 0x7c1ce800302e2) (w 0x231418240398016 0x99c3788283080e 0xfdc1e780510f42 0x25144a6803907f6)) (q (w 0x4402685510006 0x2c00f839d002e 0x10da00fc0350042 0x5c4014805100ee) (w 0x1ec008804d007a 0xd600580170aa2 0xe61fc811f07e9 0xc1201ec04d0b4d))) (q (q (w 0xc1c2ef850902ee 0x1dc2db84c30a8a 0xe7c13382d7007a 0x25141ad8385073a) (w 0x44026855106c2 0xf3c001818f002e 0x7c1608039006a 0x251417a40358016)) (q (w 0x1e842284041809a 0xd41fd811b0082 0xb040c78039079e 0x5c008800b003e) (w 0xd626a8564803f 0x13542ce80cf0ae9 0x1344a2894d006a 0x15c439a8596806b)))) (q (q (q (w 0x13401a8945058e 0x10042e5403580a2 0x117c05d84d90ae2 0xd844a280350042) (w 0x4402685510006 0x100a01ac01f002e 0xe62b885cb03de 0x118c22b83c50125)) (q (w 0x78417384090342 0x14401c817309b2 0x1ec02689450092 0xd400f80110006) (w 0xe601080170aa2 0x10637888711105 0xd140ec82fd0cf1 0xc39780410812))) (q (q (w 0xf2020c00b01ca 0x5c2a8801100ee 0xf601a800b0c1e 0x14409582c7004d) (w 0xe4020803d0342 0x1544026801f006a 0xc1b080170022 0x1841f14017928a)) (q (w 0x1314028800e803f 0x3e1b4894504a6 0xb400780590975 0x1ec1c082750012) (w 0x4bc2a881e10242 0x77c37281dd0346 0x71408680e50052 0xc00b836301f6))))))))) (q (q (q (q (q (q (q (w 0x260058023009a 0x118c1e2810f0275 0x1544204807b003e 0x48401981d90f1e) (w 0x1bcc1c08395023e 0x3ec02680090606 0x2c1ad80490046 0x26001801706c6)) (q (w 0x15ac03e829b018d 0x13a42c8400f8b62 0x114200fc04d128a 0xa61cc86a705f6) (w 0x15ba016c1e50cb5 0x154c016856901fa 0x2c026810d003e 0x154a00fc009002e))) (q (q (w 0x11c0b681710846 0x3c403785a2805b 0x209c2ab8945005a 0x4443c80f70052) (w 0x5c1b1800b003e 0xbc200fc0090006 0x2514305402d81ba 0x2e404e4035926e)) (q (w 0xb401a8307113a 0x1e34029805b004a 0x209c07b803302da 0xc005801706c6) (w 0x27405c80dc804b 0xe0418182fb013e 0x3dc012811f023a 0xc00b83630016)))) (q (q (q (w 0x5843af899a804b 0xac11c845f128a 0x209c00f800902e2 0x213a015c937004a) (w 0x9a016c9450792 0x11c01a802d0472 0x251449b802b02da 0xd8c41380f7003e)) (q (w 0x94001800b002e 0xcc4618052804b 0x9408d81210d6a 0xd8c00580f7003e) (w 0x22ba012c003002e 0x7c01486b50236 0x3dc01283991186 0xc00b83630016))) (q (q (w 0x164400785ae803f 0x3c4a2893e801f 0x13143ba4025809a 0x15c42cb870b0bb6) (w 0x5c4a2800f004a 0x7c0088551009a 0x7c2a880510012 0x142c4a28608801f)) (q (w 0x44c1c082fb0f4e 0xe544a284bb0236 0x117c32d401f809a 0xe5408d88e3004b) (w 0x12940048011003e 0x5c0018363001e 0xca4012402b8016 0x7c1ca802b00b2))))) (q (q (q (q (w 0x3c25280090022 0xc005801706c6 0x251401b401f8aae 0x1294008801f009a) (w 0xd8c004800b001e 0x20a004c0170006 0x14401b847105a2 0x90c12c400f8aa2)) (q (w 0xb0411780a5001e 0x1e2c25284650022 0xd4c0c283630976 0x3e00480030016) (w 0x241a981f905e9 0x101200bc00b0152 0x5c42982430242 0x3c004800b030a))) (q (q (w 0x59427e85a8802f 0x11c00e8305060e 0x2084093878d00a6 0x18dc20b8407070a) (w 0xf3428e88530ea6 0x12bc1a98049045e 0x4400c82c11056 0xc0078361014a)) (q (w 0x240058185002e 0xc5c01f8552803b 0xc40768635079e 0xabc0b488db0d06) (w 0x4fc02384d700b6 0x12bc00e86bf0912 0x5c008882b0032 0xc0c2800f06c2)))) (q (q (q (w 0x3e00480a50016 0x2a449b84af0c0d 0x24415800f1096 0x243200bc0110016) (w 0x6607283630f86 0x21441b986c90441 0x12843038509091a 0x9a429a80ed0a8a)) (q (w 0x109c18b830504ce 0x10c23182b5080e 0x5041db83b90f1a 0x3941ad8049024e) (w 0x24dc165882b095e 0xd84010800f0d4a 0x82400b822f0032 0xc005801102fa))) (q (q (w 0xc04142401d8012 0x1d418b8413052e 0x18441e9845d04ce 0x16c02981a70c6e) (w 0x5ac08c811701ea 0x8bc00c801d02d2 0x5f441582cb002e 0x2c00180110412)) (q (w 0x5e0078009014a 0x2c004817d0b92 0x90c12c8072803b 0x7408a816d008e) (w 0x5c005817d045e 0x24010800f0d4a 0x9640288072803b 0x90c00786a5002e)))))) (q (q (q (q (q (w 0x7400485510042 0x2200ec009045e 0x5f400c401f845e 0x8635280368033) (w 0x841cc842111a5 0x7c00c824304b2 0x2c001801d06c6 0x5c0078009014a)) (q (w 0xc1c20b828c803b 0xe643eb820b089a 0x154405280670042 0xd8c00b800f06b6) (w 0x24001800b0032 0x6600b81f9003a 0x212c1aa804502c5 0xe042a8803b045a))) (q (q (w 0xc1c17d8029082e 0xe643eb820b089a 0x641b180a901ca 0x2c004800f003a) (w 0x24dc013401f8006 0x5c007801f00e2 0x6400e800b0152 0x7e00b81f88033)) (q (w 0x3c00f83371291 0x7e005801d0152 0x212c27a86810aa1 0x19e4228811f045a) (w 0x15da010c20b01ca 0x19242c3402583d6 0x174401083070bfa 0x34407085ab004a)))) (q (q (q (w 0x17342ba85bf00fa 0x3c127801f0b3a 0x2a400480a5002e 0x641b0800b003a) (w 0x72c1eb40038006 0x1382004c0030366 0x2e001820505ee 0x39c005841f0ba1)) (q (w 0x2e238846b0006 0x3e001823d0ac5 0x304152805f0655 0x13cc24582b30206) (w 0x130c303827f0c46 0x8a4229884b07fe 0x3c00580030476 0x2e001823b095e))) (q (q (w 0x3e0dc81bf0a19 0x5e00181b30826 0x6604b82fd0141 0x104c17b8301013d) (w 0xc00c81c3036a 0x153c06a85568033 0xa00ec1710016 0x704209400f801e)) (q (w 0x3e001819d001e 0x6a00fc9450df9 0x26c433801b851e 0x39c0e1801f060e) (w 0x74008876b0006 0x2c06e80191096 0xc073801a803f 0x4c0b6401b8016))))) (q (q (q (q (w 0x24dc0034013802a 0x4c155828f02ae 0xc0738019003e 0x3c00e80110ed6) (w 0x6a003c00b01ba 0xbdc18080990026 0x6f40d881bb0826 0x1dac001884b000e)) (q (w 0x2c06e801d0022 0x1c2148016800f 0x1e005800301ba 0x1c2406583110ad5) (w 0x1bf4262848b0956 0x117c4a2848f0c46 0x212c003800b0ed6 0x196c1ba86fe801f))) (q (q (w 0xb3c243845f128a 0x114c21481b30826 0x2c001845f001e 0xbdc1d34007800e) (w 0x1c00184250826 0x3c0d88528801f 0x1094005876b128a 0x1c004884b0006)) (q (w 0x1adc25f85a8800f 0x3e0d980028013 0x4e0018231000d 0xc0038245129d) (w 0xb3c3ee8554802b 0xe2408840178826 0x24184843f0296 0x16a4189887508aa)))) (q (q (q (w 0x167c2c785ab01b2 0xadc13e4009928a 0x6ac20b84250012 0x9fc247852f09f2) (w 0x5c4a286fd0c0e 0x10643478675002a 0x2c0038245001e 0x2c41380130006)) (q (w 0xc040dc81da800f 0x138400380030336 0xec42ad40038006 0x1b1c0f980ea800f) (w 0x2e05285568013 0x1604380050f31 0x182c19982c509b5 0x194418982ed0dfa))) (q (q (w 0x25142a3400f8c46 0xfc41574013849e 0x5e1c78854802b 0x19f200cc36d0e11) (w 0x24ca00dc333066a 0x12d44a283b30e32 0xe001855e803b 0x6a200fc01d0a91)) (q (w 0xffc16d402187fe 0x9e00e8252804b 0x10ba014c3ff06c9 0x7437e402b87fe) (w 0xc600e848e805b 0x188a01ac01d0a89 0x743b34037803a 0xee00e860a8073))))))) (q (q (q (q (q (w 0x140a01ec01d0c0d 0x743af403f803a 0x10e00e81948083 0x1a022c3ff05d1) (w 0x7413e4007803a 0x3e00e800e8093 0x5a002c3ff0009 0x7400c4017803a)) (q (w 0x15ec19d84c08033 0x71c020401d8b6a 0x1fec45d87f0809b 0x2b40624051872a) (w 0x1e445f40558096 0x166055877880af 0x3ac0bd83db07f1 0x6a02dc20f1282))) (q (q (w 0x122c16280551222 0x17e01b803b005a 0xd2c00d827b002d 0x6c025847a802f) (w 0x144014847680c3 0x4f43dd808c8053 0x14618d80ff0262 0x15c00f80590071)) (q (w 0xdc2458055001e 0x228c17e81f4801f 0xc07f8815026e 0x153202bc0110402) (w 0x11202bc057001e 0xc743d2830500d6 0x22c10085190c8a 0xc02b854d0022)))) (q (q (q (w 0xbac23f4045801e 0x1464035802504c6 0x6d442c8020804b 0x98c14280650d3e) (w 0x1464012830504ee 0x22c00880031172 0x742d940218046 0x124401382370fd2)) (q (w 0x167a00ec1e1014a 0x122c0628013015e 0x11c0044013806e 0x7405280110026) (w 0xc4262802103c2 0x8c04580450006 0xcc00280528013 0x1040b8805102da))) (q (q (w 0x78407f800b0006 0x440458023102a 0x210c4a740058012 0x7cc01580eb0662) (w 0x8c0028307005a 0x153402280030116 0x11ec00d4005801e 0xae415d800d04f6)) (q (w 0x2602a80ab064e 0xec01b848b09ca 0x8bc2ab400b807a 0x49c021894f0aaa) (w 0x3b40af816f009a 0xc940d6835f06e2 0x19fc13d82810572 0x14ac26a801b002e))))) (q (q (q (q (w 0x12c241847b0a0e 0x314040807f008e 0x1534008800b0072 0xc427c8003001e) (w 0x142401b84e50916 0xf41708035042e 0x17401f400b8076 0x13c3f0858f0002)) (q (w 0x1540048039018a 0xec00780050016 0xf401b84e50916 0x2619b802e8003) (w 0x3aa005c0050aa5 0x4449b84bd08ca 0xa42aa400d8582 0x11c0938049000e))) (q (q (w 0x5fc1fd88a5055e 0x3449b80eb0582 0x360ad83c50022 0x153a009c3090059) (w 0x158c169899d048a 0x13cc16385610012 0x400683c5006e 0xc002800f0a9a)) (q (w 0x24444b0805e8007 0x2601b848b00aa 0x120c030801309b5 0x7c01c804f0156) (w 0xb1416385cb0012 0xdc24580550586 0x5c40c0842a8013 0x44001800907f2)))) (q (q (w 0x4160800f0a9a 0x642b140038016 0x60402d8557129e 0x131400082c10022) (w 0xc18e80310a72 0x1a004c00f0a9a 0x19dc21683c50f92 0xc741078813040e)) (q (w 0x443888015024e 0xe6c00780050a9a 0x241fc800307f6 0x449b80010582) (w 0x209c41584ae8003 0x2001c0110002 0x303f2 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h31 h55 h59 h61 h72 h79 h94 h95 h107 h112 h119 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u39 := (R (R (R Z3906 u8 8) u72 72) u103 103)
  have u45 := (R (R (R Z3908 u8 8) u72 72) u109 109)
  have good : Claims4 f s1968144 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1430,(R (R Z2933 u59 59) u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z529 15),(R u34 Z1813 34),Z3325,(R u15 Z529 15)⟩,⟨Z962,(R u111 (R u107 Z2209 107) 111),Z3762,Z962⟩,⟨Z1217,(R (R Z2645 u119 119) u123 123),Z3957,Z1217⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2992,(R u65 Z130 65)⟩,⟨Z617,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3489,Z617⟩,⟨(R u82 Z1011 82),Z2269,Z3831,(R u82 Z1011 82)⟩,⟨Z1274,Z2693,Z4059,Z1274⟩⟩,⟨⟨Z293,(R u94 Z1541 94),(R Z3094 u59 59),Z293⟩,⟨(R u15 Z735 15),Z2011,Z3596,(R u15 Z735 15)⟩,⟨Z1065,Z2375,Z3881,Z1065⟩,⟨(R u94 (R u82 Z1332 82) 94),(R Z2751 u125 125),Z4158,(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1735 98),(R u94 Z3223 94),(R u1 Z424 1)⟩,⟨(R u18 Z894 18),(R u34 Z2128 34),Z3682,(R u18 Z894 18)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2525,(R (R Z3916 u8 8) u72 72),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1394,(R Z2802 u114 114),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1437,Z2947,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u107 Z547 107),(R u98 Z1829 98),Z3335,(R u107 Z547 107)⟩,⟨(R Z966 u81 81),(R u48 Z2235 48),Z3787,(R Z966 u81 81)⟩,⟨(R Z1231 u72 72),Z2655,Z4017,(R Z1231 u72 72)⟩⟩,⟨⟨(R (R Z188 u66 66) u72 72),(R u94 Z1527 94),Z2998,(R (R Z188 u66 66) u72 72)⟩,⟨(R u45 Z628 45),(R u98 Z1932 98),Z3536,(R u45 Z628 45)⟩,⟨Z1027,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3848,Z1027⟩,⟨(R Z1286 u81 81),(R Z2699 u114 114),Z4063,(R Z1286 u81 81)⟩⟩,⟨⟨(R u15 Z314 15),(R u94 Z1548 94),Z3113,(R u15 Z314 15)⟩,⟨Z777,(R (R (R Z2059 u72 72) u103 103) u112 112),Z3616,Z777⟩,⟨Z1076,(R (R Z2379 u109 109) u112 112),Z3885,Z1076⟩,⟨(R (R Z1363 u31 31) u59 59),Z2761,Z4162,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z446 65),Z1746,(R u63 Z3266 63),(R u65 Z446 65)⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3697,(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2594,Z3924,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1403,Z2872,Z1403,Z1403⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1441,(R (R Z2960 u123 123) u125 125),(R u1 Z103 1)⟩,⟨(R Z559 u79 79),(R u98 Z1839 98),Z3424,(R Z559 u79 79)⟩,⟨(R u18 Z983 18),(R u48 Z2242 48),Z3801,(R u18 Z983 18)⟩,⟨Z1239,Z2678,Z4035,Z1239⟩⟩,⟨⟨(R u65 Z231 65),(R u94 Z1532 94),(R Z3016 u114 114),(R u65 Z231 65)⟩,⟨Z650,(R u98 Z1943 98),Z3543,Z650⟩,⟨Z1051,Z2329,Z3860,Z1051⟩,⟨(R u82 Z1316 82),(R (R Z2724 u55 55) u61 61),Z4075,(R u82 Z1316 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1628 u30 30) u31 31),(R (R Z3122 u123 123) u128 128),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u45 Z2070 45),Z3620,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1108 82),(R u48 (R Z2456 u47 47) 48),(R (R Z3900 u8 8) u72 72),(R u82 Z1108 82)⟩,⟨Z1369,Z2783,Z4167,Z1369⟩⟩,⟨⟨(R u65 Z452 65),(R u107 Z1780 107),(R u63 (R u48 Z3270 48) 63),(R u65 Z452 65)⟩,⟨(R Z941 u17 17),(R u98 Z2158 98),Z3738,(R Z941 u17 17)⟩,⟨Z1182,(R (R Z2619 u55 55) u59 59),Z3936,Z1182⟩,⟨Z1421,Z2898,Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1446,Z2966,(R u65 Z125 65)⟩,⟨Z613,Z1852,Z3464,Z613⟩,⟨(R u82 Z1000 82),(R u107 Z2257 107),Z3813,(R u82 Z1000 82)⟩,⟨Z1262,Z2682,Z4047,Z1262⟩⟩,⟨⟨(R u65 Z238 65),(R u94 Z1536 94),Z3087,(R u65 Z238 65)⟩,⟨(R u94 Z709 94),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3579,(R u94 Z709 94)⟩,⟨Z1058,(R u48 (R u45 Z2333 45) 48),Z3873,Z1058⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2745,Z4154,(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨Z406,(R u94 Z1646 94),(R (R Z3201 u30 30) u61 61),Z406⟩,⟨Z815,(R u107 Z2106 107),Z3639,Z815⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u48 (R Z2460 u47 47) 48),(R (R Z3912 u8 8) u72 72),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2793,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z513 15),Z1799,(R u63 (R u48 Z3274 48) 63),(R u15 Z513 15)⟩,⟨Z951,(R u107 Z2200 107),Z3758,Z951⟩,⟨Z1210,Z2630,Z3945,Z1210⟩,⟨Z1426,(R (R Z2909 u119 119) u128 128),Z1426,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1432,(R (R Z2934 u59 59) u61 61),(R u65 Z24 65)⟩,⟨(R Z536 u43 43),(R u98 Z1826 98),Z3327,(R Z536 u43 43)⟩,⟨Z963,(R u111 (R u107 Z2214 107) 111),Z3763,Z963⟩,⟨Z1223,(R (R Z2646 u119 119) u123 123),Z3958,Z1223⟩⟩,⟨⟨Z139,(R (R Z1473 u31 31) u61 61),Z2994,Z139⟩,⟨Z618,(R (R (R Z1904 u97 97) u103 103) u109 109),Z3495,Z618⟩,⟨(R u82 Z1012 82),(R Z2275 u112 112),Z3832,(R u82 Z1012 82)⟩,⟨Z1277,(R Z2695 u114 114),Z4060,Z1277⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u94 Z1542 94),(R Z3096 u59 59),(R (R Z294 u66 66) u72 72)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u48 (R u39 Z2013 39) 48),Z3613,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1069,(R (R Z2376 u109 109) u112 112),Z3882,Z1069⟩,⟨(R u82 Z1334 82),(R (R Z2752 u119 119) u125 125),Z4159,(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1736 98),(R (R Z3224 u125 125) u128 128),(R u65 Z434 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2131 34),Z3684,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3917 u8 8) u72 72),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1398,(R Z2804 u114 114),Z1398,Z1398⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1438,Z2948,(R u1 Z99 1)⟩,⟨(R u107 Z548 107),(R u98 Z1836 98),Z3337,(R u107 Z548 107)⟩,⟨(R Z967 u81 81),(R u48 Z2236 48),Z3789,(R Z967 u81 81)⟩,⟨(R Z1234 u72 72),Z2656,Z4030,(R Z1234 u72 72)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u94 Z1528 94),Z3004,(R (R Z190 u66 66) u72 72)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1936 98),Z3538,(R u45 (R u15 Z631 15) 45)⟩,⟨Z1032,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3849,Z1032⟩,⟨Z1288,Z2710,Z4064,Z1288⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u94 Z1551 94),(R (R Z3118 u123 123) u128 128),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u15 Z778 15),(R (R (R Z2061 u72 72) u103 103) u112 112),Z3617,(R u15 Z778 15)⟩,⟨(R u18 Z1089 18),(R u48 Z2446 48),Z3886,(R u18 Z1089 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2778 u50 50),Z4163,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R u39 Z1752 39),(R u63 (R u48 Z3267 48) 63),(R u65 Z447 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2152 98),Z3726,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2604,Z3925,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1404,(R Z2880 u55 55),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1442,(R (R Z2961 u123 123) u125 125),(R u65 Z115 65)⟩,⟨Z565,(R u98 Z1840 98),Z3460,Z565⟩,⟨(R u82 Z997 82),(R Z2247 u43 43),Z3803,(R u82 Z997 82)⟩,⟨Z1247,Z2679,Z4044,Z1247⟩⟩,⟨⟨(R u65 Z232 65),(R u94 Z1533 94),(R Z3017 u114 114),(R u65 Z232 65)⟩,⟨Z652,(R u98 Z1948 98),Z3572,Z652⟩,⟨Z1052,(R u48 (R u45 Z2330 45) 48),Z3861,Z1052⟩,⟨(R u94 (R u82 Z1319 82) 94),(R (R Z2726 u55 55) u61 61),Z4077,(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z1629 u30 30) u31 31),Z3177,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u45 Z2083 45),Z3632,(R u48 (R u15 Z787 15) 48)⟩,⟨(R u82 Z1109 82),(R u48 (R Z2457 u47 47) 48),(R (R Z3901 u8 8) u72 72),(R u82 Z1109 82)⟩,⟨Z1370,Z2787,Z1370,Z1370⟩⟩,⟨⟨(R Z509 u66 66),(R u107 Z1781 107),(R u63 Z3271 63),(R Z509 u66 66)⟩,⟨Z948,(R u98 Z2160 98),Z3739,Z948⟩,⟨Z1191,(R (R Z2620 u55 55) u59 59),Z3938,Z1191⟩,⟨Z1423,Z2904,Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1447,Z2978,(R u65 Z126 65)⟩,⟨Z614,(R u45 (R u39 Z1866 39) 45),Z3465,Z614⟩,⟨(R u82 Z1007 82),(R u107 Z2258 107),Z3826,(R u82 Z1007 82)⟩,⟨Z1265,Z2690,Z4048,Z1265⟩⟩,⟨⟨(R u65 Z239 65),(R u94 Z1538 94),Z3091,(R u65 Z239 65)⟩,⟨(R u94 Z713 94),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3589,(R u94 Z713 94)⟩,⟨Z1059,(R u45 Z2339 45),Z3874,Z1059⟩,⟨(R u82 Z1328 82),(R (R Z2747 u119 119) u125 125),Z4155,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1649,Z3220,(R u1 Z417 1)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R (R Z2115 u97 97) u109 109),Z3641,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2488,(R (R Z3913 u8 8) u72 72),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2794,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z517 15),(R u34 Z1801 34),Z3317,(R u15 Z517 15)⟩,⟨Z952,(R u111 (R u107 Z2201 107) 111),Z3759,Z952⟩,⟨Z1212,Z2636,Z3946,Z1212⟩,⟨Z1427,(R (R Z2910 u119 119) u128 128),Z1427,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1433,(R (R Z2938 u59 59) u61 61),(R u65 Z25 65)⟩,⟨(R u107 Z542 107),(R u98 Z1827 98),Z3328,(R u107 Z542 107)⟩,⟨(R Z964 u81 81),(R (R u107 Z2220 107) u123 123),Z3764,(R Z964 u81 81)⟩,⟨Z1226,Z2647,Z3959,Z1226⟩⟩,⟨⟨Z175,(R u94 Z1478 94),Z2995,Z175⟩,⟨(R u15 Z621 15),(R u34 Z1906 34),Z3496,(R u15 Z621 15)⟩,⟨Z1021,(R u45 Z2281 45),Z3835,Z1021⟩,⟨Z1280,(R Z2696 u114 114),Z4061,Z1280⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u94 Z1545 94),Z3111,(R (R Z296 u66 66) u72 72)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u48 (R u39 Z2016 39) 48),Z3614,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R Z1070 u81 81),(R (R Z2377 u109 109) u112 112),Z3883,(R Z1070 u81 81)⟩,⟨Z1341,Z2753,Z4160,Z1341⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1739 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u65 Z440 65)⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),Z3686,(R u82 Z906 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3918,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1400,(R Z2805 u114 114),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1439,Z2958,(R u1 Z101 1)⟩,⟨(R u107 Z554 107),(R u98 Z1837 98),Z3339,(R u107 Z554 107)⟩,⟨Z970,(R u48 Z2240 48),Z3791,Z970⟩,⟨Z1235,Z2665,Z4032,Z1235⟩⟩,⟨⟨Z194,(R u94 Z1529 94),Z3007,Z194⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1937 98),Z3540,(R u45 (R u15 Z633 15) 45)⟩,⟨Z1038,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3854,Z1038⟩,⟨(R u18 Z1297 18),Z2719,Z4073,(R u18 Z1297 18)⟩⟩,⟨⟨(R u15 Z317 15),(R u94 Z1552 94),(R (R Z3119 u123 123) u128 128),(R u15 Z317 15)⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R (R Z2062 u72 72) u103 103) u112 112),Z3618,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u82 Z1103 82),(R u48 Z2448 48),(R (R Z3895 u8 8) u72 72),(R u82 Z1103 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2781,Z4164,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z449 65),(R u39 Z1765 39),(R u63 Z3268 63),(R u65 Z449 65)⟩,⟨Z917,(R u98 Z2154 98),Z3733,Z917⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),Z3934,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1406,(R Z2883 u55 55),Z1406,Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1443,(R (R Z2964 u123 123) u125 125),(R u65 Z117 65)⟩,⟨Z598,(R u98 Z1841 98),Z3462,Z598⟩,⟨(R u82 Z998 82),(R u107 Z2252 107),Z3806,(R u82 Z998 82)⟩,⟨Z1248,Z2680,Z4045,Z1248⟩⟩,⟨⟨(R u65 Z233 65),(R u94 Z1534 94),Z3071,(R u65 Z233 65)⟩,⟨(R (R Z666 u79 79) u109 109),Z1955,Z3575,(R (R Z666 u79 79) u109 109)⟩,⟨Z1053,(R u48 (R u45 Z2331 45) 48),Z3866,Z1053⟩,⟨(R u82 Z1322 82),Z2732,Z4078,(R u82 Z1322 82)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z1630 u30 30) u31 31),(R Z3198 u61 61),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u48 Z793 48),(R (R Z2088 u33 33) u43 43),Z3633,(R u48 Z793 48)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u48 (R Z2458 u47 47) 48),(R (R Z3902 u8 8) u72 72),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1381,Z2788,Z1381,Z1381⟩⟩,⟨⟨(R Z510 u66 66),(R u107 Z1792 107),(R u63 (R u48 Z3272 48) 63),(R Z510 u66 66)⟩,⟨Z949,(R u98 Z2163 98),Z3741,Z949⟩,⟨Z1197,Z2623,Z3939,Z1197⟩,⟨Z1424,(R (R Z2906 u119 119) u128 128),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2989 u50 50),(R u65 Z127 65)⟩,⟨Z615,(R u45 (R u39 Z1867 39) 45),Z3467,Z615⟩,⟨(R u82 Z1008 82),(R u107 Z2259 107),Z3829,(R u82 Z1008 82)⟩,⟨Z1268,Z2691,Z4049,Z1268⟩⟩,⟨⟨Z281,(R u94 Z1539 94),(R Z3092 u59 59),Z281⟩,⟨Z719,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3591,Z719⟩,⟨Z1063,(R u48 Z2345 48),Z3875,Z1063⟩,⟨(R u82 Z1329 82),(R (R Z2748 u119 119) u125 125),Z4156,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1657 u95 95) u128 128),(R u94 Z3221 94),(R u1 Z420 1)⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),(R u34 Z2119 34),Z3651,(R (R (R Z827 u72 72) u79 79) u112 112)⟩,⟨Z1129,Z2499,(R (R Z3914 u8 8) u72 72),Z1129⟩,⟨(R (R Z1392 u95 95) u123 123),Z2795,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z518 15),(R u34 Z1802 34),Z3318,(R u15 Z518 15)⟩,⟨Z960,(R u111 (R u107 Z2203 107) 111),Z3760,Z960⟩,⟨Z1213,(R (R Z2641 u119 119) u123 123),Z3955,Z1213⟩,⟨Z1428,(R Z2911 u128 128),Z1428,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1436,Z2946,(R u65 Z28 65)⟩,⟨Z546,(R u98 Z1828 98),Z3333,Z546⟩,⟨(R Z965 u81 81),Z2223,Z3774,(R Z965 u81 81)⟩,⟨(R Z1229 u72 72),Z2652,Z3960,(R Z1229 u72 72)⟩⟩,⟨⟨Z177,(R (R Z1499 u95 95) u125 125),Z2997,Z177⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z1922 34),Z3500,(R u45 (R u15 Z622 15) 45)⟩,⟨Z1023,(R u45 Z2285 45),Z3837,Z1023⟩,⟨(R Z1282 u81 81),(R Z2697 u114 114),Z4062,(R Z1282 u81 81)⟩⟩,⟨⟨Z300,(R u94 Z1546 94),Z3112,Z300⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u48 (R u39 Z2019 39) 48),Z3615,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R Z1074 u81 81),(R (R Z2378 u109 109) u112 112),Z3884,(R Z1074 u81 81)⟩,⟨Z1349,Z2755,Z4161,Z1349⟩⟩,⟨⟨(R u65 Z443 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3265 63),(R u65 Z443 65)⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),Z3688,(R u82 Z907 82)⟩,⟨(R Z1176 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3923,(R Z1176 u95 95)⟩,⟨Z1401,Z2859,Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1440,(R (R Z2959 u123 123) u125 125),(R u1 Z102 1)⟩,⟨(R u107 Z558 107),(R u98 Z1838 98),Z3341,(R u107 Z558 107)⟩,⟨(R u18 Z981 18),(R u48 Z2241 48),Z3794,(R u18 Z981 18)⟩,⟨Z1236,(R Z2670 u50 50),Z4034,Z1236⟩⟩,⟨⟨(R u1 Z206 1),(R u94 Z1530 94),(R Z3015 u114 114),(R u1 Z206 1)⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1942 98),Z3542,(R u45 (R u15 Z634 15) 45)⟩,⟨Z1039,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3858,Z1039⟩,⟨(R u18 Z1303 18),(R (R Z2721 u55 55) u61 61),Z4074,(R u18 Z1303 18)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1606,(R (R Z3120 u123 123) u128 128),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u15 Z783 15),Z2064,Z3619,(R u15 Z783 15)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u48 Z2449 48),(R (R Z3896 u8 8) u72 72),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2782,Z4166,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1770 u33 33) u43 43),(R u63 Z3269 63),(R u65 Z450 65)⟩,⟨Z935,(R u98 Z2157 98),Z3735,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),Z3935,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1413,(R Z2884 u55 55),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1445,Z2965,(R u65 Z118 65)⟩,⟨Z612,Z1850,Z3463,Z612⟩,⟨(R u82 Z999 82),(R u107 Z2253 107),Z3809,(R u82 Z999 82)⟩,⟨Z1251,Z2681,Z4046,Z1251⟩⟩,⟨⟨(R u65 Z237 65),(R u94 Z1535 94),Z3085,(R u65 Z237 65)⟩,⟨(R (R Z670 u79 79) u109 109),(R u39 Z1962 39),Z3578,(R (R Z670 u79 79) u109 109)⟩,⟨Z1057,(R u48 (R u45 Z2332 45) 48),Z3868,Z1057⟩,⟨(R u82 Z1323 82),Z2733,Z4153,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z1631 u31 31),(R (R Z3200 u30 30) u61 61),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u48 Z796 48),(R u107 Z2093 107),Z3635,(R u48 Z796 48)⟩,⟨(R u82 Z1115 82),(R u48 (R Z2459 u47 47) 48),(R (R Z3903 u8 8) u72 72),(R u82 Z1115 82)⟩,⟨(R Z1388 u95 95),Z2789,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z512,(R (R Z1795 u97 97) u103 103),(R u63 Z3273 63),Z512⟩,⟨Z950,(R u111 (R u107 Z2197 107) 111),Z3756,Z950⟩,⟨Z1200,Z2624,Z3944,Z1200⟩,⟨Z1425,(R (R Z2907 u119 119) u128 128),Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2991 u50 50),(R u65 Z128 65)⟩,⟨Z616,Z1888,Z3488,Z616⟩,⟨(R u82 Z1009 82),Z2265,Z3830,(R u82 Z1009 82)⟩,⟨Z1273,Z2692,Z4050,Z1273⟩⟩,⟨⟨Z283,(R u94 Z1540 94),(R Z3093 u59 59),Z283⟩,⟨(R u15 Z726 15),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3595,(R u15 Z726 15)⟩,⟨Z1064,Z2374,Z3880,Z1064⟩,⟨(R u94 (R u82 Z1331 82) 94),(R (R Z2750 u119 119) u125 125),Z4157,(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨(R u1 Z421 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u94 Z3222 94),(R u1 Z421 1)⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R u34 Z2122 34),Z3680,(R (R (R Z828 u72 72) u79 79) u112 112)⟩,⟨Z1135,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3915 u8 8) u72 72),Z1135⟩,⟨(R (R Z1393 u95 95) u123 123),Z2799,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z524 15),(R u34 Z1810 34),Z3319,(R u15 Z524 15)⟩,⟨Z961,(R u111 (R u107 Z2207 107) 111),Z3761,Z961⟩,⟨Z1215,(R (R Z2642 u119 119) u123 123),Z3956,Z1215⟩,⟨Z1429,Z2912,Z1429,Z1429⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
