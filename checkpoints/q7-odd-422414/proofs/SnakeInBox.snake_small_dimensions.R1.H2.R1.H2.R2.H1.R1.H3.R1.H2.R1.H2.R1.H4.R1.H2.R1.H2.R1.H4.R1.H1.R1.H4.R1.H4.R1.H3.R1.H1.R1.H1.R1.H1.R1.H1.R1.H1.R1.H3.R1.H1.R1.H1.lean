import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4362592315) (lf 3195173) (lf 141838208024582)) (node (lf 10537345173) (lf 999913480378728646) (lf 131954281152576) (lf 10537345173)) (node (lf 100617059360903) (lf 1859683) (lf 100617059360903) (lf 100617059360903)) (node (lf 133602945163411) (lf 132506722107568) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 9597722763) (lf 106115557105825) (lf 113259361976336) (lf 9597722763)) (node (lf 119309428007049) (lf 1080978823225868432) (lf 131957099724906) (lf 119309428007049)) (node (lf 129205167055019) (lf 1908841) (lf 129205167055019) (lf 129205167055019)) (node (lf 4353710854812276670486) (lf 2007157) (lf 4353710854812276670486) (lf 4353710854812276670486))) (node (node (lf 3154255887) (lf 15503777927) (lf 1277980) (lf 3154255887)) (node (lf 121506840682651) (lf 14564352151) (lf 121506840682651) (lf 121506840682651)) (node (lf 97318524477583) (lf 138004481728683) (lf 97318524477583) (lf 97318524477583)) (node (lf 12953526455) (lf 136904835801273) (lf 12953526455) (lf 12953526455))) (node (node (lf 114910844559497) (lf 128656552321162) (lf 126456051843126) (lf 114910844559497)) (node (lf 2214830097) (lf 14564270233) (lf 2214830097) (lf 2214830097)) (node (lf 132503030849681) (lf 7584210991) (lf 132503030849681) (lf 132503030849681)) (node (lf 138001394393267) (lf 1056831) (lf 138001394393267) (lf 138001394393267)))) (node (node (node (lf 9799024774) (lf 4228341807) (lf 3162419) (lf 9799024774)) (node (lf 3691192343) (lf 999912930287337614) (lf 128656685744206) (lf 3691192343)) (node (lf 100067236438150) (lf 15705358563) (lf 100067236438150) (lf 100067236438150)) (node (lf 2007219) (lf 531488535422451762) (lf 2007219) (lf 2007219))) (node (node (lf 10403045515) (lf 106115489988768) (lf 131951059927056) (lf 10403045515)) (node (lf 7969822190145161576584) (lf 16309182611) (lf 136355683172466) (lf 7969822190145161576584)) (node (lf 128654538793098) (lf 132506789404873) (lf 128654538793098) (lf 128654538793098)) (node (lf 100617327796375) (lf 16443662549) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 96216999387275) (lf 14564270279) (lf 100067235512366) (lf 96216999387275)) (node (lf 8117288054694580748428) (lf 14967005383) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96768768688270) (lf 1062978719843958954) (lf 96768768688270) (lf 96768768688270)) (node (lf 136902151184567) (lf 1121530463204868280) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 7674638247921714299016) (lf 15906480331) (lf 136351656640566) (lf 7674638247921714299016)) (node (lf 4362346513) (lf 1117012018828214424) (lf 4362346513) (lf 4362346513)) (node (lf 131954281685136) (lf 7449927759) (lf 131954281685136) (lf 131954281685136)) (node (lf 1126003273486450842) (lf 2056415) (lf 1126003273486450842) (lf 1126003273486450842)))) (node (node (node (lf 13355835527) (lf 516143) (lf 3342691) (lf 13355835527)) (node (lf 12282175639) (lf 114912858316945) (lf 1917034) (lf 12282175639)) (node (lf 7046897705) (lf 4353927054535982596166) (lf 7046897705) (lf 7046897705)) (node (lf 1548437) (lf 134706483716275) (lf 1548437) (lf 1548437))) (node (node (lf 13624369291) (lf 1745101) (lf 105563317338136) (lf 13624369291)) (node (lf 237595) (lf 16443416787) (lf 237595) (lf 237595)) (node (lf 26941189349391) (lf 136355080093896) (lf 26941189349391) (lf 26941189349391)) (node (lf 101167352037526) (lf 8121147447) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 113811198713999) (lf 15638143177) (lf 1425454) (lf 113811198713999)) (node (lf 8117414157133615890572) (lf 122060287918230) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35737416622097) (lf 7584194667) (lf 35737416622097) (lf 35737416622097)) (node (lf 16711622809) (lf 16846250171) (lf 16711622809) (lf 16711622809))) (node (node (lf 10403111059) (lf 15906611405) (lf 126456320278586) (lf 10403111059)) (node (lf 106113677861009) (lf 6174621722) (lf 106113677861009) (lf 106113677861009)) (node (lf 1378164161762451474) (lf 4722875450107926216752) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 4362575931) (lf 1056833) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 84122371432583) (lf 4722659250934311682080) (lf 85771570872336) (lf 84122371432583)) (node (lf 84122774184073) (lf 132505178579089) (lf 128658296356966) (lf 84122774184073)) (node (lf 58827026554891) (lf 127558852821190) (lf 58827026554891) (lf 58827026554891)) (node (lf 65424767508503) (lf 1126034063570518194) (lf 65424767508503) (lf 65424767508503))) (node (node (lf 112709673787531) (lf 15503794375) (lf 100066027552796) (lf 112709673787531)) (node (lf 102814874558603) (lf 16443482325) (lf 102814874558603) (lf 102814874558603)) (node (lf 4058562945784431820814) (lf 495455339819909162) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 66524816023607) (lf 2039929) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 927820697673220230) (lf 129206509478091) (lf 102266795671606) (lf 927820697673220230)) (node (lf 34087008124942) (lf 1777753) (lf 34087008124942) (lf 34087008124942)) (node (lf 35737416572945) (lf 16108069068) (lf 35737416572945) (lf 35737416572945)) (node (lf 279256166205636634) (lf 70376529559612) (lf 279256166205636634) (lf 279256166205636634))) (node (node (lf 14161240211) (lf 1695823) (lf 113262583201856) (lf 14161240211)) (node (lf 1368103) (lf 14832795852) (lf 1368103) (lf 1368103)) (node (lf 12550824083) (lf 132506789224625) (lf 12550824083) (lf 12550824083)) (node (lf 12953559227) (lf 3162371) (lf 12953559227) (lf 12953559227))))) (node (node (node (node (lf 1138823) (lf 4362592311) (lf 3309861) (lf 1138823)) (node (lf 117108525703317) (lf 936862535504150670) (lf 136352327729216) (lf 117108525703317)) (node (lf 127005875364007) (lf 63229100089443) (lf 127005875364007) (lf 127005875364007)) (node (lf 133603213598867) (lf 1085497268139327664) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 10403029131) (lf 106115288670369) (lf 1179664) (lf 10403029131)) (node (lf 6789122479188201341064) (lf 1728595) (lf 136355146301546) (lf 6789122479188201341064)) (node (lf 129204361715851) (lf 66528037642343) (lf 129204361715851) (lf 129204361715851)) (node (lf 101717107957927) (lf 8121131123) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 5301739535) (lf 1035941177416278150) (lf 126454307012636) (lf 5301739535)) (node (lf 121508719730843) (lf 14967054535) (lf 121508719730843) (lf 121508719730843)) (node (lf 96218744414351) (lf 138004481532075) (lf 96218744414351) (lf 96218744414351)) (node (lf 12416639129) (lf 136905574121688) (lf 12416639129) (lf 12416639129))) (node (node (lf 114910844690577) (lf 128656686538890) (lf 128655075131446) (lf 114910844690577)) (node (lf 4362346525) (lf 16711884953) (lf 4362346525) (lf 4362346525)) (node (lf 132504104607889) (lf 7449960551) (lf 132504104607889) (lf 132504104607889)) (node (lf 138001260044443) (lf 974959) (lf 138001260044443) (lf 138001260044443)))) (node (node (node (lf 9597689991) (lf 516155) (lf 3211577) (lf 9597689991)) (node (lf 100615582834835) (lf 1712209) (lf 131955220676686) (lf 100615582834835)) (node (lf 126455515504774) (lf 16242229475) (lf 126455515504774) (lf 126455515504774)) (node (lf 1548473) (lf 531488535422320690) (lf 1548473) (lf 1548473))) (node (node (lf 11476787339) (lf 106115221553312) (lf 136349106503696) (lf 11476787339)) (node (lf 7969822190145161560200) (lf 133055135768722) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 128655344099466) (lf 136904835915977) (lf 128655344099466) (lf 128655344099466)) (node (lf 101167352135846) (lf 16712114389) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 113809185431691) (lf 15638012103) (lf 102266258800686) (lf 113809185431691)) (node (lf 8117414157133615939732) (lf 14967005335) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96768768655502) (lf 1126029664986939562) (lf 96768768655502) (lf 96768768655502)) (node (lf 136901614297241) (lf 136904768684216) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 7674638256168252850316) (lf 14832771277) (lf 105565599039546) (lf 7674638256168252850316)) (node (lf 88521223381137) (lf 6241804315) (lf 88521223381137) (lf 88521223381137)) (node (lf 1466419) (lf 7449927727) (lf 1466419) (lf 1466419)) (node (lf 1126003273486385306) (lf 2048222) (lf 1126003273486385306) (lf 1126003273486385306)))) (node (node (node (lf 11208417415) (lf 1581121) (lf 3342697) (lf 11208417415)) (node (lf 12282159251) (lf 132505178595529) (lf 1966192) (lf 12282159251)) (node (lf 1400875) (lf 4353927054535982596134) (lf 1400875) (lf 1400875)) (node (lf 2007229) (lf 138005018599603) (lf 2007229) (lf 2007229))) (node (node (lf 13624500363) (lf 14228750536) (lf 113259898847256) (lf 13624500363)) (node (lf 3959660571) (lf 14295916693) (lf 3959660571) (lf 3959660571)) (node (lf 61026184060943) (lf 136355549880520) (lf 61026184060943) (lf 61026184060943)) (node (lf 100617260679318) (lf 7986896999) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 113811198697611) (lf 15638012041) (lf 126455514972206) (lf 113811198697611)) (node (lf 17593931055118) (lf 118761350283414) (lf 17593931055118) (lf 17593931055118)) (node (lf 62126769446959) (lf 132507057873101) (lf 62126769446959) (lf 62126769446959)) (node (lf 136902151184537) (lf 138004951548090) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 12013723795) (lf 14832738445) (lf 128655343566906) (lf 12013723795)) (node (lf 88521156264080) (lf 5503533082) (lf 88521156264080) (lf 88521156264080)) (node (lf 12550856883) (lf 4722875450107926020144) (lf 12550856883) (lf 12550856883)) (node (lf 4094124061) (lf 8658034801) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 110511187435657) (lf 4722659250934043246624) (lf 95667175669776) (lf 110511187435657)) (node (lf 119307817394327) (lf 132505178546321) (lf 131956831289446) (lf 119307817394327)) (node (lf 58827831861259) (lf 127558852821158) (lf 58827831861259) (lf 58827831861259)) (node (lf 4353710855362368127014) (lf 1126034063570387122) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 112710479126669) (lf 15503843527) (lf 102265050841116) (lf 112710479126669)) (node (lf 102265051635858) (lf 9003002018649834406036) (lf 102265051635858) (lf 102265051635858)) (node (lf 4058562945234340462606) (lf 495454789460115498) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 66524279136281) (lf 4722911483303528562776) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 927837190347636870) (lf 113813212455051) (lf 105565330604086) (lf 927837190347636870)) (node (lf 34086605471758) (lf 16711885013) (lf 34086605471758) (lf 34086605471758)) (node (lf 62126769446929) (lf 7584211051) (lf 62126769446929) (lf 62126769446929)) (node (lf 279256166205571098) (lf 70375992688700) (lf 279256166205571098) (lf 279256166205571098))) (node (node (lf 7748434236364146507923) (lf 495439944778072134) (lf 1572928) (lf 7748434236364146507923)) (node (lf 30239724216359) (lf 14832795804) (lf 30239724216359) (lf 30239724216359)) (node (lf 16308986035) (lf 132506990739664) (lf 16308986035) (lf 16308986035)) (node (lf 106115557187741) (lf 3293443) (lf 106115557187741) (lf 106115557187741))))) (node (node (node (node (lf 1204359) (lf 4362592303) (lf 3326245) (lf 1204359)) (node (lf 1237015) (lf 999913480378728590) (lf 1687630) (lf 1237015)) (node (lf 127005338427527) (lf 194621209362531) (lf 127005338427527) (lf 127005338427527)) (node (lf 1515699) (lf 1990771) (lf 1515699) (lf 1515699))) (node (node (lf 11476770955) (lf 106115490054320) (lf 126453501706256) (lf 11476770955)) (node (lf 7969714099905612644488) (lf 16309199059) (lf 133057014022256) (lf 7969714099905612644488)) (node (lf 129205167022219) (lf 13282196222757367775272) (lf 129205167022219) (lf 129205167022219)) (node (lf 101717107957911) (lf 136905641320661) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 43433863553039) (lf 7047094345) (lf 128653330300956) (lf 43433863553039)) (node (lf 121508719763613) (lf 14967054487) (lf 121508719763613) (lf 121508719763613)) (node (lf 792729753094504590) (lf 1126029664987136202) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16711622839) (lf 136905574121656) (lf 16711622839) (lf 16711622839))) (node (node (lf 6493974569610265067656) (lf 14027432139) (lf 131953610063926) (lf 6493974569610265067656)) (node (lf 2214797329) (lf 136903762026649) (lf 2214797329) (lf 2214797329)) (node (lf 131954281685166) (lf 7449960527) (lf 131954281685166) (lf 131954281685166)) (node (lf 846779546229620890) (lf 974911) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 10134610055) (lf 4228309039) (lf 3350935) (lf 10134610055)) (node (lf 10268893331) (lf 62127843434513) (lf 136353267253326) (lf 10268893331)) (node (lf 126456052375686) (lf 16242262243) (lf 126456052375686) (lf 126456052375686)) (node (lf 1515669) (lf 138005152948435) (lf 1515669) (lf 1515669))) (node (node (lf 13624270987) (lf 1679561) (lf 100065759117336) (lf 13624270987)) (node (lf 1269787) (lf 14564368595) (lf 1269787) (lf 1269787)) (node (lf 4094009387) (lf 136905372803273) (lf 4094009387) (lf 4094009387)) (node (lf 101167352135830) (lf 8121147507) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 96216999387271) (lf 14564335817) (lf 105564793733166) (lf 96216999387271)) (node (lf 8117414157133615939724) (lf 14161600663) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96218677297294) (lf 1126029114627145898) (lf 96218677297294) (lf 96218677297294)) (node (lf 12953526425) (lf 16846315755) (lf 12953526425) (lf 12953526425))) (node (node (lf 7674638256168252833928) (lf 15906513101) (lf 113262180548666) (lf 7674638256168252833928)) (node (lf 106113677893785) (lf 6174687306) (lf 106113677893785) (lf 106113677893785)) (node (lf 63225878470707) (lf 7449731119) (lf 63225878470707) (lf 63225878470707)) (node (lf 1126002723126591642) (lf 1056889) (lf 1126002723126591642) (lf 1126002723126591642)))) (node (node (node (lf 13355901063) (lf 4722659250934311747632) (lf 3187075) (lf 13355901063)) (node (lf 12282159239) (lf 114912858284177) (lf 1982578) (lf 12282159239)) (node (lf 58827026571307) (lf 128108608643239) (lf 58827026571307) (lf 58827026571307)) (node (lf 1499191) (lf 133605898215603) (lf 1499191) (lf 1499191))) (node (node (lf 7453250302387237781643) (lf 1630279) (lf 1245208) (lf 7453250302387237781643)) (node (lf 483355) (lf 14832836821) (lf 483355) (lf 483355)) (node (lf 4058562945784431853606) (lf 495455339820105802) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 1515577) (lf 7986896951) (lf 1515577) (lf 1515577))) (node (node (lf 113811198697607) (lf 1663051) (lf 128654538260526) (lf 113811198697607)) (node (lf 34087008157718) (lf 122060287819926) (lf 34087008157718) (lf 34087008157718)) (node (lf 62125695688721) (lf 16108069098) (lf 62125695688721) (lf 62125695688721)) (node (lf 1531963) (lf 70376529690716) (lf 1531963) (lf 1531963))) (node (node (lf 14161207443) (lf 15906480269) (lf 131953878499386) (lf 14161207443)) (node (lf 105563922038928) (lf 1810525) (lf 105563922038928) (lf 105563922038928)) (node (lf 12282388627) (lf 4722875450107657584688) (lf 12282388627) (lf 12282388627)) (node (lf 4362575917) (lf 8658034753) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 109961364447366) (lf 106115557171377) (lf 102264245534736) (lf 109961364447366)) (node (lf 119307280507017) (lf 1080978823360118984) (lf 133056342933606) (lf 119307280507017)) (node (lf 10994520702001000833034) (lf 127558852591782) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 4353710855362368126998) (lf 1099011914909499570) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 112159850864778) (lf 13893165191) (lf 105563585773596) (lf 112159850864778)) (node (lf 102265051635850) (lf 14967054547) (lf 102265051635850) (lf 102265051635850)) (node (lf 97318524510375) (lf 138004616011947) (lf 97318524510375) (lf 97318524510375)) (node (lf 66524816023577) (lf 4722911483303528562744) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 97317584773263) (lf 129206509461643) (lf 113261912113206) (lf 97317584773263)) (node (lf 1318945) (lf 14564368537) (lf 1318945) (lf 1318945)) (node (lf 106114751783057) (lf 7584211047) (lf 106114751783057) (lf 106114751783057)) (node (lf 279255615845777434) (lf 1056887) (lf 279255615845777434) (lf 279255615845777434))) (node (node (lf 86321931657363) (lf 495439944778072078) (lf 126456722931776) (lf 86321931657363)) (node (lf 30239724199943) (lf 14832730268) (lf 30239724199943) (lf 30239724199943)) (node (lf 102816619585683) (lf 132506990739632) (lf 102816619585683) (lf 102816619585683)) (node (lf 12685107357) (lf 3350935) (lf 12685107357) (lf 12685107357))))) (node (node (node (node (lf 1204363) (lf 532543) (lf 3326251) (lf 1204363)) (node (lf 1677910023) (lf 999913480378695822) (lf 126457662455886) (lf 1677910023)) (node (lf 127005875298439) (lf 133606435250403) (lf 127005875298439) (lf 127005875298439)) (node (lf 1548467) (lf 65428794531939) (lf 1548467) (lf 1548467))) (node (node (lf 13624254603) (lf 106115490054304) (lf 128652524994576) (lf 13624254603)) (node (lf 7969822190145161576596) (lf 14295916691) (lf 136355548954736) (lf 7969822190145161576596)) (node (lf 102266259726474) (lf 136905372803303) (lf 102266259726474) (lf 102266259726474)) (node (lf 101717107859607) (lf 16712114419) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 5301985295) (lf 14027399367) (lf 131951865233436) (lf 5301985295)) (node (lf 6936696433977169445004) (lf 14564253847) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96768768688294) (lf 1126029664987136170) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115288719513) (lf 136905573990584) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 7674566190327676371080) (lf 14832738507) (lf 133053121708086) (lf 7674566190327676371080)) (node (lf 4362346521) (lf 136903761928345) (lf 4362346521) (lf 4362346521)) (node (lf 131953275027600) (lf 7449960495) (lf 131953275027600) (lf 131953275027600)) (node (lf 1126003273486450858) (lf 70376663924798) (lf 1126003273486450858) (lf 1126003273486450858)))) (node (node (node (lf 11208351879) (lf 516151) (lf 3318163) (lf 11208351879)) (node (lf 10268893319) (lf 132505178595533) (lf 1884262) (lf 10268893319)) (node (lf 1035927981531652230) (lf 1892455) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 2007225) (lf 134706483716307) (lf 2007225) (lf 2007225))) (node (node (lf 11476885643) (lf 1745097) (lf 102264782405656) (lf 11476885643)) (node (lf 3959660571) (lf 14832804051) (lf 3959660571) (lf 3959660571)) (node (lf 1433647) (lf 131957033582792) (lf 1433647) (lf 1433647)) (node (lf 828762948696850582) (lf 8121147495) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 113809185431687) (lf 15638077641) (lf 113261375242286) (lf 113809185431687)) (node (lf 8117414155484147122316) (lf 122060287918278) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033)) (node (lf 16711688377) (lf 16846315707) (lf 16711688377) (lf 16711688377))) (node (node (lf 3422740499) (lf 14027432077) (lf 1523770) (lf 3422740499)) (node (lf 106113677893777) (lf 6174687258) (lf 106113677893777) (lf 106113677893777)) (node (lf 63225610002451) (lf 4722875450107926216784) (lf 63225610002451) (lf 63225610002451)) (node (lf 1548349) (lf 1056881) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13356032135) (lf 4722659250934311747616) (lf 3219847) (lf 13356032135)) (node (lf 819738705199775878) (lf 132505178595473) (lf 2031736) (lf 819738705199775878)) (node (lf 58827831894059) (lf 128108608413863) (lf 58827831894059) (lf 58827831894059)) (node (lf 65424767508519) (lf 1126034063570518226) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 86321394720907) (lf 13893181639) (lf 136349643374616) (lf 86321394720907)) (node (lf 102814874558611) (lf 16443449557) (lf 102814874558611) (lf 102814874558611)) (node (lf 4058562945784431853582) (lf 495455339820105770) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 35737953558553) (lf 7986798647) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 783705509597364358) (lf 7181295691) (lf 131953073193006) (lf 783705509597364358)) (node (lf 34087008157710) (lf 122059885166742) (lf 34087008157710) (lf 34087008157710)) (node (lf 35737416605713) (lf 15906717900) (lf 35737416605713) (lf 35737416605713)) (node (lf 279256166205636650) (lf 70376529690684) (lf 279256166205636650) (lf 279256166205636650))) (node (node (lf 12013756563) (lf 8707854109071898132620) (lf 136351925076026) (lf 12013756563)) (node (lf 19596148776) (lf 761885) (lf 19596148776) (lf 19596148776)) (node (lf 16308953267) (lf 132507057856689) (lf 16308953267) (lf 16308953267)) (node (lf 4362575901) (lf 8657969217) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 1138699) (lf 106115557171361) (lf 105562780467216) (lf 1138699)) (node (lf 119307280490633) (lf 941365585509941392) (lf 136354877866086) (lf 119307280490633)) (node (lf 102816082649227) (lf 127008761233574) (lf 102816082649227) (lf 102816082649227)) (node (lf 4353710855362368028694) (lf 1126033512673722546) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 1171471) (lf 127007486173319) (lf 113260167282716) (lf 1171471)) (node (lf 102264984453258) (lf 14564352199) (lf 102264984453258) (lf 102264984453258)) (node (lf 97318524510351) (lf 138004481728715) (lf 97318524510351) (lf 97318524510351)) (node (lf 11511308765289750265880) (lf 136905641238745) (lf 11511308765289750265880) (lf 11511308765289750265880))) (node (node (lf 114909770817679) (lf 113263389532298) (lf 1490998) (lf 114909770817679)) (node (lf 2214830105) (lf 16711885001) (lf 2214830105) (lf 2214830105)) (node (lf 132504104607919) (lf 7584211023) (lf 132504104607919) (lf 132504104607919)) (node (lf 103916399648939) (lf 1056879) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 117108257235091) (lf 495439944778039310) (lf 128655746220096) (lf 117108257235091)) (node (lf 56628540203047) (lf 1827023) (lf 56628540203047) (lf 56628540203047)) (node (lf 133603213631667) (lf 132506990543024) (lf 133603213631667) (lf 133603213631667)) (node (lf 12953559197) (lf 3178789) (lf 12953559197) (lf 12953559197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ae211815508a1 0x5560aa815b0899 0x55420d8153083d 0xd741af848682ab) (w 0x106e126823282b7 0x12b614482470509 0x114e24d836108a5 0x114c1ae836b08ad)) (q (w 0x12be05a846e88a7 0x8ca258c3070631 0x80c22444b385c2 0x2d423844b5840a) (w 0x12e610380d8896f 0x6b225dc35d07cd 0xec41de44bd836a 0x12fe0068286877b))) (q (q (w 0x130614382650835 0x130e14882950465 0x4d2262c1210299 0x54c10d413581fe) (w 0xd6c1b1849a898f 0x132e05a80d68993 0x1182260c4c10511 0x127a266c3af0762)) (q (w 0x13362668469076e 0x108a267c117026d 0x60c00444d181d2 0xffc20a840889a7) (w 0x8520b8c0f702e2 0x22406c421583e2 0x13560f882168813 0x86226bc2e30795)))) (q (q (q (w 0x8ec14044d98402 0x12ce16e84b289b7 0x2ea26ec103028d 0x6ca05dc0bd000e) (w 0xb8c1e340bd8206 0x11ec0dc849689bf 0xff420244e188be 0xbc0f343fd81ee)) (q (w 0x47c004440583d2 0x83422644e388a2 0xf44090834a89cb 0x11ec101845e89cf) (w 0x13ae1d8849689d3 0x57c11244ed88be 0x13c6183834689df 0x125a279c23b050d))) (q (q (w 0xfcc24b44f587da 0xa04016805689ef 0x61c0d544f9850e 0x844105844a89f7) (w 0x13ee08184fa8897 0x111227ec1030299 0xdb423c444583ee 0x84422644ff889a)) (q (w 0xc0c248444d840e 0x140e05884408a03 0x14c282c11f0291 0x142610881388a0f) (w 0xb74285c2a705a1 0xdf412783308a1b 0xd74250450f86fe 0x13dc249451186c6))))) (q (q (q (q (w 0x7e40b981e68a27 0x93412883808a2b 0x93413282a08a2f 0x115a126c2870512) (w 0x115228cc4a106ce 0x115628c836106b6 0x146622883670921 0xa8228dc2f70881)) (q (w 0x76a150c22f0462 0x76228ec1f3022e 0x62c0f4451f82da 0x5b40d04521830a) (w 0xffc20a83f88343 0x45408c80f70002 0x4660f983d8822b 0xe2a1fcc35107b5))) (q (q (w 0x3e40cf43ff8746 0x148e0a7821a882b 0x10de0db81b9086d 0xd32292c2930465) (w 0xd32293c02f0062 0x86a294c02b005a 0x3fc09c452b8372 0x6ec044819c8a5b)) (q (w 0x115c0a884288a5f 0x120a22bc12f02a6 0xd441b941bb8376 0x14c611d82888907) (w 0xb52299c2b50465 0xcc41bd4535802e 0x14e611e82d68a6f 0x14ee1e1818f0795)))) (q (q (q (w 0xf0a191c32306e1 0x62c114453d865e 0x5fc0d9453f8456 0x150e0bf81ec8a83) (w 0xbf22a2c2f707b5 0xe5a17dc2fb0462 0x5fc1cf42fd8572 0x7c40ec4547879e)) (q (w 0xeb41f345498416 0x93c123831c8a97 0x153e1fa82168a9b 0xaea2a8c27106ad) (w 0xcd215dc2cd058e 0xe0219ac35b06a2 0x82c06a4553864e 0x3b41134555816a))) (q (q (w 0x156605a82f08aaf 0x156e12b80b105e1 0xcea2a8c55106f5 0x64c0f3433b84ae) (w 0x10c06b455d8312 0x82c05780d48abf 0x158e1e783ea8ac3 0x1b4035800b0039)) (q (w 0xbfc11d82d68017 0xc401482848acb 0x15a61d783e68acf 0xe7a2b5c17f0731) (w 0x3622b6c3970312 0x4942a1456f8086 0x7ec2ab4543879a 0x28e00c80a28ae3)))))) (q (q (q (q (q (w 0xfaa224c20f0891 0x541684573879a 0x2d42a44575859e 0x15e600682888aef) (w 0x15ee2ba8243059d 0x6ac0d680130215 0xe9c0bb83988afb 0x160619983188aff)) (q (w 0xbba2c1c3270785 0x5dc1cd4585815a 0x10c13e4587874e 0x162605982f084fb) (w 0xd1c1a2803304bd 0x16360fd81e88b17 0xbfc2c7c23b059d 0x164e193837a8b23))) (q (q (w 0x16560d680130355 0x136a2cbc1c9078d 0xf3427844db85fe 0x1436046850c89e3) (w 0x85229cc2ff0a71 0x87427d42018402 0x876107852e842b 0x227dc20f0339)) (q (w 0x100407b400187f6 0x3de20180f687f7 0x21fdc41707f5 0x10342034001881e) (w 0x8061f882008803 0xf9a104c2090a39 0xcc41c0440386c6 0x103612b82ec880f)))) (q (q (q (w 0x4a2207c27106fd 0x7c426c4417805e 0xbf615782fc8a3b 0xf9a297c2570669) (w 0xb4130459986ca 0x167614382810b37 0x15122cfc35706f5 0xe942c1454583e6)) (q (w 0x156e17b855a874b 0xdfa2d0c28d04f9 0xec41f345238a46 0x1696151839a8b47) (w 0x12f22d3c3270aa1 0x90416b44bd82d6 0x16ae1da83e68b53 0x9ea2d6c00f0011))) (q (q (w 0x46213dc36504ae 0x59c115411985ee 0x16c600882d68b5f 0x16022d9c2bd07d5) (w 0x1d415545b58592 0xc622dbc2d5059e 0xe222dcc2390652 0x8e418c43898602)) (q (w 0x16f60b183808b77 0x16fe1e683070ad9 0xb522e0c3070689 0xff420945c38122) (w 0x104e1d0839887fb 0x171618f824b0635 0x15f22e3c1b5042d 0x99c2c545c9831e))))) (q (q (q (q (w 0xb522c5c3070b82 0x61c0f545c18482 0x2e40f545cb83da 0x173e1e883ea8b9b) (w 0x8e611782390b6d 0x104a2e8c17f0355 0x58c11544138602 0x17560e482248ba7)) (q (w 0xc6c18c80170211 0x6cc0c281b08baf 0xb7c16d82328bb3 0xcae19585ba8bb7) (w 0xb9617382e50465 0x14ea173c1d30455 0x9ac20d45bb864e 0xcb429d441b856a))) (q (q (w 0x177e05781da8bbb 0xf1a2f0c1d30795 0x5cc0f445e3838a 0xe9c2f145e583fa) (w 0x179e16081ac8bc7 0x7a22d9c5b3072d 0x5ec1cd45e982fe 0xcaa2f6c3a70bd7)) (q (w 0xd4c119432b860e 0x17c611d83188bdf 0xb522f9c3ab078d 0xa2225fc23d097e) (w 0xc9c08545f58096 0xf2c0e585d68bef 0x17ee0c981e88bf3 0x8de11782370b6d)))) (q (q (q (w 0x1ea2fec02b0509 0xe8c1ec407b80fe 0x17fe007810880ff 0x14ca300c1c9044d) (w 0x974142460384ce 0x136c134837a8c0b 0xa02303c28f064e 0xa3c292460984b2)) (q (w 0xa4c196859e8a4b 0x166c14342938466 0x17e2196c23b09b6 0x8fc18e459b864e) (w 0xab4155423f820e 0xb5403a858e8bf3 0x15922c7c23b05fe 0xf1a305c07900e2))) (q (q (w 0x9442c0460d834e 0x134c0f4460f8632 0x8cc138837a89a7 0x184e19383188c23) (w 0xe6230ac1930789 0x9441994617860e 0x4c03a80088c33 0x187611e82d48c37)) (q (w 0x187e231836508b9 0x7aa310c1230695 0x6f42344623823e 0x189e183834c8c4b) (w 0x8f416a82ad0981 0xd6c24146298a72 0x18ae02381368907 0x862316c1530431))))))) (q (q (q (q (q (q (w 0x504084462f81c6 0x1340a54631801e 0x18ce0b08148809b 0x53231ac0530511) (w 0xbfc1f54637821a 0x18ee095814c8c73 0x97a31ec26504c1 0x97e1a6834704d2)) (q (w 0x7fc31fc1cd044d 0x190e0c181e88c83 0x2a322c1ff044d 0xe62005c06d04a6) (w 0x79a323c17b074e 0x14da324c1eb00ee 0xf4064464b84e2 0xbc612b82f0807b))) (q (q (w 0xcda326c0b101ad 0x13c1434337822e 0xcbc29d464f847a 0xb3c30d82d48ca3) (w 0x105620a831e8ca7 0x2232ac5f905a9 0x18f4143465780e6 0xb4412482428c7b)) (q (w 0x40c0d8465985ae 0x426084831e8cb7 0x8f429c82ad05a9 0x197e11d831e8cbb) (w 0x1762084c23b0211 0x195416b46618216 0x94412582d48cab 0x199602281388cc7)))) (q (q (q (w 0x199e330800f0bb1 0x460078011063d 0x982334c3270635 0x54410c433f867e) (w 0x17be28b85ee8cd7 0x19b61a382690699 0x1082337c3ef07cd 0xdd2210c0470082)) (q (w 0x139422d4375851a 0x11c06c44b5896a 0x19c604484b889cb 0xe642d98185078d) (w 0xdbe1f7836e8b67 0xd663368359068d 0x462336c04708f1 0xa42d641198746))) (q (q (w 0x11622d6c149028e 0x1122339c20f0416 0x19242d644498422 0x63c1cc464983d6) (w 0xe0413683568ceb 0xc0c19d438186fa 0x6140c581e68677 0x19e608081b28cef)) (q (w 0x190a33dc3d104bd 0xf3c32a4643879e 0x19f61e881288cab 0x19ea33fc1f9044d) (w 0xe842d2467b8242 0x1a06107845e8b4b 0x190c1e780790735 0xf3c186831a8c87))))) (q (q (q (q (w 0x4c0a5468387a2 0x1a1e32b8685801a 0xd2c1a483cd0615 0x946128832e8693) (w 0xa7a344c3c5078e 0xbc0f4429f8462 0xfa40c481930aba 0x1a2e1c8830a8abb)) (q (w 0xdf2346c01b0149 0x108409b468f864e 0x1a4e14d82328d23 0x90a188c3b30621) (w 0x1a5615585b7000a 0x6b21e0c3c10c31 0xca411946198cea 0xfc423d432986a6))) (q (q (w 0x1a660e481aa8d2f 0x52234dc1c90795 0x1a76127832f06f2 0x51a34fc1890355) (w 0x17ba350c14b0056 0xf2c1c083c5056e 0x17be1e685b2856f 0x822351c26d0695)) (q (w 0x2bc0ec46a5815e 0x20405546a783e6 0x1aa6023845c8157 0x14c2267c367099d) (w 0x134423d453185fe 0x1906076864089a3 0x120a28ec3f10a39 0xbfc327448387de)))) (q (q (q (w 0x191e1e786468c9f 0x1fa32ec2ff0cb9 0xfbc1fc407f87da 0x19e604a867887f3) (w 0x8da25fc2ff097d 0xfa432a423785fe 0xdd61af83748cab 0x152a196c2ff0659)) (q (w 0xf342c546ab87da 0x1ab61f883d88b17 0x148a263c205098d 0xec420a452387ea) (w 0x132e10584ca882b 0x190a11bc2df046d 0xd9c19b41838306 0x16861af85a0866f))) (q (q (w 0x100a314c2ff0c51 0xfdc26344038766 0x16c600685b0898f 0x1ab2321c20707cd) (w 0xc5c08646ad83ee 0x1a8409546af802e 0x70411246b1828e 0xd5e11683568d67)) (q (w 0xc4a35ac3430291 0x61c0d646b78642 0xb5235cc1c1044a 0x340d846bb8486) (w 0xd5e1ab83308d7b 0xe7a35fc1030d11 0x1afc0d8439f80f2 0xc6c2e283328d83)))))) (q (q (q (q (q (w 0xd1401981268b8b 0xff41924127868e 0xff60e08226864b 0x1212361c3270789) (w 0x6aa362c423051a 0x6240d646c782ea 0x9d42cf46c9878a 0x7e4277427586f6)) (q (w 0x1b3604986808d97 0x57c11581c10d01 0x76129801c8d9f 0xcc411982db0b2d) (w 0x74034824f0532 0x52409180250702 0x40c34280f30092 0x7fc048815f0d42))) (q (q (w 0x57c34280090326 0x1b3c36681c109de 0x143a00ec20f08be 0x57c1c0815f06ae) (w 0x1a614b80f2804b 0x1a0400e815f0d71 0x79433e81e8803b 0x7a2127c00700e2)) (q (w 0x94e0fc8515082e 0x74198c21108a1 0x105e04881ac803b 0x79a33ec2f700fd) (w 0x5fc33a4685879e 0xa3614684828ceb 0x1292241c1030b89 0x4f411246b98746)))) (q (q (q (w 0x1b3e0fc85150d9b 0x19261e881210c91 0x94a00bc017050d 0xbfc2e7425382e6) (w 0x1b4e0b981ac8da3 0x1b560fe817303c9 0x8a236bc17f0d09 0x24c0d646d981de)) (q (w 0x174400981ac8db7 0x4c36946dd82fe 0xb5c12485328dbf 0x90418e424985a2) (w 0x3c35e45338612 0x1b86080814c8d7b 0x6b236ac0b90da9 0x1b8e0be81e500e2))) (q (q (w 0xe02372c1730355 0x40c0d5435786ae 0x1ba617f82848dcf 0xbbe17785a507b1) (w 0xb141e5818f0b05 0x17ec2b543d9864e 0xe8c35645a5879e 0x1bae02184ca8bf7)) (q (w 0x1262376c20b03b5 0x133a377c36b06ce 0xc9c2eb46f18416 0x1bd602085088de7) (w 0x1bde08b83670671 0x1a8237cc2570909 0xedc24e46fb821a 0x5b41da819c8dfb))))) (q (q (q (q (w 0x1c06058843a8dff 0x4da381c0e50845 0x45c02087058416 0x82c337470786ce) (w 0x108c268866a8e13 0x762335c47b040e 0xdd4211470b8416 0x6dc073821686eb)) (q (w 0x1c360478008836f 0x71404b470f811a 0x1c46003800303a2 0xdea389c20708f5) (w 0xd3c14b8347062a 0x76c1eb866b0226 0x124c24280b503e2 0xfa428c836106da))) (q (q (w 0x15f40d584510742 0x1a5c23d818f0312 0xf9c0edc46f0e26 0x2218ac7130d2e) (w 0x4c0c9855d049e 0x6240c781ab035a 0x19ae2df8494868f 0x12441ec8497075a)) (q (w 0x4ec0a981170926 0xb2c24280470a12 0x11ec0ed831505fe 0x6ac07c857d08a2) (w 0x82c0c78189035a 0x121209dc34708de 0x11c28441db808e 0x124a1ecc36d062b)))) (q (q (q (w 0x3742aa471587de 0x64c09d8717844e 0x63c0c481ad010a 0x125a09dc34708de) (w 0xed41d88495074e 0xd1c22483e6868f 0x121238cc13b08be 0x1c761b6871b85fe)) (q (w 0xd1c224845107ce 0x11421a3c13b08be 0x37409d844909ca 0x1c6c0c9818f044e) (w 0x193632684408e3f 0x1c7c04484350aae 0x112422f84510082 0x108c11380dd0276))) (q (q (w 0x8941a3871502c6 0x1c6209dc193031e 0x12e21a3c13b0d2e 0x1c7422847198082) (w 0x5542404347868e 0xd9c244415588ae 0x594035445786da 0x1c760ae822882cb)) (q (w 0x33238fc17f0735 0xfc265472185ea 0x14a409181488e47 0x1c9602981488a53) (w 0x1472393c0550c75 0x82c10b4729829e 0xf9a395c1f107e2 0x1cbe1db872d8416)))))))) (q (q (q (q (q (q (q (w 0x1cc61d381cf078d 0x8ca399c199042d 0xa6414d82e5074a 0x82c353429b8aa6) (w 0x61c0c284ee8d4f 0x1cde007810c8e6b 0x147228fc20b0a3d 0x82c2e3473982a6)) (q (w 0x1cba2e3c1f107e2 0x9c4119473b87e2 0x177a39ec37f0a2e 0xf3431345df8416) (w 0x5b410581d68c4f 0xcdc20983d683af 0x1cfe057851e8827 0x1cf23a0c1cf044d))) (q (q (w 0x7bc28f473d856a 0x40c394814a8e87 0xa6434947298e46 0x6ac35086868533) (w 0x1a22343c1030cb6 0x62c0d546938312 0x11c2654745830e 0xade15b837c8e8f)) (q (w 0xdf626485110931 0x1732264c36d07cd 0x7dc21f4511823e 0x1d2602a814c8b9b) (w 0x1d2e1b2835b0915 0x1d361b6836b090d 0x7a2202c3e90809 0x3161f480c50182)))) (q (q (q (w 0x10b621b86250859 0x6ee21b81bb0861 0x10c6228845707cd 0x6b221bc36b0a59) (w 0x1014094452d8386 0x122a094c3e903ce 0x105a312c36d06c2 0xc1c30c474f82e6)) (q (w 0x1d4605b80088c33 0x152c24a47538172 0x14b60b9852c8eab 0x14723abc0af01ad) (w 0xf9c099c4cb0266 0x11ac33684ca8eb3 0x1d6e0b9857c8cdb 0x11622f2c3e90bc9))) (q (q (w 0xec064475d816a 0x65e0cb83d88ebf 0x3fc1ec47618436 0x1d960bd81e88ec7) (w 0x72c20b8189078d 0x5dc20b476785c6 0xdb432141c38386 0x10142ca80088ed3)) (q (w 0x81c1f887588ed7 0x1db61f886428eb3 0x1da23b7c03700cd 0xa6c21147698d2e) (w 0x53c0a981510926 0x81c3b0864282a3 0x1da4242429b86da 0x904169476185fe))))) (q (q (q (q (w 0x7a420287530e1e 0xf0c2eb8391071e 0x191a169c2e307d2 0xdc41a88491060e) (w 0xb4c19083270926 0x114417f848506da 0xec424b83b5092a 0x11043b081fd08be)) (q (w 0x10dc247829b01c6 0x114417f8485008e 0xa6e34b845f040e 0x125c24781510929) (w 0x5461d883b7076a 0xdb434b829b07ce 0x81c22882ff090a 0x14b214dc46f08be))) (q (q (w 0xa6e237829b0122 0xc1c1f483470b65 0xe46270820085a7 0xe4428f82d30929) (w 0x124422f8437091e 0x121402381f1099e 0x114414d80b505fe 0x5ac30c42d3840e)) (q (w 0x123c1d681d9092a 0x1d9c24b8643075e 0x12441b683e90122 0x121402381f1099e) (w 0x81c22880b505fe 0x76614d869705a6 0x12520a8c1510ed9 0x1d9c24b854b0386)))) (q (q (q (w 0x1a5c0ec815108be 0x114417f848506da 0x168c24b4151840e 0x81e2b4848e83b3) (w 0xf1a12fc3e904bd 0xb4e0e8829b874e 0xe4624483510915 0x1a221e1c2050431)) (q (w 0xe9c36144058d16 0x5460a8847a8a5b 0x166a2b4c3a70789 0xecc230459b85c6) (w 0x1bf423345b3876a 0x10c621886198b66 0xf140c981890251 0xcee08b833a8c87))) (q (q (w 0xcec23786b70c85 0x125424780ff0606 0x74c242849108be 0x54430c843109ea) (w 0x125219dc45108ae 0x114422b845f0b56 0x16ae0e984d68863 0x13d41f7859b0925)) (q (w 0x168612b85a08b37 0xc3419d859b0861 0x10c626683e68677 0xfa40c381930731) (w 0xb2c15e80a68b37 0x157a0c8c1910736 0x45c250455f815e 0x7e431f461988ea)))))) (q (q (q (q (q (w 0x108c02284ce8c7f 0x110421087568c87 0x1ade06e80ed01e2 0x4ec11381870321) (w 0x1adc0a883e9039a 0xcec228815108de 0x4ec31f81508277 0x3b42ad84408277)) (q (w 0x54424284910276 0x64607885d28277 0x126219dc04708d9 0x157c22045d38766) (w 0x133a2afc0dd01da 0x1142af822b029e 0x1160e381910846 0xfa4022825308dd))) (q (q (w 0x116248815108a2 0x3c4267c55f0845 0x157e24281c70456 0xf5c1f383870929) (w 0xd441f783370826 0x3c411381ef030e 0x124423781c707d2 0x157c0a7864308ae)) (q (w 0x124c248815108de 0x114409d8485008a 0xe1e078863e866f 0xcdc1c385a10845) (w 0x121424880450926 0x11619881510276 0x147c24a83070b35 0x11c21b848f016a)))) (q (q (q (w 0x53c242845f08de 0x114113822b03de 0x1160a8844908a2 0x3c424284cf08dd) (w 0x7340a88449008a 0xec423b404582a2 0x7e4112413b88b2 0x374210864c8663)) (q (w 0xe1c2b881f9044e 0x5442248451008a 0x1102022c151039a 0x61c20b40e181c2) (w 0xcde0a88045038e 0xdb423686a7087d 0x5ac07c84210272 0x114404884170362))) (q (q (w 0x89c07885570896 0x71c19b8225029e 0x71c3a78151008a 0x108a022c151008a) (w 0xbfc02241398dd6 0x5dc183857c808b 0xb142cb41518afe 0xe1e28d807e866f)) (q (w 0x11b2209c21107cd 0x10de10884e50aaa 0xf14225c2df065d 0x136c134837e899f) (w 0x3bc322432d865a 0x157e13582f88aaf 0x11de23883af08ed 0x35402080b50839))))) (q (q (q (q (w 0x254004441d81b2 0xb1c34d45718126 0x12722d0c3270c26 0xfaa24ec3ad075e) (w 0xecc254463f87a6 0x10ae1d6842a8c87 0x17d2326c6ab0949 0x8e42c045f584ba)) (q (w 0x1982307c23b0c1e 0x5e2ec8667002e 0x127a330c1c90eb5 0x129a24ec49d0c86) (w 0xeb4253449f8c9a 0xecc24d4643894a 0xb52333c4a50c9b 0xc9c34d46b78476))) (q (q (w 0x59c0c985d48d37 0x104e24e84128dfb 0x1c7a387c25d0011 0x4bc0aa471f879e) (w 0x77610581dc82ab 0x17b22b5c3cf0ad5 0x71436445ed879e 0x93e039824e8d93)) (q (w 0x6da2d2c1730b49 0xfcc19141b78406 0x19d61e786748647 0x14aa38cc0e90e31) (w 0xbfc30742038406 0xc1c1e683968a57 0x183e10586fe872f 0x1b3a191c35d0645)))) (q (q (q (w 0xfd410146cf8382 0xfd610884e48407 0x124214fc22f053d 0x155423746ff86a2) (w 0x1d8639684748eb7 0x10ea3b3c1f30cf9 0x173c22a476985ee 0x125c1c384948ee3)) (q (w 0x1dce0be8008870f 0x56c24d83690915 0xd5e1ab850e82b7 0x1dd624783690909) (w 0x108a3bbc21507f9 0x57c29f40e181c2 0x1ac23bdc4510ef3 0x1142358c7770206))) (q (q (w 0x104a3bec573004a 0x1102209c4510ee2 0x158c209477f81be 0x79405c80088827) (w 0x19e436d81ab027a 0x57411080f302e6 0x70433f84130662 0x8840e3874e8443)) (q (w 0x8863b483da838f 0xcc61a8814f0645 0x8940f781ff0441 0x82c23983510662) (w 0x8861be83e7038e 0xdf4110870908e1 0xebc2474221838e 0x1d82110c2210663))))))) (q (q (q (q (q (q (w 0xdf4110849b075e 0x88624b81c1038e 0x4fe1a4813f0509 0xf9c142c35d091d) (w 0x71c24e846f0416 0x71e11085730926 0x11443b882110ea9 0x71c2e7830d0906)) (q (w 0x11bc0f983868443 0x1242110c2210882 0xd26220846f0d4a 0x8842b9856308a2) (w 0x6ac1c985c487b7 0x15c40d944138206 0x88c24186a10726 0xf6c1f581030826))) (q (q (w 0xd22110c1c70442 0x14fa1a4c4510ae6 0x71c11083db0eee 0x108c255828c8443) (w 0x3bc24884850926 0x7ec186852b07fa 0x8840e385cf0ac6 0xf6e1b0854a851b)) (q (w 0x12542b987070921 0x108c10884ab07b6 0x884077846f0926 0x1912146c28d08a2) (w 0xa3411083db8382 0x108c37584848443 0x196c2b8805308de 0x1ddc111815d01ba)))) (q (q (q (w 0xd042e784fd028e 0x40c24183eb061a 0x15c2146c221038e 0x6cc35882230d42) (w 0xc1c1c985630826 0x40c1f58483051a 0x71e24b81c70442 0x14640e3801d0ea9)) (q (w 0x46422042218b9e 0x466110846f092a 0x11bc21180410995 0x114408c828d81de) (w 0x88624b80dd0442 0x125c11083db0231 0x37414683488233 0x53c378422188a2))) (q (q (w 0x8841ed8348851b 0x9208cc1190ac6 0xd9424340258b9e 0x71c01281188443) (w 0x6b404280d8804b 0x52439a81c1007e 0x143c00e863f067a 0x71c08c83eb02be)) (q (w 0x4bc3bd80dd004a 0x4bc3be81c70232 0x1a1a012c1c70232 0x4640af80250382) (w 0xa142494025838e 0x71e05982f08233 0x5cc0d5813d03cd 0x150c18485a4850b))))) (q (q (q (q (w 0xd260858540867b 0x18121c9c77303d1 0x6c03343fd8096 0x8bc15686ba8827) (w 0xcc2fe450f8556 0x152e02486328a87 0xe4a287c50f0cb1 0xcf400443938c46)) (q (w 0x8861108498867b 0x1222140c5250501 0x886110836306d2 0xbe21cfc077073d) (w 0x12f4385449985fa 0x19d436e44bd842e 0x171608087268b4b 0x1432e82ab0a71))) (q (q (w 0xc741e081ae8bfb 0xa1a0d7c65f072a 0x163c0044605805a 0xffe0b683fe8b1f) (w 0xc42307c1b50c1d 0x47c31b43038606 0x6ee0dd845a8623 0x188e3a5835f0941)) (q (w 0x18ce1f485130049 0x106607480e30831 0x117a14fc29f0abd 0x1be42ac41d983b2) (w 0x45c38245598922 0x197638184348c7f 0xf342acc2f50ab1 0x11ec07384348ceb)))) (q (q (q (w 0x135610584d48d4b 0x11ba358c1ff0e81 0x155233ac3cf0cea 0x19d41f546bb8112) (w 0x8b411782f88dbb 0x1bc61d38582845f 0x1c0e23c836508fd 0x1c1624283650921)) (q (w 0x162c18382710931 0x125c2f1845e8933 0x1cb424783af076e 0x19d42ac84990d2e) (w 0x103e135840e8b17 0x156424c87750b15 0xc042b6458b8cea 0x169c1d2855e8e0f))) (q (q (w 0x121417884908abf 0x192e135864a85e3 0x12641058207092d 0x117a103c6750ab2) (w 0x123c2f187098e5e 0x81c33a85590932 0x1c9e0b1853e840f 0x88e20782230535)) (q (w 0x3b414dc6bb0869 0x178c22f82fb0d77 0x1ac23a7c2fb0d62 0x81c27a874f01ba) (w 0xe6a103c58b05f6 0xbe415782b90e6a 0x1144358c15f081e 0x12643ba474f88ae)))))) (q (q (q (q (q (w 0x2a3a7c6750e9e 0x58c077838305ce 0x2e139827104d6 0x81e2c5874f040d) (w 0xb9e3a586230911 0x144c198815b0e59 0x81c33a8499092e 0xedc22e42078ab2)) (q (w 0x7c423d4331890e 0x81c398858a890f 0x162e1d7872c840f 0x124a29bc53702b5) (w 0x162c24746238dfe 0x13b22c5c4970d2e 0x1c2424746ff804a 0xcc619883e68e13))) (q (q (w 0x156424c85370b15 0x106c17d82e90c82 0xbe4138822f0cea 0x117a29bc207056a) (w 0x11ec3ba848f0e76 0xdec1df839b02ee 0x1a2c360437b8836 0x54c0da8451035a)) (q (w 0x6dc28e845f09aa 0x10d424981f101ce 0xb1434b837b08f6 0xd1424c853705c6) (w 0x19d415e86030ab2 0x1b7417c8271045e 0x1a421bdc207056a 0x53c0af84510e9a)))) (q (q (q (w 0x2e105800b0e7a 0xefe0e484050359 0x56c24983ef0e11 0x44c1bd800b077e) (w 0x156424c83450696 0x106c30182710a6e 0xb1417d822f05f2 0x81c15a86750dba)) (q (w 0x81e3a384508017 0x11020e3c1c70881 0x292071c47b01c6 0x12121a2c07d011a) (w 0x117a0e3c491038e 0x3bc38e437b876e 0x15ac0bf85c8877f 0x101425a8430880b))) (q (q (w 0x150429a8348896b 0x10840aa813689ab 0x814316413782ca 0x816023867082cb) (w 0xe4424583ef07a9 0xf5628884d28723 0x1662269c00b08dd 0x13a4242849109da)) (q (w 0x47c33b45358d2e 0x6cc2e880930012 0x14d40bf81030cf2 0xa7c2d3867509a6) (w 0x136082804c853f 0x1343a981fd07a9 0xbec269829f02c2 0x106c2af404d8cea))))) (q (q (q (q (w 0x115c0ec429f8b4e 0x14d622684510d2e 0x2542a0404d809a 0xbc3a84537820e) (w 0x7f42acc6d70bd2 0x19d4026855f8a6e 0x13614f84d305f6 0xbf4117864b05f1)) (q (w 0xa7e02683090cea 0x134184864709a5 0x1d8c22f404d853e 0x19d4358429f891e) (w 0x15ae0bd812885fb 0x19d426981fb07d6 0x13617d804d05fa 0x14ba17ec37b091d))) (q (q (w 0x11d420682a30e0e 0xdee17a846d08e6 0x14ca2c5c58503d1 0xf52299c1050666) (w 0x14cc1eac5110ea2 0x15b2288c37b03fa 0x14461f585110b6a 0x8bc288855f0a69)) (q (w 0x2c17d804d06f6 0x14bc249437b8cea 0x7f42c545118922 0xbd42f682a3072a) (w 0x41418f452f88de 0x14bc32345338482 0xbec1bd800b08de 0x81421a437b8cea)))) (q (q (q (w 0x10d4073847b08be 0x7c08e420588f6 0x104415484010012 0xc14096856d0a66) (w 0xfe419a83390602 0x11cc23a825706a2 0xb9c1c282f508da 0xc7200fc12f061e)) (q (w 0xf5412081050666 0x76200fc01f03f6 0x1564224851305ce 0x8bc00f846f03f6) (w 0xdec33a800b009a 0x23c174411d85f6 0x4b62ba82d7056a 0x4b415182f50b09))) (q (q (w 0x1602182c22f0482 0x7ec18281e9072a 0x4b433a800b08de 0xdec17d822f0482) (w 0x7ec2b5811d009a 0x19d4117801f08de 0xdec02682fb0016 0x1d940608740803f)) (q (w 0xdec00f846f03f6 0x7e17d800b0cea 0xbd4236840d08e5 0x133427483e68183) (w 0x10c208ec3090b4a 0x30c19e812d8d02 0x144c173811d07aa 0x15b415180c10552))))))))) (q (q (q (q (q (q (q (q (w 0xc2400582fb009a 0xb9c25a8675003e 0x15b415180c10a26 0x13400f83090cea) (w 0x1694096411d8016 0x144c18482e707aa 0x101409641e983f6 0x2c060811d03d2)) (q (w 0x13428982e705f6 0xc2433a856d0546 0x19cc2cc40c1803e 0x15fc1f78459076e) (w 0x11b4239847508e2 0x13400586470612 0x30433a801f0612 0x9c413384e6803f))) (q (q (w 0xabc15c85ea809b 0x19d402680c185f2 0x15ea08ec4d3003e 0x302096c2af056a) (w 0x126411784d30c96 0xf9a060c675003e 0x11240ad84cd09ea 0x19d400f84990182)) (q (w 0x70c17440c1823a 0xd2c092857109aa 0x4b417c827104ce 0x19d400f8499045e) (w 0xabc15c871e83d3 0x150400781368483 0xd2c16581130692 0x314228874d0c96)))) (q (q (q (w 0x8bc17d81e9089a 0x99c139827104d6 0x9042e4871f05f2 0x5fc33a801f0932) (w 0x940e0876a801f 0x1c7c154800f03f6 0x13d4060817f0b92 0x19d4269811d0932)) (q (w 0x12aa007c01f05f6 0x124c14f814f0db2 0x17b2060c1fb090a 0x47617c80c5855e) (w 0x1a041984137809a 0x18aa0bfc74d0d2e 0x103c1a5814f0226 0x31417c827104ce))) (q (q (w 0x3163a6868102fe 0x11420f4c2bd0bd9 0x12642378137018a 0x2c00f800f0cea) (w 0x176c15c853c818b 0x5fa09bc22f05f2 0x1340228451040a 0x2c23780c5026e)) (q (w 0x19d400f8499001e 0x88c3a0400b8dba 0x3160fd81e9023a 0x4dc02680c108a1) (w 0x1b7400584d3018a 0x7c24c800f05f6 0xaf42c3400b8cea 0x19d400786dd0bc6))))) (q (q (q (q (w 0x4b434a400b8016 0x12a2007c00b0af6 0x11a200fc3b1076a 0x7e00f8467075a) (w 0x13624683650945 0x19e4060c0930011 0x340a640c58366 0x4760be81a90012)) (q (w 0xe72096c00d0dc1 0xbdc2c441378bce 0x7a60bb813682ff 0x522102c1870af9) (w 0x1c02111c1470e6e 0x362117c0d50aaa 0x176c2c742418082 0x14c426d82910096))) (q (q (w 0xa7e07c850884e7 0x86a15cc0370191 0x194217dc3e507ba 0x1a1c2284305846e) (w 0x59410b81b5029e 0x1a7c1e341658432 0xac41554331838a 0x6ce0b981b28667)) (q (w 0x1b6a098c1310dd9 0x24c285433582ea 0xbfc04a861c8673 0x9fe023827e867b) (w 0x6b21a4c0850971 0xdee32d834b8d26 0x1b6c079854b0011 0x8ac0ff8735082e)))) (q (q (q (w 0xf2a1cac10102be 0x198c19743d5858e 0x71434f86c287f3 0x101617f86b68803) (w 0x19a088c1110649 0xd841f343258532 0x2640418324881b 0x103e02380da864b)) (q (w 0x1dba208c35f07cd 0x27c03644318096 0x22224c03b0192 0x1c40f6444d80a6) (w 0x18f4144417d82fa 0x11a60c9868888cf 0x6c40d681010ee5 0x10f633e843c8933))) (q (q (w 0x6ea254c28b04f5 0x10406b41bb885a 0x117c0db84348083 0x1242216c69708f6) (w 0x1c4c1f344b586c6 0x61c1cd44b98d2e 0x892269c3e90326 0x7e4142c3e9050a)) (q (w 0xefe0fd83be89ab 0x322273c3cf0bd1 0x62c30a44e980fa 0x65e0cb82fa8a17) (w 0x89217dc1cf0ad1 0xd84284452f839e 0x14d61ad866e8a13 0xa1a2a0c1b90a9d)))))) (q (q (q (q (q (w 0xd9c1f3454b8c62 0x4d61b581348a9f 0x8922acc1cd09dd 0xdf41f3455f82ce) (w 0x100e20184a08ad3 0x12860b9818b0359 0x5cc0d681c10e25 0x6b40e2849e8ad7)) (q (w 0xf441be856b02e6 0x40c080839309ce 0x72428943938942 0xf440d684030d2e) (w 0xbc36b81e7094a 0x1ae435644038936 0x7142408183094e 0x126422381c1031e))) (q (q (w 0x5cc201800905ee 0x1d4c22384a10206 0x1b8a0c1c1010726 0x12660e084038d9a) (w 0x68c0e4863303cd 0xa141a580248347 0x1264004802f0346 0xe4c0c183e10e26)) (q (w 0x6cc08181010942 0x53402481688307 0x3120b4c11f0d42 0x5a40c181a5034e) (w 0x5a60e08183034e 0x1c4c31741a38356 0x53c0fc85130902 0x1d4c22381ef0b5a)))) (q (q (q (w 0x5f40f681a30202 0x4720bec1730306 0x7ac0d4814d0052 0x4760c1817d03ce) (w 0x13f40bec37d0971 0x1c4c074856e8347 0x14c024848b0852 0x21437180090346)) (q (w 0x12040c1812d02d2 0x6ac081817c8347 0x9432181a303c2 0xfa41e783d10a26) (w 0x15a208ec169023a 0x77c09081690dce 0x5f608e87130d2e 0x40c30d83090a8d))) (q (q (w 0x69608f81210ba2 0x69432181f902f9 0x5f608e818302d2 0x12e20d9c1690dc9) (w 0x4041be80090806 0x47c0be81b30206 0x60c0b481a50c86 0x60a08ec11d0242)) (q (w 0x10642b7417d8ae2 0x7940fe848b0852 0x21401480530092 0x60c0d4817d023e) (w 0x69638984810366 0x6960d2850502f9 0x53c36a862f088d 0x5f408f81ef034a))))) (q (q (q (q (w 0x69638984810d2e 0x79c33383d10345 0x5f408f81a50dae 0x6cc08181830352) (w 0x12b416386508347 0x34c021848b0c6a 0x2b401880dd0852 0x794300814102ba)) (q (w 0x1afc2ae81f90d66 0x6cc0d481030346 0x5a408e817d023e 0x18ca069c183010a) (w 0x11d208ec1c10d12 0x7e43004169816a 0x60e1f784ba82fb 0xf9a0d1c1c109a9))) (q (q (w 0x12520d2c37d0e2a 0x48c1a641b38766 0x3ac34641df84ba 0x7ae10880d883c3) (w 0xf9a0f6c1b307cd 0x1404247428588a6 0xe4e1208422869b 0xf1a1f7c2650d45)) (q (w 0xc32201c5f90666 0x106632f853104ba 0x220f6c1ed091d 0x7e41298125049e) (w 0x4960d183e90a2a 0x7040b981ad0b2a 0x10a61d784ba84a7 0x186c3ba870f0c41)))) (q (q (q (w 0x134c396830900ea 0x13d41d783870b36 0x6b42478337092e 0x1d140c986e70b2a) (w 0xfa40f781ff030e 0xcde12981c108de 0x108c06e86eb0e35 0xcdc359822702ba)) (q (w 0xcde129846f0382 0x37404282530eb5 0x12062b08440888f 0x1a242478323092d) (w 0x124c0a78193042a 0x4bc3bd822b044e 0x8560e08337069e 0x6cc1ae84f70e59))) (q (q (w 0x5dc24784930d82 0x6b432d87350312 0x11bc0e08215088e 0x1d1c38d421584a6) (w 0x1bd219bc0dd0647 0xd84223c4230956 0xc8c06e83da8917 0x124437c817f0882)) (q (w 0x854129845108de 0x146c0e3846e82ff 0x5fe17f817e838f 0x1aca0a8c3e902a1) (w 0xc2c102812706ee 0xfa40a886c3078a 0xcdc11341278382 0x94c23781c108a2))))))) (q (q (q (q (q (q (w 0x7fc1c34151842a 0xd1c093815103de 0x49e0bf8253042a 0x49c0bb86170af9) (w 0x70410a83e9068e 0x1c9c32e412782fe 0x914088415181ba 0x5fe0e2852c8223)) (q (w 0x5dc1d381370bc5 0x83c06d4137838a 0x10fc17b839081b7 0x4740f283a10ea6) (w 0x68c2e786cf03f2 0x74108844f0206 0xb1c126411d8e26 0x5040ae83050347))) (q (q (w 0x11440a0c0250206 0x7e41f483cf044a 0x69c00e83e10a2a 0x8541f542458e26) (w 0x474108824485ef 0x1c4a08ec0130352 0x18c2a1424583f2 0x93c0b380090ed6)) (q (w 0x89c112813d089e 0x6a40d3811d048a 0x1c4c00e82110026 0x1c4c0e081aa823b) (w 0x11ba08ec173023a 0x476340811d0416 0x91601281c906f5 0x47400e82f707d2)))) (q (q (q (w 0x11441f087130d02 0x4761f3801d8422 0x1afa127c309026d 0x72411287450326) (w 0x3422642f7804a 0x1a6403983310346 0x1ce0ae80250282 0x5dc34c83a70d7d)) (q (w 0x91424282f700e6 0xa1a039c0250392 0x9320a0c28904ca 0x7242cb83c5062e) (w 0x68e01286fd004a 0xf1418b82db0981 0x13ca122c1c90b2e 0x9412283ab0986))) (q (q (w 0x68e009810b0346 0x3e4228848b0925 0x124c2558508848b 0x12c00980c0849b) (w 0x1802060c1a3048a 0x120423741a38e8a 0x2140d180dd01de 0x3741c94245804a)) (q (w 0x304122808504cb 0x30412285af08a2 0x1802060c0250392 0x5ac3534245830e) (w 0x3bc2378441035a 0x72406081ad048a 0x124c1b08447004a 0x72406081b101f2))))) (q (q (q (q (w 0x1cc2428451004a 0xbea039c715003a 0x992060c73104a2 0x1d142ea860102c6) (w 0x6c4042801d048b 0x89a128c0730392 0x13d2132c1c10e8a 0x214122425184a2)) (q (w 0x94401281c90362 0x5a122c073003a 0x62436486c306f2 0x13e200bc1c90352) (w 0x1b0c1d58525058e 0x6b42be80130d36 0x5e0e48163002e 0x61c0c986c30af9))) (q (q (w 0x5e0e480170baa 0x5c012c4f50049 0x12140398451048a 0x9160e48024802f) (w 0x1a40798051050d 0x6b42cb809b058e 0x13bc39a819303fe 0x940af82450456)) (q (w 0x5e0398017090a 0x7fc1ed80ef0abd 0x1c6c00b40518382 0x17403184f2802f) (w 0x1754330817d02ce 0x94c012848503f2 0x3040f6405d802e 0x5cc0d5810306fa)))) (q (q (q (w 0x1c540e4805d0b9e 0x5c00e8253004a 0x18e18b832e80bb 0x158a034c1730d31) (w 0x1682039c01704a6 0x173c277857d061a 0x6b4039812503f2 0x72403481730dbe)) (q (w 0x94c012805d002e 0x18141404017802e 0x24c16b405d8a4a 0x107a039c23b0552) (w 0xf7437f40938482 0x4961b6827e8183 0x1d5a09ac20d0269 0x39c33841678416))) (q (q (w 0x6ae108841c81cf 0x9020e0c20f01a9 0xfdc0b2420d8422 0x916075844882cb) (w 0xc920d7c1af0ac9 0x82c25e425181d6 0xa061ca84ee84ff 0x84e10986970431)) (q (w 0x7a210cc3f30851 0x8ec0d741e9874e 0x8160e48204835f 0x193a15bc327056d) (w 0xfc23342c78986 0xc161c782ce85ef 0x7cc1c3817705dd 0x146c220846f0166)))))) (q (q (q (q (q (w 0x49c129821500a2 0x92059c4f5004a 0x59a012c0b307d2 0x2b439040b3808e) (w 0x18a176c2f305da 0xd0431d40638496 0x1752096c12d063e 0x1992125c02503f2)) (q (w 0x15f2177c4230956 0xc7e01281c90d26 0x11bc35380510881 0x9434c806902d6) (w 0x18040ff844080a3 0x36401280dd01be 0x22c21a8211008e 0x240ba81ad010a))) (q (q (w 0x114418f8051020e 0x22e01281c9002e 0x195c35e80150259 0x1b9c32d806907d6) (w 0x5601281c90206 0x7240c484cf0661 0x1a640458215002a 0x1b6c0044069804a)) (q (w 0x85400a81c90d26 0x22c0348101004a 0x1a609c8016802b 0x22e13c86f904f9) (w 0x932034c06908dd 0x5c13c84510842 0x72403486e501f2 0x188c1b740df804a)))) (q (q (q (w 0x26c1e583210d8a 0x1b4c2e786d501e6 0x5406f811f01a6 0x5f400b827902b6) (w 0x940e4806904a6 0x26e330802480d3 0x1a404d815d0495 0x57423485d48137)) (q (w 0x34e03480250392 0x68c04280ef0901 0x11bc01281c90362 0x1a404d80d30216) (w 0x180200ac0150006 0x72400a80dd08d2 0xdd42494015804a 0x5740c483c50642))) (q (q (w 0x1a640288687029e 0x1c5401281c9002e 0x3e41774051802a 0x82c249801706da) (w 0x144081845108de 0xf6400b4069802a 0x144081845101f2 0x374059409b802a)) (q (w 0x5c04d814f0456 0x1a42ab844108de 0x40c22880250392 0xc52034c01500a2) (w 0xdb4034824b029e 0x14407c810308a2 0xe0200ac017002a 0x4bc2fb83d9029e))))) (q (q (q (q (w 0x49c2e786df002e 0x72400a86e501f2 0x1b2c00a4051804a 0x1142034c0250392) (w 0x812028c06900a2 0x175400a81c9056e 0x5a034c12f004a 0x14423780dd0e8e)) (q (w 0x108c10586648137 0x5c1b6805108de 0x540b1814f01f2 0x26c132405180d2) (w 0x48c004405180a2 0x1d1408083350502 0x940e4801509de 0xc4a034c05108a2))) (q (q (w 0x7a424a81b3069a 0x64c07c83210b2e 0x1dd427787450a16 0xc24247801704f2) (w 0x540af868700d2 0x940e4805108a2 0x12140458422802b 0x1dfc21a40178922)) (q (w 0x1c4c00a8680804b 0x13c4194835880a3 0x1a625880090246 0xaa416482a50a66) (w 0x123c1f48397060e 0x22e1b6845106d2 0x1a204dc369091d 0xea42df82a90592)))) (q (q (q (w 0x26c183853307d2 0x1c141b684510116 0x1a617f848505fe 0x2fc05d802301a1) (w 0x117c397846e8047 0xa405f408b891e 0x2ce04481c08137 0x166002800700b1)) (q (w 0x38a05dc08907e9 0x11c2066c0dd019a 0x11ba069c459076e 0x7c40db40df8996) (w 0x11b423c843301df 0xd12080c69708ba 0x1a41f341278966 0x1a434081d8825b))) (q (q (w 0x1c4c096413989ea 0xb2c1cd412d802a 0xfa437380bd031e 0x62c094417582ee) (w 0xc1c165846f035a 0x76c1cc839b0996 0x123c0ba8451068e 0x70c352812d075e)) (q (w 0x13d409c801502ee 0x4a624b82ff07d2 0x123c18386f10a21 0x1a5c22f83e7076e) (w 0xc0415e87310bc6 0x1a41f483990736 0xe9c02882ff090a 0x3bc23d40698252)))))))) (q (q (q (q (q (q (q (w 0x22438b80ef8d2e 0x11bc22f84df086a 0x5ec0bb8185030e 0x1a609483a700d2) (w 0x32a094c1d109bd 0xf3c31c40238046 0x4b632080e08197 0xb942f041398cba)) (q (w 0xad420d861082eb 0x5ee1d385ee82ef 0x5de19381770b75 0x5f623a835b08e5) (w 0x296054818d0149 0x2a605880b50875 0x136c143802d0b1d 0x73c33f40b1897e))) (q (q (w 0x63e03483ea830f 0x68e347826d0aa5 0x6060c080710179 0x6b618383cd073d) (w 0x1061f280e90081 0x1a415282dd05a1 0x6c6100846e81d3 0x18d20d9c0690ae5)) (q (w 0x5435241b784ba 0x70e0fb84428383 0x17f20e4c327047d 0xbfc2b885c1035e) (w 0x41e0e481070006 0x176c304824f0bf1 0xcf404a823d0a72 0x6be083800505fe)))) (q (q (q (w 0x6bc14785db0679 0x41c04a834a835f 0x171c2374107835e 0x142fc8563020e) (w 0xcf404a853905fe 0xcf2083c01508f6 0x41e08381c105c6 0xc420d7c0030b89)) (q (w 0x1bea0e0c00300a6 0x57c111812b0006 0xe42a180348257 0xd6025856704b6) (w 0x102c1d68087037d 0x3dc1fd81710002 0x56408d854900de 0x13640f886ed02ae))) (q (q (w 0x7c4105821703e2 0x82c06a83f10e5a 0x439980d48003 0x7c41f8820b0e5a) (w 0xe630385da8003 0x8cc12383050b71 0x8cc19580690b3e 0x68c2ed83a50b06)) (q (w 0x18fc23f406f864e 0x1a940808047032e 0x11440ea819507c6 0xb8c0a7830705f6) (w 0x1bc37883270072 0xc9c2eb83b5092a 0xafc1ce4039832a 0x2d400040878632))))) (q (q (q (q (w 0xc1c248842308f6 0xe9c3618185010e 0xe40b0815f0cba 0xc9c03786f105c6) (w 0x61da849507c6 0x17c432f83790a95 0x44c0ee40398476 0x600084ea810f)) (q (w 0x18a207bc1990e55 0x197c08485ff0026 0x46e0a082328203 0x61db8001091d) (w 0x12520a0c3b7091d 0x8ec08d4157831e 0x1a42c882a50237 0x5c60fc855882b3))) (q (q (w 0x1d4a0c7c1f90451 0x35c01f814b020a 0x1442c68357015a 0xe8c1de414b8e6a) (w 0x13d422f8497092a 0x13bc0da814b079e 0xc8400a80f303f6 0x3ce06e81710702)) (q (w 0x3cc0fc81cf09dd 0x10d428180b281e7 0xefc06e801508be 0x2ce29f80f301e2) (w 0x832078c05107cd 0x57c05940f38112 0x4c00684c48167 0x164c09e83ee8297)))) (q (q (q (w 0x59a0b8c3530346 0x61405e4167807e 0xa240198466832f 0x6fe19383808333) (w 0x196a0e4c01508f5 0xfb41dd4197832e 0x7662b9849483ab 0xe2a058c23b0161)) (q (w 0x5b403f851f05d6 0x103a0f4c3b10746 0x45c23741f7816a 0x5bc08a41178922) (w 0x67c0ce80fb01fa 0x1a5a07dc3e107ba 0x3f608b84f5030e 0x3ec0b586850929))) (q (q (w 0x4561e7849481f7 0x12520b7c3e10481 0x3740b741878ac6 0xe3c2f6416f81fa) (w 0x5436186f3061a 0x108a0cfc69709ea 0x1a5c0fc822502c6 0x5be08b816f0e2a)) (q (w 0x6d410f80fb0339 0x12441f083dd02de 0x3f408981170d2e 0x1a5c00a845e81f7) (w 0x191c181849481fb 0xb54184848f046a 0x135c171819f0642 0x13d421a81d3008a)))))) (q (q (q (q (q (w 0x224042869707be 0x124438a80fd01f6 0x1a5a07dc117025e 0xbec186411783f2) (w 0x5be00a83270de6 0x67634b852f09e9 0x3ec0ce814f0269 0x5bc34b413581fa)) (q (w 0x11bc2ef844082df 0x1a5c0f781f903fe 0x13d40b7848f026a 0x3ee38a80fb025e) (w 0x1a5a072c0e501e5 0x68423740f3839e 0x123c07f86f4826b 0x10d407280fc82df))) (q (q (w 0x8940b1842309ae 0x39634b80f30326 0xf7c072832702dd 0x58c211814f01fa) (w 0x1a5c0798193044a 0x544272848481cb 0x54634b83e105fe 0xf740a885cf0269)) (q (w 0x1b0c24780ff07c2 0x39407984df01fa 0x6cc24a40ff81f6 0x3ee07d80ff026b) (w 0x3f426f80890869 0x1c5407d80e501e6 0x59c0a440e589ea 0x57c00a822281f7)))) (q (q (q (w 0x3fe34b80e508a2 0x68c0ba84090869 0x13d406e80ff064e 0x11440af8149007e) (w 0x3f434b83e101ca 0x3fc079822a81ff 0x114434b815f09ea 0x4aa07fc71501ca)) (q (w 0x15cc0af806f079e 0x54034871507d6 0x13d434b80e508a2 0x45c0eb846e8257) (w 0x3cc07e822503de 0x3fc08984f50d2e 0x1c52079c12b092a 0x39422880f302be))) (q (q (w 0x3ce1f380e58d2e 0x3f607282790239 0x172a078c0e501e1 0x132207fc3d10242) (w 0x1d64236411781ca 0x144208411d822e 0x5460f8851e8257 0x1252095c0e50255)) (q (w 0x394396416789e2 0x5d6183817a82df 0x12520bdc0e50b45 0xf3424a419d874e) (w 0x6861838494833f 0x86a0d1c3850619 0xe1415541b381ca 0x806152849483af))))) (q (q (q (q (w 0xdca102c38d0929 0x3941b8420b81ca 0x84607283d6841b 0xc2a10ac38507a5) (w 0xe142db4217870a 0x88e1d284948437 0x8e211ec0e50a89 0xe1411b4239870a)) (q (w 0x8fe2bf8494846f 0xf0a120c6270929 0xe1424e424b81ca 0x93e1c2852a849b) (w 0x9fa129c385070d 0xe14287426581ca 0x7e1c2801e84fb 0x1252005c00b0929))) (q (q (w 0xe1434a427f8a6e 0xa9639884948503 0x1252154c2fb0929 0xe14201417f82fe) (w 0xad61c285f88557 0x7b6072838503d9 0xcca15ec3850831 0x4dc24a42c9870a)) (q (w 0x1ce0398494826f 0x1252065c0cb0929 0x394045406980d2 0x6b60d684948117) (w 0xa12165c0e50819 0x3942a7428581ca 0x5660ac849481cb 0x1252074c0e90929)))) (q (q (q (w 0x1bc24a41818302 0xb4e169849480df 0x3ca0bac1750929 0x57c15b42e58766) (w 0xbae1da80f2856f 0x5ea177c36501e1 0x4f40df417b80a2 0xd9c228413d8cd2)) (q (w 0xbee1848136837f 0x444106430182fe 0x115407941118416 0xc0e04f80668417) (w 0x3ca182c0dd0a7d 0x4e426843078dde 0xbae10782ea8273 0x1192185c35f08e9))) (q (q (w 0x2d428f430d86be 0x55e08a81568623 0x220fdc1fb0451 0xc5626883138096) (w 0xc7e29e860d0579 0xa0a02ec2ff00b9 0xa22141c04b0986 0xcf403a831305fe)) (q (w 0x1d422643238582 0x7aa192c2c1067a 0x214192845109a2 0xa2401f8323002a) (w 0xb940c341eb85fe 0x74212836b0356 0x24c17f871904f2 0xc8e00a8279003a))))))) (q (q (q (q (q (q (w 0x134413c801d0125 0x562049c085002a 0x3ca0acc2bd0a9a 0x61c0df82ab0856) (w 0x1c640d381ab084e 0x163c12e809302b2 0x9e400e812f0646 0x7ac143801509a2)) (q (w 0x21403a82c1067a 0x3d4176409385fe 0x5415182f30152 0x11da054c1ef03ca) (w 0x12e423883b3026e 0x4de00a84d10aaa 0xb241e486d504a5 0x9c0548137030e))) (q (q (w 0x69c18482870d3a 0xc427e814d0352 0xcf4004825d0066 0x24c22880750582) (w 0xbfc0f582550122 0x12d424740a9810a 0xcc27e80a9026f 0x24c228800904ba)) (q (w 0x1d4160833d03d6 0x24c01680088127 0x7ac160833d00ea 0x11c41d982ca8127) (w 0xdf40f640a988ea 0x56418f824e82b3 0xac41608279003a 0xa5c14a82010346)))) (q (q (q (w 0x12c17f82870986 0x240f5825d0126 0x24e03a82c1067a 0x3220acc30708a1) (w 0xae20c3c0270062 0xb3404940eb81d6 0xfac0af86b48127 0x3d401e822e834f)) (q (w 0x2140a580bf034e 0x25c00680030cba 0x2140d5403d80ea 0xf422885cf0cba) (w 0x3425f82890542 0x24c13c801d012e 0xabc159823100ea 0xb0416681350436))) (q (q (w 0x3b4064403d85fe 0x11440db800881db 0x3d617f86d10356 0xa24014802101d9) (w 0x1344070800904ba 0x21401e808f01ea 0x86c15782b300ea 0xbfc16082cd026a)) (q (w 0xa603a870c8043 0xd0c3a4865f0509 0xed413c801d067e 0xa5c006828907d6) (w 0x8401480970c9e 0x186c049845f00ea 0xb04166821b0462 0xc42006c13505fe))))) (q (q (q (q (w 0x32014c46f03de 0xb3417f80210bea 0x14c0cc8724801b 0x68c17f81090072) (w 0x14c0cc86368043 0xbfc3298021021e 0xf6084810e8043 0x704127871109bd)) (q (w 0x1c92076c013007a 0x3b411780e302ba 0xcc01880eb007a 0x84150804b0512) (w 0x194c00980970b3a 0x24c0428279003a 0x340d180750592 0x86c15782b30462))) (q (q (w 0x4e17f82c1059a 0x8606e818701c5 0x56402981990299 0xbfc1668279003a) (w 0x68c009865f0b66 0x22009c093001a 0x86c11882610af2 0x3417f82c1059a)) (q (w 0x32c009c0750026 0x692018c0850eb6 0xce13c801d0162 0x82c31a8081030d) (w 0x9e400e84c301c2 0x80402e800d05fe 0xc04b82cd0026 0x24c01880dd00ea)))) (q (q (q (w 0x9c2098232807b 0x9e025828304b6 0xb0417f803d0065 0x4c100805d001a) (w 0x96c17c4033859a 0xf431a820a807b 0xbfc13c801d0066 0x4c100805d001a)) (q (w 0x130c0134033859a 0xf1c10283ea804f 0xcc1d8849703a6 0x37422f802709a2) (w 0x1d400180970062 0xb3416082ff0126 0x1972013c0130402 0x362018c009011e))) (q (q (w 0xc413c801d05ee 0xb3417f8075010a 0x8041638027001a 0x9c03a80090026) (w 0x4e11e8440801b 0x8c400ec1d70015 0xc6000816e804f 0x7e4154873f08dd)) (q (w 0x7bc220820d0642 0x8ac1138645029e 0x5422f8623039e 0xce248849306b6) (w 0xd6c22f820f01e5 0x13b42488493007b 0xce3bc8033002a 0x2bc07d81130dd9)))))) (q (q (q (q (q (w 0x7e423781ff0882 0x7bc0af803301ba 0x156414d404b89de 0x87c00a80dd08be) (w 0x2cc237804b0066 0x124c00a803c8097 0x55a01ec04b0922 0x5422f803d076a)) (q (w 0x188c35d8012807b 0x11bc06e801508be 0x4e019804b007a 0x136c1bf82690965) (w 0x3420240338162 0xf62ed800d8b22 0xfc073404b8c0e 0x1d60fe864880bb))) (q (q (w 0x4fa049c1cf056d 0x106c26d40b185fe 0xf440d140b3801a 0xa9c03d40cb822a) (w 0xbe4157824880f7 0x38638180f081b3 0x39e00682e3049d 0x3c2076c36b01e1)) (q (w 0x1442a040f386fa 0x3ee10a83ea81eb 0x6ca06ac05101a9 0x144109410980a2) (w 0x35e02880d6821f 0x1aaa08ac0510335 0x144291413f80a2 0x56602884148297)))) (q (q (q (w 0x5920c3c0510431 0x14429a416580a2 0x60e02881828337 0x3920d2c05103d9) (w 0x14408e40e580a2 0x69e02881f6823b 0xb9208bc051022d 0x14405441a980a2)) (q (w 0x2a617380f080a3 0x19da06ac08501a9 0xbfc03941ab8196 0xe617f803880e7) (w 0x6ce00682b50ac9 0x11420dbc6ef01e1 0x7141ea40418082 0x1abc1c041bf8d92))) (q (q (w 0x40c20041c18d42 0x74e05680d6839f 0x4220f5c03f01ad 0xda40784109829e) (w 0x25604a862883db 0x1a1c09181850189 0x14a20fbc4dd0206 0x5c40d1420587d2)) (q (w 0xb0c2ed831d0632 0xc9c03483e90b76 0xd7c1b6849308a2 0x5c617f84850eea) (w 0xe24102808704bd 0x5c424b83a307c6 0x1d4237816d016a 0x7dc22f80690a36))))) (q (q (q (q (w 0x12141b684510eea 0x11ea043c2ff0e0a 0x1c2c22081f10c82 0x87421a816d0ece) (w 0x117c03480b502da 0x17ec23d420583ee 0x192403a81f90882 0x1a4043820508de)) (q (w 0x1dd40b8849707c6 0x1214382836d08a2 0x74c2e5407585fe 0x108c02180df0242) (w 0x124c228807502c2 0x1c14242835f06da 0x872021c2ff07d2 0x3e408a407582da))) (q (q (w 0x44c1128147036a 0x5b428f81dd03de 0x37e07a843c810f 0x3c207cc2c50661) (w 0x3e432d41138086 0x1140e580f98206 0x3e60e280f8822b 0xecc1d6848f092e)) (q (w 0x10c175845f0226 0x1c6c237820700d2 0x2b42f285028227 0x4fc24b41138226) (w 0x44e08980d682e3 0x117a0e9c2eb08bd 0x76c21a80bb0226 0x1c6c17f8451008a)))) (q (q (q (w 0xecc07c848e8177 0x2ec021806901e2 0x74c021806902e2 0x11ba021c0690086) (w 0x89c05680b50a42 0x11440ed81ff01b6 0x183c23740bb82ba 0x22405d81fb0456)) (q (w 0x10d432e801508be 0x3741f486a5004a 0x63c0148228804b 0x2d40a8402981ba) (w 0x1a4021802908f6 0x36e38280f08177 0x1a401280450c92 0x38c05d846f03fa))) (q (q (w 0xbfc03480430052 0x1c140fb87748053 0x1a40218025008a 0xa422f80f105fe) (w 0x117c08a84968053 0xecc1da83ad091e 0xbfc0348043004a 0x124c1af80f10177)) (q (w 0x11409c848502c2 0x10c01280bb0052 0x292012c2ff00d2 0x125a014c08f0032) (w 0x147c22f404380fe 0x19740ae853e808b 0x394248406981ba 0xaa40ba844a814b)))))))))) (q (q (q (q (w 0x188c10640bb854a 0xd8415480bb0642 0x292072c4510926 0xbac07280c1026a) (w 0x53c0b1849306c2 0x5422f8025060a 0x1a632e806908a2 0x28a052c02507d5)) (q (w 0x190403440a3811e 0x3e606080f081cb 0x44e22082090921 0x45603481cd0321) (w 0x147c08980bb01f1 0x110423780af03e6 0xd8400a845f004a 0x114407281150926))) (q (q (w 0x73433f830502ba 0x1a4096806901ba 0x2be0bd845e80d3 0x1a9205dc14101e1) (w 0xa426840e580d2 0xa603480dd01ca 0x204051818b01a1 0x38c259803b01ba)) (q (w 0x9c034802909a2 0x13c00280250b62 0xec06e801900ce 0x1a426880e30966) (w 0x6603486a50052 0x37405f80810191 0x106c001826f01c6 0xa425980050032)))) (q (w 0x2ba001c0690d4a 0x125c0c3848f04fe 0xa64249835f05c6 0xb7426884c3090a) (w 0xc35280190052 0x380d2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,132499137585207),(1,9060630561),(5,14832746610),(6,15503917263),(7,8486502194534202065096),(8,127008760782983),(9,15705055407),(10,1581239),(11,1053955572166934608),(12,13959749665),(14,995412080043081874),(15,136351656632435),(16,8117481728719608438817),(17,66497856892333821558685842),(18,223),(20,14496620577),(24,132498533605431),(25,72846304027456941967409305),(26,8191291231262745960587),(28,8892371099300633428145),(30,136904701501644),(32,783691760466608145),(33,136347160117308),(34,819718358127042586),(37,136905372786895),(38,1117021364273741935),(40,8855473085557179367471),(44,113259563843727),(46,78619443912729),(49,131957033328807),(52,1581089),(55,1121528813869990002),(57,1040445325658185842),(58,4464643553819619680281),(61,7859114700806605160595),(63,66528171753532),(67,477898054357111743575000277018),(69,126456320933998),(73,1121528813870129327),(74,113811735560327),(77,102264984453263),(82,250),(84,131957100494966),(85,7969822190145430036616),(87,12214804590),(88,584378731421040985658298343599),(89,127008425763018),(93,15435939895),(94,1040432131183337622),(96,136354341593207),(98,824256600089084042),(101,16846184635),(102,8117432186925086769185),(105,1035930181091385402),(106,10133700634),(107,2147696654),(108,122060623413398),(109,15705161846),(111,58034195270651978623410208),(112,1053955575388225600),(113,12886179873),(115,8855477611153214087283),(116,117108257243250),(117,66496713050082214595928203),(118,7919689775),(119,105557076140057),(120,966766),(121,131957100691574),(122,544971293066715168),(123,4390617855957936635927),(125,128657760141427),(126,13892501614),(127,129205167055002),(128,1040455772629549230),(131,136903090692231),(132,97311141593120),(135,35738154827808),(136,297139765641665520304751247404),(139,7919493167),(140,16108011631),(141,8523395677733214814350),(142,7600896292774574678048),(146,43985767284783),(147,7526992244335807979656),(148,16712106137),(149,7919771727),(152,2213875028164350263311),(153,499935296725835808),(154,1925234),(155,15705358447),(156,1179681),(157,1116994974384054330),(158,75264524655623515695079595),(159,8121114734),(160,15436013623),(165,72846488431799445993488416),(170,1080969473349263407),(171,1532018),(172,69823804902845401987997718),(173,131956832059503),(178,8523219982912391184416),(179,1062978720179241074),(180,131953878499355),(183,7919747131),(184,16643940462),(186,136904970133618),(187,1121528813870358728),(189,8121073719),(190,1080992565912526906),(191,1121528813870047346),(192,8523220017003292156018),(193,7919771751),(195,8121098343),(203,127005875363990),(204,8634076139426088837262),(205,7919771755),(206,16712114290),(207,16846250098),(208,129208120270962),(209,15705333875),(210,15435980910),(211,43434669105174),(212,7718420583),(213,124807120625834),(214,1058472916428152946),(215,8634008573885799587975),(216,102258943918128),(217,1040445323443585139),(219,128658296455215),(221,1116998272919207993),(223,136904768544951),(224,72846414604324297063653515),(225,1035913683047817277),(227,128656686399644),(228,1499200),(231,1121528813870047407),(233,12214755438),(234,545000433883349080),(235,116562393710707),(236,15772401778),(239,9224430507025914781835),(240,65289410557456870878118033),(244,544998780857442359),(245,9596829722),(246,7919689807),(256,14295916658),(257,544971292731113504),(264,7785513020),(267,15436898419),(269,999917878760751219),(272,128658297176175),(273,9187564043225643262066),(283,136903090839667),(284,1040453574210429043),(287,1126036811208384626),(288,1058472919582457970),(290,4462667441652123926058495919726737),(293,292766964349526048),(294,136354877857907),(295,9150666051479267827827),(296,596734554919356978718689050764),(306,55313890563358362695893018),(313,9187518994034289942662),(314,1085496168627699853),(317,58829241442374),(318,69521425910033900995919987),(320,569519521424211857348624973939),(326,797195961876471822),(329,9187564044874642219212),(332,132505379938449),(335,752161614132011022),(338,136903694753906),(340,136904768495730),(346,119311172780147),(349,9003002016999626956948),(361,136903694426226),(371,131957100494959),(373,7718420535),(375,7919722575),(376,128656685629466),(381,1121524965512241266),(382,15436529783),(384,1121528814071373938),(385,537328847096122236276697055372),(389,1080966172600033338),(390,1080963973576777782),(393,932325396946477190),(394,7637816817918155997217),(406,8892384612848361922736),(410,12349530259),(412,999917878827737235),(413,927843781712404495),(420,83017490235406),(446,131957100691567),(480,131957033476281),(508,1080992019110412438),(510,8670969628123867521163),(511,4464643553821163216951),(515,9150670554527931367600),(523,101167352135833),(534,105565331324988),(536,62871780292669494613074056),(539,927843780974084118),(546,1053928081825734717),(553,131956831797359),(555,128656685785135),(577,9150666051479267631279),(579,12885401659),(596,114906146398278),(599,1523739),(601,14564294809),(603,126456320278555),(608,8191331766408306016398),(609,116562259992721),(611,508942495779250208),(613,3959685134),(614,136354878374007),(616,12886081569),(624,136352328237113),(625,842267148361449518),(628,66496823744058005826723980),(637,531455546046693398),(638,1040432130981970062),(639,927847088032440384),(643,932347939015483531),(645,16712007869),(646,122060086124691),(651,132505715417264),(652,15704899695),(653,1278045),(654,35738087718944),(655,517946946456313882),(658,132505379938511),(659,1126029114626760843),(665,127008761045127),(669,16712007896),(680,1085496168627806416),(681,1121528813870252208),(682,3959685142),(685,7181295645),(690,127007687565462),(699,4362559538),(713,1121528814205984976),(724,1040453573807358087),(725,136904768495769),(726,792729753094414482),(729,126456051982451),(733,136905372786904),(734,1085495067505336465),(737,999917877821104281),(741,137451504222362),(742,927827290380312637),(743,15772401851),(745,1053968764628787306),(748,12282282134),(749,16711885004),(750,136905372664009),(760,127558852821199),(761,136903694917816),(769,121510599155912),(773,127007485812883),(777,1121528813870399686),(780,8855491099955487432747),(783,1053955574717079606),(786,131955220668463),(800,12953297049),(806,1080990362393010288),(808,1121528264047395016),(810,1130512370671730834),(812,8486502188486216564870),(813,1040432681274695830),(815,127008761307302),(821,129208120131698),(822,7600923351755667136544),(829,8670987641421523443850),(833,1130531065322496166),(850,12886147105),(852,927841582420713487),(865,1121530463808970936),(867,101167352037523),(874,842273747042017419),(877,101167352135827),(882,102816686727334),(883,1040432681274720431),(884,114363102478478),(886,32989308600346),(887,128658296397871),(891,486447588594638895),(898,15705161839),(904,136901614035083),(913,9597050912),(916,8523220016997251637280),(917,35738087784480),(922,132504104624303),(924,508942495980576800),(929,851243555451494426),(937,102814874558598),(940,531460494117429280),(942,102266795638811),(943,66498483964537087903039633),(947,66528171483165),(950,7919747137),(953,842273747645841542),(954,15436726383),(957,132504104468526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc24782b50b51 0x125c0478005030e 0xb7414c849305c6 0x6426886a50052) (w 0x3aa001c02500d2 0x3b422840058102 0x9e0f881e88033 0x9ac13784e903ad)) (q (w 0x3ac00440298462 0x8cc06c83390106 0xc06e80250052 0x1a9404884d101c6) (w 0x494228404f80d2 0x2404d802f09fa 0x124409a804f00f2 0x8d4242828b04f6))) (q (q (w 0xafc12380030486 0x23e13d8490809f 0x28e11a84a90909 0x4d4249835f027d) (w 0xa6424b80a30922 0x13c16882dd05c6 0x134435280250122 0x4d2027c069090a)) (q (w 0x125c13d849103d2 0x1214352828b05c6 0xffa051c069046a 0x9416881350546) (w 0x9c33540bf8762 0x117c23780bf059a 0xc9c0958492804f 0xb3433583b50a76)))) (q (q (q (w 0x28c0138497090a 0x11bc027845f03e2 0x2fe12380030486 0xa6014807903ad) (w 0x4d42dd829d0462 0x9c24b80bf05a2 0x38c35280dd004a 0x28c12380030486)) (q (w 0x11bc027845f03e2 0x1214145808f00d2 0xd7c2494027846a 0x23e01282d6809f) (w 0x1a94171817b092d 0x65c22840a380d2 0x124412b83510dee 0x123c051845f026a))) (q (q (w 0xb8c24b8493030e 0x23c01480690d4a 0x134414c80e301ba 0x1a435284b305ba) (w 0xa404880ae8053 0x125c013848508de 0x13c03486a505c6 0xb7424284d10532)) (q (w 0x8a014c0690d4a 0x117c10082af0e86 0x13f412880b50532 0x12416a82cf0926) (w 0x123c24884510246 0xd7c1b4836506da 0x11bc35280dd004a 0xdc0148027090a))))) (q (q (q (q (w 0x134407180030012 0x80416740bf80d2 0x942e140d9804a 0x3ae17580d881cb) (w 0x1a94072803108bd 0x1c4405540ed80d2 0x59c248406180c2 0xbcc0a28257021a)) (q (w 0x32413680ad005e 0x19400d8099053a 0x1a9406e804900c2 0x13440718037090a) (w 0x19605f80f080c3 0x125c0d3806108a1 0x86c00e80650762 0x1a94072845f090a))) (q (q (w 0xc00480bf01da 0xa8c16a808508de 0x940348029059e 0x117c05f80eb004e) (w 0x1a94013802901ca 0x23416a401d80d2 0x940138029003a 0x1a423d80690d4a)) (q (w 0x117c04880e8803b 0x124a013c3b70766 0x3424780270306 0xa4414b84c30966) (w 0x7403486a509a2 0x6d420b84e0803b 0x11440b08406804f 0x3c41ae836b0926)))) (q (q (q (w 0x125c1d7801d0272 0x49c0044029891e 0xa4116801b0862 0xc03480dd01c6) (w 0x3c2014c01d0272 0x1a92030c49106c6 0x842014c0690052 0x7b2032c3a3090e)) (q (w 0x121424b848f075e 0xb8c16940298052 0x29a04cc0690d4a 0xb8c046807d03a2) (w 0xa4c1d581288157 0x2ac00483fd006a 0xc01282370ca2 0x1a9417184d101c6))) (q (q (w 0xd604c806901ba 0x2ae13e809103a5 0xda4116801b024e 0x26401a8485001e) (w 0x13440718003004a 0x37435282e3091e 0x94055400f80d2 0x78414040358006)) (q (w 0x23403e850d0cb2 0x942428369006a 0x123c26880e30006 0xd603486a505c6) (w 0xb4411980790ebd 0x94046807d0a1a 0x241fe80608133 0xecc01a82370132)))))) (q (q (q (q (q (w 0x13440718003004a 0x3c35282e3091e 0x74014806901ba 0x1a435282e305a6) (w 0x62c063400f8052 0x9416880a700f2 0xa603e808d01ba 0xd7c02d81610925)) (q (w 0x284078806d00ce 0x75201ac48501ba 0xeb416c83830642 0x1861af80a280b7) (w 0x184249816100b5 0x2cc242865b08be 0x4fa02dc4970746 0x1b6228806186da))) (q (q (w 0xeb401a805b80b6 0x2c01482e3092e 0x9c413380b3090a 0x7400182330076) (w 0x3c286808d000e 0xb840f04029804a 0x11440c080ae806b 0x95c13b834f0dee)) (q (w 0x6b4248826306ca 0x112051c485000e 0x28c0308451017a 0x7bc2378497090a) (w 0xb8c05680770c16 0xec04c80c901a2 0x37401a82330052 0x3c286808d003a)))) (q (q (q (w 0x1a4268807d004a 0x1762014c06901c6 0x3940e583cb00c6 0x5dc28f845f0122) (w 0x8e417a846f0086 0x3c012800d0016 0x11ec23781f1016a 0x62c011403580d2)) (q (w 0xb440eb8083014e 0x38c06e80250122 0x10e01a80690052 0x32401180ad0e85) (w 0xdc23780dd0102 0x38c00180290012 0x117c01a806909a2 0xaec06c40438086))) (q (q (w 0x1860b08450808b 0x18e1a783550dee 0x29c022823304ee 0x124412b81930316) (w 0x19c03582410036 0x84011809b005e 0x11bc00e80dd0192 0xdc007800d090a)) (q (w 0x38c00180290012 0x10c01a806909a2 0x6e03480e30102 0x334068809b0605) (w 0x8e26880e301ba 0x134404e80a100b5 0x121416e823304e2 0x125c17086030166))))) (q (q (q (q (w 0x1b2017c06905c6 0x2c01780670092 0x8c30180b3090a 0xb84007801d01ba) (w 0x2401b82e3092e 0x134407180030052 0x1fa011c0690036 0x1344071800505ea)) (q (w 0x9141468490800b 0x1144002800b0482 0xb401580490136 0x3c00e803f062a) (w 0xb74170823308de 0xa400482e3092e 0x6c26880e30006 0xae01181ef00d2))) (q (q (w 0x124413b825700c5 0xdc00581350042 0x1a424284d101c6 0x1a41a780648017) (w 0xdc0108276805b 0x12010c4d101c6 0x2c01680210186 0x46c033806b013e)) (q (w 0xdc01181ef0056 0x11bc0048233092e 0xb8417180e309a2 0x94014801b05ba) (w 0x74001806901ba 0x1603486a5001e 0x2e04081fd018d 0x1a9400280dd0172)))) (q (q (q (w 0x2a007c06901c6 0x3740078009016e 0x38c35280050006 0x5e403d400b80d2) (w 0x23403e81e10466 0xec00484b3016e 0x38c268800b006e 0x1400180690d4a)) (q (w 0x1607f84508007 0x13fa005c61f01e1 0x3e1f18451023a 0x6e24981f102c9) (w 0x7622e855b0871 0x3c2010c13701e1 0x214132402382fa 0xae0a484508053))) (q (q (w 0x1142016c3ad092d 0x13f2017c7590e52 0x6bc00480530332 0xd611d8073004a) (w 0x114201bc35f0ed9 0xc3422e403b8906 0x40c36380088087 0x9c0b58576808b)) (q (w 0x11bc24b81bd086a 0x9e23d846f0e56 0xa60f880290aa9 0x16ea013c003004d) (w 0x1262c983530bb6 0x11bc25787290081 0x3c41da845f0846 0xa6416d85ba8083))))))) (q (q (q (q (q (q (w 0x3ec02080270092 0x6d40d84041804a 0x154c0a7819d078a 0x5a024c027064e) (w 0x1040ba80490516 0x43544017804e 0x33c05680d70676 0x154413a81c701e2)) (q (w 0x67428583c5031a 0x154c0b0845102fe 0x9c0208175064e 0xb6c1114001802e) (w 0x10400b80010532 0xed401b4001804e 0x5e242849308be 0x5c00dc01b08dd))) (q (q (w 0x400d40178002 0x124407b819a8037 0x124c22f8555026a 0x400b801b08de) (w 0x5e0e283348003 0x22c23784af0051 0xb7c2ee40018002 0xa9417184348037)) (q (w 0x30423785550112 0x5422f80f1004a 0xa600a845f05d6 0x9400682db0235) (w 0x4e0098518806f 0x11b2020c04f0909 0xcc17440498616 0x145c2b282ad0a4a)))) (q (q (q (w 0x124a019c025001a 0x1d9c220404f86c2 0x125c03a84350c82 0xa41f1801508be) (w 0x18e01280fa80b7 0x4a02dc05b08dd 0xa402d802503b2 0x8dc39180368027)) (q (w 0x196237801300b7 0x10ca020c0290082 0x117421b80890b56 0x1142033c01506da) (w 0xc9c03280670126 0x10600980290082 0x764248835b0925 0x19601280410052))) (q (q (w 0x115a033c0130096 0x1a6012845103b2 0x19c034815f00dd 0xa4009804100ca) (w 0x57c04340138006 0x10600980f28053 0x11841d983f90551 0x540208013099a)) (q (w 0x543ae80d5004a 0xc009837d0176 0x542d9816e8083 0x9402081d90026) (w 0x2ea020c0130232 0x117c00981370026 0x4c17e802880cb 0x12bc020801508be))))) (q (q (q (q (w 0x123c00a82fd0032 0xbf401040138026 0x76400a80648033 0x4e23780250026) (w 0x1302014c237006d 0x942e74041804a 0x96012819880cb 0x1142033c12308a1)) (q (w 0x15422840698242 0x1ae082845080ab 0x114202bc12f00ad 0x57c228406d828e) (w 0x1ce0a6845080df 0x114203ac11f08a1 0x4bc22940778206 0x1f60a1845080f7))) (q (q (w 0x1142029c05308a1 0x4bc085407f8a0e 0x20e2d684508103 0x1142043c67b08a1) (w 0x1cd4228408989fa 0x23605884508117 0x1142048c53308a1 0x77c2284093818a)) (q (w 0x26e37384508133 0x114204ec12f0201 0x704228409f827a 0x28e0e784508143) (w 0x1142007c12f001d 0xd42284045808a 0x9e0098026806b 0xdfa053c01308f5)))) (q (q (q (w 0xd4c1478259011a 0x5b42bb80a6811b 0x11f2055c13508de 0x2057c36b0266) (w 0x2c6009846b0092 0x2ce1a881f50221 0x10ba011c0ab0045 0xb8c16d804100ba)) (q (w 0x11ac058800d0476 0x8c069813b0026 0x32011c003032a 0x3bc21a404185c6) (w 0x9c01180130082 0x66c1ad81410002 0x2ac00984930922 0x19b2011c003014e))) (q (q (w 0x4dc05d405d8026 0xc423540b18156 0x2018c0230026 0x8c01880130096) (w 0xc600180270162 0x2c4011804b004d 0x8e01880ab0e0a 0x4640d4403188be)) (q (w 0xbec09a80ab891e 0x2ae01880270156 0x19c022c1c50089 0x14c02240678112) (w 0x2ac018810700ce 0xda022c063004e 0xd201bc03d045a 0x1140558031026a)))))) (q (q (q (q (q (w 0x176c2f98232806b 0x2340e2801b8036 0x18c0138031006a 0x9c09a8300808b) (w 0x1160188035008a 0x11401a80a3004d 0x11602880358062 0x14600981a908f9)) (q (w 0x3c2031c03500f6 0x1932033c03500f6 0x18c01a80670e72 0x11aa022c135008a) (w 0x114013801300b6 0x1c1a481b280b7 0xf412c827300ae 0x41c01a8029007e))) (q (q (w 0x16c02280270062 0x67c0d0823e800f 0x9c0188045000e 0x1ce401a40078006) (w 0x1bb2014c0a708de 0xa430c816903e2 0x1c01a80a708de 0xa601f8036800f)) (q (w 0x6a2003c003000d 0xf601a847106d6 0x12dc26581310a39 0x1440f880f10766) (w 0xd4009803d015e 0xd600380270096 0x9c0188301026a 0x1e0018035000e)))) (q (q (q (w 0x2018c25b0dd1 0x8c009845b0086 0xf60e48035800e 0x600380130001) (w 0xbc0ad403f807a 0xf401f83e30092 0xbe0018007006a 0x1c05387750001)) (q (w 0x8c051845e806b 0xd402e8023805e 0x2017c007004e 0x4c011802f001e) (w 0xc01a8027000e 0x2003c1790003 0xf44000400f83f2 0x8e03480008027))) (q (q (w 0x2013c1e30001 0x79c000402f816e 0xf60f28000806b 0x201fc0750001) (w 0x55c000404380fe 0x1260328000808b 0x2028c6550001 0x1a0c0004057810e)) (q (w 0x1760b9800080b7 0x2031c1ab0001 0x1d4c00040658daa 0x1a6372800080cf) (w 0x203ac5cb0001 0x1dcc000407b89c6 0x21e065800080ff 0x252000c0050001))))) (q (q (q (q (w 0x149c02b400580aa 0x12400c40558026 0xd40c586da8033 0x1404c807f0012) (w 0x85c01180130032 0x1402a8000800b 0x9340108045042e 0x70c0874001808a)) (q (w 0x1ec0218065029e 0x11f408380170012 0xdf407883b3002a 0xa3c01840058092) (w 0x2402981c50036 0xc0028107002e 0x692000c0190002 0x11402480010442))) (q (q (w 0x1601380a48003 0x200bc01f01e1 0x2a402481a3049e 0x11400cc01f0092) (w 0x197c03e80248037 0x8c0d180230476 0x13407840218002 0x117c07a847a804b)) (q (w 0x8c3828016804f 0xbbc2e640178042 0x1d2018c0df088a 0x56201ac0170026) (w 0xcc25980850376 0xcb422f800f051e 0x125c11d800d0072 0x9a019c0010346)))) (q (q (q (w 0x7c019802503de 0x5c00d803d001e 0x22c00d4017806a 0x14404284fa804f) (w 0x117c0dc81090142 0x2400f849708f6 0x294048816b000e 0x68c00b8001004e)) (q (w 0x114001801b006a 0x23a002c0050013 0xaa00bc07100f2 0x2400280ad03d6) (w 0x68c00080190072 0x17c2de401b8092 0xc407040278ef6 0x1b400b8317004e))) (q (q (w 0x4041802f0056 0x20c24b80590016 0x7c00280090056 0x1600d80490032) (w 0x2c07082030049 0x140a7806f003e 0xc00c80490036 0x21c0524005808a)) (q (w 0x4002803b0013 0xfc02e80928017 0x5e000800500ee 0xc6c1bc83770295) (w 0x26c26881b500c6 0x1b402e849700c2 0x1dc0e48015002e 0x1600080050016)))))))) (q (q (q (q (q (w 0x118a005c0230151 0x117a00bc3b5003a 0x2e010800b076a 0x660d980e7012d) (w 0x2c0008075010e 0x14020842c8037 0xf40f7800f0002 0x1e005801b000e)) (q (w 0x74a007c01701e1 0x2c03a801305ce 0x182c00c4007800e 0x1c00080490346) (w 0xb9c033800e8027 0x1e00380130092 0x1ac03980090021 0x114000800b000e))) (q (q (w 0x6240c286c2800f 0x12c28d82f08013 0x2401e80ad00ce 0x16c04f806b0a16) (w 0xc9c02480a50346 0x40028007008a 0x140e28068800f 0x6000800700ee)) (q (w 0x16cc0008049036d 0x1241da80da800b 0x1240d1809c800f 0x117c00280070002) (w 0x6d414f8068800b 0x1e0a98047098e 0x54c12580b3098d 0x189400381c88013)))) (q (q (q (w 0x263128008800f 0xc3c00a84790912 0x1400380010772 0x22003c0490002) (w 0x189407885d30766 0x541dc800708f6 0x1e0248001000a 0x4003862502e1)) (q (w 0x6fc30940078926 0x1402481a3064e 0x115c0d24007800e 0x1e00080070092) (w 0x1c01681170001 0x12422b813e8013 0x24003848d0002 0x414f865e800f))) (q (q (w 0x55419a83128013 0xdc2f880090782 0x41c00a8001001a 0x1c02480290346) (w 0x26003804b000a 0x240e2808100d1 0x1400381070002 0x140278000800b)) (q (w 0x1bba004c0070096 0x400280090092 0x1401680fc800b 0xb640ea4009800e) (w 0x17c400683a30642 0x1240d186ef0946 0xd9c1f18005000e 0x11400180010012))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h79 h84 h86 h95 h107 h109 h112 h119 h123 h126 h128 h136
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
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
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u90 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u63 Z1557 63),Z3489,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u90 Z497 90),(R Z2005 u119 119),Z4075,(R u90 Z497 90)⟩,⟨Z960,Z2488,Z960,Z960⟩,⟨Z1277,(R (R Z2910 u119 119) u128 128),Z1277,Z1277⟩⟩,⟨⟨(R u65 Z221 65),Z1646,Z3906,(R u65 Z221 65)⟩,⟨Z611,(R Z2063 u112 112),Z4158,Z611⟩,⟨Z1064,Z2647,Z1064,Z1064⟩,⟨(R Z1367 u155 155),Z2965,(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩,⟨⟨(R u15 Z308 15),(R u107 Z1792 107),(R (R Z3952 u48 48) u112 112),(R u15 Z308 15)⟩,⟨Z701,(R u107 Z2200 107),Z701,Z701⟩,⟨Z1161,Z2744,Z1161,Z1161⟩,⟨(R u90 Z1421 90),Z3117,(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨Z398,(R (R Z1903 u97 97) u109 109),Z4044,Z398⟩,⟨(R u15 Z779 15),(R u107 Z2258 107),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨Z1218,(R u63 Z2815 63),Z1218,Z1218⟩,⟨Z1480,(R u63 Z3236 63),Z1480,Z1480⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u63 Z1568 63),Z3553,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z518 15),(R Z2010 u119 119),Z4109,(R u15 Z518 15)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2934 u61 61) u185 185),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1656 u95 95) u128 128),Z3914,(R u65 Z231 65)⟩,⟨Z616,(R u107 Z2106 107),Z4165,Z616⟩,⟨(R (R Z1072 u81 81) u86 86),Z2679,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1381,(R u90 Z3001 90),Z1381,Z1381⟩⟩,⟨⟨Z329,(R u98 Z1827 98),Z4017,Z329⟩,⟨Z719,(R u107 Z2207 107),Z719,Z719⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2749 u119 119),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1427,(R Z3121 u123 123),Z1427,Z1427⟩⟩,⟨⟨Z402,(R u98 Z1937 98),Z4048,Z402⟩,⟨(R u15 Z785 15),(R Z2275 u112 112),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R (R Z1234 u84 84) u86 86),(R u63 Z2823 63),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨(R Z1496 u95 95),(R u127 Z3255 127),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 (R u15 Z1573 15) 63),Z3774,(R u65 Z127 65)⟩,⟨(R u107 Z548 107),Z2041,(R (R Z4136 u48 48) u112 112),(R u107 Z548 107)⟩,⟨(R u18 Z985 18),(R Z2615 u179 179),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2947,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1739 98),Z3925,(R u65 Z238 65)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z2151 98),(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨Z1132,(R (R Z2697 u84 84) u114 114),Z1132,Z1132⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3025 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z336,(R u98 Z1839 98),(R (R Z4025 u48 48) u112 112),Z336⟩,⟨Z723,(R (R u107 Z2219 107) u123 123),Z723,Z723⟩,⟨Z1190,(R u62 Z2755 62),Z1190,Z1190⟩,⟨(R u90 Z1436 90),(R u127 Z3165 127),(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1948 98),Z4059,(R u65 Z443 65)⟩,⟨Z820,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z820,Z820⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z2881 u184 184),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u62 Z1504 62),(R u63 (R u62 Z3268 62) 63),(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩⟩,⟨⟨⟨Z172,(R Z1630 u160 160),Z3896,Z172⟩,⟨Z593,Z2053,Z4153,Z593⟩,⟨Z1039,(R (R Z2641 u119 119) u123 123),Z1039,Z1039⟩,⟨Z1351,(R Z2960 u123 123),Z1351,Z1351⟩⟩,⟨⟨Z277,(R u107 Z1780 107),Z3944,Z277⟩,⟨Z652,(R u98 Z2160 98),Z652,Z652⟩,⟨(R Z1154 u151 151),(R (R Z2724 u61 61) u181 181),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1401,Z3071,Z1401,Z1401⟩⟩,⟨⟨(R Z348 u79 79),Z1881,Z4034,(R Z348 u79 79)⟩,⟨(R (R (R u15 Z749 15) u47 47) u143 143),Z2223,(R (R (R u15 Z749 15) u47 47) u143 143),(R (R (R u15 Z749 15) u47 47) u143 143)⟩,⟨Z1199,(R (R (R Z2805 u86 86) u114 114) u126 126),Z1199,Z1199⟩,⟨(R (R Z1470 u61 61) u157 157),(R (R u62 (R Z3200 u61 61) 62) u190 190),(R (R Z1470 u61 61) u157 157),(R (R Z1470 u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z450 65),Z1958,Z4067,(R u65 Z450 65)⟩,⟨Z917,(R (R (R Z2376 u109 109) u112 112) u126 126),Z917,Z917⟩,⟨(R u90 Z1267 90),Z2904,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u90 Z1527 90),Z3317,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z1560 63),Z3495,(R u65 Z24 65)⟩,⟨Z498,(R Z2007 u119 119),Z4077,Z498⟩,⟨Z961,Z2499,Z961,Z961⟩,⟨Z1280,(R Z2911 u128 128),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z225 65),Z1649,(R (R Z3909 u48 48) u112 112),(R u65 Z225 65)⟩,⟨Z612,Z2064,Z4160,Z612⟩,⟨Z1065,Z2652,Z1065,Z1065⟩,⟨Z1369,(R u62 Z2966 62),Z1369,Z1369⟩⟩,⟨⟨(R u15 Z309 15),(R Z1795 u97 97),Z3955,(R u15 Z309 15)⟩,⟨Z707,(R u107 Z2201 107),Z707,Z707⟩,⟨Z1167,Z2746,Z1167,Z1167⟩,⟨(R u90 Z1423 90),(R (R Z3118 u123 123) u128 128),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨Z399,(R (R Z1904 u97 97) u109 109),Z4045,Z399⟩,⟨(R u15 Z780 15),(R u107 Z2259 107),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1228,(R u63 Z2817 63),Z1228,Z1228⟩,⟨Z1493,(R u63 Z3241 63),Z1493,Z1493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 (R u15 Z1569 15) 63),Z3582,(R u65 Z115 65)⟩,⟨Z541,Z2011,Z4110,Z541⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z2935 u61 61) u185 185),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1657 u95 95) u128 128),Z3916,(R u65 Z232 65)⟩,⟨Z617,(R (R Z2115 u97 97) u109 109),Z617,Z617⟩,⟨(R (R Z1074 u81 81) u86 86),Z2681,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u90 Z3007 90),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z330,(R u98 Z1828 98),Z4018,Z330⟩,⟨Z720,(R u107 Z2209 107),Z720,Z720⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2750 u119 119),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1430,(R (R Z3122 u123 123) u128 128),Z1430,Z1430⟩⟩,⟨⟨Z403,(R u98 Z1942 98),Z4050,Z403⟩,⟨Z814,(R u45 Z2283 45),Z814,Z814⟩,⟨Z1235,(R u63 Z2824 63),Z1235,Z1235⟩,⟨(R Z1497 u95 95),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1606,Z3800,(R u65 Z128 65)⟩,⟨(R u107 Z554 107),Z2043,(R (R Z4137 u48 48) u112 112),(R u107 Z554 107)⟩,⟨Z1023,(R Z2616 u179 179),Z1023,Z1023⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2956,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3928,(R u65 Z239 65)⟩,⟨(R u45 Z628 45),(R u98 Z2152 98),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1139,(R (R Z2699 u84 84) u114 114),Z1139,Z1139⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3029 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z342,(R u98 Z1841 98),Z4028,Z342⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R (R u107 Z2220 107) u123 123),(R (R (R u15 Z746 15) u47 47) u143 143),(R (R (R u15 Z746 15) u47 47) u143 143)⟩,⟨Z1191,Z2782,Z1191,Z1191⟩,⟨Z1439,(R (R Z3175 u109 109) u126 126),Z1439,Z1439⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1949 98),Z4060,(R u65 Z446 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R u90 Z1262 90),(R Z2883 u184 184),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u62 Z1510 62),(R u63 Z3269 63),(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨Z185,(R Z1631 u160 160),Z3900,Z185⟩,⟨Z598,Z2056,Z4154,Z598⟩,⟨Z1043,(R (R Z2642 u119 119) u123 123),Z1043,Z1043⟩,⟨(R Z1363 u155 155),(R Z2961 u123 123),(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨Z288,(R u107 Z1789 107),Z3945,Z288⟩,⟨(R (R Z667 u79 79) u109 109),Z2166,(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨(R Z1155 u151 151),(R (R Z2726 u61 61) u181 181),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1404,(R Z3092 u188 188),Z1404,Z1404⟩⟩,⟨⟨(R Z352 u79 79),Z1882,Z4035,(R Z352 u79 79)⟩,⟨(R (R (R u15 Z750 15) u47 47) u143 143),(R u107 Z2252 107),(R (R (R u15 Z750 15) u47 47) u143 143),(R (R (R u15 Z750 15) u47 47) u143 143)⟩,⟨Z1202,(R u63 Z2808 63),Z1202,Z1202⟩,⟨(R (R Z1471 u61 61) u157 157),(R (R u62 (R Z3201 u61 61) 62) u190 190),(R (R Z1471 u61 61) u157 157),(R (R Z1471 u61 61) u157 157)⟩⟩,⟨⟨Z455,(R (R Z1979 u47 47) u167 167),(R (R Z4070 u48 48) u112 112),Z455⟩,⟨Z922,(R (R (R Z2378 u109 109) u112 112) u126 126),Z922,Z922⟩,⟨(R u90 Z1268 90),(R (R Z2906 u119 119) u128 128),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z1529,Z3325,Z1529,Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z1562 63),Z3496,(R u65 Z25 65)⟩,⟨Z512,(R Z2008 u119 119),(R (R Z4105 u48 48) u112 112),Z512⟩,⟨Z962,(R (R (R Z2512 u17 17) u33 33) u50 50),Z962,Z962⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2912,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1654 u95 95) u128 128),Z3912,(R u65 Z226 65)⟩,⟨Z613,(R u107 Z2093 107),Z4162,Z613⟩,⟨Z1069,(R Z2671 u50 50),Z1069,Z1069⟩,⟨Z1370,Z2994,Z1370,Z1370⟩⟩,⟨⟨Z310,(R u34 Z1811 34),Z3956,Z310⟩,⟨Z713,(R u107 Z2203 107),Z713,Z713⟩,⟨(R Z1176 u95 95),(R Z2747 u119 119),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u90 Z1424 90),(R (R Z3119 u123 123) u128 128),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨Z400,(R u98 Z1932 98),Z4046,Z400⟩,⟨(R u15 Z782 15),Z2265,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R (R Z1230 u84 84) u86 86),(R u63 Z2820 63),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R Z1494 u95 95),(R u63 Z3243 63),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z1571 63),Z3613,(R u65 Z125 65)⟩,⟨(R u107 Z542 107),Z2021,Z4112,(R u107 Z542 107)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2944,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),Z3923,(R u65 Z233 65)⟩,⟨Z618,(R u98 Z2145 98),Z618,Z618⟩,⟨(R u18 Z1081 18),Z2690,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3019 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z332,(R u98 Z1836 98),Z4019,Z332⟩,⟨Z721,(R u107 Z2211 107),Z721,Z721⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2752 u119 119),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u90 Z1432 90),(R u127 Z3161 127),(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨Z405,(R u98 Z1943 98),Z4053,Z405⟩,⟨Z815,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z815,Z815⟩,⟨Z1248,(R u63 Z2826 63),Z1248,Z1248⟩,⟨(R Z1499 u95 95),(R u63 (R u62 Z3265 62) 63),(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1628 u160 160),Z3866,(R u65 Z129 65)⟩,⟨(R u107 Z558 107),Z2044,(R (R Z4138 u48 48) u112 112),(R u107 Z558 107)⟩,⟨Z1027,Z2624,Z1027,Z1027⟩,⟨Z1341,Z2958,Z1341,Z1341⟩⟩,⟨⟨Z244,Z1746,(R (R Z3931 u48 48) u112 112),Z244⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z2154 98),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R Z1151 u151 151),(R (R Z2721 u61 61) u181 181),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z1394,(R u63 Z3031 63),Z1394,Z1394⟩⟩,⟨⟨Z345,Z1852,Z4029,Z345⟩,⟨(R (R (R u15 Z747 15) u47 47) u143 143),(R (R u107 Z2221 107) u123 123),(R (R (R u15 Z747 15) u47 47) u143 143),(R (R (R u15 Z747 15) u47 47) u143 143)⟩,⟨Z1192,(R (R (R Z2801 u86 86) u114 114) u126 126),Z1192,Z1192⟩,⟨Z1447,(R (R u62 (R Z3198 u61 61) 62) u190 190),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1950 98),Z4061,(R u65 Z447 65)⟩,⟨(R (R Z828 u79 79) u112 112),Z2329,(R (R Z828 u79 79) u112 112),(R (R Z828 u79 79) u112 112)⟩,⟨(R u90 Z1264 90),(R Z2884 u184 184),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u62 Z1515 62),(R u63 Z3271 63),(R u62 Z1515 62),(R u62 Z1515 62)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z1643,Z3902,(R (R Z191 u66 66) u84 84)⟩,⟨Z600,(R Z2058 u112 112),Z4155,Z600⟩,⟨(R Z1044 u17 17),(R (R Z2645 u119 119) u123 123),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z1364 u155 155),(R Z2962 u123 123),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u107 Z1790 107),Z3946,(R (R Z296 u66 66) u86 86)⟩,⟨(R (R Z668 u79 79) u109 109),(R u107 Z2197 107),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨Z1156,Z2735,Z1156,Z1156⟩,⟨Z1413,(R Z3093 u188 188),Z1413,Z1413⟩⟩,⟨⟨Z387,Z1894,Z4038,Z387⟩,⟨Z777,(R u107 Z2253 107),Z777,Z777⟩,⟨Z1216,(R u63 Z2811 63),Z1216,Z1216⟩,⟨(R (R Z1473 u61 61) u157 157),(R u63 Z3233 63),(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩⟩,⟨⟨Z486,(R (R Z1982 u47 47) u167 167),Z4073,Z486⟩,⟨Z934,(R (R (R Z2379 u109 109) u112 112) u126 126),Z934,Z934⟩,⟨Z1273,(R (R Z2907 u119 119) u128 128),Z1273,Z1273⟩,⟨(R u90 Z1532 90),Z3328,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 (R u15 Z1563 15) 63),Z3525,(R u65 Z28 65)⟩,⟨(R u15 Z517 15),(R Z2009 u119 119),Z4108,(R u15 Z517 15)⟩,⟨Z963,Z2525,Z963,Z963⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2914,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1655 u95 95) u128 128),Z3913,(R u65 Z227 65)⟩,⟨Z614,(R u107 Z2094 107),Z4163,Z614⟩,⟨(R (R Z1070 u81 81) u86 86),Z2678,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1375,(R u90 Z2995 90),Z1375,Z1375⟩⟩,⟨⟨(R u15 Z320 15),(R u98 Z1826 98),Z3957,(R u15 Z320 15)⟩,⟨Z718,(R u107 Z2205 107),Z718,Z718⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2748 u119 119),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1426,(R (R Z3120 u123 123) u128 128),Z1426,Z1426⟩⟩,⟨⟨Z401,(R u98 Z1936 98),Z4047,Z401⟩,⟨(R u15 Z783 15),Z2269,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u63 Z2821 63),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z1495 u95 95),(R (R u63 (R (R Z3247 u47 47) u61 61) 63) u191 191),(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 (R u15 Z1572 15) 63),Z3756,(R u65 Z126 65)⟩,⟨(R u107 Z547 107),Z2040,(R (R Z4135 u48 48) u112 112),(R u107 Z547 107)⟩,⟨(R Z969 u81 81),Z2594,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2946,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),Z3924,(R u65 Z237 65)⟩,⟨(R u15 Z621 15),(R u98 Z2148 98),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1129,(R (R Z2696 u84 84) u114 114),Z1129,Z1129⟩,⟨(R Z1391 u123 123),(R u63 Z3023 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z333,(R u98 Z1837 98),Z4022,Z333⟩,⟨Z722,(R (R u107 Z2217 107) u123 123),Z722,Z722⟩,⟨Z1182,Z2753,Z1182,Z1182⟩,⟨(R u90 Z1433 90),(R u127 Z3163 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1944 98),(R (R Z4056 u48 48) u112 112),(R u1 Z420 1)⟩,⟨Z817,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z817,Z817⟩,⟨Z1251,(R Z2880 u184 184),Z1251,Z1251⟩,⟨Z1500,(R u63 (R u62 Z3266 62) 63),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1629 u160 160),Z3868,(R u65 Z130 65)⟩,⟨(R Z559 u79 79),Z2047,(R (R Z4139 u48 48) u112 112),(R Z559 u79 79)⟩,⟨Z1038,Z2630,Z1038,Z1038⟩,⟨Z1350,(R Z2959 u123 123),Z1350,Z1350⟩⟩,⟨⟨Z275,(R u107 Z1777 107),Z3938,Z275⟩,⟨Z650,(R u98 Z2157 98),Z650,Z650⟩,⟨(R Z1153 u151 151),(R (R Z2722 u61 61) u181 181),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1400,(R u63 Z3036 63),Z1400,Z1400⟩⟩,⟨⟨(R Z347 u79 79),(R u45 Z1866 45),Z4030,(R Z347 u79 79)⟩,⟨(R (R (R u15 Z748 15) u47 47) u143 143),(R (R u107 Z2222 107) u123 123),(R (R (R u15 Z748 15) u47 47) u143 143),(R (R (R u15 Z748 15) u47 47) u143 143)⟩,⟨Z1196,(R (R (R Z2804 u86 86) u114 114) u126 126),Z1196,Z1196⟩,⟨(R (R Z1469 u61 61) u157 157),(R (R u62 (R Z3199 u61 61) 62) u190 190),(R (R Z1469 u61 61) u157 157),(R (R Z1469 u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z449 65),Z1955,Z4063,(R u65 Z449 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R u62 (R u45 Z2339 45) 62),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 Z1265 90),Z2898,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u62 Z1516 62),(R u63 Z3273 63),(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩⟩,⟨⟨⟨Z194,Z1644,Z3903,Z194⟩,⟨Z606,(R Z2059 u112 112),Z4156,Z606⟩,⟨Z1063,(R (R Z2646 u119 119) u123 123),Z1063,Z1063⟩,⟨(R Z1366 u155 155),(R Z2964 u123 123),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨Z300,Z1791,Z3949,Z300⟩,⟨(R (R Z670 u79 79) u109 109),(R u107 Z2198 107),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨Z1158,Z2743,Z1158,Z1158⟩,⟨(R Z1418 u26 26),Z3111,(R Z1418 u26 26),(R Z1418 u26 26)⟩⟩,⟨⟨Z388,(R (R Z1900 u97 97) u109 109),(R (R Z4041 u48 48) u112 112),Z388⟩,⟨(R u15 Z778 15),(R u107 Z2257 107),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1217,(R u63 Z2814 63),Z1217,Z1217⟩,⟨Z1478,(R u63 Z3234 63),Z1478,Z1478⟩⟩,⟨⟨Z489,(R (R Z1983 u47 47) u167 167),Z4074,Z489⟩,⟨Z935,(R u127 (R u107 Z2425 107) 127),Z935,Z935⟩,⟨Z1274,(R (R Z2909 u119 119) u128 128),Z1274,Z1274⟩,⟨(R u90 Z1538 90),Z3488,(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
