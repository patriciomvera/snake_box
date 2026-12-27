import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s2521677 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136355548954736) (lf 90119) (lf 90119)) (lf 12416524455) (lf 7315628109) (lf 3178773)) (node (lf 9731956871) (lf 62126769446953) (lf 14564384967) (lf 3440987)) (node (lf 118208171548823) (lf 1515577) (lf 123709823844560) (lf 117657945423896)) (node (lf 53330676293663) (lf 864795044787683500) (lf 132506789224625) (lf 11677777966))) (node (node (lf 10134610055) (lf 102816082649227) (lf 13960298638) (lf 3227941)) (node (lf 88520417992841) (lf 132503030800529) (lf 119311441764505) (lf 3309935)) (node (lf 84628054252200188107210760) (lf 101717107974297) (lf 57731273482311) (lf 1875996)) (node (lf 123708011454623) (lf 106115489988768) (lf 139104664330421) (lf 12482797626))) (node (node (lf 2885787659) (lf 12685025453) (lf 132506252353741) (lf 3522871)) (node (lf 1812127763) (lf 837768498751226002) (lf 1558296054108602394) (lf 3219847)) (node (lf 102815008776331) (lf 1414163272303001626) (lf 1117020815994978472) (lf 10604036126)) (node (lf 1859747) (lf 56630687883271) (lf 16712114361) (lf 136352327729216))) (node (node (lf 15944059559947) (lf 97318524510351) (lf 6241853525) (lf 3195205)) (node (lf 116560313360530) (lf 16443154581) (lf 139103322218701) (lf 9664225296)) (node (lf 88521357615247) (lf 35738222026781) (lf 139104396091565) (lf 835619)) (node (lf 56628540203047) (lf 15638077641) (lf 139104060407996) (lf 15369764960)))) (node (node (node (lf 1335431) (lf 11879653513) (lf 15906480331) (lf 3375389)) (node (lf 96217938911371) (lf 97318524526737) (lf 53332287348821) (lf 3375457)) (node (lf 118208171532435) (lf 35737953558569) (lf 1013430876934635680) (lf 131951596797976)) (node (lf 35736342732817) (lf 35738222010417) (lf 132506722107568) (lf 102266795671606))) (node (node (lf 13355901063) (lf 6862972516324592599178) (lf 53331750395921) (lf 3211559)) (node (lf 114910844559501) (lf 8855301943827363070096) (lf 136903762043081) (lf 3424627)) (node (lf 7969822186296669536392) (lf 136902151184567) (lf 6913024071) (lf 16912449564)) (node (lf 123708011454609) (lf 680003) (lf 2040023) (lf 15369453626))) (node (node (lf 2885902347) (lf 15906349229) (lf 132505178546321) (lf 3391803)) (node (lf 12013707411) (lf 3825639445) (lf 1810525) (lf 3441021)) (node (lf 102264984453258) (lf 103916399648923) (lf 129757540335786) (lf 11677319203)) (node (lf 1482915) (lf 14430036103) (lf 1121530463204868280) (lf 835651))) (node (node (lf 918828891648401546) (lf 96768768688270) (lf 14832804051) (lf 3293511)) (node (lf 47832447000599) (lf 31339772698647) (lf 138553297895628) (lf 9664512016)) (node (lf 87971601760398) (lf 68723570860077) (lf 843823) (lf 16643981347)) (node (lf 100616656707719) (lf 15638012041) (lf 3195139) (lf 138553498501216)))) (node (node (node (lf 89070240874630) (lf 15637749897) (lf 15906611405) (lf 3359007)) (node (lf 10671480967) (lf 106114751783057) (lf 66526426882073) (lf 3514795)) (node (lf 118209782145159) (lf 66524279136281) (lf 860261) (lf 1335324)) (node (lf 53328528744465) (lf 1441187618644951072) (lf 203417436569650) (lf 123157516910646))) (node (node (lf 84122371432583) (lf 7315234859) (lf 16174948557) (lf 3359023)) (node (lf 7674638247921714299016) (lf 3959873587) (lf 136903762026649) (lf 3252619)) (node (lf 32437673631771) (lf 136901614280857) (lf 66527500755017) (lf 100066161770526)) (node (lf 1008911880453030032) (lf 1679561) (lf 2039929) (lf 138550948364346))) (node (node (lf 13624254603) (lf 26941189316623) (lf 696403) (lf 3350935)) (node (lf 14161240211) (lf 12685058227) (lf 6510321693) (lf 83572547584016)) (node (lf 85837127663781805736280076) (lf 103366643826858) (lf 68727060930637) (lf 12482723875)) (node (lf 1482925) (lf 7047094345) (lf 1711436585663037500) (lf 123159664394326))) (node (node (lf 25840603766799) (lf 35737416622125) (lf 16443482325) (lf 3359063)) (node (lf 47830836371463) (lf 1396146674501730326) (lf 1585320401323098144) (lf 10200776728)) (node (lf 18144022470673) (lf 68723839311901) (lf 7584194641) (lf 100067235512366)) (node (lf 819747502366670982) (lf 1663115) (lf 3416479) (lf 16108003440)))) (node (node (node (lf 4764917767) (lf 10994520700901422022666) (lf 14027415695) (lf 3490079)) (node (lf 1187857) (lf 132504104607917) (lf 103972048106303450790821912) (lf 3342697)) (node (lf 48932092846103) (lf 66524816023577) (lf 1908965) (lf 12885426204)) (node (lf 106113677910169) (lf 106115288670369) (lf 8389599349) (lf 131953610063926))) (node (node (lf 900812294115631238) (lf 7315234829) (lf 14027399313) (lf 3359031)) (node (lf 1204243) (lf 102816485367955) (lf 136903761928345) (lf 3449251)) (node (lf 2080595979) (lf 136901614182553) (lf 136905372803241) (lf 117658348077086)) (node (lf 811043) (lf 1876173) (lf 1693419988130136120) (lf 12885729344))) (node (node (lf 11476885643) (lf 3154468879) (lf 14228807826) (lf 3506497)) (node (lf 29139004497941) (lf 12416622741) (lf 6241755165) (lf 95667175669776)) (node (lf 1288047087694594062) (lf 102816283967642) (lf 16175177901) (lf 14362001443)) (node (lf 1368103) (lf 14564270279) (lf 139104127525053) (lf 131955757547606))) (node (node (lf 96216999387275) (lf 62125695688721) (lf 1540279456911474758) (lf 3539287)) (node (lf 100615582834835) (lf 100617327796375) (lf 123709890961617) (lf 100065759117336)) (node (lf 35736342749209) (lf 139100906021045) (lf 7583965233) (lf 117659421818926)) (node (lf 7046766631) (lf 5167996941) (lf 3547567) (lf 16913309820))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138554572243056) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 7315496973) (lf 3277077)) (node (lf 96217938927759) (lf 62126769446929) (lf 14430036119) (lf 3490139)) (node (lf 100615582834823) (lf 35737953558581) (lf 123709823844512) (lf 123155503644696)) (node (lf 18143888220177) (lf 1135011022429913260) (lf 132506990739664) (lf 131953073193006))) (node (node (lf 11208351879) (lf 12550791339) (lf 13960265870) (lf 3260709)) (node (lf 97316511015049) (lf 132504104607889) (lf 123709622509769) (lf 3482023)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 57731273482279) (lf 835612)) (node (lf 106113677861009) (lf 106115221553312) (lf 1135043461982748852) (lf 117660227125306))) (node (node (lf 5033271307) (lf 11879686285) (lf 123709085556881) (lf 3211577)) (node (lf 5570224147) (lf 1482805) (lf 190221686292506) (lf 3375485)) (node (lf 86871821664394) (lf 1414163272302936090) (lf 15906463915) (lf 131951999451166)) (node (lf 368681) (lf 12027736542807803314182) (lf 16712016089) (lf 138551351017536))) (node (node (lf 24740957921293) (lf 97318524477583) (lf 5973385237) (lf 3293509)) (node (lf 1237015) (lf 9002857885867424759956) (lf 123160135106764) (lf 117657408552976)) (node (lf 88521357582479) (lf 68723839311931) (lf 9298240007367613317292) (lf 1335398)) (node (lf 88859811084653856798556166) (lf 14027399305) (lf 1139544861982818492) (lf 15033221216)))) (node (node (node (lf 1204363) (lf 15637815465) (lf 13758980237) (lf 3391773)) (node (lf 10671480971) (lf 132503030849709) (lf 53332287348809) (lf 3408225)) (node (lf 100615985488007) (lf 35737953558553) (lf 13060754226330580041762) (lf 136349643374616)) (node (lf 53328528777233) (lf 1441187618913452080) (lf 1085497268139327664) (lf 105565330604086))) (node (node (lf 13356032135) (lf 3288703019) (lf 62128917192777) (lf 3244331)) (node (lf 114910844690577) (lf 1466419) (lf 119311441666201) (lf 3506547)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 6912794663) (lf 10603487262)) (node (lf 864779649745617040) (lf 811075) (lf 2039991) (lf 12483084346))) (node (node (lf 5033385995) (lf 15906218125) (lf 132506252353681) (lf 3440955)) (node (lf 10403111059) (lf 7852204085) (lf 6510321749) (lf 3506557)) (node (lf 837756402512576650) (lf 103916399583387) (lf 15839346858) (lf 11678277678)) (node (lf 1417385) (lf 117661167575174) (lf 2072701) (lf 16107044931))) (node (node (lf 112161729912970) (lf 96768768655502) (lf 14832836821) (lf 3342663)) (node (lf 30238650327059) (lf 30239992635415) (lf 1843297) (lf 131951059927056)) (node (lf 87421510402190) (lf 68723570860061) (lf 201218144911406) (lf 16644333688)) (node (lf 100617059360903) (lf 1663051) (lf 3293443) (lf 835685)))) (node (node (node (lf 1105927) (lf 8560118009301034123400) (lf 14832738445) (lf 3408159)) (node (lf 11745222791) (lf 132504104607919) (lf 66526963769429) (lf 3539297)) (node (lf 7896026202252887867526) (lf 35737953542169) (lf 893029) (lf 11677319196)) (node (lf 53330676293657) (lf 106115557171377) (lf 203417436438578) (lf 12214640694))) (node (node (lf 92919001325703) (lf 3288702989) (lf 14027432081) (lf 3457327)) (node (lf 7674638256168252850316) (lf 3959840787) (lf 136904298930377) (lf 3375481)) (node (lf 2080612379) (lf 106115288604825) (lf 66527500754985) (lf 102265185058846)) (node (lf 319523) (lf 1745097) (lf 66528305946681) (lf 12885450816))) (node (node (lf 10403045515) (lf 3288719399) (lf 712787) (lf 3375425)) (node (lf 14161436819) (lf 12148170901) (lf 8389369941) (lf 9663905808)) (node (lf 1302559) (lf 103366643826842) (lf 13429734148748914294828) (lf 12483584058)) (node (lf 1876141) (lf 5436416009) (lf 1711436585662906428) (lf 14362124374))) (node (node (lf 25840603750411) (lf 35737416622121) (lf 14832803989) (lf 3408215)) (node (lf 47832447049751) (lf 1396146124410372118) (lf 1585320401323032608) (lf 86871619387416)) (node (lf 35736342749213) (lf 106115557187765) (lf 7584194609) (lf 102266258800686)) (node (lf 1384489) (lf 5436448843) (lf 3449251) (lf 16643981413)))) (node (node (node (lf 9597689991) (lf 102816082665643) (lf 14027382927) (lf 3522847)) (node (lf 26939175854093) (lf 132503030833297) (lf 103972048137830297449857048) (lf 3309933)) (node (lf 48932092846101) (lf 94300641405253634983526424) (lf 1941733) (lf 548892)) (node (lf 123705863954585) (lf 869298094524989600) (lf 112434676557187076642734132) (lf 136351656640566))) (node (node (lf 900812294652502150) (lf 11879686315) (lf 16175079633) (lf 3408183)) (node (lf 1543675923) (lf 102816619585683) (lf 8265118743802991411352) (lf 3506553)) (node (lf 3959676955) (lf 9150418326558640242840) (lf 132506789159081) (lf 123155906297886)) (node (lf 1368227) (lf 1876181) (lf 1693419987324829752) (lf 15369502784))) (node (node (lf 13624369291) (lf 3154436111) (lf 1744981) (lf 3522881)) (node (lf 10182981059645284720658) (lf 16443187381) (lf 8389369885) (lf 100065222246416)) (node (lf 1288047087694561294) (lf 1548349) (lf 16980484301) (lf 14362632278)) (node (lf 30239724216359) (lf 15638012103) (lf 139104597410012) (lf 136353804124246))) (node (node (lf 9731956875) (lf 35737416605713) (lf 1540279456911474710) (lf 3211609)) (node (lf 118207768879251) (lf 12282388631) (lf 123709890961569) (lf 102264782405656)) (node (lf 53328528793625) (lf 139100906021037) (lf 132507057856721) (lf 123156980039726)) (node (lf 3825606697) (lf 6241787981) (lf 3383707) (lf 16107044966))))) (node (node (node (node (node (lf 1138823) (lf 138555109113976) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 14027432139) (lf 3211543)) (node (lf 10671497359) (lf 91882494582086001678942224) (lf 972895731106496662) (lf 3539291)) (node (lf 118207768879239) (lf 31339772813337) (lf 123709823778976) (lf 15369175064)) (node (lf 35736342732825) (lf 1135012671898681516) (lf 132506990739632) (lf 136351119769646))) (node (node (lf 13355835527) (lf 11745452171) (lf 13557612686) (lf 3309861)) (node (lf 114908697059465) (lf 7084346957107568115856) (lf 136904298930391) (lf 3359091)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 7047274567) (lf 16107044892)) (node (lf 123705863905425) (lf 581699) (lf 1117027413064843444) (lf 123157785346106))) (node (node (lf 2885804043) (lf 15906250925) (lf 132506252353737) (lf 3326265)) (node (lf 10134659219) (lf 7852171315) (lf 190221686226970) (lf 3391869)) (node (lf 102265185853586) (lf 1414162721943142426) (lf 15839543498) (lf 136350046027806)) (node (lf 10773348927599370633250) (lf 14430052551) (lf 16712016057) (lf 14362001475))) (node (node (lf 42333143965709) (lf 96218744414351) (lf 6241820693) (lf 3342661)) (node (lf 30238650343447) (lf 1499191) (lf 138553499295956) (lf 123154966773776)) (node (lf 87971601793174) (lf 33539064504349) (lf 925799) (lf 16107044899)) (node (lf 100617059377319) (lf 15638143177) (lf 3162371) (lf 131956428636256)))) (node (node (node (lf 1335435) (lf 12416524425) (lf 14832771277) (lf 3490077)) (node (lf 11745222795) (lf 106114751783081) (lf 66526963769431) (lf 3440993)) (node (lf 118208171532423) (lf 66524816023607) (lf 15302680738) (lf 138548666662936)) (node (lf 53330676293661) (lf 1441187618913452064) (lf 7852417075) (lf 12214362166))) (node (node (lf 7305658333200028598407) (lf 4094009387) (lf 62128917192721) (lf 3309867)) (node (lf 6493974569610265067656) (lf 32439284441139) (lf 136904298930389) (lf 3539315)) (node (lf 7969822190145161560200) (lf 106115288703129) (lf 1908841) (lf 10940039198)) (node (lf 1008894837821472912) (lf 630857) (lf 1761463) (lf 131953878499386))) (node (node (lf 5033517067) (lf 1433647) (lf 8855446076609772716176) (lf 3506491)) (node (lf 12013723795) (lf 93091568025198314593337364) (lf 6510321741) (lf 3539325)) (node (lf 85835946946058649289785356) (lf 102816351084699) (lf 15168258218) (lf 12214255651)) (node (lf 1482921) (lf 5973286983) (lf 68727329366077) (lf 16643981379))) (node (node (lf 1171471) (lf 96218677297294) (lf 16443449557) (lf 3162443)) (node (lf 47830836371475) (lf 1396146674501828646) (lf 53332555800609) (lf 136349106503696)) (node (lf 1318945) (lf 68723839311925) (lf 1974385) (lf 16912449571)) (node (lf 819750800968704162) (lf 1486229663507824650) (lf 3326211) (lf 1876070)))) (node (node (node (lf 1543626759) (lf 1400875) (lf 15906480269) (lf 3440927)) (node (lf 11745353871) (lf 132503030849681) (lf 66526963769417) (lf 3309923)) (node (lf 7896026205551422750854) (lf 66524816023605) (lf 958565) (lf 12214255644)) (node (lf 53330676293649) (lf 106115557171361) (lf 203416228479026) (lf 15369420854))) (node (node (lf 110511187435657) (lf 7315267629) (lf 15101206729) (lf 3211569)) (node (lf 7674638256168252850312) (lf 102816619602099) (lf 123709622395033) (lf 3408249)) (node (lf 3959660571) (lf 136902151184553) (lf 108807456308923179341512744) (lf 105563719991326)) (node (lf 352291) (lf 1876169) (lf 1693419988130267224) (lf 117660629778496))) (node (node (lf 11476787339) (lf 3288719375) (lf 118211795902611) (lf 3408193)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 6241820701) (lf 86871082516496)) (node (lf 17044242358287) (lf 103366643761306) (lf 16980517101) (lf 12885426211)) (node (lf 1876149) (lf 7047159881) (lf 1711436585126035516) (lf 15369683030))) (node (node (lf 25840603750407) (lf 35737416622097) (lf 9003002018649834406036) (lf 3424599)) (node (lf 84023517546404981246148614) (lf 12416639155) (lf 1585320401054597152) (lf 10939990040)) (node (lf 53328528793629) (lf 106115557187757) (lf 7584161873) (lf 105564793733166)) (node (lf 3288670247) (lf 6241755211) (lf 3482023) (lf 16644874360)))) (node (node (node (lf 11208302727) (lf 11745468587) (lf 13624729743) (lf 3178789)) (node (lf 82209907429036952849072136) (lf 106114751733905) (lf 123709622509781) (lf 3342701)) (node (lf 48932092911641) (lf 94300641436780481642561560) (lf 2007269) (lf 14362001436)) (node (lf 106113677910161) (lf 106115490054320) (lf 139104933028053) (lf 138550679928886))) (node (node (lf 900812294652559497) (lf 12684992683) (lf 15101206673) (lf 3424567)) (node (lf 1812111379) (lf 837769598330101922) (lf 9150562459341049888920) (lf 3539321)) (node (lf 3959644171) (lf 1531963) (lf 1117024664621449384) (lf 10604027934)) (node (lf 1400995) (lf 125358554317000) (lf 16712114409) (lf 12885737536))) (node (node (lf 13624500363) (lf 11142049619144025096206) (lf 5973385299) (lf 3547567)) (node (lf 99516071190675) (lf 12685058197) (lf 68725987057693) (lf 102264245534736)) (node (lf 1288046537603203086) (lf 35738222026805) (lf 16980484269) (lf 15033172003)) (node (lf 56628540153895) (lf 13490512009) (lf 139104597409980) (lf 138552827412566))) (node (node (lf 87420906365063) (lf 62126769446957) (lf 1540279456911376406) (lf 3359067)) (node (lf 87421443301511) (lf 12282290327) (lf 123709890896033) (lf 105563317338136)) (node (lf 35736342749201) (lf 139101174472885) (lf 132507057856689) (lf 11677769774)) (node (lf 7046832169) (lf 7315529805) (lf 3457297) (lf 16643981414))))) (node (node (node (node (lf 1204359) (lf 12416589993) (lf 14832738507) (lf 3522841)) (node (lf 11745239183) (lf 106114751783085) (lf 1777753) (lf 3318163)) (node (lf 100615985488019) (lf 66524279136309) (lf 123709555343520) (lf 10201382936)) (node (lf 53328528777241) (lf 1581121) (lf 132506990543024) (lf 138550143057966))) (node (node (lf 11208417415) (lf 12550758539) (lf 1712209) (lf 3326245)) (node (lf 97317584773263) (lf 8855234388183685070992) (lf 123709622509721) (lf 3391859)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 7047274535) (lf 16643981340)) (node (lf 123708011454617) (lf 614467) (lf 1135041811574325428) (lf 12483076154))) (node (node (lf 5033287691) (lf 12684992653) (lf 123709085524113) (lf 3359035)) (node (lf 10403094675) (lf 4094107701) (lf 190221015138330) (lf 3416479)) (node (lf 102265185853578) (lf 103916399648939) (lf 15839543466) (lf 138549069316126)) (node (lf 1417379) (lf 13490512007) (lf 136905641238745) (lf 15033172035))) (node (node (lf 112711552868493) (lf 96768768688294) (lf 7852433429) (lf 3211591)) (node (lf 47830836387863) (lf 31339772796967) (lf 138553499295948) (lf 15369109520)) (node (lf 87971601793166) (lf 33539064438813) (lf 925743) (lf 16107462768)) (node (lf 96218610196615) (lf 14564270217) (lf 3187075) (lf 136354475212896)))) (node (node (node (lf 1335443) (lf 15637881001) (lf 15906513101) (lf 3522845)) (node (lf 96217938911367) (lf 132503030849705) (lf 53332287348761) (lf 3490145)) (node (lf 118209782210711) (lf 66524279136297) (lf 827491) (lf 10603446300)) (node (lf 35736342700049) (lf 1441187618913386528) (lf 203417436569682) (lf 117659958689846))) (node (node (lf 1122313) (lf 3020251149) (lf 15101206733) (lf 3326251)) (node (lf 7674566190327676371080) (lf 3959857203) (lf 123709622493337) (lf 3309941)) (node (lf 1269787) (lf 136902151184565) (lf 66528037642343) (lf 95668115193886)) (node (lf 1008911880453079184) (lf 11953940565911115726914) (lf 16644751542) (lf 136351925076026))) (node (node (lf 10403029131) (lf 3288719403) (lf 1728595) (lf 3522875)) (node (lf 12013756563) (lf 12416622771) (lf 8389402717) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 846779546229620890) (lf 1941613) (lf 12215148598)) (node (lf 1876137) (lf 5973352521) (lf 1711436585663037532) (lf 16912449603))) (node (node (lf 17043571204107) (lf 1450033) (lf 14564368533) (lf 3342667)) (node (lf 30238650327047) (lf 1396146674501828630) (lf 1585320401323098192) (lf 138548129792016)) (node (lf 18144022470681) (lf 68723839311917) (lf 7584194665) (lf 16912769148)) (node (lf 783718705347707014) (lf 1679563) (lf 3350935) (lf 16107044965)))) (node (node (node (lf 2617368583) (lf 10994466657705893576714) (lf 14027415751) (lf 3473695)) (node (lf 6420178585566483398790) (lf 106114751766673) (lf 66526963769369) (lf 3342691)) (node (lf 1253401) (lf 66524816023593) (lf 1876195) (lf 12482723868)) (node (lf 88521357598865) (lf 106115557105825) (lf 2007157) (lf 12214648886))) (node (node (lf 110512261243017) (lf 7315365933) (lf 16174948553) (lf 3391797)) (node (lf 7674638256168252833928) (lf 100617462112403) (lf 136904298930329) (lf 3424633)) (node (lf 2080595987) (lf 136902151184537) (lf 136905372803273) (lf 10603749406)) (node (lf 417827) (lf 1745101) (lf 1693419988130267192) (lf 123158187999296))) (node (node (lf 13624270987) (lf 3154468903) (lf 14363033811) (lf 3440961)) (node (lf 1220629) (lf 12685090997) (lf 8389369933) (lf 10939924496)) (node (lf 1288047087694594070) (lf 846779546229620890) (lf 16175177933) (lf 12886237248)) (node (lf 1026919682631073954) (lf 14027399367) (lf 139104664395965) (lf 14362132566))) (node (node (lf 87420906365067) (lf 62126769446959) (lf 1761367) (lf 3490135)) (node (lf 87421443301523) (lf 12416639143) (lf 12986944727638820388896) (lf 95667712540696)) (node (lf 18144022437905) (lf 139101174472891) (lf 7584161841) (lf 11677491246)) (node (lf 3825541159) (lf 7315497035) (lf 3514795) (lf 16912449637)))) (node (node (node (lf 13355786375) (lf 12550774955) (lf 13960298694) (lf 3195173)) (node (lf 82209907429036952849055752) (lf 132504104607913) (lf 136903762043093) (lf 3285391)) (node (lf 84628054252200188107210772) (lf 106115288719541) (lf 7047274595) (lf 15033171996)) (node (lf 123705863954577) (lf 106115490054304) (lf 139104933028021) (lf 105565599039546))) (node (node (lf 1006739467) (lf 15906218155) (lf 16174948497) (lf 3506487)) (node (lf 5570207763) (lf 819754100241744018) (lf 190221686292554) (lf 3187075)) (node (lf 102815008776339) (lf 1414163272303001642) (lf 1080992018976014504) (lf 15369224222)) (node (lf 1466531) (lf 1630279) (lf 16712114393) (lf 131954281152576))) (node (node (lf 7453250302387237781643) (lf 97318524510375) (lf 7852433491) (lf 3178821)) (node (lf 117108257235091) (lf 16443220149) (lf 139103322218709) (lf 105562780467216)) (node (lf 88521357615255) (lf 35738222026797) (lf 139104396091597) (lf 15033720928)) (node (lf 30239724199943) (lf 14564335817) (lf 139104597278908) (lf 15033213024))) (node (node (lf 96216999387271) (lf 35737416572945) (lf 1540278906820018198) (lf 3391835)) (node (lf 100615985504407) (lf 828762948696850582) (lf 123709622460577) (lf 10201096216)) (node (lf 53328528793617) (lf 139101174472877) (lf 132507057660081) (lf 15369355310)) (node (lf 11879653543) (lf 5436448781) (lf 3522833) (lf 16912449638))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9e613c82830ee9 0x9e436c82770dbd 0x1e0404386e884ef 0xef213cc5650ace) (w 0xf5c210480787be 0x159c3c04809884a 0x15a43c1480b8ff6 0x1842405c80b0aca)) (q (w 0x203e329880d8d9e 0x125c383481182ae 0x205636786529027 0x1c2240bc80f071d) (w 0x206640087e5092e 0x108240dc13b02ad 0x207e043881d8866 0xe4432dc5f90cb5))) (q (q (w 0x1ff440987e29043 0xe442fb86589027 0x1ae435b48238c32 0x16dc413c657104b) (w 0x4ec3d248298722 0x16e42fc86bc9057 0x12ac1de482d8c36 0x18c63678630905f)) (q (w 0x1adc418c6b90d19 0x16e441ac4f51067 0x20e629785b4906f 0x1a2241dc13b0f55) (w 0x1b3c323483d901a 0xd0c41fc6890c8f 0x1fec21686e89083 0x211620288069087)))) (q (q (q (w 0x10e41de48478846 0x17e430d44398866 0x2126111826c8c37 0x185a425c4d10e49) (w 0x206a426c6330d46 0xd84392484f81e6 0x1cbc111873290a3 0x215607e816890a7)) (q (w 0x60442bc13b02b1 0x211e423842490b3 0x216e0c0817d0dc9 0x13cc24684d10e39) (w 0x108a42ec16d09ea 0x67c0b4485f887a 0x218e087816a90c3 0xe2a432c30d05d9))) (q (q (w 0x10c41de486786c6 0x3940ad486987ae 0x8fc2ee486b82f6 0x191c329486d847a) (w 0xd8c1c6833f10df 0x6840b448718302 0x21d62aa858290e7 0x151243bc43b0b05)) (q (w 0x203c0ad48798aaa 0x12d4283487b871e 0x1b14363868a90fb 0x220621d850690ff) (w 0x59a441c10102d1 0x1d6c0084885812a 0x222604a8770910f 0x1a3a445c5fb0d85))))) (q (q (q (q (w 0x223632c868f8d22 0x12dc2e4488f89e6 0x146428e87f5066e 0x224e14f83a29123) (w 0x18f244ac4450a0d 0x222c308463d8be6 0x225e41e84f28c23 0x226636286c70ca9)) (q (w 0x1b3c33e489b871e 0x193244fc689113b 0x1b1c32448a18bee 0x1a0a451c6130c93) (w 0x227436148a19142 0x229e447838e914b 0x42454c76f0021 0x1d7c00847578eae))) (q (q (w 0x1d4e3a980108ebf 0x714301869f0c45 0x9041c1460381b6 0x1a7e1cf83a30c47) (w 0x189c1d785ef0cc9 0x137c21a83bc9157 0x22b6281850709c2 0xef4270842f0a09)) (q (w 0x22be45684b5095e 0x22c627084df0779 0x1784459c2450741 0x128441748b586fe) (w 0x22de446838e905f 0x1d7a2fac5f50c65 0x2c0a246338116 0x10bc1de4145828e)))) (q (q (q (w 0x22e63678638828f 0xe3a45dc8270b71 0x22e432948bd8cb6 0x17dc31f48bf85e2) (w 0x230e30c82f11183 0x231628d851d0bb5 0x1854463c6b90ce9 0x232e36786709193)) (q (w 0x18f430a48cd8d66 0x23460658114919f 0x48a3a7c74f0021 0xe82469c32701fe) (w 0x1f6a46ac37f050e 0x235e3da878f061a 0x1b1246cc2b105e5 0x17dc30c48db8d8e))) (q (q (w 0x1edc18687e68bef 0x1b0430f46198f22 0x59a321c1c50c86 0x1e7246ec1410116) (w 0x9a246fc795115e 0x1d6c0eb48e1812a 0x197c1d7475b8faa 0x146c28e85dc91c7)) (q (w 0x1fe43b781d691cb 0x7142f786268edf 0xebc16486650bdf 0x884046826c8c4f) (w 0x17c4353859291cf 0x4fc07b816491d3 0x23b61bb835291d7 0x99a477c37706a9)))))) (q (q (q (q (q (w 0x2240b548f18446 0x23d6111854a91e7 0xe7247bc09502d5 0x192431d48f98526) (w 0xd0247ec34111f7 0x111445848ff8562 0x240e363867e9203 0x241e26189058ce6)) (q (w 0x130a484c3c50845 0x10ec401490b88a6 0x10842038504921b 0xe82487c095085e) (w 0x382488c37f0532 0x245616e891388e6 0x108c20f8057012d 0x24560628914922f))) (q (q (w 0x2466096812b0a06 0x11bc16e80c701c1 0x3fc469891902ca 0x234e19381a7073e) (w 0x24661b183610e51 0x246e3d583610e45 0x247638983710f0d 0xc6a48fc82302b5)) (q (w 0x4218dc7f30c86 0x31c48946438e96 0x2486099871e8e97 0x7ba434c8690b11) (w 0xf842a041ef8376 0x9aa491c5870b0a 0x1c8a492c1e5051a 0x1eac3a089278262)))) (q (q (q (w 0x24ae15a83509253 0xf942c4492d86e6 0x16c2a5492f87be 0x1de424687849263) (w 0x1c7c26d87e89267 0x146c2078562926b 0xecc1db844c926f 0x72c0e8833a9273)) (q (w 0x24f613a83909277 0x1a92354c6b90d51 0x16642e9493f8d9e 0x17c62f886c51283) (w 0x250e1c686c58caa 0xe324a2c3c90059 0x25262e989479132 0x1a924a5c6c70c75))) (q (q (w 0xf2421246a59116 0x13de41984f69117 0x1b224a6c2d70705 0x17ce35b85d30be6) (w 0x1ade16782d706a5 0x173c35ac8db0d69 0x664441494f8b6e 0x254e437834092a3)) (q (w 0x17924aac2b1071a 0xc30e89578d7e 0x125c2dc4959838a 0x257620c858892b7) (w 0x1a9a4afc5990e89 0x9bc2c346a78d8e 0x11be23780e092c3 0x1f5a4b1c3e70071))))) (q (q (q (q (w 0x259e3fe89658b52 0xa4afc95f0e8d 0xf2a2f2c5e70bca 0xa421145e787ae) (w 0x25ae2cc859292d3 0x25b619f88fb05e5 0x179e21285e70841 0x18e44b7c2b105dd)) (q (w 0xe3431cc6530bf6 0xc34385497186c6 0x21bc1a149738616 0x7b60dd81ec92eb) (w 0x7b44a283e30079 0xa7c1c1839c807b 0x1dd20f6c1cb039a 0xef24a2c771061a))) (q (q (w 0xac41a24977886e 0x17e62fc864e92f3 0x13dc327c31112b5 0x145c28644f7892e) (w 0x191c361495b8382 0x25f6048816892f7 0x15324bfc4dd0b9d 0x15324c0c05900b6)) (q (w 0x151a02bc05500ae 0x165c2c849838aaa 0x76410a826c930b 0x178423884e2930f) (w 0x262e11182689313 0xbb24c4c9890bb9 0x15542ed48fb91f6 0x263e1868734931b)))) (q (q (q (w 0x26462d585a90f1d 0x59a4c9c2b10b29 0x12124cac05900aa 0x9a24cbc82f01f6) (w 0x9a24ccc23f048a 0x9a24cdc23d0482 0x664380499d83fe 0x267e17288d70622)) (q (w 0x108a4d0c3250739 0x153c2c149a3886e 0x269e23885e0934b 0x5924d4c6bf0cd9) (w 0x10ec28049ab8342 0x24404a8642935b 0x26c6137826a935f 0x177a42ac09110a9))) (q (q (w 0x9d437549b386ee 0x1f0213bc2770f06 0x9c0b549b58622 0xdac38c49b78122) (w 0x26ee23583bc9373 0xaa24dec0950841 0x82c2a049bf83a2 0xef24e0c5830b0e)) (q (w 0xe024e1c49d0946 0x10ec2c349c58482 0x272625983bc938f 0x25824a5c94b0cfd) (w 0x12442dc49618a9e 0x11624e6c5991397 0x10d40a349cf88d2 0x24dc12488b2828f))))))) (q (q (q (q (q (q (w 0x274604a84249167 0x424e9c43b083d 0xb5c1d046f58dea 0x1b0c2ea49d58746) (w 0x255c32f45fb8bf6 0xcea4abc3af0006 0x275e1d0839f040e 0x59a222c4450779)) (q (w 0x103428149d980ee 0xedc25e89db8a0e 0x32c43949dd8762 0x22ac0e249df82ce) (w 0x14141ef85029157 0x278e23685da93c3 0x59a4f2c1350e39 0x13c24f3c077033e))) (q (q (w 0xedc27348b7916e 0x10b427a44e589ca 0x27a60cd88ea89cf 0x119c20182391155) (w 0x174c2ea8315062e 0x1b0c1c6814f02a2 0x55a4f5c6530c12 0x1b1c30949ed81ce)) (q (w 0x6a4221850493df 0x130c4a582ee93e3 0x27aa4a5c4530562 0x27ae0b983710266) (w 0x27b44f9c8a30685 0x233c0ad49f58262 0xdc41c649f785de 0x22ee45d838c93f3)))) (q (q (q (w 0x17ee25f85fb0cf9 0x19fa4fdc29f0b09 0x131440d867f93de 0x19b41f649ef8276) (w 0x197e1d7865f0d7e 0xef2336c3f3008e 0x162235fc4b5095e 0x16ec4fec26f0a5a)) (q (w 0x27224ffc3190722 0x110422249c9895a 0xb5416f8350888b 0x280e41e84f49403) (w 0x16ea502c13102ad 0x20d62978497106a 0x281e36881710de1 0x2dc059801b0075))) (q (q (w 0x282e26784c49413 0x13c24cec99d04d9 0x1aaa506c4c3113e 0x283e341858f0d22) (w 0x19ba508c20d0071 0xc1f685ed0ca2 0xfbc2ad85449427 0x285e0cb8168942b)) (q (w 0xbba460c8c10ced 0x286e0ab8a19919e 0x287625880e90ded 0x20c633a883109e1) (w 0x287e23d88c902b5 0x1c4a501ca0302ad 0xa741d14a21830e 0x289626887129447))))) (q (q (q (q (w 0xbc2332c665075d 0x1752513c5b70a4e 0x109c2794a299132 0x28b60d388ae9457) (w 0x19da517c87f0b9d 0x196c4fc46778d22 0x190632e86409463 0xefc519c427083d)) (q (w 0x1084012841e946b 0x28e61b58340946f 0xa7c2c4820f0745 0x28f621d8a369477) (w 0xe7251fc1a7073d 0x19041794a41853e 0x2916042872e9487 0x291e20f8a370795))) (q (q (w 0x55a524c89f09e5 0x231c23d4a4b81e6 0xc440d386f6949b 0x291a527c771128a) (w 0x12fc2138a5187d6 0x1ae4344868109de 0x19c633886750d9e 0x51c33ac3ef148d)) (q (w 0x4bc26246b9877a 0x294e09d84c48d9f 0x276a331c663075d 0x6343894a558342) (w 0x1a0e348868294af 0xe3233ec8150cf9 0x176c3c34815904e 0x296e1ad839c94b3)))) (q (q (q (w 0x2976282846b0a0d 0x9bc52fc52d0b09 0x25140ca83910b76 0x8f41144a618eea) (w 0x14b42da4347868e 0x299621384f494c7 0xe32533c97b0ba5 0x6fc1604a69949e)) (q (w 0x169628e85a48583 0xafa2d3c51d0b4d 0x6f411442bf837e 0x7c60dd81f08453) (w 0xaf22d1c51d0b45 0x146429e42bd837e 0x14fe28c853e8a7b 0x15022b1c51b0ac5))) (q (q (w 0xe1c13b45418a32 0x26be04589ae84ef 0xd1a286c1c10a19 0x6d410b4347837e) (w 0x14d62888534842f 0x8621f6c3a707d9 0x14542cd4219836a 0x154e28985528b37)) (q (w 0xf0a0d9c1b303c5 0x6e428541e3874a 0x142e4cf87da8787 0x284a18dc7690635) (w 0x17ac001499f874e 0x17b62f680028bd7 0x712001c5e90005 0x187c0e245e98c3a)))))) (q (q (q (q (q (w 0x187e31081c48c3b 0xb320e2c6250389 0x19841d742cd8c6e 0x15ae350856a875f) (w 0xb32305c6c70c15 0x1a8c2fe42cd8d8e 0x1836348860c8bfb 0x181a2ffc65d0bfd)) (q (w 0x197430746078cba 0xe36080028c1f 0xeba30ec6c10c39 0x1ac430f43af8d82) (w 0x188634386688c3f 0x198a2f5c6870bd5 0x194431746258d0e 0x18de32886448c5f))) (q (q (w 0x422f6c6510bd9 0x72400841bb8376 0x7060e080108393 0x420dec1bd0021) (w 0x71c00841bf837e 0x19163968010838f 0x42328c7630021 0x1c44008465d8ece)) (q (w 0x198e3b580108cc3 0x75a008c6d70021 0x340eb40098012 0x3e00781d6801b) (w 0x75e28783ab0785 0x107a1e1c16f13e9 0xac0dd4669877e 0x1a4609a8a388d0f)))) (q (q (q (w 0x6fa350c97b0ba1 0xe32351c00d0012 0x14cc45546b186c2 0x19fc0ac46c18a62) (w 0x16e4466847a8d8f 0x1c460998a4a8daf 0x17ba396c7130e5e 0x2294262476386de)) (q (w 0x136c09a85d50ecf 0x9bc1c7476b86d6 0xe4441385ba9157 0x160c137852d119b) (w 0x2432149f58b0e 0xa64509c00d001e 0xe7c1d08333065a 0x1c0a44a398efe))) (q (q (w 0x29b609989ec94d7 0x5b40d386f70e26 0x1a1413788bc94df 0x2932538c54f0b0e) (w 0x1782526c6150922 0xc0452d4a7386ee 0x29d621d880a94b7 0x130a53bc54f0b9d)) (q (w 0x241423d4a79914a 0x12440738a7b8986 0x3945134a7d88a6 0x1de42d68771149e) (w 0x1cbc37b813314fa 0x12fa527c1a1034e 0x29fe3bc845314a2 0x247453f85ad14d1))))) (q (q (q (q (w 0x22744128a4f0eea 0x1b0c364865b0c82 0x27042a785cf0d9a 0x11ac264850702da) (w 0x137c3c385990e26 0x202c3c0877f077a 0x1b5a527c78514ea 0xcd450946d781d2)) (q (w 0x130a534c77f065e 0x4cc4f68a758cfe 0x6840d3872f0dee 0x29c42fd4a7f82da) (w 0x247452383eb097e 0x29740b68a7f0eea 0x16a43bc84530876 0x1c4c26f87870992))) (q (q (w 0x293c3bf83bd1016 0x4d453c85d2949f 0x16342614a7986d6 0x286a540c5d30d22) (w 0x226c2e94a838562 0x226e2cc84db06e2 0x39c5264a858312 0x684397845314de)) (q (w 0x11ea526c1a70dee 0x8c0dd4a6f81d2 0x1b5e18886d6950f 0xdc42f9c5f30b71) (w 0x26b2544c59909b6 0x10ec52e4a8b949e 0x202c3bf83bd151b 0x2a46073847a951f)))) (q (q (q (w 0x2a4e2a986250d35 0x14a42c74a95846e 0x24fc3c08a9788f2 0x16642dc86b31196) (w 0x15543c34a998632 0x1dd418c89f51532 0x1de437b8453149a 0x121c24e84af09fe)) (q (w 0x202c547816d1516 0x13fe3c2877f077a 0x4a2545c07d02d1 0x5dc4f64a8f8072) (w 0x2a6e0cd88829533 0xe8253cc4db14f1 0x202a54ec29906ea 0x13fc2568a4f135a))) (q (q (w 0x2a0227fc77f077a 0x130a527c4db026a 0x2962540c13309b6 0x178252cc5970b32) (w 0xb7c2d24a9f85be 0x283e50784be9543 0x2a862ed8aa10bc1 0x284a551c4070a89)) (q (w 0x63445b4a138efe 0xe8c1998a12954b 0x11ac4f14aa786fa 0x295c51c877493c7) (w 0x174c11b85529553 0x14b44d24aab8b9e 0x1312556c5b50b9e 0xe82557c1330d8e)))))))) (q (q (q (q (q (q (q (w 0xf5c2c14ab18546 0xf842c243d787b6 0xa8c2c443e18b0e 0xa8c5538a389567) (w 0x6340c587750db2 0x2a9e51086f702da 0x284a55ac5551541 0xe8a55bc37d053a)) (q (w 0x102c0574ab98546 0x2af62aa83d69577 0x2afe2e9887f09e1 0x22361c6888d09e1) (w 0x2aae312869b1555 0x2b06279816d1551 0x1dd44a28aa71175 0xd6c1bd83770e26))) (q (q (w 0x2a92561c5e114b2 0xb4415f4aa586c2 0xd64563c355158b 0x2b2e44b81569593) (w 0x2b361ef83e510e9 0x2b3e08280fb0c85 0x27aa568c4450a09 0x245409649eb89b6)) (q (w 0x140a48ac39f0256 0x2ab2569cad1093a 0x2252556c8db104a 0x3140704ad5959a) (w 0x2ae2062c12b025a 0x1dd436c86f7066e 0x5b40c6818b030e 0x187c315821695af)))) (q (q (q (w 0x13cc43f85d48c3f 0x21fe26e836b0c57 0x176a56cc2a30b0d 0x155c2a24adb8abe) (w 0x12a424f83bc95bb 0x12e425883bc893f 0x12c619b83a28953 0x12e6235840d100d)) (q (w 0x284a403c5570b05 0xd8c1c643398672 0x2b861b1838e95bf 0x2b8e2ae837b0bc1) (w 0xafa0d9c6290365 0x18a61a88355019e 0x21d22d3c2df0b4d 0x8ec1524ae58a5a))) (q (q (w 0xecc1db84fe95cf 0x2bae222887495d3 0x201a576c89f0989 0x227425f4807888a) (w 0x9242ef4aef87d6 0x2bce072815695e3 0x13bc2e784271349 0x269626786890d86)) (q (w 0xe7257ac5610bb9 0xfac3344af786ea 0x256c56e880a8cd3 0xdac5274af987de) (w 0x11e433484be949f 0x1c4a334c8cb113a 0x59a57dc6d90316 0x2b5c3894afd810a))))) (q (q (q (q (w 0x19a434484f115af 0x287423d4aff890e 0xf7c2188671077a 0x1dfc229880b15fe) (w 0x291a338c779090e 0x1dc250ec41f07b2 0x1dec2d585a90ce2 0x2bfe25c85da8ce3)) (q (w 0x267c33583ad03c5 0x6402580c10bda 0x11ec23c84bf0986 0xeb611f82288183) (w 0x18d22f6c04d0689 0xfb2142c2850c3a 0x256c2a246359352 0x1654162859a9353))) (q (q (w 0x295c3ba42c58b1e 0x2c062ae85dc8b37 0x197a537c48f14dd 0x130c24584890096) (w 0x2c0e44e8669097e 0x4fc16a82df06a5 0xa7c04b85c91426 0xb7e3218ab314d2)) (q (w 0x173c18085970b91 0x196c46d8a698722 0x12fa582c6930d16 0x2c0e44e8b0307e6) (w 0x2c0c32986c314d1 0xb7c3ba8b0509e6 0x154434822904de 0xecc29b854f0ab2)))) (q (q (q (w 0x153420f8421146e 0x1df43bf8a470a8a 0x1cb216fc7790eee 0x284a396ca390332) (w 0x8a41b985830416 0x153c2a38587047a 0x21a6396835b0baa 0x2aac13785cd071d)) (q (w 0x15b42a783fd0b0e 0xa400f81288b9b 0x24742fd4a398796 0x122443487750b9a) (w 0x13c427986f70916 0x231c34586c314de 0x240c44e865b0c36 0xfc425f86850d02))) (q (q (w 0x1ddc3be82df07d6 0x16ac3b8877f0a1a 0x16a43bc880b08a6 0xde450942df8f0e) (w 0xfc443685dd0452 0x15142a385bd0a72 0x2b5c16f855510ea 0xb7e3bf850d1016)) (q (w 0x15541ad85d50f0d 0xfac2a2872d0a9e 0x236c53784bf0dee 0x1a2c30d88cb113a) (w 0x2b5c27986930d12 0x16ac3b8877f0a1a 0xce22e6c5a90ef2 0x173c2cb85c90662)))))) (q (q (q (q (q (w 0x15642aa857b0f0e 0x1bdc1f585450a9e 0x227446d8a6f097e 0x13cc344868b1196) (w 0x1b642e68775032a 0xb7c213880b087e 0x16ac3b8877f0a1a 0x19c42d4877908a6)) (q (w 0x640f142df8ef6 0x173a00cc47b08f2 0xce62cc85b50ade 0x17361de855b1541) (w 0x2692060c4530181 0x2ab4346467194c6 0x21a6278872d8d16 0xfc42a680550841))) (q (q (w 0x19c63598670934b 0x19c4465893f152d 0x26a2531c4530b32 0x209419c49a987d6) (w 0x13bc345868d11b6 0x16ec2bb83908673 0x16e42d6894494d3 0x2ab6278868d104a)) (q (w 0x35256bc3ef15b9 0x20cc2784add81be 0x199e1d786669067 0x2ada581c37d1425) (w 0x2ade1d1839f052e 0x138a581c37f1605 0x26344e08b058766 0x165c2cc87870aaa)))) (q (q (q (w 0x2c1e3c2877f0b6a 0x21d43c385990e59 0x1a344128b070a5a 0x2acc57d4b098f0a) (w 0x1b244128b070a5a 0x2c0c3c385990ba6 0x1dd45548a3b06b6 0x5b45108a570dee)) (q (w 0x1e143bd8b0909e2 0x2bee3bf850d15ae 0xd6c1fb86cf06a5 0x1b3e2e985cf1556) (w 0xddc56184710bb9 0x1dcc36787870aaa 0x14c42c882ab0562 0x1df455685b50a3e))) (q (q (w 0x116c2b687710eee 0xfc41bb82288a63 0x151453085dd10da 0x16643c385550a8e) (w 0x29dc3c346cf8b2e 0x1c4c0c5853090db 0x24fc46d88250d9e 0x1a2c346865b113a)) (q (w 0x1b641de86930d12 0x109c21f843709de 0x2b5c3c085ad15f6 0x1dec16f87851016) (w 0x2ada298c77f0a1a 0x2c0450946cf8346 0x1b3c199832d1606 0x9f414085ee8d9f))))) (q (q (q (q (w 0x2b02140c39104fb 0x173c555835b07fa 0x1df434486c30ba6 0x2702530c56d0eee) (w 0x121453bc3c5082e 0xfc456784bf089e 0x2aac2a783f70a8a 0x1ddc3be877f0b9e)) (q (w 0x2aae3c285990ada 0x4cc505866d02b1 0x49c06389ae8cdb 0x2ab60cc816902ca) (w 0x2ade0ba866d09e5 0x2adc39781011559 0x1df418089450e26 0x1c4a556c5ad0eee))) (q (q (w 0x35409f872f0cda 0x109c4d2864301be 0x190e3bb877d09e6 0x62c51d843f0db1) (w 0xdcc1ba87131426 0x5b452b8aa90eea 0xf141e483bd0c86 0xaac15884850ee6)) (q (w 0x38c2c78591089e 0x2ab42db8a270a3e 0x2b5c3c085ad0ee2 0x22e4406877f0a1a) (w 0x1664530893f113a 0x1b2c364868f104a 0x1664530889d1556 0x1dfc28687850f0e)))) (q (q (q (w 0x25141bb89888c87 0x147c15885b70ee6 0x16b43b88a0f0b26 0x1a0441286a90f02) (w 0x11a4271466d897e 0x1214227866d14b2 0xfac1f88acf14ee 0x121c32185550a8a)) (q (w 0x125c37b8493092a 0x1e14298880b15ae 0x1dfc286877b05be 0x173c35a85b48a63) (w 0x166419c85710aea 0x232c44e80c08673 0x1ddc321c6890ae3 0x24cc3c185650e92))) (q (q (w 0x1dec16f85310ef2 0x16d42b886b28cdb 0x1ddc33684ef0aea 0x1e0c3bc85650e92) (w 0xb7c3c285311266 0x3cc0ad45718ef6 0x1dce22986688d6b 0x288437b86cf0b35)) (q (w 0x13c4277842d0db2 0x1e1c2b885970cda 0x24cc3c287830672 0x15c63bd82df0a62) (w 0x14b443a886d0b05 0x1b0c27785b5084e 0x163a2cdc6890d66 0x16d422980c10a3e))))))) (q (q (q (q (q (q (w 0x1d243bb868d104a 0x166c49f889d1196 0x13bc21387728a3f 0x12fa28fc59b0a3e) (w 0x1a2444e84531352 0x2a9c389459b8aaa 0x13bc21385870482 0x15542ee859b09e2)) (q (w 0x147c2cb85990f0e 0x24cc3bc87850ae2 0xb7e3bd82df0a62 0x26ea28fc329073d) (w 0xfc42104531880e 0x166e1f7881c8ae3 0x19d2336c43112ed 0x278c1de46758762))) (q (q (w 0x1a4a367c555159a 0x81c2c446d99042 0x1df602d81668e93 0x190c2784781884a) (w 0x1b1e36384c28c87 0x13d23c1c3f3133d 0x28c01c481d891a 0x151c1f882289043)) (q (w 0x28943bd486d8a8a 0x19dc35542df85be 0xedc2af8aa09267 0x25161e384228abf) (w 0x11e24bbc45308f5 0x166445d49a588a6 0xf641f784fe9177 0x2ba40a384210846)))) (q (q (q (w 0x287a27fc77f05be 0x270a4d4c0e708a6 0xb7c4d4877915f2 0x13fc03684870efe) (w 0x41c0b244ff8dee 0x12fc482847e9377 0x1212507c45313c7 0x245c003802108b2)) (q (w 0xfbc2104459878a 0x12944e0880a922f 0x1dfc16f8ae9028e 0x101c2088a47143f) (w 0x141c28284e90762 0x1dfc16f8ae9028e 0x202c2ab8a1e9443 0x1dfc16f84a31386))) (q (q (w 0x245c27f8a44943f 0x161c4e484b704ee 0x1664137854f0f0a 0x24742e9838f0baa) (w 0x19a43ba86530d86 0x287c3bc845314fe 0xb7c5748147090e 0x1c4c3c384db0efe)) (q (w 0x13a227fca2102da 0x51c27f850115f2 0x13fe16f877f15d2 0x1ae2334c8a10685) (w 0x129416f877f15d2 0x17323c3c2df0966 0x1dfc57485cd9162 0x2b343c382df09fe))))) (q (q (q (q (w 0x2baa3c3c4ff1016 0x1e1c28088b10a6e 0xb7c3bf8ae9028e 0x1de248bc80b09fe) (w 0xa9452681a108b2 0x108c2a380a70476 0x14ec1ed858712b6 0x22c42838aeb0aaa)) (q (w 0x2ba40a387870a02 0x202c16f877f09fe 0xe7a16fc9170f0a 0x5dc4d444599606) (w 0x141425988b089ff 0x3944fb477f8a0e 0xef420885828f0f 0x2476074894a922f))) (q (q (w 0x1a2a50fc42f1391 0x288627885f18be2 0x289626e818b157d 0x130a513c08502d1) (w 0x134438a4a3b826a 0x29362678642948b 0x1b6618c86d909e9 0x180a52bc22106a9)) (q (w 0x46c23182c9017e 0x53c26181fb0466 0x22741c6838f02a2 0x1a4c344865b0c1e) (w 0x118c313411b86c2 0x53c0fd823307fe 0x137445b446382a2 0x114c506460386e2)))) (q (q (q (w 0x29662b388888c4f 0xd62530c3190f35 0x1640de4a778446 0x133c4478ae094ff) (w 0x2a9e1b585d49543 0x2b82554c21504d1 0x89c1ac4a299452 0x2ab62cc879a9557)) (q (w 0x223624b83191119 0x2ade18a836d0719 0xdb41c682cb0ba5 0xd8c4ba8ae08597) (w 0x4dc09c85ea9583 0x13cc44f84c09587 0x2b3e2688aa48983 0xc4e1ae83130719))) (q (q (w 0x9c613882730389 0xd6240fc3ef103d 0x1d3a574c35505a2 0x2bae3ca800f001a) (w 0x6426b84d30ccd 0x114c44e88cb0182 0x3062cc858e8033 0x199e3cc85650f2d)) (q (w 0x2be6267879d159a 0x1c5257dca530f11 0x1a4c30d81590266 0x1cc436d817f09e2) (w 0x211c0368889010e 0xf641d984870f2a 0x1e5c2b4877115f2 0x5f418c891e95f3)))))) (q (q (q (q (q (w 0x1cc436d878b01ce 0x1dc444480870526 0x162413787970ad2 0x13fc36d4b0380da) (w 0x29643b88731010e 0x1b458187990ace 0x1e6c37c878f108e 0x1e444e484b50946)) (q (w 0xf941ec83df15f2 0x121c3ca83b10766 0x1664267886887bf 0x21a62688a0c89ff) (w 0x263252cc00915d5 0x1b3c2e3895b1546 0x160a575c8750aaa 0x21436d4af98b86))) (q (q (w 0x13c40bd81910e62 0x133c21187730d12 0x127c3c886f90f1e 0x2be42ab89c90952) (w 0x121c3ca8aeb0f3a 0x19c45318018893f 0x2acc3c540198b32 0x1be40c881930db6)) (q (w 0xf4400c878f105e 0x1b2441285b50a5a 0x13fc39685cf09de 0x1d343c68795099e) (w 0x662cc84870f26 0xf462e787730d85 0x1e3c1e884db0e29 0x166400c87911386)))) (q (q (q (w 0x153c2ab85550f3a 0x1e6c4e084870f2a 0x199c1ef8795093e 0xf4614a82688033) (w 0x4bc24fc22306a9 0x1e745508a0b0f12 0x22741c7835b0bc6 0x13d434986890cb6)) (q (w 0xa4c2bf878b032a 0x1502277c42704de 0x150c2c285c3040a 0xfac277826b04d2) (w 0x12e4243809513a2 0x10fc36d843b0f22 0x6421883bd08da 0x1e5a27fc79507be))) (q (q (w 0x19c63b885e38ad2 0x1c5227fc66709fe 0x11ec33c861b14da 0x1be40bb80e708a6) (w 0x1b6c24e84af0f1e 0x64243843d028e 0x127627f87310f2a 0x88c396c95b0a99)) (q (w 0x106442b87890ee7 0x1e5c2b4877100da 0x29144c58afa94c7 0x298c21283eb09de) (w 0x1a4c344861b113a 0x10fc36d817f09ea 0x15942b487990ee2 0x12e421384870f2e))))) (q (q (q (q (w 0x13fc39887950032 0x11b6236849d0f22 0x242a277c57f04d1 0x1b44234a638276) (w 0x23d430d878910ae 0x5fc27387710d26 0x10cc3cc86db0ace 0xef44228431081e)) (q (w 0x641ef84870f2a 0x1e4423684ff0e62 0x159c3b84019893a 0x11b61458268881f) (w 0x127608681090e9d 0x13fe4ce81f104d9 0xb442ef4845844a 0x17e45278714908f))) (q (q (w 0x19cc48188db0cf2 0x641df8487134a 0x1e644ad8ad69567 0x241a575c7970aca) (w 0x62483c9a508a6 0x2acc3c444818902 0x9b436782230f3a 0x9401587990ee2)) (q (w 0x1e5c1e585650ad2 0x1e541ef8aeb0032 0x1e4200cc4810f1e 0xac13643df90ba) (w 0x12b440389c88903 0x217614a826a8ee3 0x108a45dc3631175 0x227c25f4ab3812a)))) (q (q (q (w 0x241423c489f89e2 0x4fc3a74aeb898e 0x1e5452c4af98282 0x2bee21e850494b3) (w 0xa74581c3330745 0x2c26196839e960f 0xa44207c40f0f31 0x2c360c387149617)) (q (w 0x1e6a587c0190a0d 0x2c4624b848f1322 0x1502589c08704d5 0x2c561ed8a470b52) (w 0x2dc10883e91411 0xa42418112816f 0x2c5e10281f09413 0xd4258cc19d0745))) (q (q (w 0x161a58dc355019e 0x232c4bb4b1d8482 0x2962590c689163f 0x562591c32d0666) (w 0x62c3874b258266 0xf240408422964f 0x2cae21b841e9653 0x6fa596c2d5057d)) (q (w 0x248a597c0cd0042 0xe3a598c1cb0516 0x22fc1c84b3392ea 0x2cd6086875e917f) (w 0x2b2259bc0cd037d 0x6ec1364b398442 0xa4c0d84b3b837a 0x22fe18588be967b))))))))) (q (q (q (q (q (q (q (q (w 0xbb23c0c08b0f01 0x6241c74b3f8562 0x23ec1a04b4186c2 0x15341d685449687) (w 0x2d160848164875b 0x138a5a3c42d0dc5 0x2d262ef85dd0822 0x15225a5c2b10b25)) (q (w 0x10342264b4d92b6 0x2d4616a85dc969f 0x169a57bc29915ed 0x9242b145a78bae) (w 0x2d562cc85ce96a7 0x2d5e0858107110d 0x44e002800b0225 0x108a4d1c3c71345))) (q (q (w 0x10dc1e54b5987b6 0x166424b85f296b7 0x2d7629885048be7 0xf2a50fca1f0efd) (w 0xb441604b5f87b6 0x2d8e1ec83ca96c3 0x18e030806312b1 0x15324acc5370b05)) (q (w 0x11ea204c5470812 0x5fc36f4b6581e6 0x1c925b3c7b70e6a 0x2da63d687430262) (w 0x151a5b5c4dd09e1 0x3cc4fb4b6d8ab2 0x2dc6274850096df 0x10242a38b5306a9)))) (q (q (q (w 0xa34143800896a7 0xa3414386a296e7 0x34004875296eb 0x23c0b44b778f52) (w 0x6ec1334b7981fa 0x2dee0068009037a 0x2a1a5bec48d1419 0x2a1e134826700a6)) (q (w 0x2dda2f8c5f109e5 0xafc1a94b77801e 0x136c2f0879c96ff 0x2c6c5434b818992) (w 0x2dee0078b7a9707 0x19125c1cb8306a9 0x3c39f8009001a 0x11c42d24b858e7e))) (q (q (w 0x2e262f08b878bba 0x24006800f0ead 0x23c3ab4b8b8f76 0x2e3e2cc8a78971b) (w 0x2245c64b9188a6 0x20ce41985b8971b 0x2e4e09f81410ead 0xbd42a3824906a1)) (q (w 0xd425cac21f0a1a 0x8041334b9785ae 0x2e1c5714b99840e 0x2a2a5c3c37b0aba) (w 0x114c5be4b9b832e 0x2e761bd862896fb 0x9b22d2c9a70b49 0x158459849a7843a))))) (q (q (q (q (w 0x2e862ae8546973f 0x266c1aa4ba3843a 0xb3c5cb4ba58436 0x168e2d285a2972f) (w 0x169626784d10e51 0x1e940a0813f0ebd 0x2ea60cd8168974f 0x1bda5d5c9031215)) (q (w 0x1bc2389c713030e 0x16225d6c727092e 0x10b441a4baf888a 0x1c5a5d8c191106b) (w 0x16125d9c7a509a2 0x4fc5a24bb58aaa 0x20c0448010968b 0x23c0b54bb7811e))) (q (q (w 0x13da5ddc10d1773 0x1adc5bf44f78b32 0x59c02a835496ff 0x276c2744bbd8282) (w 0x2cbc1a949db8a06 0x20c44bb4b2f82ce 0x2cbe5de8b2e9063 0xcc095846f0245)) (q (w 0xdcc1cf403381fa 0x2ef61118b9688df 0x15325dfc2090245 0x2e645bd4bc18446) (w 0x13a25e1c37506e6 0x24d25e2c3b10766 0x2f144f049358b4a 0x2f1e19a83a293c3)))) (q (q (q (w 0x2ef61b98bbd073d 0x2f2622184470779 0x2f2e010802704d5 0x2f36147828b1709) (w 0x11c420688b109c5 0x2f462b4872e979f 0x256c5e9c21d16d9 0x16125eac2b7001e)) (q (w 0xddc1ce4bd7840e 0x155454f898c97b3 0x17745e785e0953f 0x2f6e0368268979f) (w 0x2f762cf83790bb9 0x14e43a44bdf8aaa 0x2f465e68bd08e93 0x14025f0c5391769))) (q (q (w 0x2f445f04445888a 0x2f465ef8b850e82 0x2ed402e8bcd0451 0x14342aa85470a8a) (w 0x2f4429c81cd0e7e 0x2f8e2aa85dc8a1b 0x2f8a5f2c13512a9 0x1a142fc834106b6)) (q (w 0x1c3c22981351476 0x1ce4158898d0992 0x167c2d585a90e62 0x2f44399850d170a) (w 0x2f4626784f08a1b 0x108236bc4910dad 0x141a5f3c43d010e 0x124437d4be98342)))))) (q (q (q (q (q (w 0x12443814beb8f5e 0x123c3f34bed891a 0x1c025f6cbed0e16 0xe8a5f7c7d1092e) (w 0x131a5f8c28d064a 0x2fbc3ed4bf388a6 0xdfc1ce4bed97da 0x1541334bef850e)) (q (w 0x72c124892280ab 0x2fde1f1803897eb 0x225202ac05504d5 0x2e125fcc3b10d7e) (w 0x2e125fdc29f0532 0x16525fec335065e 0x24ce22989771266 0x2ffe105820504d5))) (q (q (w 0xd62579c16f15e5 0x41c15d816b04ca 0x19be317866e9803 0x1cea601c3dd0071) (w 0x216e42d86d5032a 0x301614f829914b1 0x301e14b829d14b1 0x229a604c9c30a0d)) (q (w 0x1d3a605c361031a 0x169a606c0f701fa 0x3444e745a788e2 0x2d5e0878b56939f) (w 0x2d9a591c3271645 0x68c5834b6790b6 0x304601581f0981f 0x1a8a606c0ff1819)))) (q (q (q (w 0x10dc4ac46a3801e 0x2e6e07e8b9a92b3 0x11b25cfc1d3173d 0x5bc536446d843a) (w 0x2e560e98b9494db 0x27025c3c1d1170d 0xe9c32f4c138b52 0x180e0c686028cbf)) (q (w 0x1b02019c1cd0065 0x74c59845118a22 0x2cc60058b388d83 0x2232019c0070065) (w 0x4d408d488d8326 0x1fa40ba87288237 0x2dde3d48b769673 0x250260ac3711291))) (q (q (w 0x4d43134c1789b6 0x145354c1989a2 0x306e0158b1694d7 0xe7260ec68f09e1) (w 0xe7260fc31f06fa 0x2f142224c21863e 0x26f45ad89d09847 0x30962cc8a2496b7)) (q (w 0x309e28c851b0b09 0x1b02614c1cd03dd 0x7944914c2b8492 0x845b082fe985b) (w 0x61c38c4b61800e 0x30c602c8a86985f 0x2502619c0e305fd 0x309261ac4c5114a))))) (q (q (q (q (w 0x3fc0b24c3786d6 0x30ee1c985dc9873 0x2cea61ec0911345 0xbfa61fc1070216) (w 0x20c43042c18582 0x24c046864490c3 0x310e04989689883 0x158a622c36b1281)) (q (w 0x2cea2b1c5470812 0x3c3284c47801e 0xa341438b73001a 0x7ac08582fe9893) (w 0x1ef418f8c489897 0x3c3314c4d8fda 0x313e3fa8009001a 0x314600283f10bcd))) (q (q (w 0x1f72629c9770fa1 0x2a7c3e14c558b32 0x31661118b8298af 0x23e262dc0cb0285) (w 0x22942e94c5d86b6 0xfa401d48a59502 0x10fc21d81ac98bf 0x105620a806a98c3)) (q (w 0x318e1ba837316f5 0x31962c384190a89 0xbfa633c0cb06a5 0x31a600380cb03de) (w 0x2682539c55514e5 0x114c2c749a1853e 0x15842d18af498d7 0x29f626d8a7c95eb)))) (q (q (q (w 0x1fe63fa85990ff1 0x3c33185991151 0x1fe63fc8009001a 0x24006800f0381) (w 0xad43514c6d8a2e 0x31c62cc880298df 0x50a639c4db0e4d 0x31d658d835500b6)) (q (w 0x2e1263bc21b0c51 0xe8c1ba8373053a 0xfc42a64c79873e 0x62c63c86d498f7) (w 0x31e60c6873502da 0x25da63ec07f04d9 0x2e5c3144c7f8922 0x320e21688369903))) (q (q (w 0x99a642c1eb04d9 0xaec1a84c87979a 0x158c12285469913 0x1a9635289409917) (w 0x61c63c83330de5 0xdd41b98b850e1e 0x32362b2874098f3 0x88c6434c8f8e86)) (q (w 0x8143a085690e5e 0x153c213862a8e5f 0xa7c39785850b12 0x2e141ad8c79191e) (w 0x1cec26e837506e6 0x18ae38783770e8e 0xe8c28182091229 0x69c1d1472f834e))))))) (q (q (q (q (q (q (w 0x13ec2e44c798666 0x1b141c744fb8b4e 0x3400786f48b4f 0x1b1638280090e0a) (w 0x321e00780090379 0x24648c1bd1305 0x324e636800f001a 0x29045f1851d0b3e)) (q (w 0x3242520c39d0532 0x32461be837f18da 0xe5c149856908b1 0x2422ccc270fda) (w 0x3256520837f06fa 0x12ec3c081150245 0xa8c1cb84f90072 0xf2c07085c90b06))) (q (q (w 0x146428d8c27118a 0x341da851d0776 0xdf42d585a91922 0x38664a8a4106fe) (w 0xdfc0708459001d 0x2f82070ca4106fa 0x1852070c0e1053e 0x30ec2c241158d52)) (q (w 0x3842e285c10aaa 0x11661bb835081c3 0x2dea25dc5690ca1 0x85413344f9984e) (w 0x39438045c183b2 0x15a43eb4a4181e6 0x30ee2b4870697c3 0x1d7a648c5690ff9)))) (q (q (q (w 0x3256006800f0012 0x325e330818b0021 0x32660c581870da1 0x326e09a813b0e1d) (w 0x1e8a64ec1330e2d 0x327e37d873301ce 0x290437c80e70f1d 0x78407287069943)) (q (w 0x5dc0bd86e483c3 0x329600680109947 0x194264ac7e11929 0x1fb4006800f0012) (w 0x32a61be839e994f 0x2bca655c43f0b11 0x3cc178482d905a 0x2bce0988af2995b))) (q (q (w 0x2e82657c19d0741 0x5e41c64ba1843e 0x4140de4cb18616 0x132448540fb81f6) (w 0x2d2e2298b4a9967 0x2961f180a50071 0x229265ac2910741 0xf42452c37109b6)) (q (w 0xa5c1d04cb78106 0x2acc1ec8be89973 0x21f60cd887c9977 0x131256cc55515b1) (w 0x328454146698cd2 0x2fb436c4cbd8f1e 0x1b6638087d10fb6 0x56265fc1e704d5))))) (q (q (q (q (w 0x330e09d8cc180e2 0x13a2662c1a102cd 0xef41ec84450b96 0x154a663c7d513a6) (w 0x10a4279469b8d36 0x1b2c0e2868f0c4a 0x124c4a485d3062a 0x1742664c195092a)) (q (w 0xdb43b14ccb8b32 0x2cbe59781648ec7 0x9a2666c08302cd 0x133c2794ccf844a) (w 0x334e046826899a3 0x335604981eb04d5 0x2a4a66bc4cf1291 0x11741f983cf046a))) (q (q (w 0x130c27984f10baa 0x191c341868f0d86 0x2b041a186690c9a 0x6041b184cf0276) (w 0xc344b3856519b3 0x1ed43e987c510e2 0x4c438e48718f1e 0x17544b0838e99b7)) (q (w 0x26b428384c902da 0xd8c2b287d90876 0x16bc25b89618fae 0xd8c39c8cb10e02) (w 0x1f4266ec7b50f1e 0x194c3618cdd10e2 0x1e3c158833f0c8e 0x85439c87b506c6)))) (q (q (q (w 0xa3c145875a90e3 0x21c643887a299bb 0x337e1f5813b1415 0x33864e083d70845) (w 0x10ec52383b3198d 0x155c1f7854a998f 0x258435f870099c7 0x1f5432986c31962)) (q (w 0x112c2c4496186c6 0x337c4b087d099cb 0xd0432686470d06 0x256c204854d0276) (w 0xd024b0c2b106c6 0x141a66dc64719b6 0x25843c74cdf887a 0x26b24b0c7390f6a))) (q (q (w 0x339e4a484870992 0x21c63d1887112c1 0x23da4b0c1730e39 0xd040718ce9825e) (w 0xac445c864712de 0x2f2c06581ba99d7 0x9bc0b4816704d6 0x194c1c6886702da)) (q (w 0x6ee04a836319d6 0x13cc1f584271379 0x1934341868f1416 0x219e26789e50682) (w 0x33b621d819b0a0d 0x5b41f58b7916b5 0x33b43e888671416 0x27941a0864d0d06)))))) (q (q (q (q (q (w 0x6ec18587010952 0x1f646288ad70b5e 0x1f5c4ad8565012a 0x1e3c15883630faa) (w 0x62438e41bb8f6a 0x33be02c888690cf 0x1e8a678c4c90a01 0x33ba0ddc8710376)) (q (w 0x21c606582691796 0x33ae1c68ceb0ca5 0x5641a1806d1551 0x33be036826a9553) (w 0x99a679c2010eb5 0x17e45544cf583b2 0x11c3c14aa98c36 0x282c27980eb01de))) (q (q (w 0x1a0c347881b10ae 0x4ec1a0864d0bee 0xdac38e4783899e 0xac43ac878319ef) (w 0x266c4a647838f1e 0x25b267cc3a10746 0x9a4135821503b2 0x1b40d38cf892db)) (q (w 0x15444cf4cf99942 0x1c7426d8a530baa 0x215c07580ef00de 0x17dc34186c31036) (w 0x4ec1a0864d0c8e 0xa4c14887d90dc6 0x215a2a8c78f0eb2 0x19342fb881b19f2)))) (q (q (q (w 0x4ec3c183410fa2 0x1e8c3c782b10b96 0x1e3c15887390aa2 0x15463d18cf70f46) (w 0x2534176823d19e9 0x1e0e1d083a30602 0x1c722a8c5510375 0x228c0ae4cf582ea)) (q (w 0x1c7267cc34319ef 0xa443718cfb82e2 0x1e0c09888fc99fb 0xd6c3d185cb0e3a) (w 0x1e8c3c782b10742 0x15440b6873919fa 0x2fb464145518376 0x15943eb47838fa2))) (q (q (w 0x3342641c7d911fb 0xa4c6414cd1885a 0x2cfa680c1bb19ff 0x1a3c31e84f10232) (w 0x76419f864d0c96 0x9a4135896d042a 0x1c0426e836b012a 0x6840cc87d10e3a)) (q (w 0x266c679496d8562 0xe8c4ea809504d6 0x1e8c4b68cf38742 0x34042a881bb0f1e) (w 0x6ec67f8cf292db 0x6ee4b6816d0aa2 0x17922a8c1130291 0x10bc35f496d81de))))) (q (q (q (q (w 0x541e78956885f 0xffc01f84670176 0x55c27884f30ba6 0x1b0c0a8814f02b2) (w 0x191c30685f70d1e 0x4c426e83410c9a 0xb3c47c40bb86d6 0xf8c2c443ff85a2)) (q (w 0x744b1446787d2 0xb5c16e81270246 0x33ce0118b1692c7 0x1f5c2b28bb50fb1) (w 0x51c2804cff840a 0x340e2688a3a9a03 0x215a682c56512cd 0x22ac3da4bdb97b6))) (q (q (w 0x30442a184249157 0x1f741358cff04d2 0x1f742ed8d078376 0x8fc2f04d098376) (w 0x34242cf875b047a 0x1f741358cff04d2 0x56446b806d0376 0x191c32988ab071a)) (q (w 0xac41a0864d0bee 0x1c741b081310f1e 0x22ae39c87a30f6a 0x34263c782b10f45) (w 0x254a685c3610e39 0xfc2f249538262 0x28140ac80eb01de 0x54411985e90262)))) (q (q (q (w 0xd04326860d0bee 0xe3c1c683090606 0x1e3c3ac87d30f8a 0xfe09884c90f6a) (w 0xfa119c537175d 0xfe39c871d12a6 0x11c1a288a114a5 0x3ac07785e5008a)) (q (w 0x254e09d815702b2 0x22ac3da8d0b007d 0x1ce44b087a31a12 0x22ae675803f8f6a) (w 0x258656884ad0a05 0x21c60b4887102cd 0x27941a04d09812a 0x194c3238d0d8562))) (q (q (w 0x1c741b0878f071e 0x343e13787b50f46 0x140c28284af1791 0x1b8c689c7d11a23) (w 0x343c0b68867031a 0x343e38e87b50faa 0xc2c3d183611155 0x343c38081850f1e)) (q (w 0x176a455c71d0f6a 0x266c68383810b3e 0x1f7467588d7012a 0x1c741b0803f0376) (w 0x1e8c3c788ab0f6a 0x2cfc2e0833e99d7 0x25468385e09a1f 0x22ac01f81bb0fba)))))))) (q (q (q (q (q (q (q (w 0x344c38048ab99d6 0x219c0c2818d0dc6 0x1ed43ea88ab02da 0x21f42a848ab8e3a) (w 0x218422381670196 0x1f743ea88b1033e 0xfc04188ab0376 0x1a4c2fc88fe8aa3)) (q (w 0x1f444f2818d09e6 0x161c1f084271162 0x33ae38e84c90faa 0x1b8c04a819710e1) (w 0x196434784f3085a 0x235c446838d0e02 0x3412438c7b50fb6 0x15541f04d058b62))) (q (q (w 0x1e8c4f284c487c3 0xfc04a842107d6 0x22ac2648c0b084e 0x6341c78653113a) (w 0x1e8c38e83610fa2 0x23fa605c26f0f6a 0x2d04683c6530c8e 0x302c2a889e50dc6)) (q (w 0x1c741b0878f04de 0x33aa605c7b50f46 0x21c4675c7d90aaa 0x1f743c787d1031a) (w 0x22ac264803f0376 0x1ed43d1871d06c2 0x6244aa403f9816 0xfc2a889e50dc6)))) (q (q (q (w 0x1c741b0878f11ae 0x33aa01fc7b50f46 0x6ec3ee878f1a0a 0x302c3d183611156) (w 0xfe38e87b5007e 0x238a2a8cd07071d 0x254c262809f07f2 0x186c2ff889d005e)) (q (w 0x38c34986890252 0x4c42688acb09e6 0x121c24a84930562 0xb8416d88370f06) (w 0x1f4c3e285df0b2e 0x1f4421687db0eb2 0xd9c2f4409f8fb2 0x1a2430d8cdb12a6))) (q (q (w 0x1f1426884f30d26 0xc3c15887590fa6 0x9bc3c7871d013e 0x1d6c1be82c30fb6) (w 0x10b467e8287051a 0x1f6414886e30fa2 0x2d3c210409f8526 0xfac52942e19012)) (q (w 0x4c40ac806d05c2 0x1a2430d889d0e3a 0x27c26484f30d26 0xa4437187d1085a) (w 0x27e67e82930fb2 0xc441cf81a70e01 0xcb451f45ff8602 0x17fc4f28cbd106f))))) (q (q (q (q (w 0x1e3c39c8cfd013e 0xa343ad837d0fb6 0x142c3c1409f850e 0x165c16d839f0332) (w 0x1f6c38e818b0bbe 0x21c637187d106fa 0x13141f5809505c1 0x13cc344889d13ca)) (q (w 0x10b4264871d0316 0xb863e887d90dc6 0xa1c146875b10e2 0x10b614987d90522) (w 0x177c45884351975 0x10b40d0839f05b6 0xa1c3ad837d013e 0x1e3c3d187d5051a))) (q (q (w 0x27e01f81bb0fba 0x177a216c20f1769 0x10b43ec87830b2e 0xc041968cbc8f07) (w 0x161a438c37d073a 0x155434988ab9456 0x1e8c09884d11552 0x235e1ad87d119ea)) (q (w 0x1a4c5898b4709e5 0x1f442688aa919fe 0x21c41bf875b0262 0x1f4467a835b0262) (w 0x27c38e88d70fb2 0x1e8c0dd87dd007e 0x254e2ae875a91af 0xccc3808bed1059)))) (q (q (q (w 0x177c2f0859712a6 0x4c443887db0f1e 0x1f743e88cf50e3a 0xe7418087a30376) (w 0x20b604f88d7007e 0xdf41ce82db0bbd 0x25560cc8b0290e3 0x343432684d11839)) (q (w 0x25543808bed030e 0xd6c1bf875b0e3a 0x1ce443887d10f46 0x1f7401f809f105a) (w 0xcea51fc78f0376 0x66428586e30f06 0xe841ce8caf02da 0x20b439c8871147e))) (q (q (w 0xfc0dd87dd0f1e 0x32f23c1c09f0fb6 0x1c740b787a30262 0x1d6c63c87010622) (w 0x6ec3ee837d06fe 0x1f6c01f8783013e 0x32f2416c7390f1e 0x5b43c787db0bfe)) (q (w 0xe8438e8131034e 0x1e0c01f809f105a 0x9aa416c7a30e72 0xdfc3ad8201012a) (w 0x6844ea83a30742 0x6ec3ee8783105a 0x1c723c1c09f007e 0x13c4349861b15e6)))))) (q (q (q (q (q (w 0x13243c7870117da 0x254c5c4482d8fa2 0xe74416832d0666 0x1f743d18cf511ae) (w 0x1e0c04f803f0376 0x14bc3eb482d8fa2 0x16ec29689fb0fb2 0x61c278868d104a)) (q (w 0x25543808bed0622 0xdfc2ec875b0e3a 0x1f6c3e884c906fa 0x14b45da82e08a5f) (w 0x13c434688250b76 0x5b40cc850b17da 0x1ce429783a1195e 0x1e3c3d187d1105a))) (q (q (w 0x1f6c01f81bb0fba 0xb863c184c9013e 0x1c0439c816f1979 0x142c0d08d088a17) (w 0x1d6c63c87010622 0xfc3c7837d06fe 0x279438e809f0fb6 0x6ec3ee82e10f46)) (q (w 0x6840d3850a8a5f 0x279429783a10bfe 0x1e8c04f82e10e3a 0x27e3ed803f0f1e) (w 0x27c0708d050fb1 0xfe0dd87dd007e 0x1c7204fc37f0eb5 0x315466b41bb831a)))) (q (q (q (w 0x1f741b187d10fba 0xb863e881bb0f46 0xef2285cbe10ef1 0x14be2c3892f0822) (w 0x142a2ffc0b70b15 0x3ac4b6403f807e 0x1e3e197839e8f07 0x141a416c4cf0ba5)) (q (w 0x167433648719392 0x27e1be809e91af 0x17aa4a9c5670ef1 0x161a03ac07500e6) (w 0x112c282496d8aaa 0x328439c4a3f833e 0x2bee0d48afa95e7 0x1402297c46b0a5d))) (q (q (w 0x10ec2c44b03890e 0x2d3e4588502968f 0x2aa2170c2e10fb5 0x25042d386cd04de) (w 0x6041b184cf0276 0x2aa63e887db0f46 0x133c66c824f0b4d 0x1de42b3818106c6)) (q (w 0x1f443e987c51552 0x3322554c7db0f46 0x169c3718a2504f6 0x5a438e84cf032e) (w 0x1f4c3e280950376 0x1e8c1b187d10eb2 0x1ce4285803f01fe 0xc5c3808c551552))))) (q (q (q (q (w 0x1f743ed82e10632 0xebc33d849885c3 0x169e44e8a528933 0x2aa611d82450a95) (w 0x22ae2ea854f1155 0xb8601f85ab05c1 0x1752605c0e31035 0xb843da4c1d899e)) (q (w 0x1d6c6158af485c3 0x1b62615c3210656 0x27d421384191362 0xc0417b8c2b17da) (w 0xbfa17bc03f0fb6 0x19a4071835b16a2 0x1d6c54f84c913de 0x155401f828f04be))) (q (q (w 0x1b663d1813b042a 0x25b4616841904d5 0x15141f582f70db2 0x256c5cf85551306) (w 0xbde39c803f0faa 0x10b236cc2d70bb9 0x30b4133442d851e 0x1b624d8c28b043a)) (q (w 0x26c43ad86d985b6 0x1f624d8c7d50aaa 0x10b44d842f785ee 0x256c4c149b1807e) (w 0x5ac5ea814893eb 0xa3c12f826105fe 0xfc1128b570faa 0x248c04a8bfe96a3)))) (q (q (q (w 0x15544c18b51176a 0xbdc4d8895b0faa 0xb863ec82e10f6a 0xb8417bc5ab007d) (w 0x6ec5f0877911fa 0x30d20ddc7b50fa2 0x331c1f589e509b6 0x6ec21d86750e3a)) (q (w 0x1f743da87a306c6 0xb842b287d885c3 0x1612170c7db0fae 0x16ac1704779841e) (w 0x10ec67042e1807e 0x159403687d90aaa 0x1f5c3ea880d10ae 0x2796685838e9363))) (q (q (w 0x15943ec8555138d 0x279413789c78fae 0xb840dd89b10ca6 0x2d424d8c7a30f6a) (w 0x15544c18cdd0db2 0x256c2b289c70fb2 0x6ec4d887390fae 0xef24d8c50b05c2)) (q (w 0xbdc4d8453b8a76 0x26c60d28d1085ef 0x26c438081850e39 0xbdc3ea88670dc6) (w 0x1ed24e3c7b50376 0x111c43e486790ce 0x62439c87010dc6 0x22c438e8173030a))))))) (q (q (q (q (q (q (w 0x1ed43ea82e1138e 0xbfa0ddc2f70376 0xb8616881cd12c6 0xc943ad809f1971) (w 0xbde01f81bb063e 0xe7c1d1829d013d 0xe3217bc1bb05ee 0x133c40249c7861a)) (q (w 0x164e229859293cb 0x197a5a8c98b05bd 0x233c656404b8096 0x2d5e049826c919f) (w 0xe125eac1d91091 0x30ae1a98359047a 0x9c431283fd0ba9 0x15943924c358606))) (q (q (w 0xd5265ec7231977 0x24d42784cc7844e 0x335e049826a9993 0x11fa407c80f02b1) (w 0xb7a66cc3a50752 0x1b40ec825104d6 0x14e42c4425184de 0x338611182de99b7)) (q (w 0x4a2675c27f0721 0x28645254cf58422 0x2eac3094a1981e6 0x33f6046899c9757) (w 0x1ffa67fc8db1059 0x1c443d4d058ad2 0x34260678b2c9a0f 0x341a63ec22318f9)))) (q (q (q (w 0x23e416f4d0784ea 0xfa61f480389a17 0x1d0a686c56705bd 0x23a43094d118ace) (w 0x20c2474cb2508a6 0xa842c44d13899e 0x9a268ac43f0a72 0x159c38442898512)) (q (w 0x25cc53086f89a2f 0x25cc4da86fc94c3 0x328407486f2936b 0x7941354d1988ee) (w 0x321e0068c869a37 0x3476007800d0285 0x2002426c84d0d69 0x15543f24d1f8aaa))) (q (q (w 0x2312690c2df0ace 0x348e1dc83bb09c6 0x1d1a692c4cf0ddd 0x4cc3924d27899e) (w 0x1a8c64383589a53 0xd0c127838e9a57 0x184c40686490ca6 0x34b61ad88fe849f)) (q (w 0x293a697c5690fc5 0x191c44e8d3191b6 0x34d612c83429a67 0x215c12a82591581) (w 0x93e1b1813b049e 0x1efa69bc96d0e49 0xff454a4ae595ca 0x19e254ac5cf0ba6))))) (q (q (q (q (w 0xf340f14a439486 0x14003814283c7 0x34ee10f85469a73 0x3296004800f1949) (w 0x1b4a025c3f30095 0x1f5a69ec18d032a 0x3e43224d3f891a 0x11ac23981249a83)) (q (w 0x29641868c4e9a87 0x2400786609a8b 0x3c32e4d47801a 0x16526a4c00d0012) (w 0x161a6a5c2b108a6 0xac45a14d4d887e 0x1ef42b487749687 0x353e2b487bc8eeb))) (q (q (w 0x3546356861b02b9 0x16126a9c1750e31 0x8ec6434d558492 0x35660ba87169aaf) (w 0x5626adc37f15e9 0x73429f4d5d8262 0x134444b8b248a7f 0x5d40bf86d2912f)) (q (w 0x2ce659c87469abf 0x35863d888570e8d 0xa9a584c37d1611 0x2ae2153c1cd03a2) (w 0x2c9c36a4ab98346 0x5d45024b279abe 0x19442b2865c9abf 0x35960b8871e9ac7)))) (q (q (q (w 0x32e26b3c5670cb9 0x159c3f24d6986ea 0x2eae5d58b249ad7 0x2eaa6b6c5690e81) (w 0xa641ce4bab8266 0x19244818d309adf 0x64c3df4d318c26 0x5ec37e4d718e12)) (q (w 0x64c3794d738302 0x5d43784d758302 0x61c3874d7782f6 0x6b26bccd770de6) (w 0x35ee1cf839d0546 0x35226bec0711351 0x125c3d74d498fe2 0x360614b8cae9aff))) (q (q (w 0x31bc6c1cc8708b1 0x1b9c6524d8591ca 0x1bc40c886d2994b 0x61c6a34c999932) (w 0xdfc6c04d878d8a 0x56c03886dc9b13 0x1c3424b88049b17 0x35fe6bf86fa9b1b)) (q (w 0x4ec66189ed0da1 0x330c64f8d8a9987 0x123c3ee4cc388ee 0xa8c6a44d8b8e1a) (w 0x31842c34d8f852e 0x364e527870e9b23 0x36560bf81910de5 0x365436a817b0da1)))))) (q (q (q (q (q (w 0x365e19288929b2b 0x1c926ccc48f0e0d 0x1c826cdc709030e 0x361e6c386c5030e) (w 0x1f743ed8c550ba5 0x1d942d2864298ab 0x10fc6614d9d8f96 0x11f403683bf0846)) (q (w 0x1a2430d88cb02b6 0x45c2758cc90d26 0x330e24780e702f6 0x15a4247817b1b39) (w 0x356a661ccc30ace 0x15544364cc983a2 0x356e664895b10db 0x36764bb88c91035))) (q (q (w 0x356a02bc05718a1 0x36864058d9f849a 0x330e12685ab1986 0x1ffc3b087c91499) (w 0x5ec6d1c569149b 0xc7c6bd4da5891e 0x33246378351190e 0x202c1bb88e501c2)) (q (w 0x13ac1268cc31b4a 0x3846cf4d7b822e 0x369e14f880a9b3f 0xc946618da517b2) (w 0x1ec2661c24d1af6 0x16b45f04d7b8276 0x16b42d587da9b4b 0x36ae126880a9b53)))) (q (q (q (w 0x35ba6d6c2270a99 0x330c6d24d6f86fe 0x2c061bf8b009987 0x36965b4884b1419) (w 0xdfc2ae85a31601 0x168e6618d6c8abb 0x330e0ac88571939 0x1ba43918c370ff9)) (q (w 0x30de2b487ab0ffe 0x30dc2b48d3f0ff9 0x202a61bc5ab0b5a 0x93461b8c3b1572) (w 0x109c2f84c378b46 0x345c14c85590b0e 0x35dc37884dd06d6 0x1bcc37d870d0e16))) (q (q (w 0xc9c19483250d8a 0x17c62d18c37063e 0x202a61bc29d1a8d 0x17c62f8824d1b3e) (w 0x324269fc5a31875 0x12345264d778b56 0x16b46bb85690fae 0x351e3908d469aef)) (q (w 0x1f5c2cc848d1449 0x15a43ff87230dd2 0x367e5938d76944b 0xe8c1b98375186d) (w 0x367c0ba8721073e 0x34fc1938d7702da 0x1640a14c378be2 0x31bc22c835318d2))))) (q (q (q (q (w 0x31a61bb88e515ee 0x17c461b824d1016 0x30dc5ec824d1b4e 0x2e1c3624d3f8be2) (w 0xc7c1938329064a 0x17c42d18c371a7e 0x293c3ee45a39ada 0x17e46d187a30e3a)) (q (w 0x236c344889d0d26 0x13ac49a84f10d16 0x17c664c84eb17da 0x1f6261bc5ad0b56) (w 0x1e8a69fc709091e 0x1c726bbc6fb091e 0x8a26cfc6f1091e 0x1dc3be4229932a))) (q (q (w 0x26560858a8a8efb 0x6741d182a31015 0x30de2d1824d186e 0xe7c1d182e10c45) (w 0x5a404280ff0332 0x168c61b819901fe 0xa646aa83a08c47 0x2cc1f1803a986f)) (q (w 0xca42f843e3815a 0x17c62d68623064e 0x2534123808507c5 0x26543118325064e) (w 0xa8c2d1819d1562 0x41c5134d558be2 0x369e2d185f1033a 0x13c1f185671b1d)))) (q (q (q (w 0x369c6b3807702ce 0x17c46aa819d132a 0xc9c2d1831f064a 0x84462f45f18c46) (w 0x92e12584148c47 0x3102052c01b0149 0xb9468c4415812a 0x31063f68c48932b)) (q (w 0x1572624c0e11991 0xee4403455d83a2 0x2d860118b60900f 0x1cba62fc0cd18cd) (w 0x7344b1472f8666 0x248e613892292c7 0x300257ac1d115e9 0x144c5494c01827e))) (q (q (w 0xb8616b82e09527 0x341a119c3b30465 0x5d405d4c6782fa 0x277e0d089de8177) (w 0x14ba5fcc3b517f1 0x5d444b452f984e 0x198c61288a8912f 0x89c612c6610022)) (q (w 0xbec1ac835306b6 0x13ac2d58bed033a 0x41c085815f0332 0x321a0afc5f10b46) (w 0xa7c15a85690fda 0x2bdc1ce835306aa 0xd6c6d18c5485f7 0x13c434588db05f6)))))))))) (q (q (q (q (w 0x16ac5f6816d126a 0x168c0cc84eb0be2 0xd4428d86a285f7 0x1312496c92d0a8e) (w 0xac2128cc987d6 0x24b41a682ff03de 0x57c4ad839d053e 0x13c4344889d15ee)) (q (w 0x16ac5f6816d126a 0x4bc0cc84eb049a 0x17c42d182fb02c2 0x309c0f4800883df) (w 0xe5c1b98c2505fe 0x6740f7835b0692 0x66427585ab17da 0x4fc0a08af702be))) (q (q (w 0x57e2f885a305f6 0x2e540f7cc8706a1 0xe641ca8c2705ea 0x17c40af8325063e) (w 0x1044206858a82bf 0x57e2d6815e85f7 0xa7c1518a25189d 0xe7c1d1835b06e6)) (q (w 0x361c5b5458b953a 0x16e435d868f1a8e 0x1dbc62787f917da 0xc04192831f1646) (w 0x13ac2d582e50b16 0x16b42f8815f153a 0x31c44e5415f9b56 0x162e38488010fb2)))) (q (q (q (w 0x1bd22d1c1bf06b1 0x1b4a2f8c661030e 0x168427146bb89a2 0x321c2a285dd080e) (w 0x260c14f855514e6 0x9345c3895b1016 0x2f641bb88e509d6 0x321a3fcc5ab02be)) (q (w 0xbd41a8423f847e 0xca45c4823f05eb 0x23943fc8325063e 0x360a3fcc15f06ee) (w 0x4d443449cb8d46 0x351c60c8b7690d3 0x10344e04a258eb6 0x177423884e30762))) (q (w 0x368257bc1d50bc2 0x1fe63fc815f049a 0x57c3fc80e11b55 0x1fe618f8ca882bf) (w 0x163a5c3c5650fc5 0x1aa4290c5b50a42 0x130c4838681104a 0x90788a6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,14564114486),(25,6789163015433742393479),(30,35727241860989546055230714535740555399),(31,117660227911766),(37,3689727161645864124443),(42,96768768655499),(43,15168356491),(49,16616688715103144019930474951534026758),(58,122406174417886809864421391),(79,9335016377732847435862),(82,114910240563337),(91,70427603630808318149271692),(93,2535548817783202240660741470543901),(96,1666400589724794962),(98,65289816507438526505361544),(112,139104932995265),(125,968367938397724810),(137,963870386017198219),(138,3039519),(141,7159938205905474400056364501303325),(162,12483543195),(163,125359426797777),(175,106115153797167),(217,14462706746241732370438),(221,117660630597718),(222,94018043199622),(223,98416089710726),(224,124804368777350),(226,14905419600110310195234),(227,95117554827398),(228,99515601338502),(235,23757373539),(240,5608057922228349820951),(241,1468229559589068806),(246,9298244486775166140585),(247,68915708536077676061229224),(248,100066833784966),(267,1342097980676988938),(268,1342104577746755594),(276,6862972516324592582815),(281,9187564041576979701936),(287,1067478468093370536),(293,15905955978),(295,4611978784841914384415),(296,3288653839),(312,122105197422654854925770786),(315,1080959577744744497),(316,9597493264),(318,123616834470152191827386402),(320,8296297843674519892463142905856032),(322,2271877479334687806636249575604240),(324,788225053955334286),(339,1080963428250927248),(350,102266796671155),(351,100067639189650),(352,56221839838157080735432850),(354,112443752373287389384835154),(357,114859759342597481028821024),(358,126034796609696959604080660),(367,1425454),(368,57128497300361709953925264),(378,846779546699489450),(379,9335016373882610393174),(381,1085495068377850032),(393,11806208973589042167833),(397,614054529363309102598229131288),(412,4612231016111217016920),(419,851278747542053002),(470,1017924578943811722),(471,14499591248083033849922),(481,26296350451642499535708185),(488,1085463728873414798),(491,132506990485703),(495,871577495398832339961443385398),(496,139104395796656),(497,435805674616520401644369838214),(500,1049431081818857606),(502,181424519471114),(511,1085473625216540847),(516,15168282794),(519,131953610571830),(522,96217066496030),(534,1139543209292456105),(535,1026944424662933657),(540,125358554357905),(546,8892357587952868196564),(556,1139516821147631786),(561,212523165492200682788326650029407069528578917757329434),(563,132504641470601),(566,132502896615566),(567,869297544769216672),(576,896312544523829383),(588,2434136767347830231678982132613144),(590,7932919694248597602358),(591,103366643802266),(596,1121521666105114777),(600,1121502421899804825),(604,125359158403281),(605,80273610948655),(608,29319845695903474919931930),(626,16913268957),(627,12987016787981636993041),(631,8892398111550401233038),(635,309521583406471136706843377689),(636,8892141388229699272872),(637,75264192573692292235722913),(639,819751350858530950),(645,14362722390),(646,9335174030106943537182),(648,2454431560583041301546289728946210),(655,1121502422705299616),(656,931042739645554859948043288647),(663,1085489020795486384),(664,1026942225639629000),(666,13282160193960348811304),(669,8892380107599735521449),(670,136355549880488),(671,131957033337013),(672,136355079848104),(680,19647258443769187041280026),(681,1639371844329504812),(686,139104865493165),(687,1139547061341618381),(689,1135039062660710570),(693,222108865839150),(696,13959807115),(709,931007081019907730490600063032),(713,203417436479538),(717,13758505102),(721,6899847980176219652230),(722,16912228445),(723,1860037228605431839),(736,96768767647783),(742,9335169519364047798472),(753,12214255663),(754,14351864145614343323654),(755,117661301325958),(756,14315123789751604543522),(757,14942159955973048975366),(758,11584893080700599877643),(759,15089887040847405711394),(760,5608467799828595482657),(761,37783396411922744837865497),(762,3481903),(763,3514655),(764,3547451),(765,4612172457770182328380),(766,3481873),(767,596758433233548811791408177292),(769,4612122915974116933661),(771,3547417),(773,3416349),(774,3514653),(775,3547421),(776,3121439),(780,9150593972441799458873),(781,3547423),(782,14499591230488700059682),(783,247603725590029681966163705866),(784,3318087),(785,128103306305670),(786,14942313105852063088706),(787,3579082729849721454618),(788,846779546498138282),(789,8265010643666361106462),(791,3350827),(792,3383599),(793,8264857497636577525856),(794,213860112490506),(795,3350841),(796,1445687919737495574),(798,3449143),(800,3547447),(801,252569087859940504999859339296),(802,711649014735487006),(803,3383611),(804,3416379),(807,13872496542762679066649),(808,80273610948710),(813,3547457),(814,1080944184179867760),(815,3689727158897085054986),(816,80273610948636),(817,1116972981198831736),(818,15052993570294320398402),(819,16107618358),(820,3394534208924291514394),(822,132506453704913),(823,2711851),(824,12215238710),(826,14363001037),(827,3514711),(830,2842945),(831,2842911),(833,3514715),(835,109412615340170),(839,3514721),(840,1414199006430904349),(845,1819515829424324652),(847,9298028310144627409056),(848,1418702609883955260),(849,1026919683100868776),(850,1670904189352116284),(851,3416435),(852,3449203),(856,11806208973589243494429),(858,10551929453568162258958),(859,102816753819802),(860,1026944424461631688),(861,79171347521552),(863,1026944424662892697),(864,1117025214578155693),(866,810742502202212376),(867,3394570222326268510222),(871,1139543212178481356),(875,4464634531228745654297),(876,139104060121269),(890,684627416971264024),(904,10551929453568162258973),(905,783709904556113953),(918,1654954),(919,1013428676367556761),(932,1121528812326559913),(933,121508115734677),(935,819735405792378934),(937,837749804301860922),(939,864771402066083904),(941,963869287847886934),(943,1008886590141939808),(945,123617277192009961460531234),(947,209463139713050),(949,563009332015751197),(951,1135006073687965820),(952,9187564043776204480729),(953,13557522607),(954,12886327360),(956,1085497264984948905),(958,914318695957930123),(959,9335174022963675136160),(960,108862389870731),(961,117570471175457090184601610),(963,16926990841650492131713038),(967,1121502422705283232),(1020,1139516820879220896),(1027,1085495068646342861),(1028,13557637262),(1029,1966254),(1030,3383583),(1031,1445673074652561422),(1032,1445673074652561430),(1033,1117015863091576921),(1034,1697892797673570336),(1035,1292568831210160160),(1036,9150666047626010296409),(1037,1288061931168718870),(1038,12987052816778589241376),(1039,13758750865),(1040,7379494858986439647366),(1041,1292568830941724704),(1042,3449209),(1043,3088705),(1044,36574286156377732283760672),(1045,1008908577555079195),(1046,1711436585662947388),(1047,1026940026482163865),(1048,3579082729849721454614),(1049,36574286124867380446691360),(1050,299615645461932298936269348881),(1051,1013416031648391321),(1052,13872496542763753201752),(1053,102261426741275),(1054,2892063),(1055,2892091),(1056,1589803657770385434),(1057,1080943082252017745),(1058,819751348979458182),(1059,1139544860908757171),(1060,102816082608270),(1061,131948912320605),(1062,11179118752074287013902),(1063,10551929455768729026591),(1064,1080925487582650427),(1065,770202401591640094),(1066,87971601784967),(1067,1288061931168718862),(1068,10551974495063806042126),(1069,1008893187613794337),(1070,1085463728604979342),(1071,123708346867854),(1072,1013406134097330321),(1073,968374535870169230),(1074,11437526296992653131814),(1075,963875879145185297),(1076,3579064712150798041117),(1077,10551974489564368805902),(1078,9335137993064527020204),(1079,2629947),(1080,9187505493131415617696),(1081,1013416029701980302),(1082,139104396050640),(1083,132506990739681),(1084,139104396001482),(1085,19647258394216945615552526),(1086,1013424278857834649),(1087,37782916796570231252451357),(1088,132506252411040),(1089,968361891486441614),(1090,96218006151322),(1091,963850593868234838),(1092,819742552952848430),(1093,118211057139847),(1094,4464548965583463874585),(1095,1445708812874547232),(1096,1031448022679232632),(1097,1085473625417785504),(1098,1085491219751575712),(1099,436893146400661518),(1100,3121473),(1101,4612230989719649124381),(1102,3383643),(1103,3579082729849386254368),(1104,2842939),(1105,2580767),(1106,4612208481068501950493),(1107,29319845686888028388589600),(1108,1134987379708313724),(1109,7708187232019566117512123920121888),(1110,1139536065151565984),(1111,1139536065151107225),(1112,1139536065151606984),(1113,9298240007366338158752),(1114,1139531664957218976),(1115,29319845722916825407553568),(1116,3383607),(1117,37783396371375504717447200),(1118,1950094376806252576),(1119,19647073926779507122053142),(1120,2810167),(1121,1292563883072208918),(1122,16980418780),(1123,3449175),(1124,2810143),(1125,3383639),(1126,36573843362462369216593952),(1127,10588822942266880737311),(1128,7896026205551691227270),(1129,8301904128513366237320),(1130,1139516820342284448),(1131,9335174032310597877969),(1132,1396148323769171990),(1133,3416445),(1134,102815075917963),(1135,8301854576272678551606),(1136,96768768688287),(1137,14315123807345938333762),(1138,16980418748),(1139,102816082608267),(1140,35062058727490647163641870),(1141,842261101920067731),(1142,1139516821147631770),(1143,1139516821147566234),(1144,102816149790886),(1145,788217356300238987),(1146,129755929600175),(1147,96217939001494),(1148,1085473625686343855),(1149,1418664672638681126),(1150,14362222678),(1151,1414163272303042586),(1152,9335137994166656278737),(1153,3416411),(1154,2842967),(1155,36574286151888978211168282),(1156,118211460276366),(1157,190221686333466),(1158,1135030815182258288),(1159,1013422627845570719),(1160,1139543209829310624),(1161,121508115685522),(1162,66801121396443998319747208),(1163,72846340947973834312122568),(1164,138542827675707),(1165,102261427019837),(1166,27808503850348464511860761),(1167,19647110820264355939139598),(1168,123151745015835),(1169,1117025214578163880),(1170,869295345141883022),(1171,56079052693531),(1172,102265185419291),(1173,846779546565255338),(1174,559607235364606335574051471528),(1175,132505715417264),(1176,129753781854347),(1177,441401147832811542),(1178,16913268829),(1179,1135039063399211180),(1180,1080987070167130256),(1181,1116994424628682904),(1182,11806208971939372072977),(1183,3383667),(1184,1711436585998450748),(1185,37783396389389903294038048),(1186,114362699333767),(1187,1715907196183052320),(1188,37783211921949166198521888),(1189,27808503850348464511860758),(1190,1135011022429954220),(1191,37783396497499936804012088),(1192,968380033428299918),(1193,117659422040150),(1194,869291496448450713),(1195,2028448957264014187361744988487686),(1196,136905372827849),(1197,227),(1198,1085495067169652879),(1199,1135043456143368222),(1200,9187564041576979857568),(1201,57128423450335020332531856),(1202,16710942806),(1203,8053899350),(1204,114359343890567),(1205,1666400589724663858),(1206,139104395854000),(1207,1396148323836420118),(1208,37781330205429911982964758),(1209,1116976274834137143),(1210,1445688469694529562),(1211,188022394642454),(1212,1414162722278686746),(1213,3121467),(1214,87971601760391),(1215,14020088509751603503133),(1216,15167873163),(1217,139104396001450),(1218,203426093613106),(1219,96216797241383),(1220,1139540463130869948),(1221,102816149790862),(1222,139104597450972),(1223,7084261359569871495198),(1224,16710811702),(1225,1666385743700254775),(1226,711652309847171095),(1227,68916704763853643288092819),(1228,130303873360014),(1229,103915594293390),(1230,96218677321870),(1231,2804242887868810346502),(1232,1085473625686335657),(1233,132504641192071),(1234,188022394642502),(1235,96218878623886),(1236,3247018787734728941582),(1237,1013416029702013078),(1238,132506252443864),(1239,87420973473838),(1240,1026944424863801489),(1241,1139544860908855483),(1242,1116998270905163831),(1243,91819892490375),(1244,864759852227338299),(1245,824246703410593939),(1246,114362766712991),(1247,8855301946026721869968),(1248,9150670557827808493768),(1249,1026944424662982860),(1250,864795044787683505),(1251,11806461178467179749408),(1252,1121521666642092236),(1253,76472970675220451356410024),(1254,13872514559909296537625),(1255,14832787611),(1256,111063963394207),(1257,132506252296390),(1258,106115020226720),(1259,74960522106096258303393944),(1260,720663361889640587),(1261,1135030815652741280),(1262,9150598488137598763160),(1263,1013416029701955726),(1264,138553566240928),(1265,3394592767815082098710),(1266,1135043453593067613),(1267,1013397337668722827),(1268,1013412731167121555),(1269,68457777383735339222529869191795957789),(1270,10551929440923711389721),(1271,3394534208372723671062),(1272,1013430876196315281),(1273,1292566082363932698),(1274,16980517034),(1275,16926990841650492131688462),(1276,11806479192865420607517),(1277,1085497268139204777),(1278,132505110650929),(1279,7626978365443625745080110658355225),(1280,134702725243050),(1281,29319698112917294823981078),(1282,10551803340134145040406),(1283,684626310412361752),(1284,896316391606640786),(1285,1558314197057093658),(1286,3579082729849385910298),(1287,414378999440523286),(1288,900821639964467334),(1289,810743601982406702),(1290,16980394189),(1291,716156463458951310),(1292,26296202859679909463449626),(1293,16926990841650492131721238),(1294,119311374614730),(1295,9335174022963675209888),(1296,37783396411922746716946464),(1297,869295894494970001),(1298,529894558506357415950282326048),(1299,87971601760401),(1300,309517654212968340240143351840),(1301,1585381974309830688),(1302,1139536065151377561),(1303,1589839395724034140),(1304,15975443353523779272733),(1305,13557612625),(1306,13556654151),(1307,13960298631),(1308,65289890366482862352572564),(1309,1558296054108479517),(1310,132506252296327),(1311,1085491220019667089),(1312,963853886832238615),(1313,1544764912113598486),(1314,100062068449334),(1315,117661704470728),(1316,1562802403186180128),(1317,10551929453568162258970),(1318,9297618433643826044960),(1319,14021083914122044071965),(1320,117661704454219),(1321,1558296053571608607),(1322,1013428677173059743),(1323,846779546028163211),(1324,819754099772031030),(1325,106114683740217),(1326,123709354016928),(1327,132506990280809),(1328,1116992773347090489),(1329,1558296054444023839),(1330,1585381974309797920),(1331,1418702609883824188),(1332,931027628072796158036596424736),(1333,12483518599),(1334,1288077324264382489),(1335,12618009843415447429145),(1336,104883207119021259148984352),(1337,1139543211641413819),(1338,157786093273114),(1339,102816284008602),(1340,563013730599133213),(1341,3394597274164025049110),(1342,37783396366853211378892825),(1343,94018647244934),(1344,1558314196050108445),(1345,17833722122367609568706582),(1346,4612230989719649099793),(1347,792729753094414482),(1348,4612231002365173891101),(1349,720663361621205127),(1350,132506252386464),(1351,4381495706021261461097490666356870),(1352,12617969311018800898073),(1353,33853944717761840547381292),(1354,63140865388219903148654454255768895554),(1355,111838256409773803523727442),(1356,10551929440373620023313),(1357,1013428124329910414),(1358,1085473625619144864),(1359,139104395952309),(1360,37782510891631169639940128),(1361,129757540491469),(1362,29319845722916825340444701),(1363,14020088505352482938909),(1364,13557440685),(1365,102816283836555),(1366,1116992771535577142),(1367,3394534193529249570830),(1368,1085473625686147217),(1369,114362498277535),(1370,1139547061341618388),(1371,11806479223652350337056),(1372,1085473625417654417),(1373,62871706699349633019265160),(1374,139104395796679),(1375,37783211944482009621430304),(1376,37781330205425513064038426),(1377,14942159955973921529862),(1378,103916064104594),(1379,6899902037117254189202),(1380,842273197286178962),(1381,29319845686869884500394006),(1382,139104395927753),(1383,3579064702804949336093),(1384,8892357587952868163744),(1385,8892357587952868188320),(1386,1139543211977023648),(1387,16175087821),(1388,1139543210836107409),(1389,1139544862318362829),(1390,64383048328715367900954771),(1391,11806479192865622130720),(1392,11806479192865622065184),(1393,139102986395821),(1394,9334989355580159500352),(1395,7084346957107501006992),(1396,102816485294234),(1397,3247018815225405685786),(1398,194069976924186),(1399,227062774988882),(1400,1139544862049927341),(1401,7896026205551489368087),(1402,1139547061341356205),(1403,76473708761183122840060085),(1404,6899902026121131114550),(1405,123709823656081),(1406,87971601793169),(1407,9335151509363786195153),(1408,139104597057709),(1409,123709823778905),(1410,123160135041225),(1411,869287647553724561),(1412,1139516820744831129),(1413,8855306450176104865846),(1414,819708462119526425),(1415,1013424277582774326),(1416,819708464468508697),(1417,96768768655505),(1418,1049453075944235176),(1419,128105319817350),(1420,869295894964723857),(1421,103366643761299),(1422,1085497266528559277),(1423,227055057428502),(1424,194069708595222),(1425,869296444452053046),(1426,1288047087694618638),(1427,86871083065377),(1428,118211459817607),(1429,132504708784326),(1430,134702389682322),(1431,846779545021571226),(1432,842273197621723275),(1433,19647258443765338347929626),(1434,67707778714526292569571424),(1435,98416425255046),(1436,1135030262003892257),(1437,788210208669253766),(1438,72846045570359781772951696),(1439,1396148323836420134),(1440,11806208973588706598929),(1441,2213875032013177929754),(1442,968376734960574611),(1443,132506722246832),(1444,1139544861177446588),(1445,1666395639640449079),(1446,15839346858),(1447,9335079445721628868768),(1448,102816149520430),(1449,9298240001317547622554),(1450,1711436585998581852),(1451,96218677297287),(1452,128107064926350),(1453,8892294524910680924294),(1454,68917073730262514229903520),(1455,128107467563142),(1456,6973707030560253272199),(1457,119311374540934),(1458,12617969311018801094687),(1459,1008911880251637793),(1460,1080966175754420251),(1461,12987070831177165439005),(1462,132506319167658),(1463,26296202859679909463449614),(1464,9298172441827256959180),(1465,8412584591307564245127),(1466,68915892971992665942253714),(1467,837768498281513018),(1468,788217906391621767),(1469,8412526042313250930856),(1470,4464548965584940040218),(1471,6936818046562150334610),(1472,8707709979582653710365),(1473,846779546095444138),(1474,810742502202261534),(1475,15033311328),(1476,1139547061005811892),(1477,864790096045736000),(1478,7084337941660231131200),(1479,563016479378202653),(1480,563016479713746973),(1481,7084391984856363483200),(1483,102816753819818),(1484,101716571013289),(1485,87421443252359),(1486,9334894774494990540970),(1487,1139547061341249709),(1488,139103389049005),(1489,139103388950701),(1490,842269349196808334),(1491,8264857502583775559738),(1492,1013397337601654926),(1493,3394592740324405387278),(1494,1116976276981882908),(1495,8892375604000980631728),(1496,36574175471427282584936465),(1497,123157785321530),(1498,139104396050608),(1499,788217355763310608),(1500,788217356300238983),(1501,968370137823658119),(1502,869297544567840928),(1503,55617118610871343442477204),(1504,124258371461295),(1505,564558995558641345920847175850),(1506,16913244361),(1507,1121502421899878560),(1508,1026944424327389329),(1509,96768768532615),(1510,8892141388779454971934),(1511,9335115476167445512380),(1512,1585335794821431328),(1513,132506319184045),(1514,102816082411559),(1515,1085497268139139241),(1516,1139516821147680944),(1517,86444690144583328991543327),(1518,1139547610761617589),(1519,1139547611097161909),(1520,14362001455),(1521,139104597450940),(1522,19647258443769737266855965),(1523,123708615549073),(1524,1013428677374386335),(1525,9150422813659485626426),(1526,1117015867252736089),(1527,1139516820946280621),(1528,869295345141883040),(1529,190221350682650),(1530,9150670553427144474797),(1531,941344690761965702),(1532,1085491218744606873),(1533,8892199937224012447774),(1534,9187347845151808798750),(1535,128104850071694),(1536,6899906538517657018515),(1537,896308694488260742),(1538,8892199938323725557814),(1539,7121262966551994310710),(1540,8412728725739174199456),(1541,1288112510515544095),(1542,716156463526002742),(1543,106114214731921),(1544,109413622153383),(1545,8892393618398818992328),(1546,37783211921949165929889821),(1547,1711436585998188573),(1549,128106460790951),(1550,1711436585126076476),(1551,1139516820879220912),(1552,869298094457921712),(1553,76171218993309590606217417),(1554,5111781282510812195248672883802172),(1555,16175112368),(1556,99517480624262),(1557,9298023807094487400602),(1558,614091105974070521880817033383),(1559,864744459064320025),(1560,792729752087707787),(1561,828762948696850455),(1562,2329486767356351424437063343924869841002446768916767563810),(1563,1085495066498539680),(1564,824246703410593945),(1565,10200932376),(1566,132504641331335),(1567,6752296548333794738314),(1568,869293696008708198),(1569,114360954577031),(1570,14020088512499308519453),(1571,564555066033151200969620537478),(1572,139104395731117),(1573,6789226075725204021383),(1574,6826119563322866843712),(1575,1116991675178483832),(1576,14362460299),(1577,12618581870388051640342),(1578,114857251139413282717876284),(1579,8892321541011289374784),(1580,103366643810479),(1581,86871821705354),(1582,1085473625417834557),(1583,103366643605651),(1584,1085482419967213720),(1585,68915893012529460567990440),(1586,1085497267736412303),(1587,2398346971400487747601),(1588,5132046375160378878003529433546910),(1589,203417436569687),(1590,124806650757288),(1591,8412557571359201657000),(1592,1135039055613829232),(1593,136347831435357),(1594,914334090999971998),(1595,6936818044912748847277),(1596,1013416030842986649),(1597,15167996043),(1598,842269348726972551),(1599,1540297598852866070),(1600,846779546699481258),(1601,16107880534),(1602,824254950485901447),(1603,1026919682631098536),(1604,846779546565165203),(1605,1135039062660751530),(1606,10604126238),(1607,16107421726),(1608,16643981359),(1609,9335137994163635978408),(1610,1008905284121591904),(1611,5387097863744826122273),(1612,83572548182049),(1613,10603683867),(1614,102258473951259),(1615,7896044219949998620695),(1616,963870386016215063),(1617,1008885483583037465),(1618,810742502202146832),(1619,98967590600806),(1621,132506721845393),(1622,11437373169657520111647),(1623,869298093987979409),(1624,11806208974138932191257),(1625,190230343376922),(1626,869298093920878737),(1627,1085463728873529489),(1628,869298093786661009),(1629,16106971164),(1630,1966108),(1631,792729753027199111),(1632,10551749296938616569873),(1633,1288131750157082638),(1634,1013416029702013070),(1635,103366643630219),(1636,190229135458330),(1637,1711436585998581820),(1638,788217906391629969),(1639,96768768458891),(1640,12987070839973862440977),(1641,96768768688267),(1642,100617126535303),(1643,96768768655495),(1644,188022327369750),(1645,1121528812326486185),(1646,8892294512816187367510),(1647,123709554950289),(1648,12550758446),(1649,16174915754),(1650,1085495068646047889),(1651,4888617825280942901733359482241056),(1652,96217938968603),(1653,11806208971938969419793),(1654,1085491219751231641),(1655,96768768655375),(1656,123709555343453),(1657,128105319817359),(1658,70427898814747242390536340),(1659,1418650926796947470),(1660,18136064199188363872485390),(1661,963817601472126993),(1662,96218677321867),(1663,1878069771875655740),(1664,1026944424864317652),(1665,1558298802887548957),(1666,16912449583),(1668,134702389682331),(1669,1085473625686343726),(1670,1425521),(1671,6369444191570174142607773384761394),(1672,131951998918686),(1673,4612122915975593197590),(1674,136905372278929),(1675,131951596265496),(1677,824255500577480846),(1678,8412526040113757798555),(1679,1139547061072363632),(1680,1139541012886437984),(1681,16980418784),(1682,1134986277444886544),(1683,1134993974026280990),(1684,131948911779867),(1685,8412557569709464420506),(1686,1414234190803034138),(1687,15033172015),(1688,157788307677213),(1689,1878228102153723933),(1690,11584825526705987993615),(1691,1139525066746101788),(1692,10604470407),(1693,129757540212909),(1694,79171347292193),(1695,8855401009271242760281),(1696,55314186107630342338822174),(1697,8154420235271450837128),(1698,74960116241692341310070841),(1699,98967590600732),(1700,1080962878159519856),(1701,1666385744035799095),(1702,132506990280849),(1703,12885426223),(1704,1670852505929695246),(1705,864744459064320031),(1707,1026919682966642856),(1708,837722860897443871),(1709,9335169526508725682350),(1710,10551803340134145040398),(1711,10551974491763392094230),(1712,86447494099215536036773902),(1713,131951194357894),(1714,1008859095303970833),(1716,869297544030847121),(1717,131956428505135),(1718,10603585566),(1719,1139543209829400749),(1720,8855301930079440609313),(1721,864774697848676383),(1722,711652310518341665),(1723,7896044216647773003834),(1724,86871619936289),(1725,1135009369000501275),(1726,26599577976677444058554385),(1727,9150422813660022513722),(1728,869298093786652817),(1730,626455997486016870419141066920),(1731,6641602578040524382241),(1732,1139516820207952017),(1733,9298122867041077305433),(1734,9298275989428407902297),(1736,8892393589807892381848),(1737,114860719424505931408826398),(1738,711652313672720417),(1739,1085473625350676640),(1740,684603224963620951),(1741,1080947480969617441),(1742,3247018802578203074582),(1743,963853889651286044),(1745,9297595910697819430944),(1746,594267439737270195990907469856),(1748,12281905238),(1749,1966127),(1750,124258371461259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521677,get4 s2521677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fc41285211349 0x114c36186c91196 0x57c0d08d2e8a43 0x114c53c871e972b) (w 0x57c6974a798f4a 0x1c8c53e87069833 0x1c1a494c9290ffe 0x15a43a086e91afa)) (q (w 0x29f42488c3a94fb 0x69c6488a7d97c2 0x2e540b68c190352 0x39c5024b958b56) (w 0x341e2b287e49953 0x2a7464a831f08dd 0x297425e4d199b2e 0x42c4be44bd8a0e))) (q (q (w 0x35561ba8d809a5f 0x234c5d480a30745 0x1ca2051c0ff064e 0x136c38b4d67826a) (w 0x6c05180389afb 0x3fc5fc88d31752 0x30a417f40a39b2e 0x2d844394c2985a2)) (q (w 0x10ec25e4d818216 0x28c6c7c9e11b07 0x28e60c8b951b56 0x1bca60cc1770da5) (w 0x5bc3924a07940e 0xdcc6274da18e86 0x1afc2834da786ea 0x281c0b78c189b5f)))) (q (q (q (w 0x29f60518a7d1833 0x2b4628184af15a1 0xa645fd8a7d189d 0xe7c1d08ab1063e) (w 0x36ac5ca8d970146 0x17e469a815c94fb 0x314c09d86790c36 0x2fb438187a501ce)) (q (w 0x363c3e8873b1a32 0x28c0af8a7d06b6 0x29e2051cdab172a 0x1fa468c8a798b32) (w 0x1afa53ec7e70fa2 0x220421d86750fda 0x2e542b4815f14fa 0x28e2d58dab0146))) (q (q (w 0x24441268d851ab5 0x356a0afc7f91b2e 0x9346d5815f06ee 0x28e2d58b950146) (w 0x1c8a0afc2490ac5 0xa3416f4a7d826a 0x15943fe4b958146 0x88c1c14d199002)) (q (w 0x73416f81e504ce 0x34d6192839d0396 0x34d26adc1e511e1 0x6fa5cacb950146) (w 0x2e1c3f24d358576 0x24b6111892c970f 0x1eb26c7c5651499 0x363c4018725188a))))) (q (q (q (q (w 0x24d4278868b11b6 0x320c5f6816d1b63 0x1e8c24687a49b67 0x36c66d88c829b6b) (w 0x36c66d8848d1905 0x1f425c8cb910e3d 0x29e66d887e914f2 0x24b46d8cd1902da)) (q (w 0x36de4ad839d050e 0x1a346c788250b15 0x36e65f6893509e2 0x31641938db3170d) (w 0xb7c5ca8db70732 0x31626d9cd190146 0x316616f892d050e 0x166441c8b1f0d65))) (q (q (w 0x1eb43d58c9f0922 0x1ebc37d87a30f62 0x1d0449487d68f47 0x34c454c48398aca) (w 0x1c245b487430e4a 0x20e440187d90dd6 0x1bc4622870c9253 0x346449487a2963f)) (q (w 0x28c4ad8c590f47 0x6a40d081a7172a 0x88c2b149299b66 0x256c6d88b6986ea) (w 0x316649480a305be 0x1c243a18ca90e49 0xdd45b48a12993f 0x1e8e4ad87a306e6)))) (q (q (q (w 0x31640d381a10352 0x24a60518b951252 0x248c613855916f5 0xb7c47c8293063e) (w 0x284e05189291342 0x309c5cacd5b18c5 0xe5c49480a305be 0x150c5ad4c599426)) (q (w 0xb7c47080a305be 0x28c16f8c4b0146 0x9a42a185e69897 0x7ac0d6808718c7) (w 0xffc62581ad1626 0xe5c49182490706 0x31640f680a305be 0x2c4e4948a13072a))) (q (q (w 0x3e4612cc250ebd 0x9ac02a82ff16c2 0xecc22b4c4b86b6 0x5142c480d50a82) (w 0x256c07c854d0832 0x318c132808d184a 0xb741ad8c4b03d6 0x35649182490706)) (q (w 0x1d4c330813119f1 0x2d8407180f90c8a 0x15417f821500da 0x115e1ad826704d6) (w 0x198a233c4670071 0xbf40944b61811a 0x121c22b81eb08ce 0xe0c1ff82dd01aa)))))) (q (q (q (q (q (w 0x6640f689230492 0x316416f8b130346 0x28c5098395072e 0x86c17a40d59252) (w 0x268447c8c2116f6 0x309c5ca8293184e 0x24bc61142fd8526 0x31842c485410766)) (q (w 0x284c1ca81ed184e 0x68416f829305fa 0x28c49480d5034e 0xa344ad892c81ab) (w 0xbf64ad8b69050e 0x256c17e8b690741 0xbf605180d505be 0xc7c62685651a91))) (q (q (w 0xe56143828d070e 0xffe5c38c9914f1 0x1cea22bc2911a32 0x24a659386e51aca) (w 0xb8407f8d1914f2 0x115c193839f0706 0x36e222bc291050e 0xffc5c380831af2)) (q (w 0xc9c4cd8d191906 0xe841d183830602 0x31021ffc45713aa 0xffa22bcd490aca) (w 0x35405182df05fa 0x115e146845687ff 0x2544ef8c511675 0xb7c1ca839f1b02)))) (q (q (q (w 0x3541ff82fd0146 0xe7c14682910f46 0x35405182df072a 0x1e8e0468c50872b) (w 0x4b62838bf70259 0x4b425784b50d71 0x75416e82e10206 0xa1c148828d0706)) (q (w 0xb7c1ff8327073e 0x3541ca80a305fa 0x1d0c6d089a8825b 0x1f64384806d012a) (w 0x2c7a170c5651336 0xe5662a8beb0922 0x1b2441285650b15 0x121c28184c9072a))) (q (q (w 0x20e2170c35b05c2 0xb843fd899b012a 0xb7c1ff8d190706 0xe844ea80a305fa) (w 0x4b41d183270602 0x275427c412d81aa 0xb866cb82df0526 0x74c14c8bf50741)) (q (w 0x28c06a812d05c2 0x1c8c654874081ab 0x4b63eb87ab0e0e 0xb863ec8c9f0f59) (w 0xbf63f4848d0fb9 0x1c221cac48d0fc5 0x5bc38f43ff9b42 0x3562d680d489f3))))) (q (q (q (q (w 0x162e13482150685 0x20e65a682610841 0x24be3d685650f55 0x26a640185650ffd) (w 0xce2509cd7d1281 0x15946534339899e 0x2c4e098834094f3 0x1e163fe85690f09)) (q (w 0x138a58fc4db1889 0x31a42d084070342 0x29cc2aa85dd0a8a 0x2bd46c287f9063e) (w 0x202c1bb89a112b6 0xa346ad49a181aa 0x256c1bb855d125a 0x1b52496c0d51342))) (q (q (w 0x3064503870f0306 0x1f6442589069343 0x1c8a483c5651002 0x1f5c503c45310d2) (w 0xdf41718597120e 0x31c5c3892f144a 0x24940978149019e 0x15c04a8c3f02d6)) (q (w 0x5b40d0819917da 0x202c4ad8bef125a 0x115c1d142e381aa 0x3545f782e30ff2) (w 0x85419f42e39016 0x325441a86e688af 0x35246278b7b194e 0x202c06a855d0d8a)))) (q (q (q (w 0xc94193831f0602 0xe640ce81a102da 0x29e46a4432785c6 0xc9419388d50733) (w 0x202c06a82e3063e 0xc7e148839c85c7 0x210c07389271405 0x1f5c38387410fc6)) (q (w 0x281c3f143278aca 0x1b1649785650fae 0x1f643f284531b49 0x24b40b682e30d8a) (w 0x1f6424687e48d8b 0xe543fe48359002 0x1b1441a85650fae 0x1c1c0738c7e872b))) (q (q (w 0x1d040968615118e 0x69c0b685650ffa 0x231c63f412d91fa 0x1c24362c61501ce) (w 0x20043ec82e10e86 0x24b40d3816d025a 0x1eba096c39505c6 0xa341d142e19b6a)) (q (w 0x23545f8839885c7 0x202c06a812d0ff2 0x16b4051412d8b5a 0x155463240a385be) (w 0x307c5bd895b124a 0x28c1498b9f184e 0x32e2051c0d5025a 0x5fc273412d86fe))))))) (q (q (q (q (q (q (w 0x1560f2805482ff 0x333a1cac5211059 0x35d439a452180f2 0x64436f47f99ae6) (w 0x1ef42b287be8323 0x41c60082fe91ab 0x6545db49078576 0x64c37a4925971a)) (q (w 0x256c1118b52924f 0x88c6458a86925b 0x2c6a496c95b125a 0x151c2b18a078492) (w 0x256c496c92d0446 0xe52539c80b144b 0x200c3fd8c7106c6 0x2fb449788d51b1e))) (q (q (w 0x29cc05181bb09d6 0x29ce2b28706872b 0xe546b888d50326 0x24da1cac5ad0146) (w 0x9a45a68421048a 0x24de11283f1011a 0x5b407f892502d1 0x29e60cb88ea924b)) (q (w 0x1f5a5a9c98116a5 0x29362d68565149a 0x60464688eb1249 0x23541ca8a4d02da) (w 0x2d4a1cac80b0146 0x281c32e4a4d8442 0x293411185470ac6 0x256c4058395140f)))) (q (q (q (w 0x15942d687d6872b 0xe544058a07091a 0x20c50b439592b6 0x159419c87fe940f) (w 0x285e2678abe8673 0x285c526c18d0e49 0xce44018c7106c6 0x28c1ca892f11aa)) (q (w 0x2afe2d681ba8673 0x28c19c8b53891a 0x2140b54339872a 0x2da66a98734872b) (w 0xaec0de4b8d9726 0x1c3a5c9c35506a6 0x3fc6a04b958282 0x2fae09f8660976f))) (q (q (w 0x1bf203dc07b0ae1 0x30e44ec81918322 0x2edc0b2457182da 0x1bf2322c6f50c8a) (w 0x5a438c80ff030e 0x1bc25f7c05302da 0x2edc37a4bf181fe 0x117c32f4bf58196)) (q (w 0xa0222fc4c50986 0x10ac32986650626 0xa060ab8a03101a 0x17c2ad80a90899) (w 0x23413484211012 0x13ac11283f1169a 0x2a6405833900bf 0xc4e02c805b0e59))))) (q (q (q (q (w 0xaec1ac40a98152 0x132c140442b8446 0xfac09d89ef099a 0x1d0418c80870bce) (w 0x3e40838707064e 0x1f243b084eb01c6 0x299207cc5650fd6 0xefc44e84230d12)) (q (w 0x179c1f58aeb098e 0x216441e817e8503 0x114c140806d04f2 0x3e447b87410276) (w 0x24bc2b287bd0376 0x209453440f98856 0x5fe349868d0cb6 0x13d42bc85751199))) (q (q (w 0x16b407c417f82fe 0x28c6b1842b16a6 0x1f5a054c0a91016 0x1c8c26885ad16fa) (w 0x2a6054812f0aca 0x1c3a07cc4d10e45 0x9e65b4818d0302 0xc9e3de81810e81)) (q (w 0x1c8a226c1930c89 0x15942adc7bd031a 0x249a054c0a30152 0x23da322c757124a) (w 0x17c32e872d820e 0x20f6054880b0672 0x2a1c4ce8aa90551 0x223438480ff140e)))) (q (q (q (w 0x1eb4392884b06c2 0x16c02980590282 0x162a446c7bf0016 0x1a4c04a858b8bf2) (w 0x2a94278836104de 0x212c5a987ad0e4a 0x1efc446865d027e 0x202c051883d025e)) (q (w 0x10ac405483d8152 0x28d2446c0a90cba 0x131c23c84f507d6 0x203448188c70d12) (w 0x1b442b86130c2a 0x4ec3ec84530502 0x1eb441e87430b5a 0x202c02f888d0152))) (q (q (w 0x16b441a405f8672 0x2a4275805f0673 0x20d64ad8c7a80bf 0x114c41ec5ad0fb1) (w 0xce4097884b141a 0x2934054805f09d6 0x17e05180a90f7e 0x2fca054c08910c5)) (q (w 0x218e2f3833987d6 0x198a02fc05f1a31 0x1652446c13f0282 0x15a0dbc1b70372) (w 0x30a202bc5ad12b6 0x114c44f41b98d6e 0x123407c8642919b 0x1d843e487d701f3)))))) (q (q (q (q (q (w 0x249616f85ad0ad2 0x168e21582230b45 0x1d02492c057124a 0xc5c6754927849e) (w 0x108427785489407 0x13be11283f1011a 0x368a02ac28f00a9 0x8f457a4549891a)) (q (w 0x285a51ac86d1306 0x1ffc526c59906c6 0x28d42a48abe94cb 0x28c49282df12b6) (w 0x2934454454980be 0x16d23a9c7570ea6 0x232c41289a50a4a 0x133c27886890d1a))) (q (q (w 0x12343d587b10b32 0x24fc4af858e8a4b 0x13c450686890276 0x13d41f58a329153) (w 0x20344818689098e 0xa0403688570c26 0x14a44548d270276 0xa02454c453077e)) (q (w 0x349c6b0813b00da 0x186c34484f1099e 0x22a44d286791196 0x149424687530e5a) (w 0x6ec22980570a92 0x1ef2140c9250146 0x1494246828114ca 0xa0649280a30376)))) (q (q (q (w 0xa3c0f28c6504d5 0x2a7c462800f0a4b 0x132446647538aaa 0x15141f581bd0ea6) (w 0xa045cf85551306 0x249405181bb091a 0x256c02f854900ae 0x79413340578b5a)) (q (w 0x15643604281851e 0xcfc1ad8b888a93 0xb7a15bc2ab056e 0x8f443648a98ad2) (w 0x295c5c948cd9306 0x211e16a8846924b 0xf761ec83dd0251 0x1d843e486430fad))) (q (q (w 0x33242a64a338ad2 0x227451982df0446 0x4bc2d284f10d12 0x1b45924a3392b6) (w 0x27ac1118269101a 0x226c39c82df04de 0x1f4c38e813f0ad2 0x1ed43eb87590f8a)) (q (w 0xbf42468495110e 0x13ac05185ad1466 0x1d6602b895b1302 0x189a4f5c05318a1) (w 0x189e0dd812f0b4a 0x99412f8c631859 0x28c3ac862684cb 0x28c5a985ad00ae))))) (q (q (q (q (w 0x2bdc5c446278eb2 0x256c2aa89830696 0x189c02b805f09d6 0x28ce18082fe8eb3) (w 0x2bb42784a4d8722 0x6ec3a9848d0992 0x1b041f585ad037a 0x260c51a89810a8a)) (q (w 0x15c09780a30aaa 0x1d6402f862712b6 0x189e16b838080af 0x1d660ca81930da1) (w 0x5b42b880ff13b2 0x15c422687568ae3 0x5b40a989bb02ca 0x15c62b48326889b))) (q (q (w 0x15c05182df089a 0x5040c68bea94af 0x64c5f84a65971a 0x14c5f78169031a) (w 0x2fd45134a6982da 0x1d5c0ca81930022 0x2a96534815302da 0x6340ca80850da5)) (q (w 0x2a9406581691a9e 0xb7c051805702da 0x15c416f4a5794ae 0x15c602b80a314ae) (w 0x9e203dc43f00f5 0x28c02b844d0146 0x1c640c586de94af 0x5a40418aa59a7a)))) (q (q (q (w 0x5b453486450196 0xd601a83ca8c8b 0x21c21f8423016a 0x2d9c14a87f902da) (w 0x21c1e84a6989d6 0x19142d68a689553 0x15c402b80a314ae 0x15c63c2805780be)) (q (w 0x20145cf8a9f189d 0x15441884c9099e 0x1f6c07180ff17da 0x198c2b880a911e6) (w 0x28c226805f09d6 0x1cb42b840ff80ae 0x218c3ed40ff81fe 0x256c2778662889b))) (q (q (w 0x191602b805f0ae2 0x1a0c42c806d0899 0xc6a226c13b0bee 0x283411a81fb091e) (w 0x2b8416585d5071a 0x4ec0c08363099e 0x1b64619431b8e8a 0xfac62782b713de)) (q (w 0x1494264821504ca 0x347c3a989830a8a 0x1b2c2a4831b100a 0x1ebc22686590c9a) (w 0xb943ed84530b46 0x1d140c087f50ada 0x2c05187c101fe 0x256c02f85710c8a)))))))) (q (q (q (q (q (q (q (w 0x2d0207fc5ad00ae 0x25459d426592ea 0x8861108358856f 0x160a18dc2230549) (w 0x1742226c5190a36 0xfbc4e14525928e 0x27042ab89c28ae3 0x2bca322c9ad0946)) (q (w 0xa6464346d9932a 0x1d4e0c486d08e5b 0x1b4a3c2c10d1515 0x1bc242cc185031e) (w 0xdc44a147538ea6 0x2d4121806a90c7 0x8ec18d4243815e 0x161c2a385830416))) (q (q (w 0x23ce0cd85028637 0x19724a1c1a10a05 0x22b24a3c13f0282 0x24ec4a649959386) (w 0xef249dc3a30742 0xab41664a578fe2 0x5044f340d981b2 0xb36048816a855b)) (q (w 0x322c4c54a69821a 0x21643a94a8b8446 0x26d64da878a8ea7 0x2afe0be81730da5) (w 0x19fc575c13b0985 0x328c39d4af39036 0x1cd257bcd950e06 0x2cee38c86fd02de)))) (q (q (q (w 0x19a25a6c1790de1 0x2cda5a9c13506d6 0x3944084b69821a 0x63c3724b7d9962) (w 0x2f1a3acc7590e06 0x15645c24b8d853e 0x15662c485870a72 0x2e7e20684111381)) (q (w 0x2da5f5c2830dd1 0x2d3205bc40d0826 0xccc171441382e6 0x2d36223850685c7) (w 0x2fbe22381a50a0d 0x1edc38f81730e75 0xec45824bf184f2 0x2fd618a85e8960b))) (q (q (w 0x6463ac81910f6d 0x1efa3acc1a91699 0x29841c8485190a2 0x1bd415686d0969b) (w 0x21625fbc1850312 0x1bc43308b9513ce 0x1c3a4f3c15317ee 0x1d4a5cac6f3030a)) (q (w 0x279c086816900fa 0x104c5ca49e7968a 0x129c28344139676 0x9bc1ad8b829677) (w 0x67c2834b95871a 0x62436a4bf7888e 0x2e541c84c018e1e 0x1c940c687e4972b))))) (q (q (q (q (w 0x1cb614f872c9833 0x23942aa8bcf1381 0x2afe55f8c00983f 0x30060b685070896) (w 0x25ee58f897b0d21 0xbe40df802104d9 0x846424b1f8576 0x308e33f84c49843)) (q (w 0x1b6665086d90e61 0x309c612c29305bd 0x2d4e26d8b529853 0x11fa334c1350cd1) (w 0x2dbc3cb48c99192 0x1eaa5b7c7d70e82 0x7c2619c72306d6 0xf0c3914c418046))) (q (q (w 0xf0e38387ab0e82 0x1722622c8a11475 0xcbc5bd47718ee2 0x33cc1344c4b866a) (w 0x206c64e4c4d84ce 0x34746954c5582ae 0x88c63a854c98b3 0x4c44078b4098c3)) (q (w 0x119405e8956901f 0x11962b08b1c817b 0x2aaa4abc29f0a5d 0x2c6184aab8282) (w 0x30c62d580d4963b 0x2122631c19902c9 0x32c1ac4c6983d6 0x15c3e04c7f8576)))) (q (q (q (w 0x19cc48184be9907 0x32366378358990b 0x1d5a64ec4fd0845 0x177a64fc10d0212) (w 0x240c5f94ca185ae 0x19fc2634ca38c26 0x340048c469963 0x92a236c46d188f)) (q (w 0x14621080b100a2 0xef2058c26113e9 0x92e4ac866d0cea 0x32e62e4857b179d) (w 0x9de13788e104ed 0x1c42664c2b10f59 0x1722388c1331962 0x17223a4c5390e92))) (q (q (w 0x29c2114ccf8662 0x3152053c58707ae 0x8c41a14ceb8c36 0x29844da4237846e) (w 0x157e270855e936b 0x2d3a530c45308fd 0x2d3a679c19f17ee 0x137c2ed4895912a)) (q (w 0x9ec2f74b4f8b3a 0x33e629b85888bdf 0x347609d8cb110ad 0x206a68fc5690f55) (w 0x34c609d8d2b93e6 0x29ac47b86d9141d 0xefc5af80291472 0x6ec46682610846)))))) (q (q (q (q (q (w 0x260c2398c8717ba 0x101c2648465077a 0x291c2ed85dd07d6 0x14e42de85c50afa) (w 0x256c2d5844d0a6e 0x29822dec5a912da 0x16f443a45c5918e 0x9bc6138c588b7b)) (q (w 0x2d9c5c58381071e 0x29861ad843f0876 0x29845afc23d1305 0x109c27986930cb6) (w 0x256c21d843f16ce 0x29845af8c9494c3 0x29862de843b12b6 0x1edc3d286b10e3d))) (q (q (w 0x74c2b08bce96bf 0x8544c14d41886e 0x2ddc1b081310686 0x1a8c0f74d5398da) (w 0x1a4c2fc8d5311ca 0x2e2c64a8d4709e6 0x2d9c2138d410a1a 0x16f4530843f0876)) (q (w 0x17241038bb483df 0x73c29c866d0b3a 0x1e920f7c5bd03de 0x33ac34949ef93de) (w 0x258c36c89ef09e6 0xfac1358b17004e 0x15ec2a28c65119a 0x256c2d585a90b02)))) (q (q (q (w 0xb5c1bc85c9035e 0x10fc21d8b67084e 0x6be0e8850d0b3e 0x2b2c09786b718a9) (w 0x109c27986930c36 0x258e2d486d88af7 0x2df41b08bdf0f49 0x1c7c3c887031242)) (q (w 0xc8c4b1857b0f6e 0x14340d78cb90662 0x7bc0e881d50b3e 0x10fc21d8b67086e) (w 0x147446b41af8b7a 0x1c0c4908b7c83df 0x2632191c7b70f22 0x6bc26481ef83de))) (q (q (w 0x9bc45341af8b7a 0x309c264835b032a 0x23143f088e50dce 0x2f5c2e4450d8f76) (w 0x29ac4db451d8a72 0x31941358b170af7 0x17642c0895b119a 0x324c16b83790b92)) (q (w 0x10fc21d85ab0a1a 0x17642eb851d084e 0x147411e89f48a3b 0x16062aa8bce8a3b) (w 0x10ec28684370a3a 0x6bc0f78427087e 0x5e445f41af8b7a 0x88c5ca41ef81ca))))) (q (q (q (q (w 0x1476105853c8a1b 0x85a2cfc4911521 0xfd41f6c3ed0cde 0x2bac263822d009a) (w 0x17e434183450682 0x4ec2ca86ad0d56 0xa2610e82888b7b 0xe8a2ebc17913d9)) (q (w 0x88c1498b831786 0x1fc01880b48cdf 0xe8c19480d48dcf 0x6ec01f82f70546) (w 0x255c28340d582da 0x1f4439c844b147e 0xccc380818702de 0x27541d1875b0e3a))) (q (q (w 0x3540b682a31ad2 0x2e6c156888685ef 0xab63e8873913d2 0x1ed406a818d02e6) (w 0x1c740c2870105ee 0x28a06ac2f70f6a 0xbde01f82e51322 0x1f644ea829112a5)) (q (w 0x331206ac16d01aa 0x1f440b78739010a 0xccc380871d030e 0x3543ad829d0746) (w 0xca60b682f71ad2 0x1ac443807d0159 0x27741948141027e 0x61c0b787d10e72)))) (q (q (q (w 0xccc106871d0e02 0x1d6c14e8bc70746 0x5b417b8d6901aa 0x5cc156870080fb) (w 0x1ed40dd8185031a 0x1c7203ec71d00fa 0x1f437187d10316 0x5c442a873881ab)) (q (w 0x1f4371816d0e3a 0xbde28f80a2855b 0xca638081830e39 0xab603e86e3055a) (w 0x1f437188d30651 0xc941d1820901aa 0x33ec39c40d582da 0x35603e86e301aa))) (q (q (w 0xbdc06a809f1861 0x2374443409f82da 0x60c39c870111d6 0x27c01f871d02e2) (w 0xab403e86e302da 0x1f603e86e310ce 0x353204fc82302b1 0xa1c5c140d5852a)) (q (w 0x99a156c21b06ea 0x22ba17bc2691882 0x34c15f43258336 0xca625a8bee81a7) (w 0x51a28fc9b11162 0x1b8e28085df0b3a 0x1312380c6530a19 0x28042ee473989a2))))))) (q (q (q (q (q (q (w 0x88c4c1475b86f2 0x23f43ec803f1047 0x162420c854c90cf 0xa4c443cc4d04d2) (w 0x16c42d748a78446 0x121c301871c917f 0x15f43b885c90fa2 0x1f542a38b971402)) (q (w 0x1f641118cdd04de 0x221c3ec46038fb6 0x1ed4301822311fa 0x219c3ee88fd007e) (w 0x1f6401f88a7117e 0x20a201fc95b11fa 0x161c2c1826f0a5a 0x1c7618888328c07))) (q (q (w 0x142a3b8c0850845 0x16cc5a5403f807e 0x19040798b6512de 0x1a0435488c70d0a) (w 0x122c332450b88a6 0x1acc4ff47d58912 0x9c59b47dd8ca6 0x355a414c84914ee)) (q (w 0x219e1d0839f040e 0x17744148555054d 0x2dfc15f8b2d17b2 0x221e1bb8353019a) (w 0x221c02ec05d0849 0x23bc1a980cd1412 0x6640ce816306ee 0x25041ad8cc6910f)))) (q (q (q (w 0x44e08985a90f36 0x38c5b48831007d 0x2dac34588db0226 0x13740b686f91622) (w 0x1e7438a81a10f22 0x2642089c199110e 0xd6c510879b1062 0x1374071811306a6)) (q (w 0x5b40cc86f91622 0x1e7438a81a10f22 0x4d42624113910e 0x11f41df842507d6) (w 0x221e3c488cb113a 0x1d3a453cb1109e1 0x434084848300ba 0x1760718887007e))) (q (q (w 0x4242a683f10e9d 0x221c01f895b021a 0x1c540b180e300ba 0x229c34481131622) (w 0x6843c881990df2 0x4c438a405d82da 0x2ab435083428227 0x153c2aa879d06c6)) (q (w 0x256c2a68545042a 0x98421141639322 0x307c1e283e1086e 0x23e43bc89228907) (w 0x1e741b1878b0526 0x150c1a1835b0906 0x120e01f8991042a 0xa4c47c8b9905ed))))) (q (q (q (q (w 0x1a861ad83630f16 0x13243bcc9ad0f21 0x22742628a0b0032 0x2ab435085d10d86) (w 0x151c4c1854f0f3a 0x1a861f5899112b6 0x7b2443c9c31359 0x229e1358c110402)) (q (w 0xa4c126888913a2 0xa4c45384249113 0xd6c4f98158914f 0x22fe1d1839d02da) (w 0x6426484970ef1 0x236c41285cf0b72 0x5dc0ac86130c2a 0x22fc1808b230df2))) (q (q (w 0x229c03680870db6 0xa4c55688890e62 0x153c2aa878b0f3a 0x15342a28163042a) (w 0x256c5e989910f36 0x29143c84163867a 0x131400c84c9135a 0x1a84241864d0d06)) (q (w 0x23da0b1c16307d6 0x4bc0898731093a 0xfc4ad84ef02c6 0x23dc598882882c7) (w 0x23da241c09515f2 0xf7a24ec0951052 0x19643cc868f0876 0x5b43cd8b4d0aca)))) (q (q (q (w 0x13d21efc78b084e 0x1e72277c48f1642 0x51c38a8b4f16a6 0x1e541ef84ef0f22) (w 0x9bc37c803f02da 0x2e0438a43df884e 0x1e5a02ec39700ba 0x1e242a1805d07be)) (q (w 0x109410a83eb093a 0xa45e58c4316ae 0x26dc071810d01fa 0x1404a88f702ce) (w 0x14111814880bb 0xf7e5ab805d000e 0xd8413246a1804e 0x138c4d98c8a84cb))) (q (q (w 0x2dcc49c8a0112b6 0x524111898b0526 0x143ca81a1033a 0x2bb427944e3800e) (w 0x5b4097879109a2 0x1c54212842707d6 0xf7c0158ab300ba 0x1de604a86a102d2)) (q (w 0xaa40e8899b0c51 0x262c05587790876 0xfbc27181e70446 0xf7c0158ab3084a) (w 0x25402e86a102d2 0x17400380050292 0xf7e04a84fe80bb 0x5b452444e380ba)))))) (q (q (q (q (q (w 0x1a86268890b09a2 0x1e2435081630ccd 0x5a438a8483025e 0x138c112874f0196) (w 0x9920b1c09500ba 0x1b6c3cc878b0506 0x1e440cf843b10e6 0x32c38a816902c6)) (q (w 0x120c3c48095025e 0x138c112874f042a 0x25d20b1c42700ba 0xa0c1b08b41026a) (w 0x1b6c38a87990f16 0x1e240cf843b198a 0x38c27786f884cb 0xfc132879102da))) (q (q (w 0x23dc0b38c0d0212 0x120c04a842702c6 0x138c112874f042a 0x4d439c416380ba) (w 0x1e741ad898884cb 0x1c542688b530cd2 0x85424187890f22 0x150c1f783eb00ba)) (q (w 0x138c04a81630842 0x19a400c8cf08507 0x277c3c5871506c2 0x58c21083eb0506) (w 0x138c10a82250e9e 0x25402e84830f12 0x58e1478cbe80bb 0x140a141c52f0a09)))) (q (q (q (w 0x155447a44e38032 0x9ec13f8bf48a5f 0x14c2350c38f071a 0x1ce6210842307b2) (w 0x1d3e2648d290989 0x19723bcc6131206 0x88c0f58b1b106a 0xde41bd8d48906b)) (q (w 0x158a1bdc1e5106a 0x31bc4ad8a770696 0xdee1bd81e50fe2 0x8f441ac95b0a8d) (w 0x24921bdc37b0492 0x1972439c37b03d6 0x7ac43980cf18f6 0x86c1a8821b12b6))) (q (q (w 0x1641a840cf86f6 0x19741118c889113 0x1fc40678c6f1112 0x7ac439837b03ca) (w 0x2e641208d48819f 0x2fca1bdc2d704ce 0x33c47348738d06 0xbd617a82fe9113)) (q (w 0x197406780931091 0xbd2444c8890576 0x33c44482ff06f6 0xc841958d48819f) (w 0x33e11180ce85eb 0x42c32e89470441 0xe32110c0cf020e 0x14c32e437b9022))))) (q (q (q (q (w 0x2226067826d1842 0x1efc0b98811071d 0x2a1c623826f06e6 0x1d0c1ad87f11336) (w 0x19740298725025e 0xd6444481e503d6 0x33c63f80e30442 0x1d0c0be887a8443)) (q (w 0x2dd404486eb0f7e 0x2c7c036807904de 0xad417c826d04ce 0x38c3f8835b0442) (w 0x2c7a03cc0cf18fe 0xd5417c826d00a6 0x88c067807906a2 0x26942298c8480f3))) (q (q (w 0x1ebc186879e819f 0x10f425a8b5c8443 0x10f433a42b599be 0xbe666f86bf094e) (w 0x197662c8373106d 0x1eda408c13b0f59 0x29dc16f48899ae6 0x2aac1138ac6914f)) (q (w 0x28e2d580a2917f 0x234e0e585611245 0x235e180839d0c31 0x3a423e88c112dd) (w 0x239e36781ae9183 0x92a277c0e909dd 0x8942a6424b8aae 0x101455d48fd87e2)))) (q (q (q (w 0x25b41058874880b 0xc2c072891e9243 0x9a40ff8848924b 0x5e43c341ff8446) (w 0x28409347878616 0x12d42e640a18252 0x232435a44af895e 0xa2c35144b581e6)) (q (w 0x1f8c0bd87068b9b 0x5e444449538e82 0x1fe4381873b1113 0xe3c44c882c8ff3) (w 0x255e50f88ac9133 0x1c8c374837118cd 0x1f924b1c7bd0ffe 0x349c39d49759a7e))) (q (q (w 0x5b40568b669313 0x1d0463386e8931b 0x1c4c3bd49b38f7a 0x1dee2b287ec8e27) (w 0x1d123f6c2230a8d 0x17e46c949b782ae 0x236c344889d0d26 0x6641d149dd8d16)) (q (w 0x27ce0d1870693df 0x27d622984cf15e5 0x27fe0b682970745 0x6a4504c2910745) (w 0x11f6074847c8353 0x32c0b44a0b891e 0x1ae250fc095110a 0x30fa4a2c147128a))))))))) (q (q (q (q (q (q (q (q (w 0x43e04a810f0f46 0x2212522c57f0551 0x29260ce8291163a 0x289a530c37718e9) (w 0x114c5794a91833a 0x141456688b09557 0x2aee21d844d115a 0x1636575858d1059)) (q (w 0x192448188db0682 0x133c42b813b0c26 0x2b2e0438422958f 0x2eba566c1d11739) (w 0xcac17f453b8a76 0x268a0f4c10303d2 0x146c11f432b8102 0xa74199839a847f))) (q (q (w 0x1cd40b886de8737 0x201a576cabf0e32 0x40c5db4807876e 0x6be07081ae95f3) (w 0x2db2444c1171111 0x68c1cd421f843e 0x8ce1da82328347 0xbe21cdc16f1951)) (q (w 0x5e449242f9834a 0x2c762d58628924b 0x2f3a4e0c44d1381 0x10ec3224b1f91ca) (w 0x279e0b689e68c8b 0x2e7a06cc36501b1 0x6d430f4b218762 0x187e0b9880e836b)))) (q (q (q (w 0x12ba407c0e111cd 0x10fc05344af896e 0x22fe00588be814f 0x30d222fc51508bd) (w 0x21421043898712 0x16c402b48e7887a 0x36618280d880af 0x562182c3b91641)) (q (w 0x205e0388275102e 0x2c86199832d0011 0x2ee2596c093197d 0x238416f4b4f81fa) (w 0x263e4c7873096cb 0x1c7a5b4c26f19dd 0x9242ff4b6b826a 0x23944e54247848e))) (q (q (w 0x13e438145ff86ee 0x211c35144f99af2 0x272e645826891cb 0x2db637d83190f5d) (w 0xbda2edcaf10bb5 0x263c3a24af1843a 0x8861108788931f 0x1e643df830d1001)) (q (w 0x1b541888bb096e7 0x1cc43a286f30e86 0x2b7a5bac73b0e82 0x7c41354b7d861a) (w 0x1c5c1b887b096ff 0xa3c2e64b819232 0x28a61b18a288b9b 0x2e0e1f78bc11151))))) (q (q (q (q (w 0x8fe2a2823f0a99 0x10f44738b5d19bd 0x2104279454593c2 0x22841a24841842a) (w 0x2d7622982b1098e 0x21243da82150f3e 0x1d5c013810d04da 0x287c4e8878107d6)) (q (w 0x43c3c58167025e 0x13fa3c0c09502d2 0x1e04014875700b2 0x5a40b38a1f021e) (w 0xefc0674781812a 0x33e210842307d6 0x1a1e424813f0d0d 0x1d0247dc8fb0689))) (q (q (w 0x3124e8c79701e6 0x12e448b4037806e 0x28c01f40c588d6 0x62437241bb8376) (w 0x11ae552871f0f6e 0x5b407e801b02d1 0x5b41718b668037 0x2a961478cda922f)) (q (w 0x175416582350bd1 0x7ee1c7838d03f6 0x1d1211ac22b0369 0x118a165c6f30632) (w 0x245c57b4463879e 0x245e65a84128bd3 0x2e76100885304cd 0x1cea5cfc5650e85)))) (q (q (q (w 0x2e745c24baf9af2 0xdcc1ba82910352 0x2ebc209833d049a 0x2e1248bc16d122e) (w 0xb8c1d0837306ea 0xad45f343758522 0x1cfc17c8bf0856b 0xdd60b6891706ea)) (q (w 0x27e248bcbcd0ab1 0x27e639a870f0826 0x2e763298d330ca9 0x1cd4379831913f1) (w 0x2afc672874293f3 0xe34296826f0aee 0x23fa1c5c5b70716 0x326c51d85779142))) (q (q (w 0xac44bd4abf86d6 0x114c36b86f292f7 0xe7c1b98bfa8daf 0xc4437981a70746) (w 0x1d143988301131e 0x14b42a7894e9763 0x22a24a7c5890b0e 0x13f44a78bb78526)) (q (w 0x1d143a087470992 0x2ee639f88b112be 0x275419d820f168d 0x1d045dc8bb70746) (w 0x1cc43a286f30622 0x1cd42098c149773 0x2ee45cf4bc38e1e 0x132437983111786)))))) (q (q (q (q (q (w 0x257c3a287410e8e 0x2ee6398873f1162 0x69c41b8bfb0741 0x2fec63c8b849787) (w 0x69c54e8bc306e6 0x121c0b688809787 0x2f0c39a8a89182a 0x2ee42b287431762)) (q (w 0x1324398897b0e66 0x1d143a0870f0e8e 0x2a2639f88b112be 0x84402a8af90251) (w 0x226c1378b470a82 0xef435f84731802 0x27e41c583050602 0xb7c3a1865b104a))) (q (q (w 0x15a42b286cd0d92 0x28c39a83711282 0x13243a2895f1512 0x1cfc38788b10e8e) (w 0x104455140558e82 0x1cfc4ad8471077a 0x12e42988a1c8717 0x104602a873f094a)) (q (w 0xb7a298c5ab00a9 0x16a401f49f998c2 0x1ccc55f8453143b 0x2a8e25288809513) (w 0x2afe64784111101 0x2e5c17b857d09f5 0x1d2463087ed122e 0x256c2b482df10a6)))) (q (q (q (w 0xe2c29880550e82 0x2afc27e8c8f0822 0x14c43988a89067a 0x22c43a384c900aa) (w 0x11fa02ac73f0e1e 0x46622989a50232 0x9bc48d85651a6d 0xe2e1c8838d0d62)) (q (w 0x246a208c56517d5 0x13ee49783611976 0x137c458877b14ad 0x4cc61144fd89c2) (w 0x1c8c3eb870714da 0x19fc53645318e82 0x1c943ec87090e9e 0x2fdc29885650e86))) (q (q (w 0x108c39c83eb078a 0x13240438be70652 0x13f421a83b51016 0x200427d86a08cff) (w 0x16ac2f2807911aa 0x540378799034e 0x5640ab8a4b0e12 0x1a1432d861b13da)) (q (w 0x358c05c8d290e9e 0x5b440587a3078e 0x1bac1da83d9115a 0x13f41e287d90cfe) (w 0x1a863b287cb0fde 0x16ac4008491019d 0xc2c1c5892e819f 0x33c27f87990446))))) (q (q (q (q (w 0x1bac0c18be911aa 0x105c20e83c707b2 0x13f433f87250e86 0x21d21c5c4c91016) (w 0x10ec22688b107b6 0x1a1432d838b0e93 0x1c1455e88b08717 0x88c3d6474f8e12)) (q (w 0x33c26283df026a 0x105c20e83c70716 0x13f439286a10e86 0xfac26487491016) (w 0x1a841928742819f 0x1d3c3a4838b8fe2 0x1d3a067c3eb019e 0xe2e3a483eb0716))) (q (q (w 0xd6c27d82231635 0x1314342865b071e 0x1d0446a81330822 0x1c8c383887d145a) (w 0xfac264838b0aca 0x358c20b867f1016 0x22b40b683c707e2 0x1d2427e83b507b2)) (q (w 0xc2c48384828717 0xe3c1c884fb0602 0x20a449743df9016 0x1314097813511ee) (w 0x10441ef8653113a 0x1c8c29881a111aa 0x5b46b1880b0aca 0x33c3ec43df822e)))) (q (q (q (w 0xf64456838b07be 0x10741da83c5078e 0x1d2427e867f07e2 0x1b1a067c4c907d6) (w 0x1f643a18d2908a6 0x25403683c50992 0x5b440580cf1012 0x13f41da83d9115a)) (q (w 0x1f5c5d587408717 0x5b41c585650e46 0xf640368095115a 0x13f440483b5078a) (w 0x1d2406784c91016 0xa941208af4819f 0x24844b68ab30342 0x2abc3a0438b8876))) (q (q (w 0x2c416f43c58e46 0x29c1c583c50ad2 0x22c44078abb02da 0x25b42aa83eb00da) (w 0x10ec4e98423089a 0x29e06784e10992 0x1c943a187791649 0x2acc26483c50aca)) (q (w 0x1b420f83eb1016 0x33c27e84350846 0x22bc4d040b1814e 0x10d455980b102da) (w 0x202c27e867f076a 0x22c2053c0cf014e 0x73c19986bf006e 0xde27084df039a))))))) (q (q (q (q (q (q (w 0x2c609582d90249 0x33e0998c9b0e2d 0x22c2095c7bb1161 0x29d40ab42d98e42) (w 0x25bc52d88fe8717 0x185431e86130c92 0x1d0c0b98724878b 0x120e0d38bf887bf)) (q (w 0x328227dc8071385 0x241451d42db85b6 0x11ba27ec45312ee 0x12cc35c446f865e) (w 0xedc12544ad895a 0xef43368cf88497 0x1c0c0c686fc876f 0x61438f44b38de2))) (q (q (w 0x1b45ea879e8a63 0x1904435881b05e2 0x15d42dd467f8c36 0x19fc34986bd09ea) (w 0x1bf43e0878b136a 0x1f0a350c56705be 0x16ec350842715ca 0x1a4c35e84f517a2)) (q (w 0x26d43e084970cfe 0x1e2c07284eb1112 0x15d43df467f8dfa 0x166429687c310ea) (w 0x125c35e864f0b76 0xf4c05e4575884e 0x47c178801700e6 0x190443581570242)))) (q (q (q (w 0xfec2ba861b0c0e 0x1ecc3dc84f509e2 0x13ac44484970eaa 0x96c178401781ca) (w 0x1a4c30d864110d6 0x39433f82df002e 0x26d43c587c10dfa 0x1ce5338342802f)) (q (w 0x32dc5bc80f714fd 0xa9205eca07199a 0xb7a08fc96d1242 0x8441f441218126) (w 0x114c2858aea87a7 0xfee2cc8b4a87d3 0x1cd224bc83f0689 0x30b41354017802e))) (q (q (w 0x108c21f88d48a17 0x15d605187570102 0x23542b4885d05bd 0x2042ba802b0f7a) (w 0x1fe22bac0a30eae 0x181e051816d1a5e 0x114c327c13b098d 0xb32350c3eb0cff)) (q (w 0x4ec39a86b98216 0x23da3a4c0a3025e 0x28c3ab810b0292 0xbfc1908d568e9f) (w 0x1bf4155810303d2 0x186c2fc8a99068a 0x7a610a80a30f76 0x1cd40f4868517e5))))) (q (q (q (q (w 0x1b7c1f587490e9e 0x2d5c049826b0f3e 0x1de6051875703d6 0x298c26484cf18ad) (w 0x355c1548a3d0f6e 0x23523dcc0a30f76 0x9ac3cf87b9051e 0x7ac5ab821d0126)) (q (w 0x1a143bc80a30eae 0x1b7c3a7873503d2 0x7ac1358b570f3e 0x1d2405187570126) (w 0x7a6051879f0eae 0x7a410ec0a30ee9 0x1d260498c6883d3 0x15d40f48757043a))) (q (q (w 0x1c8a0f4c0a30f6a 0x239210ec7ff06e2 0xf944404575918a 0x2e5a1f2c53d0a82) (w 0x87c18d80090a86 0x261e384371656 0x15023a7ccd505bd 0x256c05180090b56)) (q (w 0x14f2004c20f0a32 0x2610780090b56 0x14f428e8b2d1015 0x31ac3e9451d8b56) (w 0x11e229ec5150a1e 0x226c3914775891a 0x1ff43ff82750ef3 0x5b43dac5690dd2)))) (q (q (q (w 0xbfc637853b14ba 0xc6c01080230afa 0x28c21d811f0846 0x87c56b85ab0a32) (w 0x1c0f480090a3a 0x1d2416f895b000a 0x1ff407c87e28637 0x15a407cc7c90ec2)) (q (w 0x216c3a482df0b56 0xc6c002800703d2 0xc6e3a482df17c2 0x150410282110059) (w 0xc6c048810b187a 0x1ed2016c51d0b56 0x1ae40b6834d1306 0x1400381e91a5e))) (q (q (w 0x8163a482df12b6 0x144c18347183d 0x5b4546898c8637 0x82c102831b0f6a) (w 0xa42a083bd05fe 0xf1c012802b003e 0x87c16f8069005a 0x14742d5874915ae)) (q (w 0x1400381e90146 0x26004851912b6 0x28c0b68d2f16cd 0x1bac0388742804b) (w 0x1a63a4880a805b 0x3e62b480f90fad 0x16ac034843b004a 0x8165428722804b)))))) (q (q (q (q (q (w 0x15a437487fd0ffe 0x91415285ab1242 0x942c4858304de 0x1c0f480a305be) (w 0x1d240348009000a 0x2421f880a8013 0x1a60cf8d2e804b 0x167c1df87711ad9)) (q (w 0x1f72105c453134a 0x2fb45f0820b1196 0x7a461d80090c0e 0x3232105c005000e) (w 0x14410f85430542 0x11344e0801f1a72 0x28f403489a30846 0x3242034c0090102))) (q (q (w 0x9440580690416 0x3e2012c95b05be 0x28c2b487e3064e 0x9416f80091736) (w 0x28f4202824280d3 0x1421f8069034a 0x2401280310102 0x7ac63e40259016)) (q (w 0x262d58009004a 0x962068407146d 0x1d0c40885d70e11 0x3e6010896880d3) (w 0xe020d2c9271a09 0x1c82105c5df0bb6 0x9163dd873f02e6 0x7c2150c1cd137d)))) (q (q (q (w 0xa9600e820300ae 0x151a18dc5650e45 0x10bc281415f82be 0x42433143478a0a) (w 0x404631434d821a 0x10166cc87e2878f 0x30e2206c19f1999 0x29ac0b5442f8336)) (q (w 0x256c4e5444d821a 0x1476111898b0526 0x14ee2648a9f13c9 0x11322cfc78f10cd) (w 0xa0c44045d78122 0x47c12085e08507 0x2bd22edc55512da 0x2f0208fc11f08ca))) (q (q (w 0x2cf2232c22314c2 0x21222efc26b10ba 0xbc2303c0270042 0x18bc34e46b98622) (w 0x19410bc2170aa6 0x5442ea822f0082 0x10403283ec8aa7 0x5441a184c5045e)) (q (w 0x10630586491206 0x2802032c49108f9 0x69c1a3422f8446 0xfb639c8506868f) (w 0x27ba1f0c3e10b01 0x7ac02b447d8526 0x9ac60d84228923 0xf861f0896c8b03))))) (q (q (q (q (w 0x25722c0c5810b11 0x262c5e08023162e 0xfdc10b402391e2 0x28a42628231009a) (w 0x85e5708653113a 0x1192317c1a71b5d 0x9845ac469d8342 0x9864b6898310ea)) (q (w 0x27022bec57d1899 0x256c2aa82610b56 0x1ce6182864484c3 0x1ce439fca730e11) (w 0x1ce638289c3094a 0x1dac09a8a710989 0x2d323a4c36309b6 0x173c37e86cd0cb6))) (q (q (w 0x16642a7826f0526 0x13240b687ed0046 0xb7c4d6888112b6 0x1c1c39c85ad0ad2) (w 0x1bc23c7c70d0e16 0x1c3437c870b12f6 0x16a42d6878f0df6 0x1e3c05384448f1f)) (q (w 0x26b2222c7390e0a 0x1ce43c7844509be 0x181c16f44458e7e 0x19042fc8d0e8c0f) (w 0x1334471473f8562 0xe1c259478f8996 0x32d468b86f68f6b 0x1ec38447b99562)))) (q (q (q (w 0xa4454347d38ace 0x59c02c87d30dee 0x1bd63c286f500ee 0x35e437a8109144d) (w 0x1c0c3da86fd02da 0x24e434384228deb 0x1a7423281611692 0x5861bb849f1302)) (q (w 0x17fc5de829112b6 0x17fc1178293051a 0x88c640428d851a 0xddc146839d0146) (w 0xa3410d8acc851b 0x384405421b8146 0xa9c4eb421b8436 0x16ba146c0a30742))) (q (q (w 0x1e62153c0a30436 0x16ba232c70901d2 0x1aec278469d8146 0x3a462944e789ce) (w 0x212c41846bb8e06 0xe237bc7e508ca 0x121409483dd003e 0xf760728444803f)) (q (w 0xa0a3e9cb1f0b0d 0x10ec21047dd8876 0xf161e281568fe3 0x201e4ef81491989) (w 0xd02414c8730c7d 0x2b42157c365055e 0x35446a54365834e 0x31e2429c0f30276)))))))) (q (q (q (q (q (q (q (w 0xf745204867853e 0x12944bb803e87bb 0x230c0ad486b890e 0xee41dd84e890e7) (w 0x20021dcc54515f6 0x1fb42bf887d8aca 0x1ff41118a8712b6 0xf240498423000e)) (q (w 0x14226814a9113 0x52e4448093000e 0x20141f58c730989 0x256c226c9831782) (w 0x1b40ac86131206 0x19f422648898e8a 0x9bc3e0895b071e 0x222427f82690146))) (q (q (w 0x1c58d835b10fa 0x1bb2226c13f025e 0x5c438587e7056a 0x1fd40b6816f02ea) (w 0x1d14226867d8e4e 0x1852226c7fd027e 0x17160798a4b0b8a 0x11b421d853b0fcd)) (q (w 0x159448184c51002 0x1094211861307d6 0x1e6c4ce802b1496 0x198c004809316ae) (w 0x4bc3fa847713d6 0x16c3b9453b8ffa 0x52c29d87da80b7 0x28aa02dc05b0cc6)))) (q (q (q (w 0x108c3f3868f126a 0xac0cd865906f2 0x9b45bc838f1a8a 0x10541378241111a) (w 0x11340ab8a870e8a 0x26d43e0835b025e 0x56c3a2453b9b4e 0x29da43ec06d012a)) (q (w 0x203445c82f10a76 0x313c1c782d10ca6 0x9b44cd826f03b2 0x369c3e0835b04d2) (w 0xaac1ac42d18f36 0x9bc13381d905e6 0x1854226887b0c7a 0x24c43e86630e8a))) (q (q (w 0xb44036808d012a 0x369c3e0835b0f36 0x198c226842a85a3 0x26da215c08d0126) (w 0x203453b812f111a 0x7ac637838f0ca6 0x9a4136899b04de 0x369c3e082d10856)) (q (w 0x11b2168c7f506b6 0x1fd42b288011256 0xd3a215c2d10ffa 0x24c331844d0576) (w 0xd3e168842b011a 0xbca215c2d1093d 0xfac1a882ab1052 0xd3c3cd82d1084a))))) (q (q (q (q (w 0x2a1c13181d9025e 0x52c3ed802b089a 0xd3c13184ff0856 0x98e215844d150e) (w 0x98c5ab8b6104d9 0x3462131c42b089a 0x20ba168c267051e 0x1f6c38581291706)) (q (w 0x3243fa80f301ca 0x5dc091870a869f 0x18fc2fb887d02da 0x2cdc064834f05e6) (w 0x1d145cc83590556 0x76404386ed012a 0x11344ad87fd0406 0x33f44ce80930cc6))) (q (q (w 0x32616881e50f36 0xaec627824105ed 0x113458d835915d2 0x24c0e342038192) (w 0x313c120899b19a6 0x80c0648ae906aa 0x80c33e805a8577 0x114c260405b8576)) (q (w 0x1c2c5d487e709a2 0x109c0b6826301d2 0x1f6c4be879b07d6 0x7ac39384250846) (w 0x9b40a580270056 0x16c3a28415111a 0x80c06482bb025e 0xbe2064c22300b7)))) (q (q (q (w 0xb7a0a5caed048a 0x54c27c4203954a 0x98e243847a848b 0x1b42034c0690f7d) (w 0x1bca15dc6d502f2 0x63e15d818f02fa 0xd0215dc80d0e01 0x1eb2168c13b06c6)) (q (w 0x1dec1de434f90a2 0x8fe11f83ef14ae 0x5a420ac08508d5 0x23c424442b82da) (w 0x26640558a44889b 0x79c4c587ed1566 0x5a44ad844d0056 0x582015c08f021a))) (q (q (w 0xd444ad8a8b1a12 0x88c4c583970526 0x5a42d6802b033a 0xae5dd808f021a) (w 0x70414984591259 0x4fc0a08a87037e 0xa4c470408f8446 0x23c477895b125a)) (q (w 0x23da047c02b0446 0x50415b41618212 0xada0e0c13f0056 0xc34431402b8056) (w 0x7040b0802a83cf 0x7040548b308057 0x3114348402b8056 0x1404488448153)))))) (q (q (q (q (q (w 0x9bc2c586928113 0x13ca0e0c8b709e2 0xc0462e4397907e 0x11ee0d383dc889b) (w 0x27b229dc1930f69 0x273c242458b8d8a 0xcbc18f81ac8cfb 0x147c36d431f88de)) (q (w 0x1c540c38790865f 0x2fda362c7951162 0x5bc36d87310032 0x2c343c887150306) (w 0x301a362c6f90d8a 0x2c8c58c839f06fa 0x237c3c846d19b12 0x5b436886db0316))) (q (q (w 0x1e42380c6c50b96 0x6340c4832f865e 0x5c4197477b8f2a 0x1cc2197c79502ea) (w 0x1dec3c5832f0e02 0x1cc2362c7150d8a 0x1dec197878b0da2 0x33ca197c16d0e2a)) (q (w 0x61c39887910032 0x1be43ca871502de 0x64479432f865e 0x62c37c87310f22) (w 0x1b6c38a818302e2 0x2952197c6c5065e 0x6428446c58032 0x1cc40b886db0886)))) (q (q (q (w 0x142638a816d0d8a 0x2c2a362c3eb04c9 0x2ca368cb191572 0x2c8c6038067010a) (w 0x5d439886d1065a 0x61c37c818b0db6 0x5b438a85090f22 0x1e440c586db0866)) (q (w 0x1b42033c7150a12 0x2d92219c2971646 0x10fc3cc45098ace 0x32bc591823d0a12) (w 0x1b460b684330746 0x161c284c5090f31 0x32bc591823d0492 0x10cc368816d0746))) (q (q (w 0x1e440b684e28867 0x1c5421986f9030e 0x1e4435f88f28867 0x1b6c0c1818b0df2) (w 0x19c38a87950866 0x1e444d886da80cf 0x5bc0ba81710df2 0x1c543ca80670e62)) (q (w 0x19c19784e480cf 0xcbc0b683b88867 0xa1c20744e38866 0x164284440f980a) (w 0xcb4591840f1102 0x12e43978039122a 0x2f1407e816d0f2a 0x60c37c8ba9181a))))) (q (q (q (q (w 0x10cc66284e30db6 0x2c3c38a8067065e 0x10ca207c16d0866 0x3032272c16d161e) (w 0xcbc4ed8d430116 0x12e4207872f014a 0x60c37c879509ca 0x19c21984e30db6)) (q (w 0x1b6a033c16d0e2a 0x5b4219817119be 0x6403387310e2a 0x5cc2a2873080cf) (w 0x62436d816d065e 0x19c3c5818d0f22 0x6ba033c7950e2a 0x3532052c5850b8e))) (q (q (w 0x234a14dc46b0536 0x42207caf50482 0x24043bf40118312 0xa6a0c4c16d12c2) (w 0x6242b0840f01c2 0x1f4a0c4c1d3081e 0x35bc19d81a7160a 0x15840e581d10bc2)) (q (w 0xdfc488829901c2 0x2e843d541d185ca 0x15a45e982de8537 0x6ba14dc95b0536) (w 0x296052858715fe 0x15a416f828b0d82 0x1ff2207c56103a6 0xe3c186826f014a)))) (q (q (q (w 0x23fc32386530d62 0x29f439187bd06c2 0x6242b081d3081e 0x2d7a052c29b03a2) (w 0x20542db41898c32 0x4d439341d1861a 0x49c5088d428537 0x18d4300440f88e6)) (q (w 0x2fc228830b01b6 0x1ac41fc80430592 0x5440a78a3b098a 0x191c30686830ca6) (w 0x4d41b083410c9a 0xa4c1f040438562 0x23e04782a6817f 0x32164c37d1561))) (q (q (w 0x19821fcc32d0666 0x1c9a219c75f02ea 0x1bea25cc71707d2 0x121c25c816f09fa) (w 0x5b422387590efe 0x28c19783dd1342 0x104c153807d09f2 0x13e426488b102a6)) (q (w 0x5bc39044b982a6 0x2f2460444e38e0a 0x137c27084e30972 0x54c0b689a109f2) (w 0x138e0848b348973 0x1eda272c1930a61 0x12ce25984e5185e 0x2fdc5e483d90ee1))))))) (q (q (q (w 0x1bf409581830dbe 0x137c20987bb0e32 0x61439043d98966 0x13c0b341858e0a) (w 0x5b40428243015e 0x61467983e71792 0x22c43a984b30826 0x137c27083d9030a)) (q (w 0x47427e41858966 0x47609a80e9123a 0x32d46cd85670e25 0x90e0b6837d0592) (w 0x2c62164c1091521 0xa74056c0ad041a 0x59c02782431b0e 0x1e14164866100ee))) (q (q (w 0x8360c38d8902da 0x25bc14e83011631 0x19e412186411b0e 0x367c074871712ee) (w 0x61c106807d054e 0x2ebc6c480a3065e 0x8360c284b9014e 0x1f4153811d0f49)) (w 0x614051832f0992 0x476053820d0e3e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,117660295028871),(6,1026919682631073931),(7,1026919682631073939),(8,44131105699797613446176797),(11,74960485185573317100970048),(12,14564114486),(13,716156462586454049),(15,4381532852081048213366829793575056),(17,8892348559860342063279),(18,14832738439),(21,118210050777247),(22,8855148803294063091727),(25,6789163015433742393479),(26,7896102763995906252934),(27,76472860120860096462061721),(30,35727241860989546055230714535740555399),(31,14362787926),(32,8457992603826039293959897564266513),(33,3394493675977620848669),(37,3689727161645864124443),(40,8744693536427575722120),(42,1013431425616298014),(43,100614307520609),(45,1116995523670524024),(46,100067303481398),(47,1117024661265236065),(49,16616688715103144019930474951534026758),(50,12618117929805699014681),(51,12214255649),(52,708174245104801875699560218711),(57,37783211921946417352228890),(58,122406174417886809864421391),(60,1080966727188471920),(61,16174424203),(62,14362001441),(68,100067303481483),(71,1139516821147607199),(79,19647110820264355939172366),(80,65288783350142316842197135),(81,1581239),(82,139104395567159),(83,16980386013),(84,4612100394677042561053),(86,477898054135939990069863104652),(88,7969808679346279465096),(91,70428083376767420421308561),(93,2535548817783202240660741470543901),(94,8892118861434395500689),(95,9335137994164508524719),(96,1666400589724794962),(98,8892375604000712237256),(100,136351992635512),(103,102265184837659),(105,116010692018355),(106,132506990272657),(108,126034796605192810220724249),(112,139104932995265),(124,13959880839),(125,968367938397724810),(127,1116993323237687393),(135,100617059295383),(137,819687571398582299),(138,3039519),(140,1540278906014605337),(141,7159938205905474400056364501303325),(142,76472712515359767794032665),(143,76473708761167727529672848),(144,9597673518),(149,9335065932722649694272),(150,1139516820207960209),(162,12483543195),(163,125359426797777),(165,1013415479879082017),(175,1135039062660849834),(176,968370137823658131),(177,1085463728806281351),(191,36574175444400737622622240),(194,1139532214645751841),(196,792356586808465621361401528352),(199,711652313672458273),(200,1008911879848984609),(209,869298093518168209),(210,76168156266251830304301088),(212,1013416031379906705),(215,139104932995288),(217,14462706746241732370438),(218,30225064158939170161885194),(219,24830951459),(220,467997858884264306003884032134),(221,14362820694),(222,94018043199622),(223,98416089710726),(224,29079742750146929419105613692732178458),(226,14905419600110310195234),(227,95117554827398),(228,99515601338502),(232,36574286156377732552253472),(235,23757373539),(240,5608057922228349820951),(241,1468229559589068806),(243,37783396389389902958297117),(244,963870935370252352),(246,9298244486775166140585),(247,2398324453952576544793),(248,100066833784966),(253,64475265903537215234865257122017591328),(255,102816082632846),(257,1121528812326428718),(258,4612231010061755219985),(261,9335151500565276999860),(262,76472712236132739385139225),(267,20771459291815533951220174486046507034),(268,1342104577746755594),(269,139104932602043),(270,138545310736445),(271,132506319282349),(272,9150449853955188408377),(276,6862972516324592582815),(279,134702725243055),(281,1121528813467541680),(282,30225064172451068555624458),(283,1414190210337841178),(287,8855455085458026299560),(290,123155503128607),(291,596749970051835241733584781457),(293,1121528813668974797),(295,4611978784841914384415),(296,3288653839),(304,1139543210836025519),(305,1540350375411466262),(306,1558298802350678045),(312,122105197422654854925770786),(315,8855202854738076377137),(316,105563720261665),(318,123616834470152191827386402),(320,1085468127255675049),(321,1085491219214500000),(322,2271877479334687806636249575604240),(324,96218878451854),(326,614090802156015478950530842768),(333,136347495391259),(336,1080969475833340048),(338,91818415824993),(339,139102583791803),(342,106115422871725),(343,1414162722144362522),(346,8412728703745720000657),(347,788217355763269766),(349,10589273367651230875680),(350,102266796671155),(351,100067639189650),(352,56221839838157080735432850),(354,112443752373287389384835154),(357,9150296712868308394014),(358,87421510402183),(360,11585118263981107462175),(364,1139534415615557660),(365,139102986379445),(367,1425454),(368,9150593984536695742522),(369,869290946692645017),(378,8855270421928506237040),(379,819751900950118568),(380,125359426314385),(381,1085495068377850032),(382,9298167937122211668057),(386,136355616891085),(393,1269899),(397,925724),(399,5050874646784473400376240714793112),(401,554655172754491308109415579679),(402,1139536065151099033),(403,864777996719628321),(404,123708548259985),(405,132504641216647),(407,139100435169313),(412,190229135417370),(419,1026944424864129177),(422,9150553421901131235448),(423,1080969476168351805),(434,8892357587952868008089),(442,6899870500373311791134),(445,19647258430245742634549270),(452,284361177655804617240852458975203837999482091549876258),(453,3394570222326268510230),(458,87421510402193),(459,1418687215110324256),(460,131953476337832),(461,10551929455767118389273),(470,1017924578943811722),(471,14499591248083033849922),(475,9187564041576107311280),(476,9298172429179383177361),(481,56220880467810773134442538),(482,477898050077183346066248122390),(483,968380033428308121),(488,1085463728873414798),(489,128102769434758),(491,132506990485703),(494,1013393482733314071),(495,1080950779504238625),(496,1139543212178243760),(497,435805674616520401644369838214),(498,1117020815793389728),(500,4464526444836145258527),(502,8412728729037708722318),(508,8412584594056007590027),(509,13651153631024781942839),(511,1080950782188978209),(514,1008889886260535383),(516,15168282794),(518,1013406134097363089),(519,4482947376886669760739649415938182),(520,79172421034033),(521,105563720712225),(522,1008911880318738465),(533,1008911880318795809),(534,1139543209292456105),(535,1013410532143874201),(537,8264798946442770391071),(540,125358554357905),(546,123709487775768),(550,1085473624812920889),(555,1414224295265525810),(556,1139516821147631786),(559,104576400349151623639154698),(561,25942769225122153660669548427196984680334556897306),(562,8855256894083166822423),(563,8892123369431062618246),(565,123158188392481),(566,8892357563210836279438),(567,1121502422638174368),(573,8301904116411758010391),(574,8892199939422901493913),(576,896312544523829383),(577,1085491218744877209),(584,824254950284402785),(587,1589803107410591770),(588,2434136767347830231678982132613144),(590,842269348257284234),(591,103366643802266),(596,1121521666105114777),(598,1121521666642092246),(599,1139536065151574169),(600,1121502421899804825),(601,123158188458017),(602,26297162157928485549760526),(604,1139532211960422431),(605,80273610948655),(606,74961702814824861019668632),(608,29319845695903474919931930),(625,8265109706363072757856),(627,12987156408366782939168),(631,3579060207451390607385),(635,309521583406471136706843377689),(637,8892375604000980672727),(639,819751350858530950),(645,614091105974070521880817033358),(646,11806758476516061282336),(648,2454431560583041301546289728946210),(654,1135013221520236686),(655,1139536065151049873),(656,96768768483467),(658,37783211994006760236449824),(663,1139543210433405103),(666,13282160193960348811304),(669,1008889885924794401),(670,24832032869),(671,131957033337013),(672,136355079848104),(674,9298185957570451333265),(676,136355616514221),(680,19647258443769187041280026),(681,4237528169261099874800303179665015762296455185),(684,75264524538501884481355806),(685,105559962165281),(686,139104865493165),(687,1139547061341659341),(689,1135039062660710570),(693,222108865839150),(696,1026944424662982859),(698,1139531664017686696),(699,1562782060006268954),(701,102265789866119),(702,8892398124745010569386),(704,8892267492317867663502),(709,4464503896599559356441),(710,7708172341677331189921802071990303),(713,203417436479538),(717,13758505102),(719,9187505475537887125664),(721,6899906538516784431238),(722,16912228445),(723,1860037228605431839),(734,3615931166055465336863),(736,96768767647783),(738,3210048751038095417370),(742,8892357563211104788655),(747,118209983537287),(749,76473450412175103421169808),(751,72846045561347634715885710),(753,12214255663),(754,14351864145614343323654),(755,117661301325958),(756,8264929567876005888033),(757,14942159955973048975366),(758,11584893080700599877643),(759,1012665177679242374300435759121),(760,5608467799828595482657),(761,37783396411922744837865497),(762,3481903),(763,3514655),(764,3547451),(765,4612172457770182328380),(766,3481873),(767,9334921798841533825192),(769,596758433233301089616807788576),(771,102814471741486),(773,3416349),(774,3514653),(775,3547421),(776,3121439),(780,9150593972441799458873),(781,3547423),(782,14499591230488700059682),(783,19647221500728248306376718),(784,3318087),(785,128103306305670),(786,14942313105852063088706),(787,864795044787724460),(788,846779546498138282),(789,8265010643666361106462),(791,8412728721890614976665),(792,3383599),(793,8264857497636577525856),(794,213860112490506),(795,3350841),(796,1445687919737495574),(798,3449143),(800,3547447),(801,252569087859940504999859339296),(802,9150670553429560754391),(803,3383611),(804,3416379),(807,1558290556013469727),(808,80273610948710),(813,3547457),(814,564568667112772208396558647449),(815,3689727158897085054986),(816,80273610948636),(817,1116972981198831736),(818,15052993570294320398402),(819,16107618358),(820,3394534208924291514397),(822,132506453704913),(823,8892357570358467223712),(824,12215238710),(826,14363001037),(827,3514711),(830,8154433776309922652310),(831,1558293304792539167),(833,3514715),(835,60150959396328725181218954),(839,3514721),(840,1414199006430904349),(845,1819515829424324652),(846,16644751553),(847,9298028310144627409056),(848,1558357077339365407),(849,1026919683100868776),(850,1670904189352116284),(851,3416435),(852,3449203),(856,11806208973589243494429),(858,10551929453568162258958),(859,102816753819802),(860,11437526291493953937430),(861,846818694612989590738297348151),(863,1026944424662892697),(866,1558357078010454045),(867,3394570222326268510222),(871,1139543212178481356),(875,47758178229975592529747998),(876,963870386419859479),(881,76473745596118427521188028),(883,62870636662092568835793031),(890,8265109702514378547224),(891,594278925418180402737557725216),(904,26297162175942884059242525),(910,299616551934913580619228512281),(918,8892357570357997478059),(919,1013428676367556761),(924,1013429227599626264),(927,130872714015360478022664247),(932,596749967690192573756363505693),(933,121508115734677),(935,100617126207534),(937,83572547919905),(939,864771402066083904),(941,1139540460647653546),(943,1008886590141939808),(945,123617277192009961460531234),(947,209463139713050),(949,563009332015751197),(951,1135006073687965820),(952,114362498146449),(953,13557522607),(954,12618117935304398225478),(956,4612231010061755220000),(958,914318695957930123),(960,864787346461286464),(961,117570471175457090184601610),(962,968361891486376071),(963,2398324455051618361358),(967,14315123814493904764994),(977,14362730635),(986,1008889883777048600),(988,7121289977152964534296),(1002,123314123386405015691821122),(1006,132506252083360),(1014,129757540212911),(1016,132506252296334),(1020,1008911880251703329),(1027,8301904130162633588874),(1028,13557637262),(1029,1966254),(1030,3383583),(1031,1139547611097497804),(1032,1080966172666748955),(1033,1117015863091576921),(1035,19647258389713345988214801),(1036,9150666047626010296409),(1037,1288061931168718870),(1038,12987052816778589241376),(1039,13758750865),(1040,7379494858986439647366),(1041,1139543212044017839),(1042,3449209),(1043,3088705),(1045,1008908577555079195),(1046,1711436585662947388),(1047,1026940026482163865),(1048,3579082729849721454614),(1049,36574286124867380446691360),(1050,1933482),(1051,1013416031648391321),(1052,1062963874826166447),(1053,102261426741275),(1054,131953677172822),(1056,423404813281286939295042764826),(1057,1080943082252017745),(1059,139102986346675),(1060,102816082608270),(1061,131948912320605),(1062,11179118752074287013902),(1063,10551929455768729026591),(1064,1080969471201878075),(1065,3615953684053937610766),(1066,87971601784967),(1067,1288061931168718862),(1068,79169199546393),(1069,1008893187613794337),(1070,1085463728604979342),(1071,123708346867854),(1072,1013406134097330321),(1074,11437526296992653131814),(1075,1085491218207809689),(1076,3579064712150798041117),(1077,12618694466434170798102),(1078,9335137993064527020204),(1079,2629947),(1080,9187505493131415617696),(1081,16926990787607296603242510),(1082,139104396050640),(1083,132506990739681),(1084,139104396001482),(1085,19647258394216945615552526),(1087,37782916796570231252451357),(1088,132506252411040),(1089,968361891486441614),(1090,96218006151322),(1091,8892357587952868188364),(1093,118211057139847),(1095,1445708812874547232),(1096,1031448022679232632),(1097,1085473625417785504),(1098,9335137994166656237728),(1099,436893146400661518),(1100,37783211944467164335308832),(1102,3383643),(1103,3579082729849386254368),(1104,2842939),(1105,2580767),(1106,4612208481068501950493),(1107,102816283836462),(1108,1425511),(1109,7708187232019566117512123920121888),(1112,1139536065151606984),(1113,9298240007366338158752),(1114,1139531664957218976),(1116,3383607),(1117,37783396371375504717447200),(1118,1950094376806252576),(1119,842273196547981451),(1120,26599578080275080573018137),(1123,3449175),(1124,1292580927314640918),(1125,3383639),(1126,9335137993064728445102),(1127,10588822942266880737311),(1128,7896026205551691227270),(1130,16107700288),(1131,74961665804228828026634297),(1132,1396148323769171990),(1133,3416445),(1134,102815075917963),(1136,96768768688287),(1137,14315123807345938333762),(1139,123708615418001),(1140,35062058727490647163641870),(1141,842261101920067731),(1142,1139516821147631770),(1143,1139516821147566234),(1144,102816149790886),(1146,129755929600175),(1147,96217939001494),(1148,1085473625686343855),(1149,17833722122377505911652378),(1150,15168037003),(1151,1414163272303042586),(1153,3416411),(1156,118211460276366),(1157,190221686333466),(1158,1135030815182258288),(1159,1013422627845570719),(1160,1139543209829310624),(1161,121508115685522),(1164,138542827675707),(1165,102261427019837),(1166,27808503850348464511860761),(1167,19647110820264355939139598),(1168,139104395853993),(1169,1117025214578163880),(1170,2398324453952106733582),(1172,123155906691105),(1174,1135039062660833455),(1175,16107651130),(1176,129753781854347),(1177,441401147832811542),(1178,16913268829),(1179,138554572660875),(1181,623996740321928747607938826392),(1182,11806208971939372072977),(1183,3383667),(1184,1711436585998450748),(1185,1013430876934512799),(1186,8412728725189686313095),(1187,8855279415932480438384),(1188,37783211921949166198521888),(1189,27808503850348464511860758),(1190,1135011022429954220),(1191,596749969571990183645884940344),(1192,968380033428299918),(1193,1008893188150968353),(1194,869291496448450713),(1195,1139547610225057952),(1196,136905372827849),(1197,227),(1198,1085495067169652879),(1199,1135043456143368222),(1200,9187564041576979857568),(1201,76169410834020367063048214),(1202,16710942806),(1203,8053899350),(1205,1666400589724663858),(1206,139104395854000),(1207,1396148323836420118),(1208,37781330205429911982964758),(1209,1116976274834137143),(1210,8855446079355061403737),(1211,188022394642454),(1212,1414162722278686746),(1213,563016477834666013),(1214,87971601760391),(1215,14020088509751603503133),(1216,15167873163),(1217,139104396001450),(1218,203426093613106),(1219,96216797241383),(1220,1135030262003638302),(1223,9150449851754554531870),(1224,16710811702),(1225,1666385743700254775),(1226,9335079445721561792672),(1227,68916704763853643288092819),(1228,130303873360014),(1230,96218677321870),(1231,2804242887868810346502),(1232,86871620321313),(1233,132504641192071),(1234,188022394642502),(1235,96218878623886),(1236,16913399932),(1237,1013416029702013078),(1238,132506252443864),(1239,87420973473838),(1240,1026944424863801489),(1241,58034269161203918065491990),(1242,1116998272919207993),(1244,864759852227338299),(1245,824246703410593939),(1246,114362766712991),(1248,1117025214578426056),(1249,1026944424662982860),(1250,864795044787683505),(1251,11806461178467179749408),(1252,1121521666642092236),(1254,13872514559909296537625),(1255,14832787611),(1256,819742000445841431),(1258,106115020226720),(1260,720663361889640587),(1261,1135030815652741280),(1262,1589857538269470750),(1264,138553566240928),(1265,3394592767815082098710),(1266,1135043453593067613),(1267,68010010295535137878188065),(1268,1013412731167121555),(1272,1013430876196315281),(1273,869283248500162584),(1274,37782510923153066684571670),(1275,16926990841650492131688462),(1276,1017916882429394990),(1277,1085497268139204777),(1278,132505110650929),(1279,869295894763282465),(1280,134702725243050),(1281,11806461178465904492561),(1282,10551803340134145040406),(1284,869295894897623185),(1285,12618009843414642122777),(1286,3579082729849385910298),(1287,414378999440523286),(1289,14020363234277547540538),(1290,16980394189),(1291,4612208489316382900256),(1292,26296202859679909463449626),(1293,16926990841650492131721238),(1294,16711598166),(1295,96218006151315),(1296,37783396411922746716946464),(1297,869295894494970001),(1298,138554572759215),(1300,37782916774043986778521632),(1302,1139536065151377561),(1303,1589839395724034140),(1304,15975443353523779272733),(1305,824256599484973113),(1306,9335169526510940274862),(1308,65289890366482862352572564),(1309,1558296054108479517),(1311,1085491220019667089),(1313,1544764912113598486),(1315,117661704470728),(1316,869290946021433483),(1317,10551929453568162258970),(1318,792336940066679315466660741152),(1319,14021083914122044071965),(1320,117661704454219),(1321,1558296053571608607),(1322,1013428677173059743),(1324,819754099772031030),(1326,123709354016928),(1327,132506990280809),(1328,9334966838136812159134),(1330,58035339139943329654644769),(1332,118208171556999),(1333,12483518599),(1335,12618009843415447429145),(1340,842260551761551505),(1341,3394597274164025049110),(1342,6845587483),(1344,1558314196050108445),(1345,17833722122367609568706582),(1346,4612230989719649099793),(1351,4381495706021261461097490666356870),(1352,106113543618705),(1353,33853944717761840547381292),(1354,63140865388219903148654454255768895554),(1355,111838256409773803523727442),(1357,1013428124329910414),(1358,1085473625619144864),(1359,139104395952309),(1360,37782510891631169639940128),(1361,1121528813467656352),(1362,1121528812326477993),(1363,14020088505352482938909),(1364,132502896590993),(1365,3394592755167879487510),(1366,1116992771535577142),(1368,1085473625686147217),(1369,114362498277535),(1370,1139547061341618388),(1371,11806479223652350337056),(1372,1085473625417654417),(1373,139104395993248),(1376,37781330205425513064038426),(1377,14942159955973921529862),(1378,103916064104594),(1379,37782510801555876745568270),(1380,842273197286178962),(1381,114362498277521),(1383,3579064702804949336093),(1385,8892357587952868188320),(1386,1139543211977023648),(1387,16175087821),(1388,1139543210836107409),(1389,1139544862318362829),(1390,64383048328715367900954771),(1391,11806479192865622130720),(1392,11806479192865622065184),(1393,139102986395821),(1395,7084346957107501006992),(1396,102816485294234),(1397,1558296054108479519),(1398,105563720646689),(1399,227062774988882),(1400,819751900950143144),(1401,3394570237169742635030),(1403,1008893188151312417),(1405,123709823656081),(1406,87971601793169),(1408,139104597057709),(1409,123709823778905),(1411,869287647553724561),(1412,1139516820744831129),(1416,819708464468508697),(1417,11584825526706189361181),(1418,1049453075944235176),(1421,103366643761299),(1422,1121499673859096746),(1424,8412584594056007590023),(1425,869296444452053046),(1426,1288047087694618638),(1427,86871083065377),(1428,118211459817607),(1431,846779545021571226),(1433,19647258443765338347929626),(1435,98416425255046),(1436,1135030262003892257),(1437,1013428127618302105),(1439,1396148323836420134),(1440,11806208973588706598929),(1441,2213875032013177929754),(1442,968376734960574611),(1443,132506722246832),(1447,788217356300263559),(1448,102816149520430),(1449,562990639311306781),(1450,1711436585998581852),(1453,8892294524910680924294),(1454,3210066767637171748890),(1457,119311374540934),(1459,1008911880251637793),(1460,96218407903247),(1461,123151745245211),(1462,9150422813657874776121),(1463,529893348768565748528165683214),(1464,9298172441827256959180),(1465,9150666030035837517881),(1466,614090803299686581126128861214),(1467,837768498281513018),(1468,788217906391621767),(1469,8412526042313250930856),(1470,96718677800160054364004384),(1471,6715407572583236878470),(1472,138550947881021),(1473,124258572787815),(1474,810742502202261534),(1475,16107962464),(1476,1139547061005811892),(1477,864790096045736000),(1478,1121528811319795872),(1479,563016479378202653),(1480,8264704361502197080123),(1481,6936818045460759527558),(1482,96720965439677298989531168),(1483,102816753819818),(1484,101716571013289),(1485,87421443252359),(1486,176480005349405),(1487,131951999377438),(1489,139103388950701),(1490,842269349196808334),(1491,8264857502583775559738),(1494,1116976276981882908),(1495,1008893188150403102),(1497,123157785321530),(1498,139104396050608),(1499,132504104607847),(1503,55617118610871343442477204),(1504,124258371461295),(1506,16913244361),(1509,96768768532615),(1510,8892141388779454971934),(1512,1585335794821431328),(1513,132506319184045),(1517,86444690144583328991543327),(1518,1139547610761617589),(1521,139104597450940),(1522,19647258443769737266855965),(1523,123708615549073),(1526,1117015867252736089),(1528,123158188507169),(1529,190221350682650),(1534,9187347845151808798750),(1535,128104850071694),(1537,896308694488260742),(1540,8412728725739174199456),(1541,1288112510515544095),(1543,106114214731921),(1544,109413622153383),(1545,8892393618398818992328),(1547,1711436585998188573),(1548,1080987063387955233),(1550,1711436585126076476),(1551,1139547061341454524),(1554,132504104607790),(1555,16175112368),(1556,132506520657966),(1557,9298023807094487400602),(1561,102262970826813),(1563,1085495066498539680),(1566,132504641331335),(1571,8412526041763293757582),(1572,139104395731117),(1573,75264044855604722401665196),(1574,1049438780548047018),(1576,14362460299),(1577,12618581870388051640342),(1578,1288131750157082646),(1580,8412557569709464420510),(1581,86871821705354),(1583,103366643605651),(1584,1017916882429534366),(1585,869282149592932502),(1586,1085497267736412303),(1590,124806650757288),(1592,1135039055613829232),(1594,914334090999971998),(1595,6936818044912748847277),(1601,9150449852302700060736),(1603,1026919682631098536),(1607,16107421726),(1610,1008905284121591904),(1611,5387097863744826122273),(1612,83572548182049),(1613,10603683867),(1614,1013431425482104974),(1615,7932964730244871307328),(1617,157785757663258),(1618,810742502202146832),(1619,98967590600806),(1621,132506721845393),(1622,11437373169657520111647),(1623,869298093987979409),(1624,157785422118938),(1625,190230343376922),(1626,869298093920878737),(1630,1966108),(1632,10551749296938616569873),(1633,1288131750157082638),(1634,1013416029702013070),(1636,1080966172666945587),(1637,1711436585998581820),(1639,9187577554574280925337),(1640,12987070839973862440977),(1642,100617126535303),(1643,96768768655495),(1644,188022327369750),(1647,123709554950289),(1648,12550758446),(1649,16174915754),(1651,4888617825280942901733359482241056),(1652,96217938968603),(1654,1085491219751231641),(1658,70427898814747242390536340),(1659,1418650926796947470),(1663,1878069771875655740),(1664,1026944424864317652),(1665,1558298802887548957),(1666,16912449583),(1667,131956428562528),(1669,1085473625686343726),(1670,1425521),(1672,131951998918686),(1673,4612122915975593197590),(1674,136905372278929),(1676,16644964472),(1677,824255500577480846),(1678,3025599326898532638734),(1679,12482723887),(1680,1139541012886437984),(1681,16980418784),(1682,1134986277444886544),(1683,1134993974026280990),(1684,131948911779867),(1685,18136064199188913963876374),(1686,1414234190803034138),(1687,100616052662407),(1688,2213875024315052974102),(1690,842273747645841542),(1692,10604470407),(1693,129757540212909),(1694,79171347292193),(1695,8855401009271242760281),(1699,98967590600732),(1701,1666385744035799095),(1702,132506990280849),(1703,12885426223),(1706,869297544030838929),(1708,837722860897443871),(1710,10551803340134145040398),(1711,10551974491763392094230),(1712,86447494099215536036773902),(1713,131951194357894),(1715,138546787082267),(1716,869297544030847121),(1717,131956428505135),(1718,10603585566),(1723,7896044216647773003834),(1725,1135009369000501275),(1727,9150422813660022513722),(1729,74962293160178114161279128),(1733,9298122867041077305433),(1734,9298275989428407902297),(1736,8892393589807892381848),(1741,1080947480969617441),(1742,3247018802578203074582),(1743,963853889651286044),(1748,12281905238),(1749,1966127),(1750,124258371461259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152a121c4e31521 0xa4413442c99a42 0x1df40b380590592 0x83408e824300ee) (w 0x12e40538baf02da 0x17e46964059830a 0x28ec09a86850f72 0x1f415386fb08a6)) (q (w 0x5b402c86f10dea 0x29c051832f0992 0x60c38f4059830a 0x47664c86e50e06) (w 0x1e9202cc0a700b2 0x32520c2c2a716d6 0xe7c5808333065a 0x23fc2c9835b0b2e))) (q (q (w 0x1a1434085f90d52 0xac40c284531476 0x5b403e82a70f4a 0x28c19780590992) (w 0x157464a41858e3e 0x8361998337065a 0xdf464a874b177d 0x8341cf83a306fe)) (q (w 0x5b40c2810118c6 0x62c6a3418580b2 0x24c464b420d994a 0x5b43a5812301ee) (w 0x3dc0458c968593 0x8a41648c6302ce 0x83401982e30412 0xdfc1bb85d906fa)))) (q (q (q (w 0x1640b6839f0746 0xce2358929030a 0x8a638b818b0db9 0xcdc196855d0419) (w 0x24a40c280330666 0x522019c05908d6 0x61644288fd143e 0x337a019c0a70065)) (q (w 0xfa403e82c9894e 0x74c44885ff16ee 0x132401b851f03aa 0x4ac051832f02da) (w 0x16419482d902e6 0xcc02c832900aa 0x1662298a7a806f 0x311a095c55b0fc5))) (q (q (w 0x1a941fd42d997fe 0x1eb44348724865f 0x25dc1588a4286ff 0x340a1ecc4870032) (w 0x1e641a783e78aee 0x1aea1f4c7ad0e4a 0x12e633b868f09e2 0x1f9a26fc45314dd)) (q (w 0xb3c1ce44e393ca 0x2e044dc87c289cb 0x13f626d890a89f3 0xed428b8877047d) (w 0x73c28d85190776 0x15a4614450983aa 0xeec1da8517047e 0x7540e781d3194e))))) (q (q (q (q (w 0x152e2848d228a63 0x9bc3f68aa10f51 0x160c61382df084e 0xed428b823f0ad2) (w 0x1f8428d85190776 0x329c2a5876f0a12 0x152e0ea81cf03a6 0x152e2a585310f75)) (q (w 0x160c0ca843f1949 0x754298823f1716 0x74c0e783b50a2e 0x1f8428d85190776) (w 0xb7a0cac54b0a12 0x12340bf41cf8fda 0x65428f41d3861a 0x2bb431789a083ab))) (q (q (w 0x15a44d7423f832a 0xeee09d8cb0876b 0x14262b483f10ca1 0x1efa1ddc3bb1035) (w 0xbf440245178302 0x13e45c0879e85fb 0x1b9469284f289f3 0x141c23481468a33)) (q (w 0x11a60ca81a7068e 0x224a28dc10f05bd 0x6541de451f8666 0x14c60ca88b0877b) (w 0x265a2a5c195105d 0x6540a3455b832a 0x15760ca89c2828f 0x1afa2b0c1951391)))) (q (q (q (w 0x6540074577832a 0x360ca800c801f 0x1b3a2c2c1951825 0x6545694593832a) (w 0x12a60ca84a88b8f 0x28b22ffc1950d45 0x6543364681832a 0x1a8e0ca8b7a8cdb)) (q (w 0x321a352c1951361 0x65432246bb832a 0x15c60ca85708c8b 0x265235fc1950e59) (w 0x65423646c1832a 0x1b3e0ca8c4688db 0x312a368c19518b1 0x65444a4701832a))) (q (q (w 0x19760ca865c8e0b 0xbe2389c1951811 0x65419242f9832a 0x19be0ca866e864b) (w 0x10e2371c1950dc5 0x6544074439832a 0x1cb60ca89568e43 0x12ba3a5c1951289)) (q (w 0x65459044af832a 0xede0ca83b68eb3 0x1512062c1950189 0x6542564545832a) (w 0x13ee0ca84fa895b 0xad22e6c1950b99 0x65412542b5832a 0xfb60ca83ec8497)))))) (q (q (q (q (q (w 0x142a3bdc1951a01 0x6541a3450b832a 0x167e0ca859e868f 0xd923bfc19512c1) (w 0x6544384365832a 0xf860ca83e08f2b 0x2fa317c1950c5d 0x65444340bf832a)) (q (w 0xfe60ca83f88f53 0x1ae20cac19505b1 0x2ff41cf42d981d2 0xab60d682ad0c56) (w 0x18ac47c821b1449 0x2ff210dc733066e 0xa441ce831f18ee 0x86c156862b0146))) (q (q (w 0xdd442d421b8e66 0x28045cb85c8855b 0xea41d580c0863f 0x278c26d871a8183) (w 0xea41d383a501e6 0x23fc1b0871a8d73 0x3cc39b88f7025e 0x17e433b8cd901c6)) (q (w 0xac42ca86ad0d56 0x34723dcc3a90756 0xa5414147bb80da 0x1f6e49f80c08fa7) (w 0x271c137835b07c1 0x264a3f0c30d0722 0x193a3fac3a90756 0x1eca327c3a9074e)))) (q (q (q (w 0x162413782930722 0x13d42dd84270a5a 0x232c32d86890d66 0xe9424684790cf2) (w 0x33a439b44f58752 0x25bc071864f098e 0x1ab435586410d06 0x193e1d483a70fea)) (q (w 0x2545598c111091 0x194c3ed87cc8d5b 0x5f43e28b950b52 0x1ab439b417d8d72) (w 0xa3c41187cf02fa 0xa5437082930f66 0x256c3f6857d0b12 0xb9432787a10446))) (q (q (w 0x1fb42bf802282fb 0x193c3d0402392b6 0x5f6172817d0046 0x5f4327c5690eed) (w 0x15a43e4417d8f92 0x313401185888d5b 0x18a2011c22305ca 0x12a4172831f070a)) (q (w 0x1fb218fc22319c6 0x1ae6111857d12b6 0x1bfc35c8721063d 0x1ecc186830b0f9a) (w 0x338c011828b0526 0xb9435687770446 0x1ee43e2402382fa 0x8c3d0831f8b52))))) (q (q (q (q (w 0x14dc2d48a468d73 0x161c2c482f70a86 0x1eca29bcaa50526 0x14de17285370d72) (w 0x1ae610a8b530e35 0x25b42c48c4d0f9e 0x1f3418687b30526 0x5f417283a70a6e)) (q (w 0x1f3a29bc0230f42 0x248c1be854f10fe 0x2ffa370c2930d46 0x1b840f68bb50f76) (w 0x11f40b687370e36 0x1ecc14988f90746 0xe9c3e68549061a 0x1e840be83010752))) (q (q (w 0x10ec3e384270046 0x137442082f68dc3 0x1cdc38d81ed0262 0x23e423e816d06b6) (w 0x1f3c3d082930962 0x12c418f87b28963 0x10ec3e386e10e42 0xc041728537084e)) (q (w 0xc7e01187a102fa 0x7b41d386b905ed 0x1c8414987cf0f42 0xc4418587cd0f66) (w 0xc04172831f0dfe 0x161a011c02302fa 0x10c42ab83ef1072 0x8e3e4864f0046)))) (q (q (q (w 0x5f61d483a50ee9 0x8c3e585650f91 0x23dc09784c68047 0x12c618c86fe863f) (w 0x14de01185ad0f19 0xc8617f83210bbd 0xc8424885ab0f99 0x5a42b287cb0f8e)) (q (w 0x15a43bb810f012a 0x346a190c0230f1a 0x254190846d051e 0x15942b487cb0eee) (w 0xa3e3e480230f1a 0x15a43bb810f063d 0x165435586830f92 0xeac1d3828f0556))) (q (q (w 0x43e011878d0752 0x1f32147c3611625 0x16b42d587c502fa 0x5f63e380230f1a) (w 0x1f342488a3309e9 0xaac2d685ab0f8a 0x5f433986a70b2a 0x1cdc0c083a90756)) (q (w 0x1f1c05187b3021e 0x15a43bb85650f96 0x5f6011878d0f92 0x15c27a81030961) (w 0x16b42d587c50f9a 0x1ecc08787370302 0x1f1c011878d0146 0x15a43bb85650f96))))))) (q (q (q (q (q (q (w 0x56a087c17d0f92 0x196c30d839116d2 0xc7e356877682fb 0xc7c01182610f19) (w 0x1f242b287cb0876 0xdc438d431f821e 0x121c4d684c90ba6 0x24fc33b86c308f2)) (q (w 0x1f3c2cc80c10d56 0x1f2c29b87c5063e 0x1ecc1d483a50aca 0x43c011878d0146) (w 0x1e342d587c90f9a 0xe3c3cf40238046 0x20343248653067e 0x1e43d640c18c26))) (q (q (w 0x2ed45ff8922821f 0x21240ff81f0863f 0x2e9457486ce8643 0x2b72111c22303fe) (w 0x10fc594437188aa 0x72e0e58af0874b 0x1bf436f81770e69 0x28bc5e84177831e)) (q (w 0x27c42ae418f899e 0x23e0478a24874f 0x1c8a1d4c4050fad 0x1fac3b087410176) (w 0x2ee01187e30ffe 0x292c036812f0445 0x17ac34d43ab8d6a 0x541fb80470472)))) (q (q (q (w 0x13140a885d50186 0x182c46d81571502 0x194c32a880d113a 0x14d2061c02309b6) (w 0x5e44b8446d8d32 0xa3a23cc30b01ca 0x1ac2258cd5f1146 0x23dc40544f58c72)) (q (w 0x202a29bc0f70a6b 0x193e0cd8639943e 0x1c2d5805f0fca 0x200c19287e48d33) (w 0xc9639284db1096 0x1baa34dc4530151 0x30640c587bf1522 0x202a356c7e50e4a))) (q (q (w 0x1eb2358c951012a 0x1efc3cc87250086 0xc9400389470d62 0x14dc07b864f0d5a) (w 0xfa2021c6990fb2 0x85413b432588a6 0x251c097832484ef 0x193c3f28043000e)) (q (w 0x18e2021c5370d32 0x13c2021c0430332 0x202a192c84b1b36 0x218440543e9881a) (w 0xe52065c3e90196 0x20c41bf80e3027e 0x1f944ba884b1b36 0x1f6422980430196))))) (q (q (q (q (w 0x28c0d889ba8197 0x25d41bf86f7027e 0x60c3ec84530fca 0x1c9402187090dd6) (w 0xfa603c880a872b 0x13d2206c1070a69 0x98c28145358616 0x247431f84c90cee)) (q (w 0x250a131c45312de 0x1a0c43584c30992 0xd6c47f864d0cee 0xc04188839f1002) (w 0x14d43df81a104c6 0x1e643758183026a 0x1274405426388a6 0x103423282630f5a))) (q (q (w 0x1f6402187090016 0x103606583950e4a 0x98e17280e904c5 0x17e41c782770685) (w 0x2542f342778cb6 0x1a1426383eb1016 0x28c3df834f04ee 0x251c3d682630f32)) (q (w 0x60c1ca840d025e 0x114c39280cb0dd6 0x10c38480070fb2 0x2f92131c5ad0197) (w 0x1efc392834f0616 0x9de3d6816d0342 0xe56267888f15bd 0x2064326868f0649)))) (q (q (q (w 0x13fc10a85a9068a 0x1c9409a87e5012a 0x16a440041359016 0x4d2206c97b064b) (w 0x1c19e82b104ee 0x1e6406580430e12 0xac405404384c6 0x10c31c40cb8196)) (q (w 0x202a021c0cb0f5a 0x88c16f40cb8642 0x9de1d582de84c7 0x12763d688111505) (w 0x1efa29ac5290ad5 0x1eb42d982a70a1a 0x14d442982c50b1e 0x10940368097049a))) (q (q (w 0x140431286af087a 0xfac24383bf079a 0x200c26484d509b2 0x242c5f9897708fe) (w 0x1c23b845309fa 0x240c39287ef0016 0x185446386130d4e 0x34a40ab880d0ca6)) (q (w 0xb1601180430e86 0xd141b3804d0369 0xac415788ff061e 0x1c943f787ad093a) (w 0x34a40ab86130c92 0xfac2d488010ee6 0x55c3098903098e 0x1f6402187431a52)))))) (q (q (q (q (q (w 0x6aa1b3c24d058a 0x10741bb86c10ab6 0x2f046308b83010e 0xb9402180070196) (w 0x1a0438440cb8ff6 0x32c24e831116e6 0x10c3a182e512b6 0xd9c22782c50fb2)) (q (w 0xb143ec83250b62 0xfac2a788f48197 0x173c638832486cf 0x293c26287ad06ce) (w 0x1c94065880309b6 0x184c46d89030c92 0x10c3a18d2902ae 0x32e40582c50fb2))) (q (q (w 0x121c25380590fb1 0x75440184db19be 0x5b41ff81710dd6 0x1d0c69487250196) (w 0x5141b840cb8086 0x106c2d08321057a 0x115406f848508ea 0x1c25385010ef6)) (q (w 0x38c172880b014e 0x32c07987d907ba 0x1eb20a2c0430e86 0x1f64401840d125a) (w 0x202c0a2895b01e6 0x10c3a180cb0e4a 0x32c2d687988197 0x31c42d58800828b)))) (q (q (q (w 0x5143ec8453114a 0x1efc3a187251006 0x10c06587990146 0x26e04d8150828b) (w 0x1e4087834f1682 0x754375802d05be 0x39c32d860f0e12 0x242c1c586c70d0a)) (q (w 0x1efc1ef87250e86 0x23a2016c4530146 0x9ac2cb82ab00da 0x794104820b05fe) (w 0x37c0948039039a 0x14043bd82f5086a 0xb7c4ad84af1746 0x1c94003834f102e))) (q (q (w 0x132405187bf07be 0x34a40658799005a 0x1c240ea86eb01c6 0x514021874301ce) (w 0xe6065879907d2 0x2d04501804d0469 0x126c1a78d31055e 0x45c1268079021e)) (q (w 0x109437581ab012e 0x140c1d7843d0cf6 0x121c1df83cd0a02 0x2fcc4bb847f07d6) (w 0x192448188c70ca6 0x55c3098615101a 0x132426a84d90072 0x2c0038453005a))))) (q (q (q (q (w 0x34a439284eb0fde 0x28c3df83df0e86 0x51402180cb0f32 0x1384282400b8046) (w 0x2c41e402d8e26 0x17aa005c0cb0f32 0x8c31240398046 0x32e01188e280f3)) (q (w 0x179206fc0230cc9 0x8c00140e78046 0x43e0118ac28007 0x18a0a2c0230c85) (w 0x8c28840638046 0x8d60118a928417 0x1e0a03ac02300e9 0x8c1c442af8046))) (q (q (w 0xb160118a94857b 0x1f5217ac0230931 0x8c23143258046 0x8e011878e86cf) (w 0x2eba067c153019d 0x13ac29d4389848a 0x9e65328278875f 0xbda1efc5a90959)) (q (w 0x1a1c11143e98b56 0xee60d083b88447 0x24ea191c2450645 0x11dc25c440d8146) (w 0x2bb415a841288ab 0x292a15ac16d17e2 0x32a231c0f31192 0xfb428240cb81ce)))) (q (q (q (w 0x217224cc90d08eb 0x81c367407f80fe 0x1a2103c26b0582 0x13e406083c30aca) (w 0x9b410a82f90826 0x81c150886104de 0x9ac0518007134e 0x16b40dd82ff0556)) (q (w 0x1a60f580931092 0xbfc03480a70ae9 0x1c4d38207039a 0x1a60f580931092) (w 0x2cca060c0a705b5 0x29745c08c9b02da 0x10f43a581e9125e 0x218403485ad0182))) (q (q (w 0x9b410a80a30542 0x269c103826b04de 0x7ac0498849000a 0x150c4e04069800e) (w 0x9b421d87f11346 0x7ac04980690b56 0x5f435e89cc80d3 0x1ec42d58b6d0f5e)) (q (w 0x6ec0f587330df6 0x1d144e687468183 0x16ac0dd8c0b0de6 0x194c32b880d104a) (w 0x9ac13780c10722 0x38c08581110206 0x7ac049884900d2 0x8541b18d3082fb)))))))) (q (q (q (q (q (q (q (w 0xc6440242c181c6 0x16ac16582c10e1a 0x40c13680c102fa 0x1a4071810b0222) (w 0x7a40f580931092 0x1a40888007000a 0x1442f8176800b 0x40c014810b0146)) (q (w 0x1782002c09300d2 0x10ec2a182a1138a 0x29c211842510be 0x9ac13680a3000a) (w 0x24c42480690052 0x1241a0400583d6 0x1140da4069867e 0x40e1c3834e8183))) (q (q (w 0x17dc52585a90375 0x1eb408188ff0c9a 0xe1c1728b731022 0x23fc3238653071a) (w 0x40e08188110f5a 0x4461b482370ba9 0x27542c4820f0675 0x27520bec2930746)) (q (w 0x45c64c41e982da 0x2a4401382b683d7 0x5b438c8a1f1492 0x9e0f58193030e) (w 0x20c13582910f01 0x64c0138c9902da 0x15640be4027822e 0x15943a1843f13aa)))) (q (q (q (w 0x2bdc051829112a6 0x13ac0b680270ff2 0x254a013c17b022e 0x20e16f8569022e) (w 0x166c059824700d5 0x10fc1518ab100f6 0x45c0b68d9b010a 0x9c04182df0ace)) (q (w 0x13ac08b84b309d6 0x1bba013c1171932 0x244436986ed12f6 0xcfc12b82de80d7) (w 0x19042fc873f167e 0x16642db86bd0107 0x62c39387290562 0x14b4114835b00d6))) (q (q (w 0xa6461b8a9d0742 0xcb419b820d1222 0x147c05180670602 0x1ba2035c16d1932) (w 0x15a40bdc7230316 0x3264035847d05be 0xc4c64b406b964e 0xb7c42a8a1f110a)) (q (w 0x32640b686eb0ace 0x32f20bec06b164e 0x1ae035817d0316 0x1d0a0bec4eb08d6) (w 0x33dc1a241878a2e 0xd0c450890a8317 0x836664879883d7 0x286a107c5230b21))))) (q (q (q (q (w 0xd12114c31101ca 0x2cca123c865130e 0xac4114426d86b6 0x23fc43789c68543) (w 0x21942e083448583 0x23ea165c63f0c9a 0x12540654313842a 0x13cc1f9804708a2)) (q (w 0x5645298d0309e2 0x13442fb86830d1e 0xc040ec82ec8677 0xd6c10a839d04ce) (w 0x18fc32688ff068a 0x1c7437d42ed8562 0x1ec21a0c7af1afe 0xda626484cf153e))) (q (q (w 0xb7a1e1cd590e65 0x1bd464c447d9412 0x1c0a013c02709d6 0x27643af449b888a) (w 0x1e1419e8b45174e 0x12b61488520893b 0xf8a257c2a31ad5 0x12b416f84af015a)) (q (w 0x1e1403b8167009e 0x126c38f81830dca 0x1b94121816d004e 0x9c24d871f0306) (w 0x13c0428806809f 0x6f422c854480ef 0x17fa056c785168a 0x32bc1cf829d059e)))) (q (q (q (w 0x355457e80ad0692 0x1de027816d00ee 0x5b403b877d11cd 0x60c3744077809e) (w 0xf92056c5690e46 0x128c25280c5053e 0x10ec44085c70506 0x9c056849a8487)) (q (w 0x24dc15b407780ee 0x90c36085d7143e 0xac027816d14aa 0x1572056c07705be) (w 0x13c0b680ad121e 0x337a027c07705be 0x1de148840d094a 0x5bc6a3820111e1))) (q (q (w 0x126c03b83751ad2 0xb5c148804f004e 0x9e0d4816d196a 0x111c2ae85310a05) (w 0x5b4013802d0886 0x13c1c4804f1342 0xb61d38502804f 0xbea013c0271a19)) (q (w 0xa8c2258713016e 0xe24016802707fe 0x13c4d0804f02da 0x22cc69d865c804f) (w 0x141c28180370e5e 0x25ec36e895b02da 0x32f40b886ed0dde 0xdc5e280550b52)))))) (q (q (q (q (q (w 0x19c01384a70a06 0x5b4121816d0146 0xb60b680270592 0xde0b68b07004d) (w 0x1d645c2800f0865 0xe841cf829707f2 0x3252027c1a302da 0x1de6a38b8502ea)) (q (w 0x159c16f80870511 0xb40278026815b 0x250404186cc809f 0x2ce41e184dd0562) (w 0x1dc3a2812d1ad2 0xc0419983370726 0x9c051806702da 0xb439d804f06b6))) (q (q (w 0x2de4ff80838e1e 0x2dc0b68a231709 0xdc03b40838106 0xa5c6a64037805a) (w 0x13e02780370492 0x13c04181751979 0x20c05687e48107 0xde0168037009e)) (q (w 0x9c01b832d1571 0x1d0c0ba8724809f 0xde0f480368107 0x13c2b380830fc9) (w 0xdc14882df005a 0xb7a016c02d1252 0xccc5df40378976 0x13e063800f12aa)))) (q (q (q (w 0x220c0298855006d 0xf1c080804f078e 0xb45848033116a 0x220c04a816d004e) (w 0x2140b68027005a 0x9c016816d1106 0x12ac00d88208067 0xe7c16e81270246)) (q (w 0x4040b6888313aa 0x9c19681cd005a 0xb7c015869e8037 0x90402786510ad2) (w 0x14c080839f0746 0x194201bc3c71106 0xa1c405404f876a 0x202a041c3a10532))) (q (q (w 0x92411e82671246 0x13c00780830726 0xf1c441805303e2 0x6c01b83370666) (w 0x5b4051802d0066 0x4044be400f804e 0x5b4013802d001e 0x4340b6897c801f)) (q (w 0x1b7c0c187188037 0xc9c3f140278ea6 0x6c0078aec805b 0xcc01884128067) (w 0x104a018c01b001e 0x140a019c01b001e 0x129c05881251226 0x1c0b68033020a))))) (q (q (q (q (w 0x3c00d8bf10062 0xc60078bf08037 0x5b40b4800f0829 0xce00784b30202) (w 0x2bc05982090075 0xee0138444806f 0x3c25380270e71 0xee007803a809f)) (q (w 0x20e0b6804f0a0d 0x524068841b0909 0x40454d816500a6 0x5b4041804f0076) (w 0x5b4164403b8066 0x14e0b68506809f 0x128c2ae840b006d 0x239c283801b02da))) (q (q (w 0x10f4027816d010a 0x61a019c03b0066 0x3c01bc02d0aca 0x2d9c21f802d1a0e) (w 0x2bb201dc033001e 0xcc007803b087a 0x5dc59d8b668077 0x14a041c00f02da)) (q (w 0x2aa416f40538076 0x2be04382de815b 0xcc007805317e1 0x3c454802c80a7) (w 0x207c0198053094e 0x20c25584a1077a 0x104c01980530076 0x2cea019c033001e)))) (q (q (q (w 0xa5416f403b82da 0x3c08b841280a7 0x20c01d84448107 0x2bb4018843d0062) (w 0x13c0084031801e 0x23743ab89e70cc2 0xc45a2801b001e 0x592008c16d0066)) (q (w 0x11ac080849d04f2 0x6c007816d0966 0x3e00880330062 0xb7a008c5530685) (w 0x66442a401b943e 0xce05389ac8063 0xb7a01dc49f05bd 0xaec1d5404f8516))) (q (q (w 0x7fc16f408385be 0x213c08a83fa8163 0x118c29485bc8167 0x5e00b87b6816f) (w 0x31241f0837d14b1 0x416286873281a3 0x114c2cc8a970289 0x1a2449f88cb099e)) (q (w 0x143416f411597a2 0x49668987b08247 0x1e92093c28b0395 0xa1c0e5412d824a) (w 0x3cc6ce416f8146 0x60e07988d882eb 0x45450b83630ea9 0x1d1a0c3c48d0b32))))))) (q (q (q (q (q (q (w 0xb0438a41a3822a 0x4120d4c363171e 0x2ecc1c5410596fa 0x49c49741e9819e) (w 0x7fe46786b4824f 0x1e6c402836311fd 0xd8c16042098f82 0x9065c78718847b)) (q (w 0x1e74158830d1431 0x6a6229813b0352 0x6a43c580b30f85 0x209c2da40b38376) (w 0x160c137852d15c2 0x16d20d4c5990b0e 0x196c4128ae113fa 0x153c2e886cd0d92))) (q (q (w 0x6a62cc83630352 0xb7a01cc0390c59 0xb6c17f42678a16 0x114c1b4889e850f) (w 0x58c0dd82e10d9e 0x2f4c02b85ad0126 0x256c43c83eb146a 0x13120b1c7a50f5e)) (q (w 0x2274145c0cf1766 0x58c3c487e10ca6 0x256c43c83eb0f5e 0x9bc12f8a4c852f) (w 0x38c1a2850b0556 0xeec32d85f900da 0x19fc22986851a3a 0x16b40dd82150276)))) (q (q (q (w 0xfac2aa8a351306 0x19a212fc95b10f2 0x1c5414cc4d106c2 0xfac4c182150f22) (w 0xa7612f895b10f2 0x62415dc2990e4d 0xd1432386530fc2 0x105c4e04189819e)) (q (w 0x113c55a84850766 0x294c26380e30992 0x19342fb868302ae 0x4ec5ae83450376) (w 0x164c1f58983042a 0x256c43c8ad70aaa 0xac40c442cf8562 0xfac14b825f053a))) (q (q (w 0x256c4c18879042a 0x17dc13782ca8313 0x30212fc857013e 0x191c432834503ba) (w 0x62449741dd9172 0x81c4238286852f 0x367450680e30992 0x24c0dd848d08a6)) (q (w 0x15c24885ad000e 0xc3412f40078276 0x81e15880938276 0x9bc128831304d1) (w 0x1b40ee86530722 0x9343f787fb040e 0xb041af835d1016 0x81e158813b061a))))) (q (q (q (q (w 0x91e45c8647048d 0x9f427984cd01bd 0x194c34483910af2 0x1254049806d048e) (w 0x5fc3f587610926 0xb041ae82070aca 0x1c33382b1061a 0x256c09d880b1746)) (q (w 0x62414b8d19170e 0x6262d681ba81bf 0x9bc134821503d6 0xb42103c36315c2) (w 0x191c44e88db0b1a 0x97e1b186530caa 0x11c1e783f308bd 0x294c5e884f3105a))) (q (q (w 0x191c341868f0d86 0x97c10382090c9a 0x279409d8ac700da 0xb7c3d7880506c6) (w 0x452103c7fd0ad2 0x4563a881bb05c2 0x1a344128a5f0b6d 0x173c162854f09e6)) (q (w 0x20cc24a84930ada 0x10a4142427d899e 0x13cc2db85330416 0x1b2c364868f104a) (w 0x15a42b6826f04fa 0x9f626788330926 0x236c34782c509e5 0x9f41c886550cb2)))) (q (q (q (w 0xdb41b78493092a 0x16b411089491066 0x1e9c2b684cf022a 0x9f63d585990ea2) (w 0xa1606f82070f62 0xbf41378acf0e51 0xa1e02b85ad19aa 0x18f4049825110c9)) (q (w 0x153410a89790c96 0x7d406040938562 0x17e442b886512f2 0xd74158861b0c82) (w 0x24a060c2c106be 0x3043428a5307d6 0x774329409385be 0x776186809f0722))) (q (q (w 0x1bbc04383a516fd 0x1e40e281f304fe 0x132c10585bb092a 0x30404986bd099a) (w 0xd741af81dd04de 0x1e74158830d0582 0x15a416f82870166 0x1ffc6bd87f70eda)) (q (w 0xa1406f820712b6 0x16b40c381ba80f3 0x2adc18b81b48127 0x25243c980450456) (w 0x226411e807304be 0x166409d84cf158e 0x24c059c24f06c6 0xa1406f820700f2)))))) (q (q (q (q (q (w 0x186c1378bda80f3 0x1cc3668215042e 0xb7c1b185991282 0x2274350854c8127) (w 0x2b04060c653042a 0x24d4049418795c2 0x1fa43f185691056 0x15b403c87a50fce)) (q (w 0x16b4059407981be 0xd8c50b848d0376 0x24bc4d48d190b32 0x1e45c3807901be) (w 0x2ce2c9803280f3 0x71603c80df8abe 0x25ba0eecd19100a 0x15dc09441f587ba))) (q (q (w 0x300c07181c901ba 0x28143b783ef07e2 0x203414087f10846 0x187c329821500da) (w 0x4c421d838f1666 0x37617c86ef000a 0x4a40da80e31a55 0x53c0a880d700c2)) (q (w 0x1bc0da40618262 0x20343238d610686 0x26b426480610c12 0x161c1e985570aee) (w 0x374137827b168e 0xc5c38682f90dde 0x54c18083150632 0x1ca4098843b0fee)))) (q (q (q (w 0x18616f80050f62 0x181433f811701e9 0xc1e883eb0356 0x85402287f10932) (w 0xd0c03680150566 0x191c44e8d61051e 0xe341bd8653101a 0x4c4160879d00c2)) (q (w 0xb7c2a484f90e52 0x1ec43ff876d0ad2 0x15b40ee8153038a 0x16b4333400380f2) (w 0x4ec2c582a10376 0xc6c1a74015925e 0x186497804586c2 0x10441c780c11665))) (q (q (w 0x2c2b2870703aa 0x142d68d630376 0x5403082c10cce 0x202c4ad88fd0276) (w 0x1e400189a9125e 0xe6c6d4400383ba 0x21c0284015901a 0x2d1c2c381ab0c46)) (q (w 0x194c570826f0fba 0x10ec0a98727002a 0x11e43cd80050e16 0x1ebc00182df0e16) (w 0x563fe856900f2 0x186c307809b1ab9 0x26b426485d50d9a 0x161c2a785570aee))))) (q (q (q (q (w 0x4c45ce8b4104de 0x5417c87270dda 0xc3d783630876 0x114c0c4401580f2) (w 0x166411088a500c3 0x153c292409b8e2e 0x10ec27c809b0c06 0x542cc80790b96)) (q (w 0x1324049409b8006 0x6a424389ad0276 0xc6438385690876 0x112c0d540938ada) (w 0x121c26485030a02 0x54c04988bb1292 0x6a2049c3630b32 0x132421d80c19606))) (q (q (w 0x2b8432a88db0ba6 0x150206bc3630b32 0x2f14071847319ea 0x1b3430d8c5509d2) (w 0x121c2a785570ba2 0x6a42c380c10b12 0xc041b185990b96 0x24c06b843b04de)) (q (w 0x5403c80030136 0x24c67388ba8127 0x542cc809b06c6 0x62200ac00300f2) (w 0x32f2049c13b030e 0x10445f383eb0ed6 0x358c00580930ae6 0xc343338005126e)))) (q (q (q (w 0x202c68c85cb12b6 0x8d409d82368127 0x20942db856f07aa 0x194c32b84010c8e) (w 0x2b7c4a4852508c2 0x24bc1b180931176 0xc00a8d190b32 0xcc3db400380f2)) (q (w 0x164c167878b000e 0x256c50a8a350a92 0xc3e187c10f3e 0xb12003c00311aa) (w 0x5627984f1079e 0x902019c3cf0469 0x1f04003879f00c2 0x25ec38c40618006))) (q (q (w 0x1e7c030878b00f3 0xe00180070f82 0xef2003c21500e5 0x2702030c4391212) (w 0x15c40e89a3084e 0x21d41ed89c080e7 0x9c41c740938aaa 0x145428985d08137)) (q (w 0x1b9c01a8aca81af 0xa5421f8087016a 0x2d9c2b48b8705be 0x5b40a9802d0ff2) (w 0xb60018181001e 0x1f4a01ac1730e45 0x5b40bb8709087a 0x3d60a9814a81bb))))))))) (q (q (q (q (q (q (q (q (w 0x15942b482df01ba 0x5e40a9802d006a 0xa943db402d8006 0xa5442e8283016a) (w 0x2bb421f82df010e 0x1f043de88d50ad2 0x54c001816d005a 0xb634584f28007)) (q (w 0x260c436823b07c1 0x9641a240b5919a 0x1fa44bd871e81bb 0x33c1c541178fce) (w 0x3cc22981e88263 0x1e444fa879c8297 0x5ce26d80a8829f 0x5b41d182911251))) (q (q (w 0x5dc19b824482ef 0x2bec21e83ec82f3 0x8b40da4187810e 0x19fc02381f7058e) (w 0x5744b788ff068a 0x186c32085f91206 0x24cc33c86730a1e 0x3cc24383d912ee)) (q (w 0x19c158800f00fa 0x5c438b40478276 0x13b44bb41718dba 0xbb418086771296) (w 0x19c007807d02ee 0x3740ae41898146 0x18fc31d85f70c92 0x132409d805881bb)))) (q (q (q (w 0x10ec4408505090e 0x3c03e80f302da 0x62a0aec0a300ce 0x3740c1825704b6) (w 0x1f7206ec2b101e6 0x5b40b881838546 0x109424084fe82e3 0x5e60a981788317)) (q (w 0x13cc1f585a70d11 0xa4410a88430a9a 0xcec32682ed068a 0x3ac077872309a2) (w 0x1fac158895b170e 0x16a468c85650ec2 0x6ca0e2c0a30cce 0x8b40da861d0002))) (q (q (w 0x18f447f834505e6 0x185418783070c92 0x7140ab8a1b0c26 0x9342b287eb0ec2) (w 0x346405186670562 0x1b1439240018b52 0x240c1a282150a9a 0x13fa0d9c2b10c92)) (q (w 0xd1421182150792 0xcec279864d084e 0x56403687251096 0x3bc0d986130d16) (w 0x1d94158895b01d6 0x199c2d48d190fde 0x6cc30941c58146 0x2e1c00081c502ae))))) (q (q (q (q (w 0x6051866712b6 0x143c1fa85ed0cbd 0x16f41dd8af30c92 0x114c30984890916) (w 0x6ec0798a4b02ea 0x199c12682b10002 0x202c09d8b870146 0x4ec14881888003)) (q (w 0x3cc0a9806b1016 0x4033800f00fa 0x1602000cb870146 0xc7a0c4c43f010e) (w 0x13cc2d489350aaa 0x5640368581084e 0x3cc2fb868f0376 0xa4c05183c505da))) (q (q (w 0x44a0d9c0cf0002 0x2642089c1b30146 0x113441941c588ee 0x1c17b41d59442) (w 0x2c8c38a81ed06d6 0x2ab40ea8b110df2 0x1e6c149879d099e 0x2ffa0eac0a3038a)) (q (w 0x15540688bb518ca 0x40ea82930146 0x256c08981b302de 0x119c00e8cd681a3) (w 0x7b41c182dd0252 0x2c8c55c88f90526 0x28c07085ae803b 0x38c00e86d88227)))) (q (q (q (w 0x44c0a781530146 0x400c80d10376 0x7605181b302de 0x34616f85691075) (w 0xac40a985690175 0x44ad80b505be 0x28c00e8671003a 0x53205dc82b003b)) (q (w 0xc1c031835b01b6 0x18043f3830f11ae 0x18f415785a9167e 0x19b4325806f08b6) (w 0x6242c083450dca 0x9ac38f821503b2 0x5640dd806d04d2 0x3cc07580ef01ca))) (q (q (w 0xbb41e2860d0bee 0xac43ae87df0526 0x400e80a30f22 0x743f188a90176) (w 0xa4c0c4806a803b 0xe82031c0d10146 0x5dc089816f129a 0x3c0b681530526)) (q (w 0xb7a035c001003a 0x4031806b01ba 0x28c033800f00fa 0x6242f44063803a) (w 0xa4c0b789d50d46 0x22a4051816d02a6 0x400e80630fc6 0x25fa00ec92f0003)))))) (q (q (q (q (q (w 0x166400a40638b32 0x117443c82f50f62 0x13c41f583f3079e 0x2ecc14588970986) (w 0x240c46d8689019e 0x1e9c6618613101a 0x3cc2b6895b0f4a 0x28c3c480e50e2e)) (q (w 0x1ec2035c001003a 0x267c43c83f700c6 0x227446d84c507d6 0x2ecc27986890d16) (w 0x160421385a90f5e 0x1ac036815500de 0x3bc07581bb0e2e 0x1e943c4875101e6))) (q (q (w 0xa4c0c486dd12b6 0x743d5856905be 0x1eba031c0010146 0xd6c2cc88f90e02) (w 0xa2a035c5d50b9e 0x256c000887907d6 0x153c03540bb803a 0x133c27984270b0e)) (q (w 0x236c34480bb0f62 0x1e94309880d1206 0xb7c093801d0526 0x28c00087ab0ad2) (w 0x54c1e1806318aa 0x103a000c0010f4a 0x12144f0801d8792 0xb2425389db08d2)))) (q (q (q (w 0x11ec0dd8681068e 0x407180f307ba 0x1212031c0a30f12 0x11a421a8147003a) (w 0x61c25385070a06 0x3cc1ee847b0376 0x28c33380e30002 0x23fc1ad8836803b)) (q (w 0x33c30986490732 0x40d382e318aa 0x16a41148d1880d7 0xac40008445019e) (w 0x24bc0b7801d00d6 0x11841e6865e80d7 0xd1429e83f5009a 0x1a9c1dd8af308c6))) (q (q (w 0x184c0ba84530c92 0x1ac0dd80cf02ae 0x199c00e892f0562 0x19200ec80b0146) (w 0x159438482d90a56 0x153c5aa87ae809b 0x1ec45e285850b52 0x315430988db014e)) (q (w 0x421d87a90992 0x21ac4d6406580c6 0x18543d784c9118e 0x33c0ab858b0716) (w 0x1bec03281bb08a6 0x10ec0518ad70c5e 0x18c4ad801d0002 0x2ab40038c4c80c7))))) (q (q (q (q (w 0xa4c0e2836b168e 0x15a405382df0f3a 0x1ea43cb87150992 0x54c36c83dd019e) (w 0x10ec31780630146 0x342a003c001003a 0xbcc1ad830104ae 0xac447f81f5068a)) (q (w 0x1c54527879c80cb 0x1ae05187a9014e 0x640dd8cb31359 0x236c31e806500d6) (w 0x184c30a86491206 0x10ec317800702ae 0x18c06780a30002 0x744ad8ad7003a))) (q (q (w 0x28c39685ae800f 0x7aa00ec00f02da 0x8542cf84c906b6 0x11c2b185af0a06) (w 0x202c126816f0276 0x24bc4ad816d003a 0x1c051800f00fa 0x5740b8401d8002)) (q (w 0x600e80070002 0x11f44ea82010d9d 0x21c148826b0512 0x33443a34007849a) (w 0xada00ec6d50e86 0x2b62023ca1f0112 0xe0c1d04063887e 0x1960b7829313aa)))) (q (q (q (w 0x1a8a035c001191d 0xa4c1d189d5085a 0x2944ad80e1146a 0x7205dc06b010f) (w 0x159c16f800713ba 0x1bca00ec7470e86 0xd6c3a282e30be6 0xe841808701170a)) (q (w 0x5bc14983a313aa 0x33e3a0856905be 0x1d1a068c97b0e1d 0x4399801d019e) (w 0x439d80bb1312 0xb6213802c803b 0x2ee4ad81851015 0x522043c087003a))) (q (q (w 0x33e4428a1f0112 0x5a206dc0a31016 0x25402382931796 0x8e401940dd8146) (w 0x13c42798aa70806 0x183434786c302a2 0x2a4326864708a2 0x1c8c6198a7d0d22)) (q (w 0xac4019c4cf0f56 0x15a43ff87e30f56 0x36c2b680dd05be 0x44e08b87a48153) (w 0x7600e80870151 0x28c00080bb0e61 0x3740518670810f 0x28c04380010e62))))))) (q (q (q (q (q (q (w 0x2de4331401d803a 0x562498014810f 0x139a043c089010d 0x204c53e8215092e) (w 0x25405185d709fe 0x29bc68186f08153 0x1a24465889d08a6 0x2a40dd8bed09ce)) (q (w 0x159416f892f0562 0x740ce81990ace 0x6ec2eb81348153 0x1eb410688190dee) (w 0x740cc80a30152 0x1c1c42184ee8153 0x159469f837e81bb 0x16a40dd845301ba))) (q (q (w 0x740ce81990152 0x367c34d8d8a8153 0x2a403540dd8b4a 0x26f416f40a9970e) (w 0x49e0eb8594822f 0x25b426880410059 0xa4c3878c9b06b6 0x15a436a82df017e)) (q (w 0x1ccc054874100c6 0x3443a3402d8002 0x1a3c36188aa80c7 0x85419f864d0c8e) (w 0x1d1419b81ed05ee 0x6b426e836b00c6 0x1ccc00e82b10e1e 0xa4c0c4802d0e8e)))) (q (q (q (w 0x1d042b480a905be 0x652016c0a30002 0xa4c1be8bb5012a 0x2944ad80b5017e) (w 0x2d601680a9014b 0x160419f8427072d 0xa4c4708095042a 0x15a426e836b05be)) (q (w 0x204c6c68bad0562 0x66405480a31afe 0x16641a040bf803a 0x1ec438b87af09ba) (w 0x16ec2938b3e81a3 0x1c343ff88050622 0x1a3441286930c82 0x6f409781608253))) (q (q (w 0xa4c04488e105da 0x4a4019856905be 0xac42b680a30d1e 0x13c209ac5d701a2) (w 0x269209ac1350b4a 0x232c0198d4b0a52 0x115434481290d56 0x4d40dd85a509e2)) (q (w 0xac4054856d017e 0xb40cc80b501a2 0x293c37840bf803a 0x4a604a85de81a3) (w 0x4d60cc85a91aed 0xac42d480dd0375 0x740168199026a 0x2fa06ec0bf016a))))) (q (q (q (q (w 0x3a409240bf8b52 0x137c38641258df6 0x282c29582f2826b 0x4d401980d101d2) (w 0x193436588cb113a 0x13c422a86890c7e 0x6ec09282b10b4a 0x2a42b680dd017e)) (q (w 0x2d400e802d0332 0x4052873a805b 0x7b42bd81f08067 0xa4c0b781290e02) (w 0x28c089856905be 0x1cec01987e30332 0x83c2db40338002 0x2961588599167e))) (q (q (w 0x74054802d0065 0x1ac0d080ba803b 0x2bec04283ec805b 0x25b2019c1a1087a) (w 0x43a0843b176e 0x164c22089c080d7 0x1ac0d0870515aa 0x19d4274406b8aaa)) (q (w 0x10ec1218a5d0a0a 0x68403240a98342 0x278402a40659152 0x150c52340b58efe) (w 0x16a46c8823307d2 0x15a416f8293154a 0x2d40d387410876 0x1e5205fc00101c2)))) (q (q (q (w 0x2a8c068c43b0496 0xb7a05fc0bf0342 0x89416f40dd83ca 0x25e12680968227) (w 0xb7a046c08d05bd 0x93401e4095812a 0x4964cc82de807b 0xb7a094c99d05bd)) (q (w 0x9341d6413589fe 0x5265bc82de828f 0xb7a0a6cbcd05bd 0x23dc16f41519732) (w 0x55655982de82a7 0xb7a0aecb5b05bd 0x20e416f416190c2 0x5c61268a3482df))) (q (q (w 0x6e20bac28105bd 0x1e8c16f4177849a 0x61e2d182de830b 0xb7a0cac24d15cd) (w 0x1b3c16f4199989a 0x6ce33782de835b 0xb7a02ec05d05bd 0x208c16f41b99746)) (q (w 0x75647e82de838b 0xb7a0eec52f05bd 0x173416f41e5969e 0x7b611182de83d3) (w 0xb7a0f8c24d0bb5 0x93408f41f5845e 0x2f605e82de823f 0xb7a0fbc92d05bd)))))) (q (q (q (q (q (w 0x93414642018a3a 0x83613082de840f 0xb7a107c57d05bd 0x16c16f40c98192) (w 0x85e2c082de80b7 0xb7a110c49105bd 0x22416f41c18382 0x88e15b82de8113)) (q (w 0xb7a015c02b05bd 0xab416f421b8436 0x8ae19082de844b 0xb7a0e5c1cb05bd) (w 0xad416f408f811e 0x41608282de845b 0xb7a03fc07f05bd 0x62416f4005800a))) (q (q (w 0x21e04382de8313 0xb7a023c04705bd 0x5e416f418b8316 0x1e00382de82f3) (w 0xb7a06ac0d505bd 0x33c16f422f848e 0x1f6007807c819f 0x5b42b4800702f9)) (q (w 0x439d801d0e82 0x74007869c800f 0x22e0458c508467 0x27542c382490705) (w 0x8de21f82a31562 0x33a0bdc17b0fc5 0x5b405d42398146 0x8cc0708007003a)))) (q (q (q (w 0x740b682388177 0x8dc06d40e1800e 0x1c00e80bb02da 0x1c2b4817a800f) (w 0x172003c0e1003a 0x7605187970ad2 0x1c05180010e62 0x1a016c02d000f)) (q (w 0x1ccc031802d00d6 0x2a2031c0010e8a 0x18c016800700d6 0x18e003802d017e) (w 0x68400c870500c9 0x1e5c00380010e62 0x601680a300c6 0x1e0008003191d))) (q (q (w 0x1cd439d82990e1d 0x21e42a383eb042a 0x4001873312b6 0x1f2016c0070aaa) (w 0xd8c4c48949065e 0x1cd4399895f0e8e 0x1d14172898f005a 0x2352016c0010006)) (q (w 0x13401f40638002 0x29a40f288b91196 0xb041c6812f0ca6 0x114026c30d05ca) (w 0x42b280431ac6 0x11416040659b56 0x204c0808153025e 0x1fec0e9817f007e))))) (q (q (q (q (w 0x36ac5c3808900ca 0xb41728001125e 0x21541d74065861a 0x5b46d58b87008e) (w 0xb4031806500d7 0x1c62032cd1905ca 0xd14326868304ca 0x327c1588153025e)) (q (w 0x2a6000879f0f6e 0x40405dc12f02a5 0x2ecc06781b1098a 0x22742aa80d50002) (w 0x85405487e10ca6 0x22443c83eb1306 0x256c0b885af001e 0x2fe172802d00ca))) (q (q (w 0x8bc05dc0e30175 0x22e405f82b112de 0x3c18687e10ca6 0x8542d780a9012a) (w 0x22443c83eb1306 0x1944ad817105ca 0xaec3f340bf805a 0x22405480bf0f5e)) (q (w 0x260c10a887907d6 0x1944ad81710b5e 0x11a054c2e5005a 0x24c0aa40bf8292) (w 0x1ed405e8d3c81ab 0x108a06dc16d0326 0x24e21f80850126 0x1e7c05480790f85)))) (q (q (q (w 0x2ec16040798002 0xc34394891909ea 0x1e405487b10177 0x413e40e1805a) (w 0x406070807900ca 0x195446d85991059 0x4040a4cb7d06c6 0x347a070c07901c2)) (q (w 0x2a40708d050292 0x209405240e180f2 0x194c32b88b9127e 0x1f8c3f4810196fa) (w 0x1e418680e10f4a 0x133c19740e18152 0x2a46828d1f06c6 0x38403c80db00fa))) (q (q (w 0x11aa03cc02d00ca 0x15a4259816d017a 0x407080790fc6 0x82203cc065005a) (w 0x194c3238153025e 0x1f044028363071a 0x13ca070c089069a 0x1934306868f06ce)) (q (w 0x1c9c4f282090aa2 0x1fcc3b48153025e 0x2241a6880506c6 0x19406d803f01c2) (w 0xb405487af0fce 0x403c87c105ca 0x4bc4f281c081c3 0xd34070809502a6)))))))) (q (q (q (q (q (q (w 0x20143d78363007e 0x1f9c06d80890152 0xb403280790f82 0x442070c00105ca) (w 0x12241fe82350536 0xe545e885d5079e 0x191c46d868f09c6 0xe3432986550cb2)) (q (w 0x44640283630fce 0xc9200dc01b010d 0x19542148ae10bde 0xa6c08d804109e6) (w 0x279400d81970dda 0x1da43f382e50e4e 0x6e40283630fe6 0x2544f2829b0381))) (q (q (w 0x25cc18483030036 0xb406d80e10222 0xd8c3f380650ada 0x1f0405488050f5e) (w 0x1ff42b4800100f2 0x37c5cf401b80f2 0x4043a3402d8e82 0x1d04399801b005a)) (q (w 0x4001898f0e6a 0x15a4000822d05ca 0xb600080030e82 0x24bc032c43b01a9) (w 0x13203cc02d0036 0x15940218d6310a2 0x13646a82e50112 0x13448d8a7d0581)))) (q (q (q (w 0x1e4032800111aa 0x7c2026c02d0036 0x29c6d58a3f0876 0x6c000804d00f3) (w 0x8c40da404d805a 0x29f426d8040810f 0x2a63ff86e90e46 0x2a42b280a51005)) (q (w 0x24fc41280cf033e 0x194c32a86571172 0x23541868b81138e 0xb940008dab125e) (w 0x153c1eb89c08153 0x5541f587190ed6 0x1f0c21d80950fe2 0x284a06dc0010f3e))) (q (q (w 0xe4432a88db1702 0x10ec04a821704de 0x37e18682e50f62 0x11d2070c0950931) (w 0x42080c43b012a 0x2f43748a7d09b6 0x21a008c7230ada 0x14940e880d903f2)) (q (w 0x166459f8069067e 0x191c45c830d0562 0x195446d80d70ca6 0x44034c707138e) (w 0x22e418680a50e46 0x182c329893f0c8e 0x195c412865511b6 0x462b680e1138e))))) (q (q (q (q (w 0xc3405280690e45 0x2094329893f1172 0x66c05d89c70cae 0x36c06f8b810022) (w 0x6c016804d0152 0x297418284e88023 0x8f2016c43b0a0a 0x15a43de87ab14fa)) (q (w 0x442b487ff0002 0xb942d74011809a 0x402008c011001e 0x46a7404d82da) (w 0x21e0088d1880d3 0x1d1404380650035 0x29600080030022 0x45c1f587490e4d))) (q (q (w 0x201402687c10876 0x1d143d7801b014a 0x21c00880010006 0x4600887fd0ad2) (w 0xac407984b11979 0x442d4803f125e 0x18c5c38c8f05ca 0x104453e85508037)) (q (w 0x33c0228197009b 0x2354497801b05ca 0x137a043c5650002 0x3a44b7863f0cee) (w 0x159404387070616 0xb9400885a9007e 0x446a892f170e 0x29653581e4810f)))) (q (q (q (w 0xc2c46085291265 0x294384897508ca 0x21c02187fb1ac6 0x449788d50562) (w 0x6c2d4803f0112 0x2352043c2e50022 0x400d808700d6 0x164200dcdab05ca)) (q (w 0x1722035c5150a1e 0x167431383810a7e 0x1404371877b086a 0x40538a150ac2) (w 0x256c0dc801b0022 0xb443ff40879b56 0x184c08186490aca 0x4ec158808702ae))) (q (q (w 0x29e0798a1c814b 0x441728c8f014a 0x132052c92f00c6 0x5cc392404d8aca) (w 0x114c0cf804d1006 0x16a401f84f9019e 0x4400d80870002 0xac405282e500c6)) (q (w 0x4116401b925e 0x5b4067801b009b 0x6e6d582e50036 0x1c82031c19f0a89) (w 0x44c0c54087942a 0x161a046c3f1011a 0x155c21883ef02de 0x2a62d48010814b)))))) (q (q (q (q (w 0x1ccc054814b007d 0x114c05b40bb85ca 0xac43a387ff1af6 0x2f64fa87b6816f) (w 0x2f442788a305a1 0xb9401f82b101e6 0xfac2a785fa819f 0x197a06bc54d0a8e)) (q (w 0x2f4427983f30916 0x4f4341868f097e 0x85419f81eb0c9a 0x349c1b1845301ae) (w 0x33c39e87350e76 0xac44ad808708b6 0x2f2067c2e5007e 0x262205ec73501e6))) (q (q (w 0xd8c51485510276 0x2564137854f017a 0x2dc06783bd076e 0x2ec4ad80870002) (w 0xfc008801b014a 0x72a054c2e50152 0x1b64418404f809e 0x2f601f84870952)) (q (w 0x33e2b481a50f79 0x21c00080bb0152 0x2a6008801b12b6 0x5541f584270981) (w 0x4bc53583cb02ba 0x79407b82228177 0x4b205dc0bb02a6 0xfc37d8d7701d2)))) (w 0x6cc7a505ca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581242),(1,136352328269855),(2,123707340152878),(3,136355549495454),(4,117660295028871),(5,131956496031856),(6,98967590600843),(7,1761313),(8,16644522039),(10,517287686287241817771684325736924247171104),(11,74961665822243225328615488),(12,14564114486),(13,16107651127),(14,12953313334),(15,4381532852081048213366829793575056),(17,1747451637511462984),(18,14832738439),(19,864774701002792985),(21,118210050646062),(22,1135043461714288800),(24,106113543643271),(25,123708011438225),(26,56079455363103),(27,8855446067260836028449),(28,1346594981489491974),(29,103366643630126),(30,35727241860987732076196471735348944943),(31,14362787926),(32,8457992603826039293959897564266513),(33,131952066846832),(34,8855301948767983870011),(35,819743103783059502),(37,3689727161645864124443),(38,102265184960545),(39,132503366377518),(40,8744693536427575722120),(41,132503030603822),(42,1013431425616298014),(43,100614307520609),(44,414379550068391958),(45,1116995523334570030),(46,100066228879406),(47,1117024661265236065),(48,968390481808597134),(49,138553565896849),(50,9335169526510872944686),(51,12214255649),(52,12482773039),(53,24831107122),(57,58491062448876436333091113845085888544),(58,14942074387581001416719),(59,8264952087524081385505),(60,1139534413669064751),(61,16174424203),(62,704545),(63,1085458779393286190),(65,463015871227637802397853810719),(67,139104932995298),(68,100066229575726),(69,14362599563),(70,12214951982),(71,1080970025991659566),(73,1139547061341118609),(74,10671480878),(75,5829819724262903169071),(77,8194885791725961331990504667365408),(79,19647110820264355939172366),(80,65288783350142316842197135),(81,1581239),(82,16174915630),(83,1121496366464622615),(84,1008908581716025376),(86,132502560841774),(87,9731956782),(88,102815679758382),(89,139104395993292),(90,76171514199761561356320798),(91,5111627781571980167450709033599008),(93,2687531111363497228400133730901570925390839840),(94,5050857321971374231308906244309024),(95,819743103783215150),(96,4888617853996325480650738185494560),(97,53337808909386909800810381959885963279),(98,1085495068377948360),(100,136351992184878),(101,247613398103517339262421909510),(103,9298023791143447552032),(104,1121528813467648160),(105,116010692018355),(106,9335169526509732093998),(107,8338694001979021738044),(108,623989487541774294428097634336),(110,100616656707630),(115,1751918947952836614),(122,1013415479542554655),(124,13959880839),(125,968367938397724810),(127,1116993323237687393),(130,53172324761635594105796638735264383006),(135,1823976542863319046),(138,5030592243527608216696634311393312),(140,1540278906014605337),(141,7159938205905474400056364501303325),(142,123155504037921),(143,76473708761167727529426991),(144,9597673518),(145,11806758416042317692960),(146,130303738888238),(147,1666526482530975794),(148,93469830922286),(149,123158188048417),(152,6862603171667795763222),(154,819748600200347694),(162,30831187482902893676478496),(163,1017924578943516719),(166,8892141388778313203742),(167,5111721872267155588874382019387414),(168,101716235460654),(169,87421510402094),(170,114362498146350),(175,1135039062660849834),(176,1013397337400287278),(177,626472622171558078219186290720),(185,562995037357883421),(186,1085468126920122414),(187,467997858884264295008499187759),(188,9187487461129847054367),(190,9664471073),(191,36574175444400737622622240),(193,1085491218207735953),(194,14362435630),(195,6899906526970838564910),(196,1085467577566765102),(199,4612208495364301062176),(200,1008911879848984609),(202,7084346955458032042031),(204,1049438780548005934),(209,5111558445746220235059005881581598),(212,596749967690404255583636512800),(214,810742502202130478),(215,139104932995288),(217,1085473625619038254),(219,24830951459),(221,14362820694),(222,94018043199622),(223,98416089710726),(224,23595764546721376950962168625197482010),(226,1139543212044017710),(227,95117554827398),(228,99515601338502),(231,129757540212782),(234,15167741998),(235,23757373539),(238,1139543210433404974),(240,5608057922228349820951),(241,1468229559589068806),(243,37783396389389902958297117),(244,1085466478256726062),(245,3394592755719447330842),(246,7342646401887424823342),(247,2398324453952576544793),(250,134702725242926),(251,1135039062660833326),(253,64475265903537215234865257122017591328),(255,26296202859673312393682958),(256,1135013221519966254),(257,1121528812326428718),(258,4612231010061755219985),(259,614090802156015471253412511791),(261,299613227610234533879222730786),(262,1139543210836025390),(263,8892398124745010528302),(268,1342104577746755594),(269,75263897281637281398374430),(270,138545310736445),(271,132506319282349),(272,824250549150687278),(273,716152614362857518),(274,67706745692307279495569438),(276,36572035410388216220696601),(277,842273195406966830),(278,105563719843873),(287,8301971694052581703713),(289,1085491219684401312),(290,123155503128607),(293,136905372647629),(303,97020909146992164410449951),(305,102814673125422),(307,74962293209700666021363758),(310,57124143319259579859337242),(315,86445095576572960602062879),(316,7084391982655930638369),(339,139102583791803),(350,34712057819312087065533747433459632737751801389090),(351,100067639189650),(358,87421510402183),(380,15100747921),(401,67706930267882239759450143),(404,123708548259985),(405,132504641216647),(412,190229135417370),(434,1085491220019945625),(440,64987621918987124745617555),(466,132505580740743),(468,1008923974476546137),(476,1135030814108803217),(478,14228750536),(483,968380033428308121),(491,132506990485703),(495,16711950553),(496,139104395690160),(499,29319476661931262779564058),(514,1008889886260535383),(516,15168282794),(520,79172421034033),(521,105563720712225),(522,1008911880318738465),(533,1008911880318795809),(535,1013410532143874201),(555,1414224295265525810),(556,1139516821147631786),(565,123158188392481),(566,15053047625036465766440),(567,1121502422638174368),(570,123709018079374),(577,1085491218744877209),(596,136903761952921),(601,123158188458017),(602,26297162157928485549760526),(605,80273610948655),(606,74961702814824861019668632),(626,869298094323687600),(635,309521583406471136706843377689),(636,138551351525437),(637,1085495068646383831),(644,111610229211183),(652,106394770293986003725320208),(653,100615985487918),(658,37783211994006760236449824),(670,24832032869),(677,119311441690777),(680,19647258443769187041280026),(685,7933045819780329840787),(688,136904298930380),(696,123709622509771),(699,123709622419609),(713,139104395927756),(719,1121502422705201312),(738,3210048751038095417370),(753,12214255663),(755,117661301325958),(760,5608467799828595482657),(762,3481903),(763,3514655),(764,3547451),(765,4612172457770182328380),(766,3481873),(769,596758433233301089616807788576),(771,102814471741486),(776,3121439),(780,9150593972441799458873),(781,3547423),(784,3318087),(788,846779546498138282),(789,8265010643666361106462),(792,3383599),(793,8264857497636577525856),(794,213860112490506),(795,3350841),(798,3449143),(802,1117025213840326871),(803,3383611),(808,80273610948710),(813,3547457),(819,16107618358),(822,16174973137),(830,8154433776309922652310),(833,3514715),(839,3514721),(850,123709823328401),(851,3416435),(852,3449203),(858,10551929453568162258958),(859,102816753819802),(861,98967590625448),(863,1085473625149415595),(872,842272097908883614),(875,47758178229975592529747998),(904,26297162175942884059242525),(910,299616551934913580619228512281),(912,139104932995276),(918,139104932864160),(932,596749967690192573756363505693),(935,100617126207534),(937,83572547919905),(941,1139540460647653546),(943,1008886590141939808),(945,123617277192009961460531234),(947,209463139713050),(952,114362498146449),(956,4612231010061755220000),(962,968361891486376071),(963,2398324455051618361358),(970,1121520016233693344),(980,1085491220020125900),(1006,132506252083360),(1016,132506252296334),(1028,13557637262),(1030,3383583),(1033,1117015863091576921),(1042,3449209),(1046,1711436585662947388),(1049,36574286124867380446691360),(1050,1933482),(1051,1013416031648391321),(1062,11179118752074287013902),(1066,87971601784967),(1068,79169199546393),(1074,11437526296992653131814),(1075,1085491218207809689),(1081,16926990787607296603242510),(1084,139104396001482),(1085,19647258394216945615552526),(1093,118211057139847),(1099,436893146400661518),(1102,3383643),(1103,3579082729849386254368),(1106,4612208481068501950493),(1107,102816283836462),(1116,3383607),(1118,1950094376806252576),(1119,842273196547981451),(1123,3449175),(1128,7896026205551691227270),(1130,16107700288),(1133,3416445),(1134,102815075917963),(1141,842261101920067731),(1142,1139516821147631770),(1143,1139516821147566234),(1151,1414163272303042586),(1153,3416411),(1157,190221686333466),(1167,19647110820264355939139598),(1168,139104395853993),(1170,2398324453952106733582),(1172,123155906691105),(1175,16107651130),(1178,16913268829),(1182,11806208971939372072977),(1183,3383667),(1188,37783211921949166198521888),(1191,596749969571990183645884940344),(1192,968380033428299918),(1196,136905372827849),(1197,227),(1198,1085495067169652879),(1199,1135043456143368222),(1201,76169410834020367063048214),(1202,16710942806),(1203,8053899350),(1205,1666400589724663858),(1211,188022394642454),(1214,87971601760391),(1216,15167873163),(1217,139104396001450),(1218,203426093613106),(1223,9150449851754554531870),(1232,86871620321313),(1233,132504641192071),(1237,1013416029702013078),(1238,132506252443864),(1241,58034269161203918065491990),(1242,1116998272919207993),(1248,1117025214578426056),(1251,11806461178467179749408),(1255,14832787611),(1256,819742000445841431),(1258,106115020226720),(1264,138553566240928),(1268,1013412731167121555),(1273,869283248500162584),(1275,16926990841650492131688462),(1276,1017916882429394990),(1277,1085497268139204777),(1287,414378999440523286),(1304,15975443353523779272733),(1308,65289890366482862352572564),(1315,117661704470728),(1317,10551929453568162258970),(1320,117661704454219),(1328,9334966838136812159134),(1332,118208171556999),(1333,12483518599),(1340,842260551761551505),(1342,6845587483),(1344,1558314196050108445),(1346,4612230989719649099793),(1351,4381495706021261461097490666356870),(1358,1085473625619144864),(1359,139104395952309),(1365,3394592755167879487510),(1368,1085473625686147217),(1373,139104395993248),(1378,103916064104594),(1379,37782510801555876745568270),(1380,842273197286178962),(1387,16175087821),(1389,1139544862318362829),(1393,139102986395821),(1396,102816485294234),(1397,1558296054108479519),(1398,105563720646689),(1399,227062774988882),(1406,87971601793169),(1418,1049453075944235176),(1421,103366643761299),(1422,1121499673859096746),(1426,1288047087694618638),(1428,118211459817607),(1431,846779545021571226),(1435,98416425255046),(1441,2213875032013177929754),(1442,968376734960574611),(1443,132506722246832),(1448,102816149520430),(1457,119311374540934),(1459,1008911880251637793),(1463,529893348768565748528165683214),(1464,9298172441827256959180),(1466,614090803299686581126128861214),(1475,16107962464),(1476,1139547061005811892),(1478,1121528811319795872),(1480,8264704361502197080123),(1481,6936818045460759527558),(1483,102816753819818),(1485,87421443252359),(1491,8264857502583775559738),(1506,16913244361),(1512,1585335794821431328),(1518,1139547610761617589),(1521,139104597450940),(1528,123158188507169),(1529,190221350682650),(1543,106114214731921),(1547,1711436585998188573),(1550,1711436585126076476),(1551,1139547061341454524),(1554,132504104607790),(1557,9298023807094487400602),(1566,132504641331335),(1577,12618581870388051640342),(1578,1288131750157082646),(1581,86871821705354),(1583,103366643605651),(1585,869282149592932502),(1590,124806650757288),(1594,914334090999971998),(1601,9150449852302700060736),(1607,16107421726),(1611,5387097863744826122273),(1613,10603683867),(1614,1013431425482104974),(1617,157785757663258),(1619,98967590600806),(1621,132506721845393),(1622,11437373169657520111647),(1632,10551749296938616569873),(1634,1013416029702013070),(1637,1711436585998581820),(1639,9187577554574280925337),(1648,12550758446),(1649,16174915754),(1654,1085491219751231641),(1663,1878069771875655740),(1672,131951998918686),(1674,136905372278929),(1679,12482723887),(1683,1134993974026280990),(1687,100616052662407),(1690,842273747645841542),(1692,10604470407),(1702,132506990280849),(1715,138546787082267),(1716,869297544030847121),(1718,10603585566),(1729,74962293160178114161279128),(1749,1966127),(1750,124258371461259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521677 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2564404854301ad 0x133c06c80bb09f2 0x43d287b108a6 0x21c0548089012a) (w 0x16a401f801b12b6 0xf9a05dc2e50022 0x114c27c87291ace 0x18d206cc0010fd2)) (q (w 0x1ac0db81fb07e6 0x194c36184bf09e6 0x4f4341868f0d52 0x7ac326864b0c8e) (w 0xd8c06b8215067e 0x114c0b984cf0e32 0x36422981730e3e 0x16a401f80bb0562))) (q (q (w 0x256c04382e50002 0x20d2035c01b0022 0x1a142a785f908ae 0x51c1f584bf0bf6) (w 0x16a44b3808b08a6 0x1ef41b1895b0b62 0xac426787ab0002 0x15a43d587e30ffe)) (q (w 0x256c04380a900d6 0x642035c0110036 0x2a60b68b67017e 0x2a4029c0530311) (w 0x2a42b4812a8153 0x1ac00082e50036 0x3cc229813080d7 0x16a401f84c90e66)))) (q (q (q (w 0x3cc55540a985ca 0x17dc62a40bb8e6a 0x23fc02a864d01e6 0x2dc1b18c9b178a) (w 0x16a401f80a90176 0x1e540b6872105ca 0x15844d684c90876 0x4400d806b014a)) (q (w 0x29ac16640a98002 0xf2a05dc0f9016f 0x5545e280bb0b52 0x26b4390843b0152) (w 0x1ac00880a50ac2 0x33c68f40a98036 0x4400d80870002 0x34205dc0a912b6))) (q (q (w 0x33b205fc16d001e 0x94c5a140cf896e 0x29f438385510616 0x347c06785690f7a) (w 0x256c04380bb09f2 0x1ac05f80a90002 0x1dc2008c0110036 0xaf4279401b887e)) (q (w 0x2aec0cf811e80d7 0x1ac1c740878876 0x1ae32986890d86 0x2a61d880c515b5) (w 0x320a05dc76308d9 0x2fe00087b714d6 0x54c535805f170d 0x44333405f8a36))))) (q (q (q (q (w 0xc647805f018b 0x17e06285ab0002 0x1a067c51b02d1 0x1a12003c0c50b56) (w 0x2c5f98411117a 0x6142f3822307d6 0x235402285ad0376 0x2540028001125e)) (q (w 0x54c097805f02c2 0x1e00380c50a36 0x254067400b809a 0x5b4033800b008b) (w 0x8b2003c011000e 0x19c0b68001008a 0x1cc42d480028017 0x7ea022c0110002))) (q (q (w 0x97c073889d0d86 0x3b4078806f15d6 0x53c5638453099e 0x1e4c3a680450376) (w 0x1e741b180530db6 0x1cc400180a50e42 0x43c58789000e 0x2942022c0110f22)) (q (w 0x1e2c5e287490b52 0x1404390879d0f12 0x2942b0843b0e2a 0x1c00087310006) (w 0x4402e8011008a 0x1c3c64d8040808b 0x1cc1ad84c90d16 0x268c2aa8c1f153e)))) (q (q (q (w 0x1b543a7814d0242 0x1d14110805700fe 0x16b40dd848d0346 0x1ccc3a28045000e) (w 0x10600080030e56 0x152026c43b0419 0x1343a380c1178a 0x1ccc020873b0876)) (q (w 0x400187450e6a 0x1142d58045000e 0x307c13680be8083 0x10dc10a812f04de) (w 0x260c0a9826702c6 0x146c2aa806501aa 0x10404a895b008a 0x4543d8404d800e))) (q (q (w 0x1c9a029c7af0f4a 0x13cc3f987690236 0x1fa202ec0570382 0x1d2202fc7e71722) (w 0x1744028727084e 0x24d405f805f00ae 0x42f383eb09f2 0x54c0978095000e)) (q (w 0x10402981bb0a36 0x54c5358045009a 0x16b402280410a36 0xecc5b84053808a) (w 0xfbc2d68b630796 0x10ec00287f102aa 0x254022800700a6 0x1142d5804d0082)))))) (q (q (q (q (q (w 0x10621d8474800f 0x1e008800b000d 0x35b4003400b9b56 0x178a001c0010006) (w 0x1a022c0070022 0xc64383404d80d2 0x121c2648ced1292 0xd8c2cc81a90182)) (q (w 0x1f8c21d80870ffe 0x15a43d587fd00ae 0x11400580070002 0x2da003c04d0006) (w 0xc00380450216 0x15c0c68726800f 0x41c215404d9906 0x14e0b68d2f0ebe))) (q (q (w 0x1340298abb0059 0x4001808b1a5e 0x19c007816d0016 0x1c82000c011000e) (w 0x159c02140038496 0x42d58044800f 0xca402a86a48003 0x1d4c01386fc8017)) (q (w 0x9e19e80008023 0x2022c2b90001 0xde4000404d86e6 0x176113800080a7) (w 0x202fcce10001 0x4fc00040658282 0x1be1a8800080d3 0x2039c3550001)))) (q (q (q (w 0xd4c000407f86ae 0x2961ac80008117 0x205bc0270431 0xd2c00040bf86ee) (w 0x31647580008183 0x2067c9e90001 0x2b8c00040d5953a 0x36e58d800081b3)) (q (w 0x206fc8ef0001 0x9c5d340e1965e 0x3b65ee800081d3 0x2078cb450001) (w 0x2e5c00041018d6e 0x42e62f80008207 0x2088cc750001 0x116400041138c56))) (q (q (w 0x45e6b48000822b 0x208dc1770001 0x29e4000412b830e 0x4c65c98000825b) (w 0x209dcc2b0001 0x1b44000413d9b5a 0x5064fc8000827f 0x201dc03b0001)) (q (w 0x1d6c0004147914e 0x52e0d980008293 0x20a6c1cf0001 0x774000414f838a) (w 0x2c6058800082a7 0x2091c1230001 0x2c74000415d917e 0x58e5a8800082c3))))) (q (q (q (q (w 0x20b7cac90001 0x29840004171843e 0x5de0f6800082e7 0x20bdc1f50001) (w 0x23b400041858c52 0x6260fb8000830f 0x20c5c2010001 0x181c00040098012)) (q (w 0x6461538000831b 0x2064c0c90001 0x2ba4000419388de 0x16e02d8000832f) (w 0x20d1c2790001 0x2374000402b8056 0x9e013821a834b 0x20d4c2250001))) (q (q (w 0x8ac00041b39a6a 0x6e61318000836b 0x2047c08f0001 0x20c00041bb84ee) (w 0x20e09481ac8003 0x1c22094c5ad0011 0x26d43c3832302fe 0x121c00c801716ea)) (q (w 0x2d9c2d784850ab6 0xaac20e80d3019a 0x37c03680af06b6 0x51c2a6819702de) (w 0x102406481b90076 0x62200bc95b00be 0x5c0c440c992b6 0x34e40da401792b6)))) (q (q (q (w 0x20340ac806d019b 0x235418681230ca6 0x15340b98c8f0cce 0x256c02d812f0312) (w 0x62200bc01700be 0x3c4ad80370322 0x1c9200bcb87002e 0x114c43d87110822)) (q (w 0x323c33388d501e6 0x6e41ad806d015e 0x17c2a683eb00e6 0x328c0dd403792b6) (w 0x4bc647803f0cce 0x17c2a683eb006e 0x16a40c8803f12b6 0x6e201bc0c9002e))) (q (q (w 0x55c0ad812f00da 0x5e40c088d4815f 0x6a4013873481a7 0x2e1c00b803701a6) (w 0x20c20c8920802f 0x15540a9814918da 0x62a013c05f1306 0x6e201bcc2512ba)) (q (w 0x113c0978485083a 0x20e1f584bf098a 0x394386854b126a 0x203444e80af01c6) (w 0x48c0008653007e 0x17c67187c3061a 0x2bc07180828003 0x1b0c01f861b113a))))))) (q (q (q (q (q (q (w 0x173c243848d0d9a 0x20e2cc84cf031e 0xdc04180010f39 0x151c2a6854f041e) (w 0x16c027802712b6 0x412000c01700be 0x1b344c787350cb6 0x153c10785cf006e)) (q (w 0x256c2a3895f0a9a 0x1d1c398805f00b6 0x4693804f004e 0x600b804f004e) (w 0x8c3ff83c101cd 0x4dc09c848b099e 0x25dc0db847f097e 0x231c29e845317e6))) (q (q (w 0x184c30a89030d4e 0xfac2d480f30376 0x8e02f895b0a9a 0x1be4041c17b199d) (w 0x227c1ad848f02c2 0x1e7422984cf01ae 0xfac2d4803f0032 0x6602f895b0a9a)) (q (w 0x123c0b080830de5 0x2f406b889f06b6 0x8c693874708a6 0xfc10783eb0032) (w 0x256c2d488350a9a 0x9c02f8ce30002 0x82a000c017009e 0x173c2db84d709a6)))) (q (q (q (w 0xdbc1b688db104a 0x48c29286550cae 0x83c01b86190f6e 0x151c2cc854d0a9e) (w 0x1fa43ae87e312b6 0x17c02d804f004e 0xf341e080ca8033 0x4dc09c84d709a6)) (q (w 0x2fcc25f8c5308fe 0x184c30a8903118e 0xfac07981bb08a6 0x256c2d4854d007e) (w 0x1f7c3ae87e90032 0x43c8873b0fc6 0x5c027802700be 0x52c0568b668003))) (q (q (w 0x17c00b800102da 0x4a402b805a8003 0x114c3e8401780be 0x1fa449a85ad01ae) (w 0x1bc1ad8b87029e 0x409481d50366 0x400b895b00be 0x16ba000c0010b56)) (q (w 0x3a200cc0010056 0x63402340238346 0x6e2013c09502d2 0x254094801701d2) (w 0x6e200bc0190002 0xae0008019812a 0x4942bf808f0551 0x2c402f895b0a8e))))) (q (q (q (q (w 0x58c0aa80ab02c6 0x194013809502ee 0x5c2d580010056 0x14042b885ae8003) (w 0x6645a340178bb2 0x106400b818903d2 0xec2a6814d032e 0x256c02f81b9028e)) (q (w 0xde02688368057 0x11e56284e5057d 0x108a015c02b0001 0x50202dc1210792) (w 0x6240668419002e 0x5e4ad814d0a9a 0x273c20e8c5b0909 0x16c27d8645026a))) (q (q (w 0x5c21d820f0b5e 0x256c000854d029a 0x5e02f802b011a 0x1402015c0db0285) (w 0xec02dc4190bb2 0x16c015403b8372 0xfc42b0803b019a 0x1534204814d0312)) (q (w 0x256c000801700be 0x170c2df80a88057 0x400b81af0ac2 0xb5c09f403b8056) (w 0x26b423885c90222 0x5341ef8b71041e 0x80c02f854d0812 0x256c00080170876)))) (q (q (q (w 0x5e01d802b009e 0x10ec15480d90191 0x2c40b18155193a 0x67c0d0809502ee) (w 0x400b8089004e 0x3740a882fe802f 0x1bc0298c5b027e 0x2f14547402780be)) (q (w 0x4fc28080c70206 0x15dc17c8c5b0286 0x6ac016402b8876 0x6240ba802b015a) (w 0x4ac0378249004e 0x53420481d50366 0x14051895b0b56 0x9e02f80170002))) (q (q (w 0x1a403280050445 0x1400c8026800b 0x601380170002 0x2002c30d03fd) (w 0x1afc1f040179b56 0x225a00cc0df017e 0x1c8c3f186e900e2 0x15a421d843f0e82)) (q (w 0x260c35d8921084e 0x400b895b02e2 0x4fc1088050804f 0x1ba4655843f1a9a) (w 0xa7c000806d00e2 0x109c4a7402b994e 0x1f8c49a8723112e 0xb614f87ff10ce)))))) (q (q (q (q (q (w 0x22c391835b182d 0x27dc30982ab11b6 0x166401681e102b6 0x33fc3f1403b8ffe) (w 0x1c1c1ad81a70c26 0xc441ce83a302b6 0x166401d830105d2 0x21ca01dc29f0ffe)) (q (w 0xb6016870701ca 0x1f8c59286111059 0x1c1c1ad81a70e46 0xc04188839d0746) (w 0x166414f803b005a 0x1ff43ff8ca70056 0x256c0b880010ad2 0x5c01380010bc6))) (q (q (w 0x2ea015c0011ada 0x43c34a402d87aa 0xbac49f859103ae 0xe4448f809f0ca6) (w 0x15a43b081df04a6 0x16e201dc30d0b32 0x1acc4e385b7005a 0x1c8a016c30d0ca6)) (q (w 0x1664016880d164a 0x15a43b087eb0ffe 0x1942027c56d0002 0xe94028c06106e2) (w 0xfc071870700f6 0xbc40f786e90556 0x9540388865195a 0x22e4027806d04b6)))) (q (q (q (w 0x166418681f3005a 0x1ff43ff87bd194e 0x15a456b87610fd6 0x5c4013856d0002) (w 0x35b4015801712b6 0xae00085e30002 0x146202dc5690001 0x17e213843b087e)) (q (w 0x1860388d150dd1 0x84c213802f0139 0x1722017c29f0b12 0x1a5c25481d7130a) (w 0x26cc3c387630e0e 0xbbc180802f0f7a 0x14e40f987eb0ec2 0x18f430986a70dd2))) (q (q (w 0x56c30b85fd0c2a 0xba041c00100c2 0xb9c48f87bd066a 0x56c30b85fd0106) (w 0x14e40ec8253014e 0x40308d150dd2 0x1f8c26e85d4805f 0x2d1c2a7872306b6)) (q (w 0x20e14f89fb0116 0xd6c12e821500fd 0x20c3de89b304ea 0x18f42fa82f30556) (w 0x184c30a861711b6 0x1ba401780a702b6 0x329c29c80611a2a 0x9c000805b0ffe))))) (q (q (q (q (w 0x5c0158ad702e2 0x178c0008d6d12b6 0xd43de40278002 0xac5c685ae8057) (w 0x256c0b8805b194e 0x9c007816d002e 0x65a013c0011ada 0x113c00f402f842a)) (q (w 0x1a9c07d854b12d6 0x330411486130e0e 0x1c8a00fc6e90002 0x1ff42d7801f0266) (w 0x22c155807300ba 0x78c08c401f8ffe 0x1a5c3108637063a 0x114c4bb81270d2a))) (q (q (w 0x18f446382f303b6 0x3cc30986150d4e 0x16a44b38b6f0d6a 0x1ba4038801f0b62) (w 0x4c56b85690e82 0x11c0df8be30546 0xaac02282d305aa 0x1cc045810100ba)) (q (w 0x256c0008387009a 0x5c01382c3039a 0x12d433581e28027 0x114c463876312ee) (w 0x1ad407986151366 0x1d043f5876112ce 0x7e00085b10f7a 0xcac0408a390845)))) (q (q (q (w 0x11416981bf0b52 0x7c045843f0662 0x96c49287070952 0x1ef43a081df03b6) (w 0x256c0008ad70ffe 0x213412e401f80ba 0xfac2678a0e806b 0x108c21087e3077e)) (q (w 0x1c4374843f05f2 0x2594079803500da 0x1ffc00081ef0e0e 0x7e00f8196806b) (w 0xd6c4b280f310f5 0x401a825b003e 0x5c3de8741004e 0x2c5420f401f8026))) (q (q (w 0x150c0cb4035839a 0x10fc6558d4d006a 0x413a86e904de 0x1ef400b8027003e) (w 0x7e013802f0026 0x9c00f855501d9 0xec12e401f802e 0xc341c886530c62)) (q (w 0x1ec5948050805f 0x1c1c15580e3007e 0xbc465686e900be 0x96c03881ef10ca) (w 0x22e4000874100da 0xe4432c868f0ca6 0xe405b4035861a 0x70c07580ef0092)))))))) (q (q (q (q (q (q (q (w 0x13c0ad809f005e 0x194c56b880d006a 0x5c4ad80010722 0x1ff418687410ec2) (w 0x1ffc00987bd003e 0x9cc12a804e805f 0x1d0400b8001005e 0x7c3fe80130f7a)) (q (w 0x165c2248602805f 0xf845f18c1f032a 0xbc02989830aaa 0x1ef400f87fd061a) (w 0x9c0e6895b0002 0x42b48013002e 0xe7a009c0010bc6 0xaa00fc04d0202))) (q (q (w 0x46b680010ad2 0x9c009816d003e 0x114c54087228027 0x4bc52586131206) (w 0x133c00a8bd0803f 0x2034344861311b6 0x173c2a789c0802b 0x1ea421d84c9178a)) (q (w 0x184c46d80150fc6 0x16a43ff87eb0ada 0x3944f986e8802b 0x400a81571982) (w 0x133c4098832802b 0xe7c3f18301065a 0x16a42cc80150486 0x2b5c00f803f12ce)))) (q (q (q (w 0x4bc4ad87410ffe 0x42b4804d0026 0x307200fc0010bc6 0xd6c2a787e311b6) (w 0xe744fd8b470c26 0x18419a853902b2 0xe82013c29f025e 0x1ff414f812f002a)) (q (w 0x43a087ff004e 0x332c26d8766802b 0x1534391854f07d6 0x541ad80c10a8e) (w 0x9c2d787fd0b32 0x1e5c3a08ca70ffe 0x5c4009812f0002 0x15a44ad801f15ae))) (q (q (w 0x57c0c240158002 0x400a8daa803f 0x404c8962802b 0x249412982f0804f) (w 0x31c050402b8616 0xbe040865111a2 0xcc401783390841 0x10fc01587070952)) (q (w 0xfc4e880270dd2 0x256c56b87bd1302 0x185431e86131206 0x4009812f02b2) (w 0x76c016402b802a 0xac3fe8599000a 0x1d842b68001007e 0x543de87ff0fd6))))) (q (q (q (q (w 0x4c0978159101a 0xb40fe8390800b 0x1ff42cc830d0b6e 0x209432980050b52) (w 0x15b40ac8615101a 0x1ef43ff87eb0ec2 0x16009812f002a 0x87403a80c30135)) (q (w 0xe9432880b90e46 0x108c1df85c5007e 0x1b403886e9087e 0x26042b682c3000a) (w 0x1ffc3f5876112b6 0x4bc00080150f7a 0x166401640058026 0x345401386e88057))) (q (q (w 0x203401587fd014e 0x1fac3b0856d02b2 0x7cc09787bd0ffe 0x1ff412a8778804f) (w 0x14653802700c2 0x5c400a87ff0f7a 0x15a4009800112b6 0x178c0008d6d0002)) (q (w 0x160008dab0002 0x19f408580f90a11 0xef433685af07ae 0x101c23887210b26) (w 0x21e406085e10bba 0x256c00089830aaa 0x4c0008dab002b 0x120c02a4005800a)))) (q (q (q (w 0x16ac002401386ca 0xae1f8813c804f 0x1c8a016c5ad0009 0x2cc3ff8599114a) (w 0x2b5c02b87e308a6 0x256c3fe87bd0fae 0x42b480270146 0x140168009002e)) (q (w 0x146b68000800b 0x24a408b8076800b 0xa8c60789d502da 0x9e0b68929048a) (w 0x104a016cbf10009 0xbe002802d01ea 0x9401b800d012d 0x1414000823f1342))) (q (q (w 0x1040c1829f02da 0x35401387dd0876 0x140b68017005e 0x2bb2012cc8f001b) (w 0x1401684130016 0x44c558400b801a 0x1cec2b3874302fa 0x2d4688402782da)) (q (w 0x9c007819102da 0x2c0008005001a 0x2c0098026805b 0x940008005001a) (w 0xb43a2895f0dae 0x2c051819100ce 0x14007807d001a 0x5740de816e800b)))))) (q (q (q (q (q (w 0x106408f400b800a 0x256c049816b10f2 0x9d4102400d8212 0x1ef43fe87ff0dd2) (w 0x424006816b010a 0x5c002800b0b52 0x13ca009c0010ad2 0x16ba012c4bf0096)) (q (w 0x9448540278006 0x194c32c889d0d1e 0x1ba410e8275071e 0x122c2448405025a) (w 0x9c3ff84cf028a 0x1d843de84530fc6 0x5c002800b0fd6 0x4c01f80010ad2))) (q (q (w 0x16ac07f87e28027 0x4e00980010ad2 0x3f4014801b0361 0x4c04882cd02ce) (w 0x1942009c017000a 0x6e002806900ca 0x1e5c4b381e70ffd 0x1c8c23b85ad002a)) (q (w 0x22740358a30804b 0x1ffc10e848b0d0a 0x9c3cb81451216 0x116c01280090fae) (w 0x1c8c56b84d1077a 0x1fac3b087bd0fc6 0x6c61e812f12b6 0x1400085690026)))) (q (q (q (w 0x10540b34013802e 0x2e6c011401b82da 0x4c00d846b0966 0x6743c24013800a) (w 0x11400c8daa8037 0x166438e4019830e 0x1ffc3fe88130e0e 0x24d42b4801d0fc6)) (q (w 0x400585a90032 0x29a400983c70146 0x67457e4019800a 0x19425d80008047) (w 0x2e22012c00500d2 0x9e05f81150a86 0x1ffc3fe84f70e0d 0x24d42b4801d0fc6))) (q (q (w 0xf40e682bf004e 0x25444458423084e 0x24408683c90036 0x28c00085a9004a) (w 0x1400c80690026 0x6e07b8c628033 0x1d843f184050289 0x24d400d801d8ad2)) (q (w 0xfc0c880010016 0x1400980a30032 0x3f449a801c8037 0x14000801b059a) (w 0x28c00c803f0322 0x51200dc0250026 0x28c01f83a90ec2 0x64449a85690fc6))))) (q (q (q (q (w 0x400c801b0062 0x18ca00cc013000a 0x8c08e80f7192e 0x5940b38021034a) (w 0x640b68013000a 0x1942f880e88037 0x15a41d4401d80d2 0x744be80e300b2)) (q (w 0x24d4097807d02da 0x6400d800f0322 0x3e00080050026 0x3c009c8550975) (w 0x1a4032816d0002 0x3e00c80050036 0x660d981bd0149 0x1ffa00dc19f15f9))) (q (q (w 0x1ba40068275150a 0x36ac3fe87bd0e46 0x6c00085a90ad2 0x47a006c005001e) (w 0x3c21d80010006 0x194c5778a468007 0xc2c49e84db178a 0x1ba438387ff135a)) (q (w 0x1e5c3de872308a6 0x10ec01f800107be 0x16bc001c003001e 0x342b485670086) (w 0x14007801b0002 0x256c015400d8016 0x4ec0438daa8037 0x4c400c81070236)))) (q (q (q (w 0x342d5801b0366 0x3600780050002 0xb3407c843b1b55 0x3c002800d0002) (w 0x59407e800a801b 0x34067842f0336 0x36aa006c00f000a 0x3c0d0800101a2)) (q (w 0x10ec0034019800a 0x2fc4f08019097a 0x400580e101e2 0x331401081a10146) (w 0x1e00780051356 0x8400380cf0015 0x1405189ab198a 0x5b457e4007801e))) (q (q (w 0x2e0028007001a 0x2c38388590f79 0x2942b481bd018a 0x59401081a5166e) (w 0x1c006816d02ce 0x1ba003c001000a 0x71c0de81c9070a 0x1c0348065037e)) (q (w 0x1e4000400b800a 0x81a006c005001e 0xcc05f80150e5a 0x400680a30342) (w 0x360078005000e 0x16a42d585690005 0x3403180110002 0xe00b8005001e))))))) (q (q (q (w 0x7a008c0c10b3d 0x440c980a312b6 0x14003800f0342 0x4412180d08023) (w 0x1400780030342 0x242d74003801a 0x2c04884230792 0x10ec001800d000a)) (q (w 0x57a004c00f002e 0x410380c112b6 0x341dc81a10006 0x3c0048005000e) (w 0xc1218d828017 0x2400681a113c2 0xe0058005001e 0x1a4001819b0025))) (w 0x14007800700ca 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h57 h59 h61 h78 h95 h97 h103 h109 h115 h117 h123 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521677 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4163,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z998 82),(R u34 Z1922 34),Z3412⟩,⟨(R u103 Z333 103),Z1200,(R u123 Z2204 123),Z3737⟩,⟨Z545,Z1394,(R (R Z2482 u111 111) u128 128),Z3929⟩,⟨Z787,(R Z1547 u78 78),Z2904,(R Z4028 u115 115)⟩⟩,⟨⟨(R u65 Z125 65),Z1063,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3491⟩,⟨Z384,Z1227,Z2253,Z3824⟩,⟨Z590,Z1423,Z2597,(R Z3954 u78 78)⟩,⟨Z813,(R (R Z1656 u95 95) u128 128),Z3010,Z4051⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1113 82),Z2051,Z3579⟩,⟨(R u1 Z417 1),(R Z1286 u121 121),(R (R u45 Z2298 45) u47 47),Z3868⟩,⟨Z658,(R (R Z1470 u31 31) u61 61),(R Z2697 u115 115),(R Z3975 u115 115)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1766,(R u123 Z3101 123),Z4077⟩⟩,⟨⟨Z249,Z1158,(R u34 Z2128 34),Z3633⟩,⟨(R (R Z510 u66 66) u78 78),(R u82 Z1334 82),Z2369,Z3904⟩,⟨Z752,Z1503,Z2794,(R Z4005 u115 115)⟩,⟨Z935,(R u98 Z1837 98),(R (R Z3227 u125 125) u128 128),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1008 82),(R u98 Z1937 98),Z3451⟩,⟨Z340,Z1211,Z2224,Z3758⟩,⟨Z551,Z1399,(R Z2487 u128 128),Z3936⟩,⟨Z791,Z1617,(R (R Z2910 u119 119) u128 128),Z4034⟩⟩,⟨⟨(R u65 Z129 65),Z1070,Z2026,Z3500⟩,⟨Z395,Z1234,Z2257,Z3837⟩,⟨Z615,Z1427,(R u55 Z2606 55),(R Z3960 u78 78)⟩,⟨Z823,(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3050 123) 127),Z4058⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1120 82),Z2056,Z3591⟩,⟨(R u65 Z440 65),(R u18 Z1302 18),Z2329,Z3876⟩,⟨(R (R Z669 u78 78) u109 109),Z1479,(R (R u117 Z2749 117) u119 119),Z3981⟩,⟨(R u82 Z903 82),(R u103 Z1790 103),(R Z3123 u128 128),(R Z4091 u115 115)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3649⟩,⟨Z522,Z1349,(R (R Z2380 u78 78) u109 109),(R Z3912 u115 115)⟩,⟨(R (R Z775 u95 95) u111 111),Z1509,(R u63 (R u55 Z2824 55) 63),Z4013⟩,⟨Z951,(R u98 Z1841 98),Z3319,Z4140⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1012 82),(R u98 Z1948 98),Z3460⟩,⟨(R u103 Z344 103),Z1216,Z2233,Z3763⟩,⟨Z558,Z1404,(R u34 (R u18 Z2557 18) 34),(R Z3942 u78 78)⟩,⟨Z795,(R (R Z1631 u31 31) u64 64),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4041⟩⟩,⟨⟨Z172,(R u18 Z1083 18),(R u103 Z2040 103),Z3536⟩,⟨Z402,(R u57 Z1248 57),Z2265,Z3854⟩,⟨Z621,Z1436,Z2655,Z3964⟩,⟨(R Z829 u78 78),(R u98 Z1735 98),Z3071,Z4064⟩⟩,⟨⟨(R u65 Z227 65),Z1135,(R u57 (R u45 Z2070 45) 57),Z3613⟩,⟨(R u65 Z450 65),(R u82 Z1319 82),(R u45 Z2333 45),Z3895⟩,⟨Z695,(R (R Z1495 u95 95) u125 125),Z2767,Z3985⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R (R Z3199 u61 61) u64 64),Z4115⟩⟩,⟨⟨Z308,Z1184,(R u98 Z2160 98),Z3716⟩,⟨Z530,(R (R Z1366 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),(R Z3918 u78 78)⟩,⟨Z779,Z1516,(R u55 Z2862 55),Z4017⟩,⟨(R Z967 u115 115),(R u117 (R u103 Z1894 103) 117),Z3331,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1048 u53 53),(R u103 Z1988 103),Z3465⟩,⟨Z353,Z1223,Z2247,Z3800⟩,⟨Z575,Z1413,(R u98 (R u82 Z2583 82) 98),(R Z3946 u78 78)⟩,⟨Z809,Z1649,(R u57 Z2966 57),Z4046⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1095 18),(R u103 Z2044 103),Z3572⟩,⟨Z406,Z1267,Z2269,Z3861⟩,⟨(R u45 Z633 45),Z1440,Z2691,Z3970⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),(R (R Z3094 u59 59) u64 64),Z4071⟩⟩,⟨⟨(R u65 Z237 65),(R u55 Z1145 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3618⟩,⟨Z471,(R u82 Z1328 82),(R u45 Z2338 45),Z3900⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1499 u95 95) u125 125),(R u117 Z2783 117),Z3995⟩,⟨Z917,(R u98 Z1827 98),Z3223,Z4120⟩⟩,⟨⟨Z329,Z1192,(R (R Z2191 u47 47) u59 59),Z3724⟩,⟨Z541,Z1381,Z2472,Z3923⟩,⟨Z783,Z1533,(R u55 Z2869 55),Z4023⟩,⟨(R u18 Z974 18),(R u34 Z1912 34),Z3339,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4164,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),(R u34 Z1924 34),Z3417⟩,⟨Z334,Z1202,(R u123 Z2216 123),Z3739⟩,⟨Z546,Z1395,(R (R Z2484 u111 111) u128 128),Z3931⟩,⟨Z788,(R Z1551 u78 78),(R (R Z2906 u119 119) u128 128),Z4030⟩⟩,⟨⟨(R u65 Z126 65),(R u117 Z1064 117),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3493⟩,⟨Z385,Z1228,Z2254,Z3830⟩,⟨Z612,Z1424,Z2598,(R (R Z3955 u78 78) u115 115)⟩,⟨Z820,(R (R Z1657 u95 95) u128 128),(R Z3013 u121 121),Z4054⟩⟩,⟨⟨(R u1 Z201 1),(R u82 Z1114 82),Z2052,Z3582⟩,⟨(R u1 Z421 1),Z1288,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3873⟩,⟨(R (R Z666 u78 78) u109 109),(R (R Z1471 u31 31) u61 61),(R u117 Z2736 117),Z3977⟩,⟨(R u18 Z890 18),(R Z1769 u39 39),(R u123 Z3105 123),Z4078⟩⟩,⟨⟨Z261,Z1161,(R u34 Z2132 34),Z3639⟩,⟨Z512,Z1337,(R (R Z2377 u78 78) u109 109),Z3907⟩,⟨Z755,Z1504,Z2805,(R Z4006 u115 115)⟩,⟨Z940,(R u98 Z1838 98),(R Z3229 u128 128),(R Z4135 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1009 82),(R u98 Z1938 98),Z3452⟩,⟨(R u103 Z341 103),Z1212,Z2228,Z3759⟩,⟨Z555,Z1400,(R Z2511 u53 53),Z3938⟩,⟨Z792,(R (R Z1628 u31 31) u64 64),(R Z2911 u128 128),Z4035⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1077 18),Z2028,Z3521⟩,⟨Z399,Z1235,Z2258,Z3840⟩,⟨Z616,Z1428,(R u55 Z2613 55),Z3961⟩,⟨(R Z824 u78 78),(R u34 (R u1 Z1669 1) 34),(R u127 (R u123 Z3051 123) 127),(R Z4059 u115 115)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1121 82),Z2057,Z3593⟩,⟨(R u65 Z443 65),(R u18 Z1303 18),(R u45 Z2330 45),Z3878⟩,⟨(R Z670 u109 109),Z1481,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3982⟩,⟨(R u82 Z906 82),(R (R Z1796 u97 97) u115 115),Z3177,Z4095⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3651⟩,⟨Z524,Z1355,Z2435,Z3914⟩,⟨(R (R Z776 u95 95) u111 111),Z1510,(R u55 (R (R Z2829 u39 39) u53 53) 55),Z4014⟩,⟨Z960,Z1852,Z3325,(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨Z88,Z1021,(R u98 Z1949 98),Z3462⟩,⟨(R u103 Z345 103),Z1217,Z2235,Z3764⟩,⟨Z562,Z1406,(R u34 (R u18 Z2560 18) 34),(R Z3943 u78 78)⟩,⟨Z796,Z1643,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4042⟩⟩,⟨⟨Z175,(R u18 Z1088 18),(R u103 Z2041 103),Z3540⟩,⟨Z403,(R u57 Z1254 57),Z2266,Z3858⟩,⟨(R u45 Z622 45),Z1437,Z2656,Z3965⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),Z3087,Z4065⟩⟩,⟨⟨(R u65 Z231 65),(R u55 Z1136 55),(R u57 (R u45 Z2076 45) 57),Z3614⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),(R u45 Z2335 45),(R Z3896 u78 78)⟩,⟨Z724,(R (R Z1496 u95 95) u125 125),(R Z2776 u53 53),Z3986⟩,⟨(R u82 Z912 82),(R u34 Z1812 34),(R (R Z3200 u61 61) u64 64),Z4116⟩⟩,⟨⟨Z314,Z1187,(R u98 Z2161 98),Z3718⟩,⟨Z531,(R (R Z1367 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3919⟩,⟨Z780,Z1527,(R u55 Z2863 55),Z4018⟩,⟨Z970,(R u34 Z1906 34),Z3333,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1051,(R u103 Z1991 103),Z3467⟩,⟨Z356,Z1224,Z2249,Z3816⟩,⟨Z581,Z1418,(R u98 (R u82 Z2586 82) 98),(R Z3947 u78 78)⟩,⟨Z810,(R Z1653 u95 95),Z2991,Z4048⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1103 82),(R u103 Z2045 103),Z3574⟩,⟨(R u1 Z408 1),Z1273,Z2271,Z3863⟩,⟨(R u45 Z634 45),Z1444,Z2692,Z3972⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),(R (R Z3096 u59 59) u64 64),Z4072⟩⟩,⟨⟨(R u65 Z238 65),(R u55 Z1148 55),Z2117,Z3619⟩,⟨(R Z483 u2 2),(R u82 Z1329 82),(R u45 Z2339 45),Z3901⟩,⟨(R (R Z749 u31 31) u47 47),Z1500,(R u117 Z2787 117),Z3996⟩,⟨Z922,(R u98 Z1828 98),(R (R Z3224 u125 125) u128 128),Z4122⟩⟩,⟨⟨(R u103 Z330 103),Z1196,(R (R Z2193 u47 47) u59 59),Z3726⟩,⟨Z542,(R u123 Z1383 123),Z2474,Z3924⟩,⟨Z784,Z1535,Z2897,Z4025⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),Z3341,(R Z4154 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4167,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),(R u98 Z1932 98),Z3424⟩,⟨(R u103 Z335 103),Z1205,(R Z2218 u111 111),Z3741⟩,⟨Z547,Z1397,(R (R Z2485 u111 111) u128 128),Z3933⟩,⟨Z789,(R Z1552 u78 78),(R (R Z2907 u119 119) u128 128),Z4032⟩⟩,⟨⟨(R u65 Z127 65),(R u117 Z1065 117),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3495⟩,⟨Z386,Z1229,Z2255,Z3833⟩,⟨Z613,Z1425,(R u55 Z2600 55),(R Z3957 u78 78)⟩,⟨Z821,(R u34 (R u1 Z1663 1) 34),(R Z3015 u121 121),Z4056⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1115 82),Z2054,Z3587⟩,⟨(R u65 Z434 65),(R u18 Z1297 18),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3874⟩,⟨(R (R Z667 u78 78) u109 109),(R (R Z1473 u31 31) u61 61),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3979⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1777 103),(R u123 Z3106 123),Z4081⟩⟩,⟨⟨Z262,Z1167,(R u34 Z2135 34),Z3641⟩,⟨Z518,Z1341,(R (R Z2378 u78 78) u109 109),Z3909⟩,⟨(R (R Z773 u95 95) u111 111),Z1506,(R u63 (R u55 Z2811 55) 63),Z4009⟩,⟨Z948,(R u98 Z1839 98),Z3317,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1010 82),(R u98 Z1942 98),Z3456⟩,⟨(R u103 Z342 103),Z1213,Z2229,Z3760⟩,⟨Z556,Z1401,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3939⟩,⟨Z793,(R (R Z1629 u31 31) u64 64),(R u57 Z2922 57),Z4036⟩⟩,⟨⟨Z139,(R u18 Z1081 18),Z2031,Z3524⟩,⟨Z400,Z1236,Z2261,Z3841⟩,⟨Z617,Z1432,Z2647,Z3962⟩,⟨(R Z825 u78 78),(R u34 Z1719 34),(R u127 (R u123 Z3063 123) 127),Z4061⟩⟩,⟨⟨(R u1 Z213 1),Z1129,Z2063,Z3595⟩,⟨(R u65 Z446 65),Z1311,(R u45 Z2331 45),Z3879⟩,⟨Z692,Z1490,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3983⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),Z3195,Z4099⟩⟩,⟨⟨Z300,(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3661⟩,⟨Z525,(R (R Z1363 u31 31) u59 59),Z2448,Z3916⟩,⟨Z777,Z1513,Z2859,Z4015⟩,⟨(R Z965 u115 115),(R (R Z1875 u39 39) u53 53),Z3327,(R Z4142 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1023,(R u98 Z1950 98),Z3463⟩,⟨(R u103 Z346 103),Z1218,Z2240,Z3773⟩,⟨Z564,Z1407,(R u34 (R u18 Z2561 18) 34),(R Z3944 u78 78)⟩,⟨Z797,Z1644,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4043⟩⟩,⟨⟨Z185,(R u18 Z1089 18),(R u103 Z2042 103),Z3546⟩,⟨Z404,Z1262,Z2267,Z3859⟩,⟨(R u45 Z628 45),Z1438,Z2670,Z3966⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),(R (R Z3092 u59 59) u64 64),Z4068⟩⟩,⟨⟨(R u65 Z232 65),(R u55 Z1139 55),Z2094,Z3615⟩,⟨Z455,(R u82 Z1323 82),(R u45 Z2336 45),Z3897⟩,⟨Z735,(R (R Z1497 u95 95) u125 125),(R u117 Z2781 117),Z3987⟩,⟨(R u82 Z914 82),(R u34 Z1813 34),(R (R Z3201 u61 61) u64 64),Z4117⟩⟩,⟨⟨Z317,Z1190,Z2166,Z3719⟩,⟨Z536,(R u123 Z1371 123),(R (R Z2460 u47 47) u64 64),Z3921⟩,⟨Z781,Z1528,(R u55 Z2865 55),Z4019⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),Z3335,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u117 Z1053 117),(R u103 Z1997 103),Z3488⟩,⟨Z378,Z1225,Z2250,Z3817⟩,⟨Z584,Z1420,(R u98 (R u82 Z2587 82) 98),(R Z3950 u78 78)⟩,⟨Z811,(R (R Z1654 u95 95) u128 128),Z3003,Z4049⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1107 82),(R u103 Z2046 103),Z3575⟩,⟨(R u1 Z411 1),(R Z1283 u121 121),Z2273,Z3864⟩,⟨(R u45 Z638 45),Z1447,(R Z2695 u115 115),Z3973⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z3099 123),(R Z4073 u115 115)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1150 u31 31),(R u34 Z2119 34),Z3620⟩,⟨Z488,(R u82 Z1331 82),Z2345,Z3902⟩,⟨(R (R Z750 u31 31) u47 47),Z1501,(R u117 Z2788 117),Z3999⟩,⟨Z926,(R u98 Z1829 98),(R (R Z3225 u125 125) u128 128),Z4123⟩⟩,⟨⟨Z331,Z1197,(R (R Z2195 u47 47) u59 59),Z3733⟩,⟨Z543,(R u123 Z1387 123),Z2476,Z3925⟩,⟨Z785,Z1539,Z2898,Z4026⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),Z3395,(R Z4156 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1007 82),(R u98 Z1936 98),Z3439⟩,⟨(R u103 Z336 103),Z1210,Z2223,Z3756⟩,⟨Z550,Z1398,(R (R Z2486 u111 111) u128 128),(R Z3934 u115 115)⟩,⟨Z790,Z1606,(R (R Z2909 u119 119) u128 128),Z4033⟩⟩,⟨⟨(R u65 Z128 65),(R u117 Z1069 117),Z2011,Z3496⟩,⟨Z387,Z1231,Z2256,Z3835⟩,⟨Z614,Z1426,(R u55 Z2601 55),(R Z3959 u78 78)⟩,⟨Z822,(R u34 (R u1 Z1666 1) 34),(R Z3016 u121 121),Z4057⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1119 82),Z2055,Z3589⟩,⟨(R u65 Z437 65),(R u18 Z1299 18),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3875⟩,⟨(R (R Z668 u78 78) u109 109),Z1478,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3980⟩,⟨(R u82 Z902 82),(R u103 Z1779 103),Z3111,Z4085⟩⟩,⟨⟨Z289,(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),Z3644⟩,⟨Z519,Z1343,(R (R Z2379 u78 78) u109 109),Z3911⟩,⟨(R (R Z774 u95 95) u111 111),Z1508,(R u63 (R u55 Z2815 55) 63),Z4010⟩,⟨Z949,(R u98 Z1840 98),Z3318,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1011 82),(R u98 Z1943 98),Z3458⟩,⟨Z343,Z1215,Z2230,Z3762⟩,⟨Z557,Z1403,(R u34 (R u18 Z2551 18) 34),(R Z3940 u78 78)⟩,⟨Z794,(R (R Z1630 u31 31) u64 64),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4039⟩⟩,⟨⟨Z141,(R u18 Z1082 18),(R u103 Z2039 103),Z3525⟩,⟨Z401,(R u57 Z1242 57),Z2262,Z3848⟩,⟨Z618,Z1433,Z2652,Z3963⟩,⟨(R Z827 u78 78),(R u34 (R Z1729 u2 2) 34),(R u123 (R (R Z3068 u115 115) u121 121) 123),Z4063⟩⟩,⟨⟨(R u65 Z225 65),(R u55 Z1133 55),Z2064,Z3596⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),(R u45 Z2332 45),Z3881⟩,⟨Z694,(R Z1494 u95 95),Z2753,Z3984⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),(R (R Z3198 u61 61) u64 64),Z4101⟩⟩,⟨⟨Z302,Z1182,(R u98 Z2158 98),Z3670⟩,⟨Z529,(R (R Z1364 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3917⟩,⟨Z778,Z1515,(R u55 Z2860 55),Z4016⟩,⟨(R Z966 u115 115),(R u117 (R u103 Z1881 103) 117),Z3328,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1046 u53 53),(R u103 Z1985 103),Z3464⟩,⟨Z347,Z1222,Z2242,Z3774⟩,⟨Z565,Z1412,(R u98 (R u82 Z2577 82) 98),(R Z3945 u78 78)⟩,⟨Z808,Z1646,Z2965,(R Z4044 u115 115)⟩⟩,⟨⟨Z187,(R u18 Z1094 18),(R u103 Z2043 103),Z3564⟩,⟨Z405,Z1264,Z2268,Z3860⟩,⟨(R u45 Z631 45),Z1439,Z2690,Z3967⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),(R (R Z3093 u59 59) u64 64),Z4070⟩⟩,⟨⟨(R u65 Z233 65),(R u55 Z1142 55),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3616⟩,⟨Z459,(R u82 Z1325 82),(R u45 Z2337 45),Z3899⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1498 u125 125),(R u117 Z2782 117),Z3988⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),Z3222,(R Z4118 u115 115)⟩⟩,⟨⟨Z328,Z1191,Z2170,Z3722⟩,⟨Z539,(R u123 Z1376 123),(R Z2461 u64 64),Z3922⟩,⟨Z782,Z1530,(R u55 Z2866 55),Z4020⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z3337,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u117 Z1058 117),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3489⟩,⟨Z379,Z1226,Z2252,Z3823⟩,⟨Z588,Z1421,(R u55 Z2595 55),(R Z3952 u78 78)⟩,⟨Z812,(R (R Z1655 u95 95) u128 128),Z3004,Z4050⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1109 82),(R u103 Z2047 103),Z3578⟩,⟨(R u1 Z415 1),(R Z1285 u121 121),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3866⟩,⟨Z656,(R (R Z1469 u31 31) u61 61),(R Z2696 u115 115),Z3974⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,(R u123 Z3100 123),Z4075⟩⟩,⟨⟨Z244,Z1156,(R u34 Z2125 34),Z3632⟩,⟨Z489,(R u82 Z1332 82),Z2367,Z3903⟩,⟨Z751,Z1502,Z2793,Z4000⟩,⟨Z934,(R u98 Z1836 98),(R (R Z3226 u125 125) u128 128),Z4133⟩⟩,⟨⟨Z332,Z1199,(R (R Z2196 u47 47) u59 59),Z3735⟩,⟨Z544,(R Z1388 u95 95),Z2479,Z3926⟩,⟨Z786,Z1541,Z2901,Z4027⟩,⟨(R u82 Z997 82),(R u34 Z1918 34),Z3399,(R Z4157 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
