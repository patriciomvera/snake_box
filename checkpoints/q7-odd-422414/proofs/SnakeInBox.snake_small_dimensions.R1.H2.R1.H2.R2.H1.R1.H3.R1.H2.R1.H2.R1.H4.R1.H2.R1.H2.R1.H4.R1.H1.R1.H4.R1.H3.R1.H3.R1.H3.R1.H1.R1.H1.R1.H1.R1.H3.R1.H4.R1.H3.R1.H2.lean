import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2394391 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 117658348077086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875364007) (lf 14564335817) (lf 6644457523)) (node (node (lf 81605370723237347941498886) (lf 16107044931) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96768768688270) (lf 114912858284177) (lf 3522833)) (node (lf 30238650327047) (lf 31339772796951) (lf 14564384981) (lf 3342667)) (node (lf 1288081172555055126) (lf 4094009373) (lf 127008828350631) (lf 3391869))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 5436448843) (lf 66527500640313)) (node (node (lf 7600770206283894702214) (lf 15436914790) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 62125695639569) (lf 14295916691) (lf 3326245)) (node (lf 118209782210711) (lf 35737953558553) (lf 1810635) (lf 3473751)) (node (lf 1581215) (lf 106115490054320) (lf 108807751488355205353373736) (lf 95667175669776))) (node (node (node (lf 2885902347) (lf 113261375242286) (lf 2885902347) (lf 2885902347)) (lf 94569476931722) (lf 1695823) (lf 1711438234930479164)) (node (lf 1812111379) (lf 132504104607889) (lf 16443416725) (lf 3408183)) (node (lf 12416393367) (lf 106115288719513) (lf 14832738461) (lf 3178857)) (node (lf 811043) (lf 56630151028807) (lf 1630362445917470762) (lf 100065759117336))) (node (node (node (lf 774704907479523466) (lf 131953610063926) (lf 774704907479523466) (lf 774704907479523466)) (lf 15906349229) (lf 114363102478478) (lf 3260675)) (node (lf 86321931657363) (lf 3825639475) (lf 119311441649815) (lf 3473729)) (node (lf 10671579275) (lf 172627352436762) (lf 827491) (lf 3539313)) (node (lf 1368103) (lf 1035945575865450695) (lf 62129722499121) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 10604068894) (lf 1204363) (lf 1204363)) (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 203416228479026)) (node (node (lf 113809185431687) (lf 15369617486) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622125) (lf 16174948557) (lf 3391773)) (node (lf 84023517546404981246148614) (lf 1396146124410372118) (lf 14564384921) (lf 3457359)) (node (lf 10671579287) (lf 105565801250972) (lf 127558852591782) (lf 3359103))) (node (node (node (lf 13355901063) (lf 1876131) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 5436448781) (lf 13872528070709319761976)) (node (node (lf 44531361882121) (lf 16108003440) (lf 44531361882121) (lf 44531361882121)) (lf 97318524526737) (lf 6241820755) (lf 3309867)) (node (lf 7896026205551489900690) (lf 66524816023605) (lf 1663131) (lf 3244381)) (node (lf 12953297041) (lf 811075) (lf 136904835915977) (lf 117657408552976))) (node (node (node (lf 9597722763) (lf 126455514972206) (lf 9597722763) (lf 9597722763)) (lf 4094009387) (lf 52232104534087) (lf 25636634718)) (node (lf 5570256915) (lf 8855301943827497287824) (lf 52232775721031) (lf 3522871)) (node (lf 1269787) (lf 136902151184565) (lf 1576312102153994270) (lf 3359083)) (node (lf 1859747) (lf 56630687883271) (lf 7584194667) (lf 10201374744))) (node (node (node (lf 43431850270731) (lf 117660629778496) (lf 43431850270731) (lf 43431850270731)) (lf 26941189349391) (lf 62127843434573) (lf 3350935)) (node (lf 17044108140563) (lf 4094074901) (lf 118761685926038) (lf 3178821)) (node (lf 51131384569883) (lf 4362575917) (lf 1876195) (lf 3473779)) (node (lf 30239724199943) (lf 1035945575865442438) (lf 13577380161132188794928) (lf 15369207836)))) (node (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 12175202411205714526218) (lf 958549)) (node (node (lf 96217938911371) (lf 136353267253326) (lf 96217938911371) (lf 96217938911371)) (lf 35737416622097) (lf 16174948497) (lf 3473695)) (node (lf 118208171548823) (lf 828762948696850582) (lf 14564368537) (lf 3211601)) (node (lf 10671595673) (lf 70922862534705) (lf 62129454243913) (lf 3473791))) (node (node (node (lf 22541666230281) (lf 1335402) (lf 22541666230281) (lf 22541666230281)) (lf 58827026571307) (lf 15906480331) (lf 136905573990584)) (node (node (lf 9731956877) (lf 131956831289446) (lf 9731956877) (lf 9731956877)) (lf 132503030849705) (lf 14564368595) (lf 3457327)) (node (lf 31337759301641) (lf 66524279021593) (lf 6241755165) (lf 3514795)) (node (lf 1253521) (lf 1745097) (lf 132506789159081) (lf 9664544784))) (node (node (node (lf 11476787339) (lf 105565330604086) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 12322848423588720590862) (lf 8658034801)) (node (lf 14161207443) (lf 434227) (lf 52232641470487) (lf 3440955)) (node (lf 1946378259) (lf 9150418326558640242840) (lf 1777873) (lf 3539307)) (node (lf 1482915) (lf 127007486189767) (lf 7584194605) (lf 131951596797976))) (node (node (node (lf 25840603766799) (lf 12885770304) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899384334) (lf 62127843418129) (lf 3514795)) (node (lf 30238650343447) (lf 12685058227) (lf 66526426882133) (lf 3293509)) (node (lf 10478164998020038606860) (lf 499765) (lf 1892455) (lf 3408249)) (node (lf 88858040197222780681601030) (lf 7047028807) (lf 132506789224625) (lf 136349911810076)))) (node (node (node (node (lf 4764852231) (lf 12886237248) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 13758980235) (lf 136905641074869)) (node (node (lf 113810124955783) (lf 14362165334) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446957) (lf 5839151123) (lf 3195173)) (node (lf 118208171532435) (lf 100617260679318) (lf 9150562459341049888920) (lf 3342675)) (node (lf 10671562897) (lf 1441222253865271344) (lf 66528037642313) (lf 85771570872336))) (node (node (node (lf 900812294652559497) (lf 16644333688) (lf 900812294652559497) (lf 900812294652559497)) (lf 7181000715) (lf 14027432077) (lf 8657805373)) (node (node (lf 11879456909) (lf 136355548954736) (lf 11879456909) (lf 11879456909)) (lf 106114751766673) (lf 14832836821) (lf 3211569)) (node (lf 10330573011789929414664) (lf 106115288719541) (lf 1810589) (lf 3424615)) (node (lf 1335331) (lf 1876181) (lf 9150666052578913616040) (lf 86871619387416))) (node (node (node (lf 13624500363) (lf 12214640694) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 114912858267791) (lf 3187075)) (node (lf 7748434236364146507923) (lf 100617462112403) (lf 12617996333166656798742) (lf 3350935)) (node (lf 10671595675) (lf 4093992987) (lf 106993846205060452603936802) (lf 3408241)) (node (lf 1482925) (lf 127008023109831) (lf 131957302001836) (lf 10940022812))) (node (node (node (lf 43432789794827) (lf 14362001475) (lf 43432789794827) (lf 43432789794827)) (lf 97318524477583) (lf 132505178595533) (lf 3244303)) (node (lf 47832447000599) (lf 16443187381) (lf 66526426882073) (lf 3424585)) (node (lf 17044242358287) (lf 4362575925) (lf 1612345848116297766) (lf 3539321)) (node (lf 127005338443943) (lf 99135754527527676485877768) (lf 132506722107568) (lf 100066161770526))))) (node (node (node (node (node (lf 1138823) (lf 10604027934) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 15638077641) (lf 203417436569682)) (node (node (lf 87420906365067) (lf 16643981379) (lf 87420906365067) (lf 87420906365067)) (lf 96768768655502) (lf 16174948559) (lf 3211543)) (node (lf 47830836371463) (lf 1396146674501828646) (lf 136903762043093) (lf 3359055)) (node (lf 1288081172555055118) (lf 106115557138589) (lf 127558852821190) (lf 3416479))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (lf 15637749927) (lf 6241755211) (lf 13872528070710125199448)) (node (node (lf 7600842263877932630150) (lf 868453) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 62126769446929) (lf 14430134419) (lf 3162407)) (node (lf 118209782145159) (lf 66524816023607) (lf 1728715) (lf 3490135)) (node (lf 10537345169) (lf 581699) (lf 136905372803303) (lf 100065222246416))) (node (node (node (lf 5033385995) (lf 117659421818926) (lf 5033385995) (lf 5033385995)) (lf 95668988559498) (lf 44535523139655) (lf 1711438234930348092)) (node (lf 1812127763) (lf 7084346957107568115856) (lf 1761367) (lf 3424567)) (node (lf 14563877015) (lf 136902151184567) (lf 6376054863) (lf 3211625)) (node (lf 1368227) (lf 56630687948871) (lf 1630362445917274154) (lf 105563317338136))) (node (node (node (lf 918820095555379338) (lf 136351656640566) (lf 918820095555379338) (lf 918820095555379338)) (lf 8707709976289488486540) (lf 114363102445710) (lf 3285391)) (node (lf 99516339626131) (lf 7852171315) (lf 118211661586583) (lf 3506497)) (node (lf 711654513434574986) (lf 172626681348122) (lf 860261) (lf 3359091)) (node (lf 30239724216359) (lf 963883583378350214) (lf 62129454063665) (lf 113260167282716)))) (node (node (node (node (lf 1335435) (lf 131951999451166) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 1663051) (lf 2007157)) (node (node (lf 96217938927759) (lf 126457662455886) (lf 96217938927759) (lf 96217938927759)) (lf 26941189365777) (lf 14027432081) (lf 3359007)) (node (lf 100615582834835) (lf 101717107957927) (lf 136903762043081) (lf 3490127)) (node (lf 10671579279) (lf 103915929829532) (lf 127008761233574) (lf 3383707))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123400) (lf 7315628109) (lf 136904835801273)) (node (node (lf 10035244958226898321416) (lf 16643981413) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 132503030849709) (lf 7852433491) (lf 3359023)) (node (lf 7896026202252887867526) (lf 66524279119897) (lf 120960373571738) (lf 3342685)) (node (lf 1286289) (lf 630857) (lf 136904835915945) (lf 9664503824))) (node (node (node (lf 10403029131) (lf 11677810734) (lf 10403029131) (lf 10403029131)) (lf 7315234859) (lf 12322848423588720623686) (lf 1056889)) (node (lf 5570453523) (lf 8855301943827363070096) (lf 52232775720983) (lf 3211577)) (node (lf 17044376608787) (lf 136902151184553) (lf 14832836817) (lf 3391851)) (node (lf 10773348927599370633250) (lf 98530627489893313900199942) (lf 7315742797) (lf 15369175064))) (node (node (node (lf 17043571204103) (lf 12885729344) (lf 17043571204103) (lf 17043571204103)) (lf 26941189316623) (lf 62127843434569) (lf 3416479)) (node (lf 30238247673875) (lf 7852236853) (lf 118761685827734) (lf 3195205)) (node (lf 10478020865789331144716) (lf 4362575901) (lf 1908965) (lf 3539315)) (node (lf 56628540203047) (lf 1646665) (lf 13577380161131920359472) (lf 126454307012636)))) (node (node (node (node (lf 1006706695) (lf 12214255651) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 12175328511995280900106) (lf 958517)) (node (node (lf 113810124955787) (lf 14362124374) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446959) (lf 8855378520966094717072) (lf 3490079)) (node (lf 100615582834823) (lf 101167352135846) (lf 16711885001) (lf 3162451)) (node (lf 10671595665) (lf 11806492703664571351088) (lf 62129454243881) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 16107044899) (lf 40133852274697) (lf 40133852274697)) (lf 7181017131) (lf 13758980237) (lf 136904768684216)) (node (node (lf 9731956873) (lf 136354877866086) (lf 9731956873) (lf 9731956873)) (lf 106114751783057) (lf 14832804051) (lf 3506479)) (node (lf 48929945346057) (lf 94298575369917379513745432) (lf 1567303803253391388) (lf 3162467)) (node (lf 1581209) (lf 1876169) (lf 136904835670185) (lf 131951059927056))) (node (node (node (lf 13624270987) (lf 12214362166) (lf 13624270987) (lf 13624270987)) (lf 11879686315) (lf 12322848423038629232654) (lf 8658034753)) (node (lf 12013756563) (lf 3691405331) (lf 12617996333166656897094) (lf 3473723)) (node (lf 1946378251) (lf 9150449853405299277976) (lf 14765719760) (lf 3244397)) (node (lf 1417385) (lf 113812943986823) (lf 110016382146554406048989228) (lf 136349643374616))) (node (node (node (lf 43432789811215) (lf 131954281152576) (lf 43432789811215) (lf 43432789811215)) (lf 1360112928808026126) (lf 62127843385361) (lf 3547567)) (node (lf 47830836387863) (lf 16443154611) (lf 48934106603545) (lf 3342661)) (node (lf 10537361549) (lf 4094009373) (lf 57731273482279) (lf 3424633)) (node (lf 88859811084653856798556166) (lf 5973352521) (lf 132506990739664) (lf 10603487262)))) (node (node (node (node (lf 2617434119) (lf 1335363) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 13893197963) (lf 134705476960436)) (node (node (lf 113811198697607) (lf 131955757547606) (lf 113811198697607) (lf 113811198697607)) (lf 62125695672337) (lf 12470386349580669698066) (lf 3227941)) (node (lf 118209782145171) (lf 1515577) (lf 14832787659) (lf 3359063)) (node (lf 1302681) (lf 12953559225) (lf 66528037642281) (lf 86871082516496))) (node (node (node (lf 1138699) (lf 100067235512366) (lf 1138699) (lf 1138699)) (lf 90068884478223274941366282) (lf 15906611405) (lf 7852630077)) (node (lf 114910844559501) (lf 132504104607917) (lf 16443449557) (lf 3244337)) (node (lf 10330573028832560988180) (lf 101717107974297) (lf 14832803997) (lf 3457383)) (node (lf 319523) (lf 125358554317000) (lf 59930564976683) (lf 10200834072))) (node (node (node (lf 7453250302387237781643) (lf 15369420854) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686285) (lf 113813078204559) (lf 3195139)) (node (lf 15944596496403) (lf 100067639189666) (lf 12617996332616565440534) (lf 3375425)) (node (lf 10537361555) (lf 3422904347) (lf 126459139874978) (lf 3441009)) (node (lf 1876141) (lf 118211393151111) (lf 130307430383788) (lf 95667980976156))) (node (node (node (lf 25840603750407) (lf 1876035) (lf 25840603750407) (lf 25840603750407)) (lf 96218744414351) (lf 114912858316945) (lf 3375377)) (node (lf 30238650327059) (lf 16443220149) (lf 66526426865689) (lf 3490121)) (node (lf 52228882915351) (lf 4362575917) (lf 1612345848116068390) (lf 3187075)) (node (lf 100616656707719) (lf 14027399367) (lf 1085497268139327664) (lf 105563719991326))))) (node (node (node (node (node (lf 1204359) (lf 15369224222) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 15638143177) (lf 203417436569650)) (node (node (lf 96216999387275) (lf 117661569302606) (lf 96216999387275) (lf 96216999387275)) (lf 96218677297294) (lf 14027448465) (lf 3424537)) (node (lf 47832447049751) (lf 1396146674501828630) (lf 14564384969) (lf 3408207)) (node (lf 1288081172555022350) (lf 106115557073053) (lf 127558852821158) (lf 3441021))) (node (node (node (lf 13355835527) (lf 1876003) (lf 13355835527) (lf 13355835527)) (lf 12416589993) (lf 7315497035) (lf 13872528070710125199416)) (node (node (lf 7600842271574581174410) (lf 1876074) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 91882494582086001678942224) (lf 117661972979858) (lf 3309863)) (node (lf 6715326495144419672198) (lf 66524279136281) (lf 14161633435) (lf 3539287)) (node (lf 12953297049) (lf 614467) (lf 132506789404873) (lf 105562780467216))) (node (node (node (lf 5033517067) (lf 11677769774) (lf 5033517067) (lf 5033517067)) (lf 1417261) (lf 52232238784587) (lf 1711438234393477180)) (node (lf 3422740499) (lf 8855234388183685070992) (lf 52232775721043) (lf 3473719)) (node (lf 12416393353) (lf 136901614297257) (lf 6376054815) (lf 3309929)) (node (lf 1400995) (lf 47834057990151) (lf 1630361895557480490) (lf 113259898847256))) (node (node (node (lf 1171471) (lf 12885450816) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 113813011087502) (lf 3293443)) (node (lf 954862087519273109) (lf 4094107701) (lf 118761685926086) (lf 3522881)) (node (lf 1286173) (lf 1548349) (lf 893029) (lf 3391859)) (node (lf 56628003282983) (lf 1035941177416278150) (lf 13577380161132188991568) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 136350046027806) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 58829174317131) (lf 991349)) (node (node (lf 113810124972175) (lf 13825294414) (lf 113810124972175) (lf 113810124972175)) (lf 35737416622121) (lf 16174948553) (lf 3408159)) (node (lf 118207768879251) (lf 101717107859607) (lf 136903762043033) (lf 3539279)) (node (lf 10671546511) (lf 1581121) (lf 1908841) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 15436374118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400875) (lf 14027432139) (lf 136905574121688)) (node (node (lf 10035389090457605750796) (lf 16644874360) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 106114751783081) (lf 6241853525) (lf 3408175)) (node (lf 7896026205551489900678) (lf 66524816023593) (lf 1810525) (lf 3318163)) (node (lf 1581213) (lf 11953940565911115726914) (lf 136905372803273) (lf 15369109520))) (node (node (node (lf 11476770955) (lf 131953073193006) (lf 11476770955) (lf 11476770955)) (lf 4094042157) (lf 12322785372643846045710) (lf 1056881)) (node (lf 10403111059) (lf 1466419) (lf 48934106488855) (lf 3359035)) (node (lf 17044376608779) (lf 136902151184537) (lf 1810649) (lf 3441003)) (node (lf 1384611) (lf 98531217821732469624815622) (lf 7315742765) (lf 126454038577176))) (node (node (node (lf 25839664226311) (lf 15369502784) (lf 25839664226311) (lf 25839664226311)) (lf 1360113478899417126) (lf 44535523123217) (lf 3449251)) (node (lf 47830433718291) (lf 93091568025198314593337364) (lf 118211594469526) (lf 3227973)) (node (lf 10478164980977407000588) (lf 532541) (lf 1941733) (lf 3252619)) (node (lf 56628003266567) (lf 5436416071) (lf 132507057856721) (lf 10469851164)))) (node (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 13893214411) (lf 8121131093)) (node (node (lf 113811198697611) (lf 15369683030) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688721) (lf 1728595) (lf 3522847)) (node (lf 118209782161559) (lf 101167352135830) (lf 14564270233) (lf 3277139)) (node (lf 12953313437) (lf 1441222253865304120) (lf 66527500755017) (lf 3539327))) (node (node (node (lf 756688309946753158) (lf 16107462768) (lf 756688309946753158) (lf 756688309946753158)) (lf 7181033515) (lf 14832771277) (lf 1121530463204868280)) (node (node (lf 11879456911) (lf 16107044970) (lf 11879456911) (lf 11879456911)) (lf 132504104607919) (lf 16443416787) (lf 3522863)) (node (lf 48932092846089) (lf 94300641405253634983526424) (lf 1810645) (lf 3359079)) (node (lf 1581201) (lf 1745101) (lf 8855486620552901755048) (lf 136349106503696))) (node (node (node (lf 11476885643) (lf 113261912113206) (lf 11476885643) (lf 11476885643)) (lf 12684992683) (lf 114912858300615) (lf 8657969217)) (node (lf 14161240211) (lf 450611) (lf 12617996333166656897046) (lf 3506491)) (node (lf 2080595987) (lf 4094058539) (lf 1859683) (lf 3285391)) (node (lf 1482921) (lf 127008023060679) (lf 132507057627309) (lf 86871887822876))) (node (node (node (lf 43433863553039) (lf 136352327729216) (lf 43433863553039) (lf 43433863553039)) (lf 97318524510375) (lf 12396716465226540220488) (lf 3383707)) (node (lf 30238247673863) (lf 12685090997) (lf 66526426882121) (lf 3211591)) (node (lf 12684861589) (lf 499757) (lf 57731273252903) (lf 3449251)) (node (lf 88859811120682653817520134) (lf 7047094345) (lf 132506990739632) (lf 10940039198)))) (node (node (node (node (lf 4765048839) (lf 13825064995) (lf 4765048839) (lf 4765048839)) (lf 7046766601) (lf 113263389532298) (lf 2039929)) (node (node (lf 113811198828687) (lf 136353804124246) (lf 113811198828687) (lf 113811198828687)) (lf 35737416572945) (lf 14430150867) (lf 3260709)) (node (lf 100615985488007) (lf 35737953558581) (lf 1810643) (lf 3408215)) (node (lf 12953313425) (lf 12953559217) (lf 108807456308923179341512744) (lf 9663963152))) (node (node (node (lf 1812062219) (lf 105564793733166) (lf 1812062219) (lf 1812062219)) (lf 96218878664843) (lf 15906480269) (lf 7315628093)) (node (lf 14027202705) (lf 132504104607913) (lf 14564368533) (lf 3375413)) (node (lf 10330573028832560988168) (lf 136901614297269) (lf 14832738461) (lf 3506535)) (node (lf 352291) (lf 1630279) (lf 58830516477995) (lf 10939990040))) (node (node (node (lf 15944059559947) (lf 126456051843126) (lf 15944059559947) (lf 15944059559947)) (lf 15906250925) (lf 114363102478534) (lf 3227907)) (node (lf 29139004497941) (lf 98968060313746) (lf 119311441748167) (lf 3408193)) (node (lf 10537361547) (lf 172627352502314) (lf 15302680738) (lf 3457393)) (node (lf 1876149) (lf 127007486173319) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 43432789794823) (lf 15435874371) (lf 43432789794823) (lf 43432789794823)) (lf 96768768688294) (lf 14027448521) (lf 3457297)) (node (lf 47830836371475) (lf 9002857885867424759956) (lf 66526426767385) (lf 3162443)) (node (lf 52228882915343) (lf 4362575901) (lf 1612345298024710182) (lf 3219847)) (node (lf 127005875314855) (lf 14564270279) (lf 7852548179) (lf 10603749406))))) (node (node (node (node (node (lf 1335431) (lf 126454441230366) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 14564270217) (lf 203417436438578)) (node (node (lf 113809185431691) (lf 13825253454) (lf 113809185431691) (lf 113809185431691)) (lf 1450033) (lf 132505178595473) (lf 3490073)) (node (lf 47832446984199) (lf 1396146674501730326) (lf 16711885015) (lf 3440975)) (node (lf 10551960965571011592206) (lf 105565801316508) (lf 1044962122311188646) (lf 3539325))) (node (node (node (lf 11208417415) (lf 1335397) (lf 11208417415) (lf 11208417415)) (lf 15637815465) (lf 6241787981) (lf 13872528070710125068344)) (node (node (lf 7600842271574581174406) (lf 16107044965) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 106114751783085) (lf 1744981) (lf 3244331)) (node (lf 7895918115861830975622) (lf 35737953542169) (lf 1728667) (lf 3277145)) (node (lf 1286297) (lf 680003) (lf 132506789404841) (lf 113259361976336))) (node (node (node (lf 80396297311661228071944203) (lf 15369355310) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 3288703019) (lf 44535523106831) (lf 1056863)) (node (lf 3422773267) (lf 8855301943827497320592) (lf 48934106587207) (lf 3506487)) (node (lf 14564139161) (lf 136901614297241) (lf 6375989279) (lf 3342697)) (node (lf 1466531) (lf 56630151012359) (lf 1941613) (lf 117657945423896))) (node (node (node (lf 17043571204107) (lf 113262583201856) (lf 17043571204107) (lf 17043571204107)) (lf 26941189349415) (lf 1712209) (lf 3326211)) (node (lf 1237015) (lf 7852204085) (lf 972895731106496662) (lf 3547567)) (node (lf 51129237069837) (lf 4362575925) (lf 958565) (lf 3424627)) (node (lf 56628540153895) (lf 1035945575462789254) (lf 13577380161132188991536) (lf 10469810204)))) (node (node (node (node (lf 89070240874630) (lf 11677319203) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 58829174300683) (lf 8121131093)) (node (node (lf 113811198713999) (lf 131955220676686) (lf 113811198713999) (lf 113811198713999)) (lf 26941189333009) (lf 14027399313) (lf 3440927)) (node (lf 100615985504407) (lf 100617327796375) (lf 16711885013) (lf 3178833)) (node (lf 87421510402190) (lf 35738222010417) (lf 66528037642343) (lf 3441023))) (node (node (node (lf 13745036271623) (lf 868387) (lf 13745036271623) (lf 13745036271623)) (lf 3154485291) (lf 14832738507) (lf 136905574121656)) (node (node (lf 10035389090457605750792) (lf 15435907174) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 97318524493969) (lf 7852499029) (lf 3440943)) (node (lf 7896026205551422750854) (lf 66524816023577) (lf 6241820701) (lf 3342687)) (node (lf 12953264273) (lf 1679561) (lf 136905372803241) (lf 126453501706256))) (node (node (node (lf 10403045515) (lf 136351119769646) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 12322848423588720623630) (lf 1056833)) (node (lf 12013723795) (lf 3691421747) (lf 52232641470535) (lf 3391803)) (node (lf 2080612379) (lf 7084382990303170461848) (lf 1810641) (lf 3457387)) (node (lf 1417379) (lf 118211393167559) (lf 7584194637) (lf 10201415704))) (node (node (node (lf 43431850270727) (lf 126456722931776) (lf 43431850270727) (lf 43431850270727)) (lf 1360113478899417102) (lf 62127843434513) (lf 3482023)) (node (lf 17044108140551) (lf 12416622771) (lf 1777753) (lf 3260741)) (node (lf 10478164998020038606868) (lf 4094074909) (lf 2007269) (lf 3375481)) (node (lf 56628540137479) (lf 5973286983) (lf 132507057856689) (lf 131951865233436)))) (node (node (node (node (lf 2617368583) (lf 12885426211) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 113813212455051) (lf 8121131061)) (node (node (lf 96217938911367) (lf 126458199326806) (lf 96217938911367) (lf 96217938911367)) (lf 35737416605713) (lf 5839167571) (lf 3178789)) (node (lf 100615985488019) (lf 101167352037526) (lf 16711884953) (lf 3293523)) (node (lf 1302685) (lf 1441222253865304112) (lf 66527500754985) (lf 83572547584016))) (node (node (node (lf 900803498022609030) (lf 16643981347) (lf 900803498022609030) (lf 900803498022609030)) (lf 58827026554891) (lf 15906513101) (lf 8657936445)) (node (node (lf 14026940559) (lf 16643981418) (lf 14026940559) (lf 14026940559)) (lf 132503030849681) (lf 14295916693) (lf 3178801)) (node (lf 10330428896601853558792) (lf 94300641436780481642561560) (lf 1810637) (lf 3408231)) (node (lf 864778000343957648) (lf 1876173) (lf 9150634525732254580904) (lf 85772107743256))) (node (node (node (lf 13624369291) (lf 117659958689846) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 114912858300559) (lf 3162371)) (node (lf 14161436819) (lf 417811) (lf 12617969311018801217558) (lf 3522875)) (node (lf 2080595979) (lf 4094058523) (lf 7181492323) (lf 3375473)) (node (lf 1876137) (lf 118210990497927) (lf 131957302001868) (lf 10469269532))) (node (node (node (lf 25840603750411) (lf 13825065027) (lf 25840603750411) (lf 25840603750411)) (lf 97318524510351) (lf 14027448525) (lf 3391755)) (node (lf 47830433718279) (lf 12416622741) (lf 48934106505241) (lf 3342663)) (node (lf 1302559) (lf 499741) (lf 1612345848116297798) (lf 3473785)) (node (lf 100617059377319) (lf 7047159881) (lf 132506990543024) (lf 95668115193886)))) (node (node (node (node (lf 9597689991) (lf 13825761358) (lf 9597689991) (lf 9597689991)) (lf 11879653543) (lf 1679437) (lf 66528306077785)) (node (node (lf 6420178585566483398790) (lf 15435874405) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446953) (lf 118211795902611) (lf 3309861)) (node (lf 118208171532423) (lf 35737953558569) (lf 14832787611) (lf 3424599)) (node (lf 1302673) (lf 12953526449) (lf 108807751456828358694338600) (lf 10939924496))) (node (node (node (lf 2885804043) (lf 11677491246) (lf 2885804043) (lf 2885804043)) (lf 95669055742114) (lf 8707854109071898132620) (lf 1711438234930479196)) (node (lf 1204243) (lf 132503030800529) (lf 16443482325) (lf 3359031)) (node (lf 10330573028832560971784) (lf 106115288719529) (lf 14832803997) (lf 3539303)) (node (lf 417827) (lf 47834058006599) (lf 1630362445917470794) (lf 95667712540696))) (node (node (node (lf 24740957921293) (lf 12214681654) (lf 24740957921293) (lf 24740957921293)) (lf 12684992653) (lf 936862535504150670) (lf 3252619)) (node (lf 46731190542357) (lf 1482805) (lf 119311441748119) (lf 3440961)) (node (lf 10671579283) (lf 172627352502298) (lf 1876069) (lf 3482023)) (node (lf 1026919682631073954) (lf 127008023044231) (lf 62129722695729) (lf 105563585773596))) (node (node (node (lf 43433863667727) (lf 868419) (lf 43433863667727) (lf 43433863667727)) (lf 792729753094504590) (lf 132505178595529) (lf 3490065)) (node (lf 47832446984211) (lf 1499191) (lf 12691900403601495457864) (lf 3244363)) (node (lf 1288046537603203086) (lf 4094074909) (lf 128108608413863) (lf 3375485)) (node (lf 100617059360903) (lf 15638012103) (lf 7852548147) (lf 113260301500446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ee14a82a31079 0x22ec3d082930f49 0xe8c1d485769177 0x6ec0e08578917b) (w 0x230620083ba917f 0x230e23283fb08c1 0x9ba462c8bb0bd5 0x1e2c39a48c780e2)) (q (w 0x1a2e3c5868a9193 0x1dd435748cb8db6 0x1b6a467c739119b 0x19cc37248d18f16) (w 0x1ce43ba868e8dcb 0xe6433886e291a7 0x1dd43b946e38d26 0x1d6a46bc6df11ab))) (q (q (w 0xe6246cc7730eea 0x1e2c35548db8546 0x237e2c7862291bb 0x238633a87890c91) (w 0x189a471c78b0edd 0x1e223b9c66d0ee6 0x23243b748e58f16 0x163c46f857711cf)) (q (w 0x23ae3c586cc91d3 0x15f439dc66f0e75 0x1dba477c77711db 0x23c632488e591ca) (w 0x1afa479c8d10d55 0xc6c18a48f591c6 0x23e611185b891ef 0x230247dc02108c5)))) (q (q (q (w 0x23fe23188fd885a 0xf6c1dd8417001d 0x1e2c3ab4901879e 0xeea482c7891207) (w 0xeea23dc47b0902 0x19cc34a4417882e 0x19fe398867e8903 0x1d5a483c1eb04d9)) (q (w 0x242e136890991ba 0x1922486c2930731 0x19cc3ca490f8f26 0x1a4234ac6950c92) (w 0x1fba488c6b10ebe 0x23fc232491386d6 0x23162c788c491ff 0x1fdc48ac23504dd))) (q (q (w 0x246631085ea922f 0x63a48dc48508c5 0x15fc2db491d8242 0xdb41c9491f87fe) (w 0x185c1b886408727 0x10dc2fa46178c96 0x100427549218bf2 0xf54104492387f6)) (q (w 0x240c39a49258056 0x24a64888182924f 0x17d2495c8eb0db5 0x12c447e492d8b46) (w 0x1ca43b686ec925f 0x1612394c533075a 0x21bc2d189318402 0x21d4439883d10a2))))) (q (q (q (q (w 0x168c28686329267 0xe5c4658184926b 0x24e6411800e926f 0x20ec40a8091001d) (w 0x24f633a877e9277 0x1c2a384c75f0e11 0x19b4361470b8e62 0x1e043c186dc927f)) (q (w 0x56c0ae800e9283 0x25163c186ce9287 0x206400749478d1a 0xeb433486f29293) (w 0x11f41dd494b8d42 0x253e1ec845c929b 0x19224a6c5371299 0x19bc358478f8f1e))) (q (q (w 0x254e370827112a3 0xeea4aac8dd0efd 0x21b4433895788ee 0x1ffc2a2888492b3) (w 0x1fec2a2886892b7 0x151c2a1880092bb 0x20a4007495b92b6 0x57c0b0800e9053)) (q (w 0x25862a1882312bf 0x189a4b1c78b0d7d 0x258c36d496591ae 0x1b1a4b4c30712cf) (w 0x1dd438f46c78ce2 0x13644b6c68f12d7 0x25c63c5871a92df 0x1d824b9c93f0d1d)))) (q (q (q (w 0x3a4bac5eb0ce6 0x1d7c3c84815902a 0x25de13886490d62 0x1c1a4bcc6730d69) (w 0x25ee22884d912d6 0x22724bec23d0501 0x25fe43488570646 0xc224c0c2010631)) (q (w 0x1e0c3c0498385aa 0x19c63388692930b 0x1c6a4c3c50d0c61 0x1df434c498991a2) (w 0x63a4c5c1cb0d96 0x14d41dd498d813a 0x264604e8280931f 0x208e44a882303bd))) (q (q (w 0x1a824c9c6e90759 0x181a334c1cb0cd2 0x21ca350c66b0eca 0x128c27449958bd6) (w 0x26660498948932f 0xc624cdc8670946 0x63a4cec1c3038e 0x2664433499f8122)) (q (w 0x268615a83a09333 0xd7c4d1c9450d81 0xb541af49a58612 0x26a60af800e934f) (w 0x5fa4d5c78b0e05 0x192c43a49ad92e6 0xf6423149af8c9e 0x22e415a884e9363)))))) (q (q (q (q (q (w 0x1a424d9c64d0c96 0x26de22889b58e12 0x26e644d85a3112d 0x1f42466c8cd0d85) (w 0x151442149bb8c9a 0x14c04f49bd8fee 0x22524dfc46308ba 0x20024e0c8050a8a)) (q (w 0x1c7c34884d9030a 0x1abc358866d0cde 0x270e4b781848d63 0x1c1a4e2c7f71086) (w 0x151c3fb49c78eea 0x80414249c99082 0x11841f380591397 0x1e224e6c09508c6))) (q (q (w 0x1e26324839711a2 0xdac3f548d186fa 0x27461be87da939f 0xaac2fb825704f9) (w 0x151c44849d38906 0x151444e49d5901a 0x1b8c0c249d7901a 0x22ac4c583348dc7)) (q (w 0x2046408800e866b 0x25864b0815f1331 0x219a4cec99d001d 0x3a4bdc86912f6) (w 0x155c404481f903e 0x9c4488818493b3 0x277624f84e893b7 0x16da4efc1c30411)))) (q (q (q (w 0x27862fb85f50806 0x1faa4f1c2f305b9 0x1e4a4f2c807029e 0x1a4e34987938e62) (w 0x18ba4f3c6950309 0x17e24f4c56b0ade 0x1d724f5c401080a 0x183431349ed8cde)) (q (w 0x27c63c5874893df 0xf7423149f38ede 0xddc11a836093eb 0x74c0ec835093ef) (w 0x27e6148839886a3 0xa444fdc9530731 0x1b3c1ae49fd8c8e 0x280648485e693ff))) (q (q (w 0x1d22501c7750ecd 0x281e2f38a059206 0x176a3c5c78b0ec5 0x8a42fc85f5086e) (w 0x28142e04a0983ae 0x282e3068642940b 0xb2506c6730ed5 0x25041ca4a0f87b6)) (q (w 0x27f2509c6431423 0x27c43bf4a1583d6 0x1d5a50cc5bf142f 0x24f43b14a1b8f16) (w 0xddc3028643127b 0x3a50ec64705aa 0x176a50fc11f0232 0x26143b84a218ada))))) (q (q (q (q (w 0x2896495835e9447 0x23341814a27872a 0x233616a823504e6 0x28a630484cf0af9) (w 0x1a5c515c77b0cad 0x8dc516c1cb0002 0x183c31342318462 0x183e306880c846f)) (q (w 0x1dba517c7830ec9 0x132c1824a318f16 0x19ac3b786c10c4e 0x191c3b187650cea) (w 0xc1447a86268997 0x132c30384d1098a 0xa1c2fb44cb8c8e 0x28ce11a827289a3))) (q (q (w 0x28d63b287830e6d 0x28de13788f3072d 0x28e6323829106da 0x195e32c86570001) (w 0x3a51dc3fb07cd 0x1e1251ec11d022e 0x251439b47738ee6 0x29064c28758947f)) (q (w 0x1902521c02908c5 0xc942654a458c16 0x181a524c60d148f 0xb541ae4a4b8c1a) (w 0x293e33586cf149b 0x268e1ae89a30611 0x28ee2328a3b08c1 0x94c1204a518836)))) (q (q (q (w 0x29563c186ac94a7 0x294c1414a578d9e 0xb541824a59850a 0x1b6c33a86bf14b7) (w 0xdb452fc39514bb 0xc84531c64714c3 0xc8419187d294cb 0x24ae495836094cf)) (q (w 0x29a615e838b0741 0x213a535c1d303aa 0xc8c41e4a6d846a 0x10542324a6f9076) (w 0x29ce23f83ba94e3 0x29d601080cd001d 0x9ca53bc2d506c5 0x19cc36b4a7983d6))) (q (q (w 0x1b5e073818e8ce7 0x156a53dc1eb0af9 0x132a2adc1c90ad2 0x18a2265c2d50c1a) (w 0x240c3814a7d8b1e 0x29fe33786e09207 0x289e323836b144d 0x289a3aeca7f0eb9)) (q (w 0xc8c3fd4a2785aa 0x2a0616a860894ff 0xc12500ca0104dd 0xc12541c39512ce) (w 0x2a1619280f1135a 0x1d7c3a74a8785aa 0xa02545c6d31513 0xa02546c25504b2))))))) (q (q (q (q (q (q (w 0x2a461058a8f843e 0x8d42be8a3f14ed 0xd8251fc55703d6 0x1d2a549c5c31516) (w 0x2a5e3608a958f06 0x2a2e1b08a8b0b81 0xe8254cc4b50949 0x11fc2314a9b867e)) (q (w 0x2a7e339835c953b 0x1d2a484c90904dd 0x29562e2826f14aa 0x1ba4550c77b0e25) (w 0x2a961d6849b1547 0x19b43b287391451 0x9cc35686af0cd6 0x2a9e2c685769453))) (q (q (w 0x2532554c77b0df9 0x120c2a9494d8a6a 0x26404e88109557 0x236e32388da955b) (w 0x2abe4ae809d1079 0x2ac642682910f65 0x2ac2559c2650526 0x191c53e4ab19176)) (q (w 0x2ad62e4864494fb 0x17ac43a858d0c59 0x12842954ab7918a 0x11dc1dd85351573) (w 0x2644b0899908fa 0x2574436846508ba 0x2586434854310ce 0x17a426b89710ead)))) (q (q (q (w 0x80443a88bb09f2 0x12d43e1812b0c5a 0x154407384950942 0x191c0c7852b0336) (w 0xf9c2bf83bd12ba 0x1214233802b0762 0x21cc2e4896108b2 0x21c42a188670906)) (q (w 0x12c42a94abb90d2 0xac4af852b1576 0x2aee40c895d12c2 0x171c2e485f310e5) (w 0x197c37f84110b86 0x54c07b80010cba 0x1d2c38f836109ae 0x19b420f857f0d9e))) (q (q (w 0x1abc1dd83e70cd6 0x13bc1fe83770d5a 0x154c3e187df04e6 0x11640cd8197046a) (w 0x3440c78065155e 0x125455d84a5017e 0x219440b886d0a56 0x21c42a1886703c2)) (q (w 0x2584015895f077a 0x197e434881912ba 0x28a411082cd0629 0x155c10689df046a) (w 0x19404e8aaf031a 0x11f41e8846110de 0x197c29a85370776 0x25740f0881910da))))) (q (q (q (q (w 0x21c4434854310ce 0x21d232fc9610056 0x292443a471f864a 0xeec288850f0f86) (w 0x21b422a83d10aa6 0x25862a18867082a 0x28a604c8027031d 0x81c4b082230b05)) (q (w 0x20642ae8521041a 0x197c2948a2910da 0xb544ae854310ce 0x2652524c86910a2) (w 0x118c2c685f108ce 0x87c10589610b06 0xd741168281050e 0x19d433587570d9e))) (q (q (w 0x1f7c35f86c106ee 0x63c07381970612 0x214416a8a49013a 0x157429081e10c8e) (w 0x14a4514886d1032 0x21a42a188670cbe 0x12f4072499592ba 0xb3418a80d905ee)) (q (w 0x1ab433586cf06ba 0x154c3ef827306ee 0x115c0cd8197046a 0x45c0c78065155e) (w 0x1484514800f132a 0x197c20d85230a52 0x25742a1886710e2 0x3960f0881910d2)))) (q (q (q (w 0x141417bc4150775 0xeea4cac5010cbf 0x13b427483cf0a02 0x105400784a31493) (w 0x2aee40c886d0836 0x2aec08d841b1291 0xff41f24abb81ca 0x2afe27684e9157b)) (q (w 0x3c05184a30402 0x257c0c78053033e 0x219c2a387fb0242 0x2aee55d80e51032) (w 0x2b0628283cf09d5 0x13ac27684b10cbd 0x2aec01380e50056 0x14940c7465f90da))) (q (q (w 0x2b0e2a387fb0a4b 0x13b4561865f10cd 0x2aec01180270056 0x8c232865f81ca) (w 0x11242be4abb8056 0x19b43a587390b8a 0x9cc35686af0cd6 0x63a561c557046a)) (q (w 0x151c3fd8ac58a4e 0xac2768abb10ce 0x2aee0728023004e 0x22ec563c5c90bd1) (w 0xeec233848910e6 0x127428e89250aa6 0x21b432384e909d6 0x21d2492c0e51032)))))) (q (q (q (q (q (w 0x2494277850713de 0xd7416683150636 0x2b0c43781fd06ee 0x19ac3ab876f0d9e) (w 0x9cc35586ad0cea 0x784323883d046a 0x1f7c0cf818f00ca 0x257c0908871032e)) (q (w 0x206455d85470ff6 0x153427446ab81ca 0x24435549258a56 0x63c49284a31292) (w 0x151c3fd812112be 0x2aec32f80e51032 0x24963ba87388d57 0x155c13988cf0af9))) (q (q (w 0xf64438886f046a 0x266c41e84ed077a 0x257c0c78065013a 0x219c55d81e11032) (w 0x233e07281210d56 0x25624cdc3d908c9 0x154a564c86708fa 0xf3c26e83bb0a6e)) (q (w 0x154a565c45d093a 0x2b245654acd89ba 0x219c436849d1597 0x2b461e783ba959f) (w 0x14ac569c5370775 0x118422e804f079e 0x2b5e29a855295ab 0x23c1044ad98a02)))) (q (q (q (w 0x118418a81b70442 0x14dc295894301a6 0x13a452483d90a12 0x2b54007811b09da) (w 0x250c0db420995b2 0x292429a81150a56 0x82423b84851592 0x1aac43388cf159e)) (q (w 0x2064436865f1576 0xddc3ef420981ca 0xb544d289430cbf 0x52452480e7004e) (w 0x206443685350a56 0x82442880e503c2 0x1aae23b84411592 0x233e013802b09d9))) (q (q (w 0x117255dc4b90775 0x2b64295853715a2 0x2b4604e8460959f 0x18421f89210bb1) (w 0x2b3c1dd89430a6e 0x25404783cf15b2 0x87c111846108ba 0x21b4106820b03a6)) (q (w 0x1aac4a782091032 0xac22f494381ca 0x1aac4a18acf8046 0x1b142ab88ec8d57) (w 0xef41ea830910de 0x141427484e501ce 0x82442880e503c2 0x14dc43882d5131e))))) (q (q (q (q (w 0x1fec467895f0a56 0x21b435588670a8e 0x82442880e51032 0x1b2450686088d57) (w 0x39c43783090aae 0xfec20189230b06 0x82442880e503c2 0x250e56088669247)) (q (w 0x14742a982d51245 0x214440c886d0aba 0x39428284950412 0xf3c22e492390e2) (w 0x2b564338ac9141b 0x20f2491c9230d55 0xc944a488cd0122 0x1f0c43a80650046))) (q (q (w 0x137c2848507031e 0x82442880e503c2 0xc94319887495b7 0x20f410388cd0442) (w 0xf944a4857f0122 0x63c2758065004a 0x214407281e11032 0x19ac4ff48cd8412)) (q (w 0xc2402d86c1045a 0x23340738a1f031a 0x65c3e187df06ee 0x2b6c2a984390336) (w 0x206422085470ff6 0x21b449183bb03c2 0x21c428e85270946 0x1aac104885105aa)))) (q (q (q (w 0x2b2c43348cd81ca 0x1aac072886d119a 0x219c04c8998919b 0x39424e88cc9247) (w 0x57c0c746ab8d56 0x105456c83ba919b 0x3944368455079e 0x257c0c749998d56)) (q (w 0x8324ffc8190056 0x18b443a4a919522 0x181c565c60b0c1a 0x198433187150936) (w 0x1c1c226806f0002 0x19ac33681510eca 0xddc36086c3134a 0xb543ef87a50612))) (q (q (w 0x154c0cb819f08ce 0x15fc1dd84a70a6a 0x16420c8a9107aa 0x39c50f84e10076) (w 0x219c2a387fb13fe 0x205c40c886d1332 0x39426181e110ca 0x1aac205820910a2)) (q (w 0x1072330c02b077a 0x14c22d83e5075e 0x238c38146638056 0x11bc306844d0c4e) (w 0x17cc0cf88730f4a 0x23f41dd83250862 0x141c28087c310ea 0x15fc27484ef0a12)))))))) (q (q (q (q (q (q (q (w 0x287c251866307aa 0x219c00785470ff6 0x1984032845b00a6 0x21b432383bd0056) (w 0x82442880e51032 0xbda104c6ab0816 0x1fec2a388670a02 0x128c27684e50232)) (q (w 0x82435580e510da 0x1aac02982f7801e 0x141427246619032 0x82407286610946) (w 0x20643558053001e 0xbde40c82f68cc3 0x151c4338ac908c5 0x139a330c6610412))) (q (q (w 0x1fec50f84a30a0a 0x3c17b83b10cc2 0xbde10480e51032 0x824282852309c9) (w 0xb2a330c0e50d56 0x1404272466383b2 0x21b420c83bb093a 0xbdc330820901ca)) (q (w 0x24bc27542f78d56 0x39443688cf0cc3 0xbdc01382090d56 0xbdc011820908c6) (w 0x39429288ce8413 0xbdc01380230d56 0x82443385470ff6 0x826142883c81cb)))) (q (q (q (w 0x17cc2fb82270b6d 0x140428283ba85ef 0xc9418b88508a4b 0x8d410446ab8636) (w 0xf6c27646c3845a 0x151c0c787fa91c7 0x101c50748fd8a52 0x24041dd894909d6)) (q (w 0x2064436849d0946 0x21b452484150836 0x23f4433841501ca 0x23f624185f6880f) (w 0x2572480c5130775 0x101e2948407031e 0xc62497c52509cd 0x29e41ae8851059a))) (q (q (w 0x19ac33786ad0da6 0x155c2e2874b0e9e 0x15742c5837710de 0x102c072881910da) (w 0x21c4203845b00ca 0x25740cb87df155e 0x21b420a85530a4a 0x8d420384570a42)) (q (w 0x14842a98525155e 0x115c436841510e2 0x148c2764999880e 0x2664433854310d2) (w 0xb5418c885093ff 0x126c3038a0f859a 0xeb437486590e26 0x1134321846d0a5e))))) (q (q (q (q (w 0x19ac38187630f02 0x189c3b787710cea 0x1aac3d2860d06ee 0x21d40cb819f0fbe) (w 0x1424283841f0f86 0x128c27484ef0a4a 0xef4012800f017e 0x2064436864713fe)) (q (w 0x102c072886b10ca 0x1fec203805300ca 0x219c2a188690a8e 0x146c49744079332) (w 0x1d8c3014703885e 0x1dbc389c5570cea 0x18342c5862710de 0x191c35588710aba))) (q (q (w 0x1254072881910da 0x141c43a87c309de 0x1d8e27684eb0a12 0x14ac4af809908c9) (w 0x2b242508922925f 0x2666433845d08ca 0x25742a18867125e 0x101c40c876310d2)) (q (w 0x29e629b852493ff 0x219c29a8ac908b9 0x27fc3b188690a86 0xbe430d4763880e) (w 0x250a4ffc62d0c66 0x250e3fd895d0a8e 0x179c13685730b81 0x19bc3ab86ad0e9e)))) (q (q (q (w 0x1b3c36986750cd6 0xddc2e483610d9a 0x12922b9c2350c8e 0x2142548c4b109ba) (w 0x1f0c43a8319150e 0x34c27485090a0e 0x25243fd895d01aa 0x194012804f12be)) (q (w 0x101c072881908c2 0xd7a06ac1490ec6 0x1dbc33a86cd141e 0x1aac30683770c4e) (w 0x142428387c310ea 0x39432384e909de 0x1f7c0a48acd0d9b 0x1d8c2a387fb02b2))) (q (q (w 0x354433854310d2 0x2a1e29a8ad2941f 0x21a44af83d7141e 0x219c2a385430ff6) (w 0x1d8c40c886d01aa 0x283e28e84e881ab 0x14dc1dd876307fa 0x1dca566c86d0a6a)) (q (w 0x21d432186ab09f2 0x66c3e189ff1596 0xff429680e50c8e 0x2b34434876307fe) (w 0x14dc1dd894306ee 0x14e43ef886d0a6a 0x1b3c3c1871c9287 0xb5407c835d09ae)))))) (q (q (q (q (q (w 0x2abc1bb8851046a 0x219c3ef87c30632 0x65c0c7819b01ae 0x21a44ae84a50a86) (w 0x21c427784b109ba 0x250c29584950aa6 0xef420380e501aa 0x22ec2b940d58ec6)) (q (w 0x250e27c86268ae7 0x15cc41e4aaf8c1a 0xb240e982c68ae7 0x22ec3238ab6858f) (w 0xc6c2c6822a8593 0xb540f583030af6 0x75416e831910a2 0x1d8c1de80e51032))) (q (q (w 0x2ade2ab88708457 0x18b443a858f0aee 0x1afc39a822b0b6a 0xdc16487570cea) (w 0x119c1de886d0336 0x20f4437887307f6 0x3c02a8285058e 0x3943b184591032)) (q (w 0x63c06a8483090a 0x1404524849f096a 0x2b2443683d907b6 0x219c23b876308b2) (w 0x29642b9403781aa 0x206443783e70006 0x257a115c87101ca 0x5643ef822b07ba)))) (q (q (q (w 0x21cc01b818f0292 0x219c22c84850906 0x1d8c06a83fb1032 0x1f7c29386cc806f) (w 0x150c434814902b2 0x8d4500422b806e 0x20f445d858d0b92 0x1224048858510e6)) (q (w 0xeec00783e5016e 0x19401288710aba 0x14ac0c7849d0946 0x11042a188690456) (w 0x20644368647006e 0x3541fd840701ca 0x127452440378ec6 0x151c4338ac908ee))) (q (q (w 0x21b401b87fb12ba 0x10d44c7403781aa 0x21b406a83fb006e 0x146c56a40378ec6) (w 0xeec22083cf09ca 0x21b429b85250a6a 0x8ae55b886e81ab 0x2b2c43885571439)) (q (w 0x21bc29c87df0a5a 0x147427283ff07aa 0x151c3fd812110a2 0xeec29280d510ce) (w 0xdc43685350a6e 0x256420a845e81ab 0x139428285010a4a 0x29d406689490052))))) (q (q (q (q (w 0xb26433881910da 0x14942a9845509c9 0x219c164852b082a 0x21b450f87fb0a8e) (w 0xb2606a80371032 0x113436787830e09 0xb541bb807506ba 0x67c42887df0f4a)) (q (w 0xef411a8121032e 0x139441e87fb08ce 0xa1443885470aa6 0x16402988670a4a) (w 0x14ac205841b0832 0x35401b80e510da 0x15cc43744078592 0x121424183d910e6))) (q (q (w 0x21c4433846108ca 0x1fec3ef8547050a 0x5840ae8055009e 0xb24203814900ae) (w 0x8b410442c981ca 0x826184835d03d6 0x19ac33686c10da2 0xddc30487650ece)) (q (w 0x63442887df05aa 0x1fec2ab8121032e 0x2b242c5854710de 0x21b42a988710aba) (w 0x35407380e51032 0xdc26f84e3092a 0x1d5a06ac2c9093a 0x182c31642c992c6)))) (q (q (q (w 0x163431944078b1a 0x16d22b9c31b093f 0x19b631686310452 0x191c2f589270af5) (w 0x89411386328d7f 0xa0c142823d0596 0x191c50c86448d9b 0x3944b0858a8d9f)) (q (w 0xb54436855d0a42 0x219c20d8a3d10a2 0x206401b88690a86 0x82239ac0d512ba) (w 0x19ac33786c10da6 0x39c072874b0e9e 0x1b0c2e24209806e 0x1cd443785570412))) (q (q (w 0x65c0c687df06ee 0x21c420580e505aa 0x219c20d8a3d10a2 0x206401b88690a86) (w 0x170a104c0d512ba 0x196411a86fd0822 0xeb436686e9107a 0x13e427b853110ea)) (q (w 0x1d243c084d70c8a 0x1d6433a866b0e36 0x16342e485e50eae 0x161401d887306ee) (w 0x119c24187df0f86 0x67c0cd83e7001e 0xef40148461032e 0x248c1d884a70962))))))) (q (q (q (q (q (q (w 0x125406884a51332 0x39443588650c8e 0x219c4ae803701ce 0x20642ae82090a86) (w 0x354434887110da 0x24bc014895e81cb 0x63423046598a56 0x39432c85351592)) (q (w 0x25742a188670412 0x206401b80d510d2 0x35623e8956806f 0x172413789550c89) (w 0x1192072c647046a 0x120c22e4209813a 0x19ae4ba86b48cb3 0xc6418a822113bd))) (q (q (w 0x19d63de800e8cdf 0xeb40008a2b0dd1 0x36c019802f0d6b 0x1b0e09d813d01be) (w 0x1ba616782d31459 0xeea0e6c1cd001d 0x15bc4ff46fd891a 0x8d4545471b8c5a)) (q (w 0x22542a188888e6b 0x207c2a189388e93 0x1d3e4a581ca8e97 0x22623b1c4b10949) (w 0x1e9a3b2c88d0a86 0x210a3b3c7a90a86 0x223a3dec8410a86 0xf8a40cc89b0a86)))) (q (q (q (w 0x28941cb486587fa 0x18b411486309247 0x13b41fe84e8925f 0xc144b383989297) (w 0x20ec03887a292ab 0x1514079818092af 0x16062c0855a92b3 0x189a4aec2d90629)) (q (w 0x1834472c64911ca 0x25864a3836092bf 0x13a24bac14f12b2 0x25cc0c249998a0e) (w 0xdf41ca4973860a 0xe5250cc64f1403 0x124a4b2c65312ca 0xed41d885530356))) (q (q (w 0x176e21d85da943b 0x17e250fc5c90b7d 0x14441dd4a258b46 0x16342fc45158a2a) (w 0xe643148a2b850e 0x143c4804a3d865e 0x1bf624486fc9203 0x17e42f9825d0bb5)) (q (w 0x17d42ea83ba9493 0x53c0c04a5993d6 0x2ade1ec84ec94eb 0x26fa547ca8f0509) (w 0x1182564c4630046 0x60a02bc057009e 0x1c8a349c6490d26 0x25bc0c046c78d8e))))) (q (q (q (q (w 0x1612565c10512df 0x49a566c1fd0b4e 0x1e4c3914ad58366 0x1e3432447938c92) (w 0x1e043c1878c95b3 0x18fc3c6c6490f03 0x1bce37983ac95b7 0x1efa56ec77f0c81)) (q (w 0x25043224adf822a 0x2b8e2f6862c95c3 0x2b962f289270aed 0x1912391c7310e45) (w 0x1e523c0c6490f02 0x19241b18ae78ce6 0x237c46c85e495d3 0x1b2637386c895d7))) (q (q (w 0x2bb632483050f2a 0x1f6a577c0f9064a 0x119c2f24af186ee 0x2bd60d8809e95e7) (w 0x2bde272802909d1 0x2be6230802508b9 0x1b241844afb8906 0x2bfe277863295fb)) (q (w 0x2c0657b83e509c9 0xf9a581c4ef09c9 0x19b2582c45d15f2 0x141c2a94b078a0e) (w 0x2c2e47888de9613 0xc4c18a802713bd 0x2c3e0828180961b 0x2c4621d84370aa5)))) (q (q (q (w 0x1efa482c9050c91 0x163c2bb4b138362 0x2c5e0688314962b 0x16ac2c282210c65) (w 0x2c6e0fe85849633 0x1bb41d64b1d8b56 0x161401583e28ddb 0xf742c54b1f8b06)) (q (w 0x160c47c858a9643 0x2c8e2c685e491f3 0x118a592c5a30c59 0x88c2da4b278046) (w 0x2cae30586429653 0x145c26c80f30f7d 0x1bc41d64b2d89de 0x2cbe19787be8de3))) (q (q (w 0x1682598c32f0729 0x2cce2bb857d0426 0xeb259ac5071601 0x2b9c3244aa39546) (w 0x2cde082830495cf 0x2ce64248b0b1099 0x2b7a573cae706bd 0x29be41e8a6f065e)) (q (w 0x188a39cc9c70e71 0xf6427249c78b1a 0x2cee2d185f295bf 0x259259ec1e10af1) (w 0x1cc0c14b3f865e 0x1cc4db81829683 0x2d0e03987a0936f 0xb725a2c3430c61)))))) (q (q (q (q (q (w 0x70c10342dd838e 0x8360e1820c840f 0x157230dc56f0c35 0x71411f455d8392) (w 0x9060e28240847f 0x247a105c1c30415 0x71c16d491f8ad6 0x90e0e2824285b7)) (q (w 0x16e22dac56b0b69 0x15b42eb45b98ad6 0x17662b685d88baf 0x278a2dbc56b0b6d) (w 0x26cc4d749e3838e 0x2ac61c68ab09367 0x294a556c0931559 0x6f411d4a53838a))) (q (q (w 0x237e32888de8477 0xf322cec5630b39 0xe9420943cd8746 0x10461d284108827) (w 0x16822cfc5630b3d 0x6ec0f845a18ac6 0x174e2b285d283e3 0x7d224dc3a70935)) (q (w 0x6ec0f941f58376 0xf2e1d183ca83e7 0x23a22acc1c10ab1 0x20e44d448e98ca2) (w 0xcd641b83349353 0x2872355c32f0d55 0x6f4118453f8a7e 0x26de2a389b68463)))) (q (q (q (w 0x2cb250ec64f11a1 0xdc4bd4b2d8a8a 0x27164de89c492f7 0x2366c0910d99) (w 0x199c00046658cca 0x196e32d80008ccf 0x11a000c65d0001 0x1a5c0e540478cee)) (q (w 0x19de34c81ca8cbb 0x72a34bc69b0395 0x1a7c0e546998d3a 0xbb635e82ec8397) (w 0xeb234dc6eb0759 0x1bec1fc43ad8dde 0xfe637c83f88d3b 0x19222a4c72f0a91))) (q (q (w 0x1e44324469f8f2a 0x1a263c186888c93 0x1a12023c783008d 0x1dd41fc46858eea) (w 0x19f63af867c87f3 0x1a72343c7310d0d 0x1b9c340469d8e62 0x1af63bd87328d03)) (q (w 0x196a351c77b0d45 0x1df433b465b8efa 0x1a6e3be869a8cef 0x1a5a000c76d0001) (w 0x1db437646978eda 0x1a663aa86988dcf 0x1c5a1d6c7550759 0x1cb433246eb8e5a))))) (q (q (q (q (w 0x1bb639686f08ccb 0x3a333c6d90ccd 0x74400741c38386 0x7260e4800e83a3) (w 0x3a0dcc1b9001d 0x71c00741c5838a 0x73e0e7800e838f 0x3a36cc81b001d)) (q (w 0x1fd400746ef904e 0x1be6416800e8de3 0x3a37dc835001d 0x20e400747178fb2) (w 0x1cbe418800e8e5b 0x77a007c79f001d 0x2c0ef4007800e 0x3600681de8017))) (q (q (w 0x77e2b083a90ab1 0x247a2acc5690ab9 0x193c1c9455d8446 0x1cc62a28b0e8727) (w 0x2732399c6511189 0x13c437647558006 0xef422e44f189ea 0x74c2db85f88ebf)) (q (w 0xbdc3b6ca2104ba 0x19041c786248eeb 0x27b44c2876f0bce 0x1dee3248ad911c2) (w 0xe623bec3f30e9d 0x288c46f4783865e 0x16542cb874e8f23 0x1e7e57886428f2b)))) (q (q (q (w 0x1f6600280d10cdd 0x17a23fac8e10db5 0x1054582481b920a 0x114c4da8182904f) (w 0x20c60c187f6905b 0x17cc2fc825d1441 0x121445d85e8906b 0x3f4333483988ce)) (q (w 0x19a2462c1850206 0x27441cb437b86f6 0xefc35a491f9176 0x1d741cb49cd878a) (w 0x22ec41c8b0f86da 0x113a41cc485107a 0x2d0e23384911686 0x19025a3c7f50731))) (q (q (w 0x235c3144b499482 0xa1c2c68b4b8732 0x20425a6c5f70be6 0x2046005800d000e) (w 0x1e025a7c2330e9d 0x1e06425884d0b92 0x206a47bc2cd11ed 0x2ac43c4481b8b92)) (q (w 0x2d4e10f831296a3 0x2d425aac41508c1 0x2d460cf819713a2 0x2d5e48786710301) (w 0x2d6603783c708a1 0x17da5adc78d0c85 0x261414386450b8e 0x263a5aecad9143a))))))))) (q (q (q (q (q (q (q (q (w 0x39c275498f908e 0x2d8601181c296bf 0x1d125b1c60b0c05 0x27cc50f4b658dda) (w 0x27ce306855711be 0x2d0a5b3c49d1601 0x2d0e5a086910e12 0x1e825b4c6951681)) (q (w 0x2d5a5a1c4911686 0x53c5a04b6b81e6 0x1e843ed8b6d8fee 0x2dbe0da81ad0342) (w 0x66c1528b6d0a65 0x19a43df86b90e56 0xca42e485cb0cee 0x190410a824f065e))) (q (q (w 0xdb41cb83950c86 0x1dfc2408b6f107a 0x2114470869f0db6 0x19025b6c60d101e) (w 0x20e43bf81ad15e2 0x2aac42685c911c2 0x212c3068b6d1082 0x211c1dd84a70aa6)) (q (w 0x1d3a578c84f131e 0xb722e8c5d10b9e 0x26143204b71801a 0x2dd60a78b6a96e7) (w 0x6b40d087db0fee 0xcbc1b6896496ef 0x18345bb883d16f3 0x140428888430f7e)))) (q (q (q (w 0x211c1dd8af109de 0x172441c4af1909e 0x1ef40d08aab109a 0x297450c4b77937a) (w 0x1f6c41e8a6f1076 0x39c0cb81a10242 0x29be2ab8ae494bb 0x213442485c90b1e)) (q (w 0x29744e48aab15be 0x127427284e9077a 0x29762a9846716ee 0x20f459fc37d167d) (w 0x1efc0cb81a10fb6 0x13bc2808511137a 0x2bc4425860d14ba 0x263c42383bb109e))) (q (q (w 0x297648285e48a23 0x2c7a578c0f313cd 0x182c3184b7b8b46 0x2dfe3218b7d8636) (w 0x1e225c0c30d09d1 0xb545764b8386da 0x1efc3fb883b01e2 0xc6c0d981a10686)) (q (w 0x2e1e3ae85ea970b 0x12742744b898732 0x2dac5ab884301ce 0x1f6c3fb87bf029e) (w 0x124c29f819f0362 0x211c1dd850f0aa6 0x2dba5b5c511131e 0xf0c2bb4b8b8d2a))))) (q (q (q (q (w 0x212459a85571086 0x18c42c685a3096a 0x24941ca831b0c66 0xdb4470878f0db6) (w 0x212c5b58b8b107a 0x211c1dd850f1082 0x2d242f24b6b8a22 0xddc2c6860b171b)) (q (w 0x2e143ed86330c62 0x21342e48839035a 0x119c4258b6b1556 0x1444287898f0aa6) (w 0x16125b5c8470776 0x168c58c8121040e 0x2c042748af70ab2 0x1ef40cf8493093a))) (q (q (w 0xeec28785531392 0x2e1c1cb4b85908e 0x2e3e1a18632970f 0x2b94066858d024a) (w 0xef422a85570a56 0x2bdc0d981a11092 0x20e456f84e509d2 0x212c5bb85c9093a)) (q (w 0x2aac426855308ce 0x14445b58b850a1e 0x20e642383bb131e 0x1efa3ecc0d70fb1) (w 0x69c41e88bb0f06 0x13b23c1c1ab035a 0x16342f9498f877a 0x2046423881096d7)))) (q (q (q (w 0x16121e6c0190799 0x18fa5bbc58d03c2 0x1d4c2e94b858b92 0x1d4e2ac85828ba7) (w 0x2e461ff83fb0be5 0x2e4e2fb84030be9 0xf3622783cd0895 0x20ea5cac4310839)) (q (w 0x181c1668301062a 0x126a5cbc31b01ce 0x2e6630286030196 0x2e6e21584230b7d) (w 0x199a5cbcb9709a9 0x19a43a3406980d2 0x2a8e5518b98973b 0x16125c2c60d1709))) (q (q (w 0x13aa5cfc58b07fe 0xf5c1dd4ba187be 0x2e9636d83989747 0x8da5d3c0d30629) (w 0x2db42778497172e 0x183442184890aa6 0x2354501896b109e 0x14e43cf42378f1e)) (q (w 0x101441a479f8a5a 0x1444246855316db 0x20f211bc84b046e 0xddc1b687db035a) (w 0x8dc42685c90c82 0x2b644c2884f0c1a 0x2b644c2879f1096 0xe4a11bc84f0c1a)))))) (q (q (q (q (q (w 0x257a288c29f065a 0x22ec50e479f965e 0x20f40d381b10fb6 0x247e48f883c965f) (w 0x247c58989d11661 0x1e7a3c1c783107a 0x20e23cfc4ef0a12 0x2c4e2a9848d0912)) (q (w 0x1e7c58987831099 0x20f411b869f0dca 0x27445ad4237909e 0x20f411b852d0a72) (w 0x20d211bc84f0c1a 0x181a2d2c3af0b4a 0x2e2c11b4783892a 0x1e7e03c8186846f))) (q (q (w 0x14ee29e853b0775 0x14f634b86a70475 0x27fa353c11f1741 0xd0c1d04b3187fe) (w 0x160c015820696b7 0xbbc16e4b8b8b0a 0x8145cbc319062e 0xc6c3174ba9823a)) (q (w 0x126407e84da9757 0x2eb62d683ba81fb 0x140e28585030775 0x2e825d7c5a90b05) (w 0xff458f4bb18246 0x12fc4ff4bb38b06 0x2ede2d18b25176b 0x10d625c84351181)))) (q (q (q (w 0x23061d885ad13fd 0x16145c5849d1701 0x2c644ff8b1f0c66 0x6125c0c5a31182) (w 0xe525dcc0af0266 0xdb41cb4bbb86da 0x2efe3a28b32977b 0x16342d685e51099)) (q (w 0xec420189fe9783 0x20f445d8bbc9787 0x1d84372848116de 0x122c4ff858d0bca) (w 0x17245e18839076a 0x154c42684671096 0x2c4e11b88471626 0xdf450e85e10c89))) (q (q (w 0x11bc3d081b5107a 0x1c022f0c8e10efe 0x17245e04bc58cce 0x27fc460884d0bc2) (w 0x14e43ed852d1096 0x14dc41c88e10eae 0x211c11b8b130a6a 0x1e3c50186028bc3)) (q (w 0xefc019869c9627 0x19a4379858d08da 0xa74193852f1242 0x28645ae8287052e) (w 0x1e845a8837d143a 0x65c0cf883d0fb6 0x203c41f884516de 0x19c447086db083e))))) (q (q (q (q (w 0x24042778551121e 0x210c28b87bf108e 0x1e7a34ec2370a0e 0x12644c9865702ae) (w 0x13541e283bf092e 0x1a743fb80f3165a 0x13bc407883f108a 0x19c428b87bf083e)) (q (w 0x211c480890f0e46 0x8dc2f085071086 0x17861a28632846f 0xed441c469d8b56) (w 0x10bc584479f8762 0x2c3c2f5442f885a 0x16d40ea861a961f 0x2d76014886496a3))) (q (q (w 0x6025e0c4670bed 0x102c3af4bc781e2 0x2f261ec85828ebf 0x2f2e22e83fd1609) (w 0x20c60328aad1061 0x1ae2556c6190c61 0x13aa35cc2a50cee 0xeea47dc3db11f6)) (q (w 0x168c4ef4bcd896a 0x182c31a4bcf8b5e 0x2f4602884608c6b 0x19a237ac69b0de9) (w 0x6125e9c299053e 0x8c1034bd5820a 0x163414385e697af 0x11725ecc62f0742)))) (q (q (q (w 0x10c42f94bdb87fe 0x2f7e26e845c97bb 0x20d2539c47914e5 0x2f861dd847f0b5a) (w 0x1db25f1c47f1419 0x2f7441a476d8862 0x1db63b682f697bb 0x15dc5f2c58d1069)) (q (w 0x118c23083bd082a 0x2fa622d852a97cf 0x2d5441a4beb89da 0x14ac22d818e96ab) (w 0x2fbe11c85c497db 0x2b7a5f8c2051641 0x2fce1ec84eb01a2 0x2fd62c1840511f1))) (q (q (w 0x1fda5d7c3d1175d 0x524418818302be 0x87c103483180ca 0x2fe62c785ea97ef) (w 0x2ce25fdc60d12c9 0xcbc30683d9169a 0x1efc277884f0a32 0x118c1fe88390862)) (q (w 0x211c3cf80d508c2 0x2cb25fec2371082 0x2ff428388430f26 0x1e7c06a8463077a) (w 0x1e4e42382371082 0x117407983bd1389 0x240428384151086 0x2cb63fb84ef108e))))))) (q (q (q (q (q (q (w 0xcbc5fec36d17f5 0x13bc596884f17ff 0x6b441e81970aa6 0x1e7c06a81a70f7e) (w 0x1fdc3c98065108e 0x6b40cb81a7107a 0x21043cf80d50aa6 0x1e4e29c8847046e)) (q (w 0x137429586951061 0x14dc20a845d08c2 0x21043cf80d50a4a 0x117234ac847046e) (w 0x68448f48318a42 0x1a7c59686e5033e 0x10543df846100ca 0x1e7c06a89010a2e))) (q (q (w 0x1e4c42382371082 0x6cc597491f909a 0x21343cf83af0a32 0x10141fe8752965f) (w 0x2ce459788391803 0x13bc48f884f0c1a 0x2db441c491f8d2a 0x2cbe423879f01aa)) (q (w 0x2d410f81a10585 0x17e42c28b2d0baa 0x145c2d187bf0be6 0x2cb620a846100ca) (w 0x15c59cc4a50a55 0x66c0d8809f0012 0x11842ac8b2d0a32 0x14dc20a882715f2)))) (q (q (q (w 0x1a5448f8b2f075e 0x8dc420879f01aa 0x279c3fb4695908e 0x1c0c03280e7031a) (w 0x3541e7846308ba 0x211c11b88410f3e 0x1e02381c5371072 0x14b43c987db06ee)) (q (w 0x211c3cf80d50aa6 0x1e0634a82371082 0x23023c9c3d11061 0x131c311491f908e) (w 0x280c46a85770c06 0x16342ab878f124a 0x212c2d28a491092 0x210c48f884f0c1a))) (q (q (w 0x14dc41c87810e06 0x1e7c06a86950aa6 0x8de42382371082 0xc4a263c3cf09c9) (w 0x3c44b94695859a 0x1e0633983608e07 0x10ee1dd843b0be5 0x160a4b9c2d51349)) (q (w 0xf0c4248b2f8b46 0x1cc07989c5077a 0x15643d081a10fee 0x145c0da88430f7e) (w 0x2134427883d0a0e 0x13bc326864b0c9e 0x2cb24e2c2371082 0x240428388270ab2))))) (q (q (q (q (w 0x211c326884d0a26 0x2402596c9c5046e 0x211c5968c0388ee 0x192c42749c5938a) (w 0x271611b89c5165b 0x213c326891f1099 0x14dc1dd82370c96 0x271442385530a6a)) (q (w 0x264c16b8656923f 0xf1c207840d06be 0x2d0c42489450782 0x53c5c0868d136e) (w 0x212c2ac837716de 0x2104407883f108a 0x12443d084a708ce 0x6843fb81ad0fb6))) (q (q (w 0x211c326884d0dfa 0x193c41e89c5123e 0xd2c31947f7846e 0x8dc3fb8b2c9083) (w 0x19345f0884c8fef 0x211c2a985350a6e 0x120c326884c923f 0x27143fb8b2d123e)) (q (w 0x12ec30d4237846e 0x18ba48fc62f0fef 0xe043a749b785f6 0x9c06881c2938b) (w 0x2d0e1ed84ea965b 0x19125b7c32f10c5 0x8b41404b8186ee 0x13ac25888fe980b)))) (q (q (q (w 0x1742603c8e307b6 0x2b1a2cdc5990b36 0x1834431475d8eba 0x5540ab86669813) (w 0xca41bc83949817 0xe541738642981b 0xa3432e4c0f86f2 0x24ac5de4c118512)) (q (w 0x14ec2a9492b86da 0xd9c19383949827 0xa2414681ca982b 0x340058814851b) (w 0x18343014c1790b6 0x8c13c8bf69833 0x305e0038c1697ef 0xa0260dc2b70501))) (q (q (w 0x2542324c1d8556 0x2a3c1058284983f 0x2b4e25c8ad29843 0x294e1418a530509) (w 0x16124e1c0f31385 0x2742314c2383f2 0x305e42d8c16984b 0x2d2e149858f1695)) (q (w 0x239e31488e70af5 0x9f2613c2230415 0xc6c3b94c2983f2 0x30ae0f082848ee7) (w 0x1f52616c5590b15 0xddc39a4c2f86ee 0x30c60f082708e6b 0x18b25b6cb6d0ed9)))))) (q (q (q (q (q (w 0xb543024bb5976a 0x27fc5a8866c9867 0x286e50d85e496a3 0x30c251aca350c05) (w 0x1a5c37f4c3192f2 0x139459684ea986b 0x74c15589e0986f 0x30ee2f882809873)) (q (w 0x28c646f8a310c05 0x179c2bc82670b81 0x191c4f6873b1512 0x19ae3358270987b) (w 0x242656382351211 0x294a466c1191199 0xc845414c3f919e 0x31061b58a838c8e))) (q (q (w 0xe624aac32112a9 0x33c0e34c4392d2 0x311e0138a52988b 0x308410581d30481) (w 0x14a41044c4994a6 0x3122625ca530056 0x294a624cc2100aa 0x118a626c28500aa)) (q (w 0x25a41ca46618cc2 0x313e2518abe92d3 0x2552628c2491459 0x1d745de49558c8e) (w 0x1074295475d8546 0x31560ff8a5298a7 0x25a262bc201062d 0x2a0a4b4c64714ce)))) (q (q (q (w 0x70c1424a8385aa 0x95c2fa4c59838a 0x31761908c4298b7 0x160c2c58223040d) (w 0x317e16a8302840f 0xe5a630ca5706c1 0x15542e24c6386d6 0x27d604c89f498cb)) (q (w 0xd72633c3df0b15 0x31a61378a5794ae 0x81a635c3d90b15 0xb7418a4c6d87b2) (w 0x2e5c4ef81d50442 0x7b40f28a2c98df 0x7b62ab860283cb 0x179a638c3cf16a1))) (q (q (w 0x18c42c6860b1692 0x27a44564b498c66 0xe8c37a83ca98e7 0x18cc2c685788deb) (w 0x25e41364c759192 0x15ac5e488a098ef 0x198455b4c798ad2 0x9b2330c3d91336)) (q (w 0x2f1420848f391e6 0x31ee20585c4978b 0x31f620283ff09d5 0x24bc17a839b069d) (w 0x2df43034c7f8c62 0x2df649f8a03060a 0x13b427480251579 0x32060118b96957b))))) (q (q (q (q (w 0x295c1394c8398de 0x8c012858a94af 0x32163068624804b 0x28e2643c5590049) (w 0xa445de4c89846a 0x213464488b49917 0x1b6c5de4c8d8f66 0x57c068818e991f)) (q (w 0x47408b89389923 0x325625984a49927 0x4aa64bc2351131 0x63a64cc0030012) (w 0x78434a4c9b9926 0x25e4339826d06ba 0xc4c08e8c448d2b 0x288c3204c9d862e))) (q (q (w 0x327e1be8bfa9447 0x118a54ec3d31539 0x11fe23f883507fe 0xd72650c5a30b09) (w 0x11d2167c2cf06e2 0x1702651c69b0e22 0x30b2652c2350aae 0xb5462043dd87ba)) (q (w 0x329e1ff83e69883 0x1902654c2630015 0xbc416e4cab8b92 0x32be1fe83e6995b) (w 0x13e41cc88d714f9 0x28b2658c647065e 0x181202fc05d00be 0x1fc3cd4cb38aae)))) (q (q (q (w 0x1c43d34cb580ea 0x8da65bccb50ffe 0x141c4ad4cb99392 0x32f61e184509977) (w 0x279a65fc46f0bd5 0x53c3f14cc180fe 0x53c3f74cc38ffe 0xf0c2294cc59016)) (q (w 0x1a7a663c88f1162 0x33261b68a9f953e 0x332e433807f0ff5 0x333615682a7000d) (w 0x1c0e281c304f9 0x13c5b04ccf8016 0x333a5b0c28104fa 0x2c3784ccf801a))) (q (q (w 0x20140068805000e 0x334e307862499a3 0x2522511ca230c49 0x21b4003800b001a) (w 0x335e04b894899ab 0x17d42fc84371441 0x335e0488cd699b3 0xa0c11e80970389)) (q (w 0xf8a66dc2ab04fa 0xf0c4344cdd973e 0x57c4a44cdf90de 0x894110827c99c3) (w 0x337666e8c2c99c7 0x2e5a672c097031d 0x141c1a94ce783fe 0x4840af899c99d3)))))))) (q (q (q (q (q (q (q (w 0x2af410080a299d7 0x33ae0b08cea957b 0x17e2676cc7d0b6d 0xc402f4cef8dfa) (w 0x33ce4cb899c99e3 0x2ada67ac0d705b9 0x145d44cf78946 0x22c048800e9753)) (q (w 0x47c6724cf9812e 0x3114051818e99cb 0x33f62ab885c99f7 0x49267fc5c91011) (w 0xa0a680c4e915ee 0xeea681c0250406 0xa0a245c48b091e 0x2ca2682c021004e))) (q (q (w 0x341e3178631080a 0x12ec1d88b290c65 0x1df2594cd070c36 0x93410a82e5084e) (w 0x179c320863f0bca 0x144120477d8c9a 0x74c6718d098506 0x179a671c2250442)) (q (w 0x13b44ad4d0b8b1e 0xec437e85a49a1b 0x344637e85529a1f 0x8d456c8a950b81) (w 0x25404d8c449a27 0x34561418313062e 0x15da68bc4b501a9 0x28d42bb47398e72)))) (q (q (q (w 0x19342e48a5c946b 0x8a420285b894bb 0x8d42e04d198c56 0x34418a8c269a37) (w 0xc43a74d1d800a 0x23c23040338066 0x7641c44d1f890a 0xd0c1894387870e)) (q (w 0x155c47686488713 0xc0158c3691db 0x348e20185b89a43 0xb2692c51d09c9) (w 0xb604b811d03fe 0x16d267ac2f319e9 0x2a1a61dc4031876 0xed42494d278b5a))) (q (q (w 0x5840e14d298762 0x34b60c78d2b82be 0xc52697c2f30625 0xd0c5a284e919ea) (w 0x34ce49e86409a63 0x34d629b84190a55 0x34de27283ff1601 0xb7269cc05104f9)) (q (w 0xc5c1898d3b819e 0x34fe23385529a7b 0x32da69ccd390505 0x33426a0c4830922) (w 0xa0a6a1c34b0692 0x118a6a2c2270446 0x11fa6a3cca71876 0x16bc66c447f875e))))) (q (q (q (q (w 0x13941ff86329a93 0x353603f88549a97 0x324a2edc56d0bb5 0x193c5de4c938242) (w 0x2b1e3268ac6977b 0x2ad26a7c64b1415 0x151c5a04ab58c9a 0x23061d988c09683)) (q (w 0x303207ec54501f9 0x15145ea4c0d8c96 0x326e48e8c9a97ab 0x1d726a5c50b1a95) (w 0x27a4683475d8caa 0x35260e98d489a0f 0x257a585c6511615 0x76c52c495f8c96))) (q (q (w 0x209e1d7882694b3 0x2c3a509c64f1425 0x15942e84b0f8c9a 0x166e2b1859a8ba3) (w 0x792607c64f181d 0x158c3ca41e58376 0x270e2a289c28f2b 0x2312674c14719d1)) (q (w 0x8c55e48c58a8a 0x1dee325877a957b 0x2d225a6c6531699 0x194c51e4b498c9a) (w 0x29400180a6947b 0x4a4002812c814b 0x4a63288b84814f 0x322a096c64f1255)))) (q (q (q (w 0x76c61c492b8c9e 0x2e0e3278b82970b 0x2d2a61cc64f1991 0x19344844b4b8caa) (w 0x322e5478d469213 0x600086790101 0x206001800502c5 0x311a33cc37d1425)) (q (w 0x1b5a623c12b1932 0x80c5294c9980ca 0x351e2ab85789993 0x3546015857f184d) (w 0x9026a9c01d03e1 0x9f469c8d5584ae 0x356619c83a09aaf 0x2d126adcca708b9))) (q (q (w 0xebc5104d5d9202 0x35861e1857a9abf 0x2e7a4aec11712b9 0x80461683e30ab2) (w 0x35962c68cd89ac7 0x34f416e800513bd 0x17d26b4c2f11acf 0xc5a6b5c56b0ada)) (q (w 0x7dc4f04d6d831a 0x342413e4d6f8402 0x357e6af85b69a13 0x341a6b8c9851569) (w 0x35b41414d738402 0x35d602c8a3a9adb 0xc5c18980cf1959 0x35de0ea8d3c995b)))))) (q (q (q (q (q (w 0x2d826bccd73062d 0x2e7c2dc4b6180aa 0x35ee2ac85b98b0a 0x11bc6bec1b50f35) (w 0x19dc36583329aff 0x1b2e4ae800c8667 0x36062bc85571119 0xed425984930aa5)) (q (w 0x46c6274d838762 0x36160fe8d3c989f 0x167a6c3c1e11a8d 0x168c317459f973a) (w 0x32740ff81c2973b 0x45c08e8c589b13 0x36363658d889b17 0x1bc26c7c2dd0621))) (q (q (w 0xc4a6c8c09b012a 0xbcc18a4d9385b2 0x845294d958c5e 0x35ee1008d7a9b2f) (w 0x1be26ccc00d18b1 0xa9c666800b001a 0x343964ccd855a 0x366e45680070016)) (q (w 0x2e9a6cec11d172d 0x36246c5898d022e 0x2c741654d9f813a 0x368e08b818e9b43) (w 0x36960488161031d 0x161466e85f115a1 0xf8401c802c9b4f 0x34e401080a09b53)))) (q (q (q (w 0xd944d04dab8506 0x36be6ab85f69b5b 0x11746d8c5211555 0x1dd42ae89eb1b67) (w 0x247c5c74db58bf2 0x2a6e15e8a9a9b6f 0x17ea6dcc1150629 0x163c65f4dbb8912)) (q (w 0x36fe27d86f49b7b 0x1cb26e0c60d1159 0x1c005800d0c1a 0x18c1314dc39b82) (w 0x340e445d78bae 0x37162b480070016 0x2c6e3c00d0385 0x372e25a861a9b93))) (q (q (w 0xbf625b84b505f9 0x12de1a582ad0741 0x2d426e6c5571629 0x100c5ed4dcf897e) (w 0x15445e54bdb8b6a 0x374e2c786249ba3 0x199a6eac02b08c5 0x19a20a5c14d0296)) (q (w 0x2b1a6ebc6f30c26 0x27b45634a419482 0x376e27081269bb3 0x13a427683fd1575) (w 0x8c01083169577 0x141c28b81269bbb 0x37862ea85f69bbf 0x378e480850f0dfa))))) (q (q (q (q (w 0x1e6a6f2c1150f71 0x357c66c4de7852a 0x37a608d83149abf 0x353a6f5c2010625) (w 0x15e23c6c64b0f1a 0x1ffa6f6c9d90b1e 0x1fdc3194def8786 0x13d43114df18c5e)) (q (w 0x13d632585d10b36 0x369a2cdc12118ad 0x272c1418a5300b2 0x2ea41008cdd013a) (w 0x14c33a45d18ab2 0x34422e846311f6 0x18126d3c4eb09ca 0x1e4c1dd4d339a66))) (q (q (w 0x1f3a6f9c5350a6e 0x171c2f987d10b92 0xe5c36e89850c8a 0x6843e1837d0522) (w 0x1efc1ff808d0f2e 0x1484568845d08c2 0x14e43db86470a5a 0x14dc3e585350776)) (q (w 0x37d63e385450f72 0x37de272851b08b9 0x37d41e785251b4d 0x14dc3e585350776) (w 0x310e3238c429b4f 0x191c1be82a3170d 0x1f2c4a68da6970f 0xdf45338a129b4f)))) (q (q (q (w 0xe5c4a08d4e9beb 0x2ed41be82910fa6 0x2443e187970f7e 0x19d40c781a10106) (w 0x14b41eb83ff09c6 0x1edc2a387b90c8e 0x149429a83bb0a72 0x128c28f87cb0a6e)) (q (w 0x369c3e285430f8e 0x6846fa87c28107 0x1f0a28fc7d30c1a 0x1f440d0846f170e) (w 0x147c4ff88c10b1a 0x4843e0819f0f2e 0x14e43db808309d6 0x14dc29285350776))) (q (q (w 0x151c3dc87c70f96 0x14b46d387c50a86 0x68433c87c28107 0x18b4319860b0636) (w 0xffc09087c10a3e 0x149404184e509d2 0x1f1c3dc87b70776 0x151c29c85350a6e)) (q (w 0x1f2c6d387c50a86 0x1c39740838a5a 0x147e452800d0016 0x369e00680070389) (w 0x37d644581eb10a9 0x1fb26fcc5a31715 0x8d45494dfb829e 0x346c54b83029527))))))) (q (q (q (q (q (q (w 0x2a5e16a855703d6 0x168421284ab16c9 0x182430283f10432 0x9b42bc857d0b8a) (w 0x25442ab8235152e 0x28bc3628a890e76 0x7ac16a83030d82 0x12ae116827c884b)) (q (w 0x3c43e346c183c2 0x8d442f46c5820a 0x8c1208280952f 0x3cc42b4b658006) (w 0x1c1a6fec6c50f82 0x1c37c4dff927e 0x3806450800b001a 0x8d43d880711011))) (q (q (w 0x31de63b869e9c07 0x20b2702c4870bf1 0x1934324482d8a8e 0x9b401f8c509c0f) (w 0x53c5e34e0984e2 0x382e1498396978f 0x72a169c2d30611 0x38362b3821105ce)) (q (w 0x1b8a707c93f1305 0x72a708c29100e2 0x225c0f38cb30c26 0x104119858b0cca) (w 0xd740f0801b0186 0xb5462f8a5b144e 0x21e444988210fca 0x23ac3c588e10a86)))) (q (q (q (w 0x193c1ca86db12c6 0x25c66e83e883cf 0x52411a818f0f7a 0xd744ad81e101ce) (w 0x238462f8a5b06be 0x79c36d896311d6 0x193c1b68441072a 0x53c57341e785aa)) (q (w 0x1f1c0cd880112b6 0x1f9416a81e70642 0x79e327836d0882 0x15be2b7856b0c59) (w 0x12602880491951 0x2ace55988bb10e5 0x245442f81eb115d 0x193c5704ca984e2))) (q (q (w 0x172468d4ae18726 0x2d1e1918b469c27 0x206a70ac19b12b5 0x60a70bc64d08de) (w 0xffc41a4e1980e2 0x225437e86590776 0x387603888009c37 0x1902478c8f10c49)) (q (w 0xde41bd4e1f8c1a 0xdee3068b0a86f3 0x2c82585c5c91c3d 0x5c0fa4b218406) (w 0x7ca710c26d04de 0x35142dc4e238036 0x1a8c7104e258b0a 0x12a45524e218cba))))) (q (q (q (q (w 0x389e1168c7a954b 0x163c58a8d530af1 0x38a6045895a9aa7 0x197446486a31aa5) (w 0x38ae6c98d3c9aa7 0x1702714c08f1c51 0x2541404e2d9512 0x2dce5b986dc9c5f)) (q (w 0x2cb2718c1ff0505 0x1e2c5514e338836 0x38d620d84609547 0x55c32b4e37810e) (w 0x16d424485f69c73 0x18bc31889010a26 0x38f628b86309c77 0x279a2e9c6970ba5))) (q (q (w 0x53c3f24e3f81ce 0x24b412b8cd89c83 0x17247168e069c87 0x1e063c0869e9c8b) (w 0x170450bca170c81 0x2c141d88e1a9c8f 0x1e542bc4e1b8906 0x296c0bd835e9c93)) (q (w 0x193c4b188eb11c2 0x1ea20bdc2d506da 0x392e23384850eba 0x193c0bd86db0729) (w 0x1c5424d417b86da 0x181430486990c22 0x2b9c517823302aa 0xdb43278ad91872)))) (q (q (q (w 0x393e29a8be09c9b 0x22542418aab104e 0xa8c4a08c629ca3 0x14b43d487e5156a) (w 0x392c2a981b1034e 0x256c28b8e511136 0xc7419087c71c9a 0x155c0bd897f063e)) (q (w 0x193c4108893112e 0xb54400886906da 0x14b4555494190ae 0x18345fd8a1309de) (w 0x20040bd88689ca7 0x6c43d4417b90ae 0x26e42e48b490546 0x25042b885170c66))) (q (q (w 0x25fc19087c71132 0xdb442b817b0636 0x5244c6417b90d2 0x23ac52d835f01ce) (w 0x32fa4a0c2d512c6 0x14b42a9497f8546 0x39560f083089693 0x65c44c855903cd)) (q (w 0xe5436d8941110a 0x1f1a0f3c36d0c9e 0x79c4a0c3210336 0x79e0bd885710d2) (w 0x60c1b080651809 0x395e0328282980b 0x9f272cc477104d 0x19cc6024e5b83c2)))))) (q (q (q (q (q (w 0x120c5124c058902 0x8b40f089a29cbb 0x5fa4d1c2810506 0x6b43f24e5f80ca) (w 0x2272731c14f1cc3 0xc6c192860b0c5e 0x179c52d86410b1a 0x23ac4f6893f0efe)) (q (w 0x398c1af86d30da2 0x17240d987c71bfa 0xa1c15a889b0c9a 0x268a732c85705aa) (w 0x19c40d98dfd1cbe 0x1f940a7835f0daa 0x215c16a8e65035a 0xddc73049a39132))) (q (q (w 0x20040f389a31cbf 0xd844a381869347 0x39964f68e069cc3 0x79e4d181a103cd) (w 0x195a4d1c1010cad 0x399e0aa815700fa 0x2682595c52d1655 0x1a7a734c2f105de)) (q (w 0x8c6134c05980a 0x39b606a85529cd7 0x1e0a737c6a30cb9 0x16b467747838c16) (w 0x39ce16a8ae69ce3 0x374a73ac3730cb9 0x12ec52c4e778ca2 0x26e45ce8cd90c66)))) (q (q (q (w 0x2e0a52cc8971136 0x171c5224e798526 0x209c4808e50948b 0x1ea42488e050b46) (w 0xfc42d04e7b9136 0x1ea22d0c5790afa 0x293273ec291033e 0xdb41c986db11d6)) (q (w 0x226473e8941046a 0x210c42b886902f6 0x5e4184417b83ce 0x26e4702494184e6) (w 0x55471c4a4d9136 0x39fe2e485e69c73 0x78c740ce390cb9 0xb3c4a0837503d2))) (q (q (w 0x1b244bc8ae906ba 0x271a167c69f0ce6 0x171c55585f309de 0x1dfc6a786410a5a) (w 0xd7436888eb11aa 0x23f444d43758906 0x268a4a0c5c70b92 0x250444c49a381f6)) (q (w 0xa1c475877f0c82 0x192c16a8c6906ba 0x6d43d449c79cbe 0x256c4e38e5f80e2) (w 0x21e4325860d059e 0xb5440088211126 0xd346fe8a5a938f 0xa1c0f58a590636))))) (q (q (q (q (w 0x254449f826f04e6 0x397c42b86d30da2 0xb544008e6306c6 0xa54634434d90ae) (w 0x1f943d4837700e2 0x22741a681ad036a 0x215c16a8801138e 0x5ec0f38843192e)) (q (w 0xd36143826e83cf 0x126a368c235153d 0x79a4e3c4a90dd6 0x9c20bdc17b0342) (w 0x1dc33241e7850e 0x8bc136407780f6 0x2a7e6fe8800845f 0x17e2634c4ef0aa5))) (q (q (w 0x24441374c978906 0xcf41a288229223 0x1aec5ac82a49047 0x17340e586970cca) (w 0x2eb235dc645181e 0x2eb62fb85f90baa 0x29163178a450bf5 0x3112607c23506b9)) (q (w 0x315c1898d391a0a 0x184c7264d058402 0x3912726c35b0c82 0xbcc5944e5f8aae) (w 0x155c3044e639a0e 0x2c6e1148b1a9d07 0x1712742c1e10af5 0x3a1e2ab8ad9152a)))) (q (q (q (w 0xc4a744c1f71a79 0x15da745c2f105ea 0x72c3ca86ed0782 0x25042e684a9110a) (w 0x155c3208b9b0c06 0xe54196860d0f1a 0x2a545178925181a 0x1e3c14386db0efe)) (q (w 0x22645c188e115b2 0x20844498879112e 0x2274434836d0c9e 0xa1c18d8d049d1b) (w 0xdb43278bbd072a 0x193c74687f51d1f 0x188a746c17b10d2 0x1e54552857707de))) (q (q (w 0x32c1688b9b0b9a 0x32cc6a786410952 0x1e2c4c288d503da 0x1b7436f88c913e2) (w 0x1b3a065c5570db6 0x386c555840b0a5a 0x225472c89410a2a 0xa1c19787c71c2a)) (q (w 0x155c0658bbd072a 0x208444988790c1a 0x2274434836d0c9e 0x1b3e44c88971d1a) (w 0x14443bf82991aa5 0x32c3208c0d177a 0x226c2e4860d0aae 0x21e444b88990d9e)))))))))) (w 0x193c17f88211126 0x5ec44e886906da 0x5119086 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(18,127008760782983),(22,7305734908138730094727),(25,16617053857904990317674203731435069449),(27,12885680192),(35,126033247002113479417102347),(36,584376614251204040031361687691),(43,114363102093451),(47,16616688715103144019930474951534026758),(52,1012658830855501803807421095942),(59,122406174417886809864421391),(64,86871888846983),(65,121506236194840),(82,927837191354318991),(83,963870386419859607),(101,436943829228876342214471940754509629194274),(106,125358554357967),(114,279806791149466371616728801294),(126,1540278906014392339),(148,1711434386438447196),(150,35737349472282),(165,123615100178952994481725446),(189,14362787926),(220,80273610948643),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(229,14905419600110310195234),(230,92918531571846),(231,95117554827398),(232,99515601338502),(239,194620672491619),(242,2089335797133173826439968242941962),(243,1360184397399375886),(246,1666395640982986834),(248,10846928735012546469894),(249,10847144907794660253702),(250,10847144912192706764806),(259,8523413684433464967302),(260,932356186829086879),(261,1035927981128999046),(262,1035927981531652230),(277,126456722907200),(279,1360113478899441702),(280,2170465435547780508135207559380998),(283,11677712430),(285,10994736874783114616842),(287,11678351531),(288,11544125578),(289,11678343306),(326,122105197422654854925770786),(355,1080969475564880016),(356,3023159),(359,21269676406271695824545494682793426975),(361,1396146123604934675),(365,12215287987),(366,12081062034),(374,124523639335178673135697940),(379,74962293209726508034818248),(382,7859263338288086687922),(409,2028399433919380983149711151349784),(410,614054529363309102598229131288),(422,1360184397399408654),(424,1116994424628682904),(442,596749665569629831761427316778),(444,15089887047995372142626),(445,544997684231782488),(451,12886450332),(452,1121502422369714342),(457,175926222979120),(470,14794739153262386675778),(485,12027664488512367419398),(486,6775131975356348764950071230414920),(494,127007485902983),(508,127243279833567804797796360),(515,136903694131305),(520,1486230763086635018),(521,1486246156249423882),(523,8412670174545636294795),(530,2434166483349566530422012528484399),(535,136903627743435),(538,125359158403281),(541,72846340947973834312122568),(573,1026937277300465809),(575,132505044328590),(576,3547423),(581,125358554357905),(589,1522263958689046546),(591,136903694680169),(597,96768768655403),(603,1121502422705234089),(611,972895731106570441),(613,544987787553079351),(616,132506990542897),(632,122408203798455938494070850),(634,511804786775567017320404041085301027045410),(641,1121521666105204940),(648,9150621006134862594094),(650,125358889861273),(655,98967590600810),(658,125358889951436),(669,125359158263965),(670,2150183021712667094620374800023562),(671,1080982672120594589),(676,1837520880541483038),(684,227),(685,1884387),(686,136355079839911),(695,16711983320),(697,136903694032953),(704,15235342503),(717,8523364137141049614495),(718,13282160193960348811304),(719,2434149150677748454006948261855266),(720,891425031574052344718489354278),(722,132506654998729),(730,1080992019110232232),(731,1117020816129196200),(732,9150666051479267508390),(744,8892371092701952991391),(745,2271899778577775211286597128749090),(747,4868283441238436891917220618305674),(748,16108069036),(749,15906611372),(752,1121523865061089449),(775,136350046003230),(779,208915330334773),(781,16443408564),(794,1121523865061097589),(804,28455207006),(811,14351864145614343323654),(812,132505044336838),(813,14499438098204019736582),(814,14315123789751604543522),(815,105563585773629),(816,8523422700980246069390),(817,8855301946026721869968),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,316946806048744545341571121166),(822,75264635363109006095352008),(823,8486326530506415587462),(824,3514655),(825,3547451),(826,684627416971264024),(827,14499591230488700059682),(828,522468138672390173),(830,3481873),(831,3514641),(832,3547409),(834,3449113),(835,3514649),(836,3416349),(837,3383583),(841,576512431430516750),(842,130873009199294453656182826),(843,14647165183078376472610),(844,14794739135668052885538),(845,14499591248083033849922),(846,1121523315305275561),(847,28992077918),(848,229255959691314),(849,3186983),(851,1040450275608092807),(853,7084297404314104045593),(856,750256347167884343290116620302),(858,2028448957264014187361744988487686),(860,2271877479334687806636249575604240),(861,704091447643262602780267427683036903954849978661868355669269947105538113643102218),(862,3187043),(863,279805884750263087619675389990),(864,96768767647783),(865,3122240455364105195389349438561857214248787978),(866,963853886832238615),(867,2810167),(868,3547447),(869,68915560944106289157628051),(870,5050914267817201515230301978230923),(872,4722848419710847303727),(875,87421510336535),(876,80273610948675),(881,316941062212147251711515475982),(882,3547457),(883,14647165200672710262850),(884,2028404385074964498368057458114566),(885,3318099),(886,14942313105852063088706),(887,80273610948709),(888,711649014735487006),(889,15052993570294320398402),(890,247614002861602096447494873094),(892,1035908187906162790),(893,1080944184179867760),(894,132506453704913),(897,28411823044005510452027406),(900,3481935),(901,3514703),(905,1860050424959918162),(907,702641815480746012),(909,136904768684244),(911,9150449786876590481433),(913,3514711),(916,30226576963107594317611036),(918,1116972981198831736),(919,80273610948714),(920,1288077325875011610),(921,911181903773496907051444265040),(922,3984978658960615907354),(924,1508763056686776390),(925,3481959),(932,125908444364895),(933,7896134285344537362527),(935,2028448957264014187371642338213922),(937,15571148998),(938,64685206127272410331078795),(942,508965587134193681),(943,114363101438023),(945,119311374639250),(946,117661569466463),(947,963883579619401744),(950,74962293182703809416749256),(953,14057252220474607173720),(954,74962293182703809416757448),(957,36574286196933771651694657),(958,4237642502641024136902981601790237691821367330),(960,576512433376804890),(961,203426094538802),(964,576512433712496688),(965,3383667),(966,66526762467388),(967,28186771550),(968,14056963983500848717912),(969,1040453023917793481),(970,2454431560583041301546289728946210),(975,117109666349102),(990,963883581632667694),(1004,1035943925054292115),(1018,21542994014),(1019,16443449524),(1032,810743601982406702),(1034,819735405792378934),(1036,1080981572138434655),(1037,4722875448457719054384),(1039,927821796849270862),(1041,9187442420744721891414),(1043,1035945575999725773),(1044,125903880405126),(1046,2914918868503522131982),(1048,121509995208902),(1050,132506722107596),(1052,918844286824349742),(1056,1121523865061171369),(1074,977398780709625990),(1117,864786795631353905),(1118,196819561537603),(1119,196819561537571),(1120,136905372664009),(1121,113813011112078),(1122,1012721393541574235948121702410),(1123,11142049619144025038865),(1124,3383655),(1125,2629919),(1126,118208171499662),(1127,118211594215559),(1128,576512433712398365),(1129,2941215),(1130,3449209),(1131,3088705),(1132,3088753),(1133,11806425166163170754577),(1134,3383599),(1135,13872496542763753201752),(1136,27717009502),(1137,968389382498336903),(1138,4722911482202540408888),(1139,316949223900487379383126261798),(1140,36574286196931022469922886),(1141,3383611),(1142,4722848424660931493926),(1143,1697913690944749606),(1144,4722911482203211546680),(1145,1445681871819456550),(1146,3088695),(1147,100615380738099),(1148,74962256293719262832951494),(1149,972895730972352647),(1150,132506990534832),(1151,8412692695292820635790),(1152,136904500256972),(1153,3023183),(1154,24764219486),(1155,11142297321521979711530),(1156,4169446089802174029838),(1157,1661854653933240358),(1158,11806492730053185962031),(1159,28723642462),(1160,1292559484488859662),(1161,1080949679992610877),(1162,1360145914559586318),(1163,91280319559469721832374286),(1164,911162559004888571988586995760),(1165,113812742217870),(1166,968374535870169230),(1167,1121523865128206516),(1168,132506722082992),(1169,4722659249834128965658),(1170,3449191),(1171,3023207),(1172,1364642366220353550),(1173,175926222905361),(1174,1121528814205984944),(1175,136905573990569),(1176,1044962122311065775),(1177,559606930624056423382736355374),(1178,9187564043225575915673),(1179,316941062212165266110024957966),(1180,963850593868234838),(1181,55011991514685236757053486),(1182,3121523),(1183,3449143),(1184,7896138805434892771414),(1185,113643749955257344492765209),(1186,3416379),(1187,2580767),(1188,864771402066083904),(1189,118211594494102),(1190,125359158337743),(1191,1040449725382910154),(1192,3481903),(1193,1445681871819423758),(1194,28714386540302495658483734),(1195,6715398548333900587023),(1196,1288077324264357913),(1197,117661569892447),(1198,828762948898119827),(1199,66526762434616),(1200,157783945461786),(1201,3383607),(1202,4464634531777360658488),(1203,2629943),(1204,614064202171868113228238471190),(1205,3449175),(1206,2810143),(1207,28413003779752411055472662),(1208,3383639),(1209,270246216762343446),(1210,3210003707894929006617),(1211,4722789847626051534862),(1212,3547439),(1213,4340945744509329376183600873127950),(1214,792729753295634571),(1215,111225898279992691517825041),(1216,1040432131183337622),(1217,170427993604118),(1218,3416445),(1219,1121530462063755417),(1220,2810177),(1221,11548112178695171801122),(1222,932341340804694166),(1223,118211594076231),(1224,932341891634380959),(1225,14315123807345938333762),(1226,1026940026482188491),(1227,118761685434515),(1228,136903627784342),(1229,1040449725315760270),(1230,824241204979908742),(1231,788217356300238987),(1232,1085473625686343855),(1233,117570471175457090184601610),(1234,2213857014314992615446),(1235,172627352543258),(1236,9150301218122102784120),(1237,3383631),(1238,1400636528287465486),(1239,16644571265),(1240,1040449725382910094),(1241,136351321169966),(1242,2744607),(1243,1121523863249158325),(1244,9187528005075795230806),(1245,131951596937240),(1246,963865988372881454),(1247,62871780463815627174445190),(1248,125908443971679),(1249,3247018808625449869326),(1250,16617053857906804222989030829341294621),(1251,1824008982147784722),(1252,927837191353917486),(1253,1040432130981970062),(1254,16617114724944771795730637837180223498),(1255,1035913683047817277),(1256,783712101432008750),(1257,1085481321395232934),(1258,1117005967889727583),(1259,1117010365936238687),(1260,86868331618334),(1261,28411527860064937010446350),(1262,972895731307430035),(1263,1035923583082487942),(1264,74962293209726508034556072),(1265,16443138194),(1266,1035914786183626779),(1267,576512431430483982),(1268,16711983288),(1269,132505715417264),(1270,3481969),(1271,1693423836756377656),(1272,3383659),(1273,4464621031426389377098),(1274,1040445877024710791),(1275,1414189110020775962),(1276,11806492703664302841873),(1277,38688024556625686398550030),(1278,28714386544804445347258382),(1279,1121523865866666196),(1280,1441222253865271325),(1281,3449203),(1282,1661887643309064234),(1283,13392912720395093475376),(1284,1085469226834428073),(1285,1711438235265892412),(1286,968388282987135177),(1287,121510532145302),(1288,1715941831134904376),(1289,522468138672422968),(1290,255044362479333145473217339406),(1291,1634877041265180732),(1292,175926222979101),(1293,13688060625574446301264),(1294,51681408974877),(1295,1630365194696540234),(1296,15906472108),(1297,38690090862210908684779576),(1298,1121528813870252208),(1299,3505174138770610692122),(1300,932336942758183047),(1301,132505110650929),(1302,2028404384168011861222355525255174),(1303,3416435),(1304,36574286196931022469922898),(1305,1360145914492403726),(1306,4280113056093288677446),(1307,38688024574640084908064782),(1308,3505174133821935853582),(1309,8486466158039661658246),(1310,931027632500442595834974445593),(1311,3948067141022061551642),(1312,1715933587616432176),(1313,936862532081139847),(1314,7707932216373539738358353635573820),(1315,36574286115857430198239257),(1316,1085495068847743184),(1317,203417771982898),(1318,616558824733213519332892262486),(1319,229252201373738),(1320,8486466158035635101830),(1321,96218408665226),(1322,32342381569822541354450958),(1323,2213834494667856855054),(1324,75263528306233309789995094),(1325,170428060852246),(1326,508965588745044048),(1327,4722659249834531676182),(1328,576496490189873174),(1329,427877702486646806),(1330,427877702419292182),(1331,1116976274834137143),(1332,72844901903755158689751196),(1333,1085473625417785500),(1334,1116988373153439787),(1335,316946806196440125911270555718),(1336,113813212414094),(1337,1085492868750647503),(1338,1288081172555079702),(1339,172627016892442),(1340,125359158403287),(1341,13208332681418425950255),(1342,113643491664804369251631160),(1343,7084261359569871495198),(1344,203416228479031),(1345,3505174140969633914902),(1346,36572035410387666129330190),(1347,15302631624),(1348,3481963),(1349,3984978658961488429082),(1350,103915594293390),(1351,96218677321870),(1352,119311173214354),(1353,3984978645767348936730),(1354,3416427),(1355,100059182391339),(1356,134704537428114),(1357,1085473625686335657),(1358,1085481323139809415),(1359,7896026205551489368087),(1360,3187027),(1361,8376922398624015532873920360808514),(1363,1612416766616289350),(1364,3187019),(1365,132505916866767),(1366,1121515068766748853),(1367,13872528070708178649113),(1368,1080959577744744497),(1369,8855301942176215605295),(1370,1711429987989159996),(1371,1040449725517127830),(1372,990909029567119507),(1373,8412710711340798935190),(1374,4361238061868040971532107659731082),(1375,8486470663288824971398),(1376,118211393167510),(1377,32342566131855913054945294),(1378,116009148268686),(1379,1657386792460615728),(1380,62871780463815627778539664),(1381,28413003779752412666126362),(1382,1085494518957400233),(1383,936862535503896711),(1384,936862535503962271),(1385,125359158403272),(1386,7896075745147323826310),(1387,14497259728),(1388,27918336094),(1389,576524531226361948),(1390,1855553423006335036),(1391,1040450275608510671),(1392,3984911086825136128048),(1393,9187577559523492823249),(1394,316946806196426614562297086022),(1395,576512433376870426),(1396,576512432705716250),(1397,2596448045819939095722619451408464),(1398,4722789852024635015190),(1399,38690090763120168722120729),(1400,4722789869065454428174),(1401,13577744960948678787176),(1402,6420178590514285723782),(1403,118761685926023),(1404,114363102478471),(1405,132505044336775),(1406,1950088878576943126),(1407,136904768421977),(1408,8486475169637500305608),(1409,118211594469465),(1410,8486466158589753508040),(1411,75264635363109006095343816),(1412,136903963369680),(1413,14020102023299600310332),(1414,8486331036855090659496),(1415,508963937866752048),(1416,15906570445),(1417,576524530555273298),(1418,13208413754460270772294),(1419,950360688727310483),(1420,1121523315976634537),(1421,1040455771153162409),(1422,1121523315976364201),(1423,8560329705974331457736),(1424,1040455772629491847),(1425,13577853047339735679056),(1426,1121530463808970968),(1427,936862535235461255),(1428,75264487744119317680521383),(1429,1711502563407298620),(1430,116009685147786),(1431,1121528813870399686),(1432,9187505488183881703623),(1433,7302553858654636807934968194465862),(1434,9187514494833246453960),(1435,11437373169657520209951),(1436,8117531279314249793682),(1437,1121528814205984976),(1438,1612380482799722594),(1439,4464634531777360404505),(1440,1288072926217846801),(1441,972895730904776839),(1442,1121530462130938039),(1443,4722911470105966075952),(1444,14497218653),(1445,36574175471422335386845231),(1446,72846488431799447537066040),(1447,17780452892580513814275791073520713762),(1448,75264487744119319828267208),(1449,828762948696940713),(1450,1085495067505451150),(1451,576512431430516758),(1452,100949106390483070995275783),(1453,1121502422705299632),(1454,977398780709626007),(1455,118761685827607),(1456,792729752087707787),(1457,203426093613138),(1458,792729753228730503),(1459,8486475169637701632200),(1460,4722789864667407925265),(1461,132506990542953),(1462,614091105752709611690147807435),(1463,9150404751430072582169),(1464,1026919683100868776),(1465,1445725856915619900),(1466,4722789869065454460953),(1467,127008760471591),(1468,544999332492353561),(1469,75264524642109967228846280),(1470,127248629965811031174692886),(1471,114857140314786373384503353),(1472,1711438234393477149),(1473,6308765744),(1474,9150670557827942441133),(1475,34155991754766555199807505),(1476,38689795660247138023440432),(1477,8560329705972183711912),(1478,38689906381259372707315772),(1479,1121523865061171383),(1480,132506990485703),(1481,132506990485680),(1482,130305953980554),(1483,100616455241874),(1484,13652112894997371207764),(1485,1630361895557636173),(1486,1121530463808970936),(1487,127008761258150),(1488,1040450275608019079),(1489,8412683688093364576391),(1490,1855553419583356976),(1491,828762947153215635),(1492,127005875232903),(1493,136905574121529),(1494,75264524628591471362441389),(1495,1121523315976560841),(1496,1040450275608289415),(1497,8560329705974532849870),(1498,1121523865866707160),(1499,9187564043226448634072),(1500,47525417897482564647499574857294815246),(1501,175930450911288),(1502,21475369008),(1503,8194979881215310306588647251050566),(1504,132506990280785),(1505,1121521666038046921),(1506,193141618486400868163327705094),(1507,10551960978765486727193),(1508,1044962122311327951),(1509,8486479672687237652682),(1510,1103507267192979656),(1511,9187564044322335940742),(1512,936862535503929483),(1513,123616834470152191827386402),(1514,1288077325875011598),(1515,819750800968704143),(1516,7464543302034975121872213387386988),(1517,8855486620551492485288),(1518,132506722107595),(1519,8006855317922267128010),(1520,9187564041576107335884),(1521,1085485721589465289),(1522,132505111461993),(1523,108207753123015370616922210),(1524,8117513262166759915663),(1525,66498853124626031253307535),(1526,66498668643670097564745878),(1527,1630361895557480459),(1528,1040455772629557383),(1529,1040450275608486035),(1530,74962256293719262833090758),(1531,100067437764751),(1532,111225898316026437949849648),(1533,544983937786019896),(1534,66526359593016),(1535,66526359592985),(1536,15503925449),(1537,1121521666105155791),(1538,53199192999981915406852122),(1539,8412683685340961161351),(1540,136351656615990),(1541,15089733908563597942790),(1542,175929981149237),(1543,1414189110893363247),(1544,117269494144196338226946082),(1545,1026939476256555165),(1546,1441222253865246745),(1547,819754099772031030),(1548,203417772114002),(1549,1085463728873414798),(1550,1085463729074946190),(1551,932356186829086859),(1552,8486322025257252274310),(1553,1044962122311000233),(1554,936862535235526815),(1555,1049465169229701254),(1556,1040428282691272873),(1557,96218677100583),(1558,15503769766),(1559,86871888076830),(1560,1950150451093954574),(1561,203417436569655),(1562,12212194965348715659298),(1563,972895730300936330),(1564,51681408991274),(1565,70428415436174596618125454),(1566,8620303888645783627377463232553007),(1567,7933045803833653018759),(1568,3505174138219110014998),(1569,28714386544808844065030166),(1570,98416425255046),(1571,64684246752438998931751054),(1572,8486322025256245641350),(1573,62568368241640420567761031),(1574,96218408771726),(1575,8486470661088258187398),(1576,16616688737389691836617105506075492358),(1577,8117513261617339646090),(1578,824254948606820487),(1579,1040432681274695830),(1580,788210208669253766),(1581,1085495065357689003),(1582,38688024552122086167093270),(1583,170428060852262),(1584,166580038483994),(1585,1441222253865205789),(1586,1630427866859126826),(1587,1040455773166289031),(1588,14765654105),(1589,1040455773166624934),(1590,69823804979453883109982342),(1591,8486326528305781686406),(1592,5050914272049770234129337491775687),(1593,15369437304),(1594,124830778326637851139915814),(1595,4722789847626051567654),(1596,125908511481958),(1597,1630414672719790122),(1598,128107534688406),(1599,9187577545776375971992),(1600,824241204979949703),(1601,8486326528305781686415),(1602,1693423836756508728),(1603,15503319175),(1604,3948031109475726401550),(1605,576949579437753854169768378502),(1606,72541969292395326774714382),(1607,226507985788976),(1608,116009148244110),(1609,824246153117778006),(1610,121510397894802),(1611,132506722099376),(1612,87421509361679),(1613,6752224487990373728342),(1614,828762947891486858),(1615,544983937785987101),(1616,1121528813870399654),(1617,277328795044833386145847509058),(1618,1630362445917511727),(1619,1049465171377447046),(1620,11142869348493644128270),(1621,14020102020550821240892),(1622,103916198355110),(1623,1035947225669755014),(1624,299615645461923308781659619353),(1625,1666395640982986802),(1626,711647911263723535),(1627,927828394320977935),(1628,113261375897646),(1629,1121515618052587615),(1630,100949106390486919353589774),(1631,111225898279992691517685777),(1632,4722789864668481708054),(1633,927828395126538267),(1634,1080950782457413659),(1635,6774919088359350094984720541106190),(1636,1040427730720604295),(1637,7600923336362504347663),(1638,69521647212432485109850214),(1639,8412526042313250930856),(1640,810742502202261534),(1641,931005868773169728304928194590),(1642,864790096045736000),(1643,7084337941660231131200),(1644,132506721845420),(1645,8892118868581690892434),(1646,8523413693231168536710),(1647,8486466149785069477952),(1648,7084265881866633003072),(1649,12416573609),(1650,968370137823658119),(1651,824254949143756935),(1652,8006855307475362939048),(1653,968374535870177414),(1654,9150634525731381903510),(1655,1085495068847669424),(1656,136123913954110099019494177768791812939782),(1657,7969961814377792356486),(1658,16443400371),(1659,1040449725315334291),(1660,788217355763310608),(1661,510085402036187522577743298694),(1662,1035927977034801206),(1663,86869002788894),(1664,65289927304997658451706002),(1665,1040455770549117063),(1666,1040432681274704047),(1667,9187577558973266985127),(1668,96768768704678),(1669,111225898316026438285582384),(1670,7748560361343505580127),(1671,132506655162569),(1672,1085492869287575764),(1673,4722852930459850752047),(1674,7637780809464317075622),(1675,1103507267193020623),(1676,131957033476281),(1677,1630362445917470767),(1678,70428415445186744212054163),(1679,113813010899089),(1680,118761685573767),(1681,1117024664621293736),(1682,121510532145350),(1683,1121528814004633821),(1684,1080981022584717456),(1685,91819892498566),(1686,752188559012774022),(1687,1103483076057931942),(1688,9187451444437322227862),(1689,4722888959806625251378),(1690,115462479495307),(1691,8597218685024632193230),(1692,96768768655499),(1693,12081062039),(1694,101167352152230),(1695,14765719633),(1696,1085482419764977679),(1697,9187347845151808798750),(1698,128104850071694),(1699,1612347497450889254),(1700,136905372336297),(1701,1121514518809747640),(1702,7600878243190485016591),(1703,208915330203708),(1704,128106460790951),(1706,15906201738),(1707,130303940485286),(1708,869298094457921712),(1709,70428415458710739180142726),(1710,9187577552374452461751),(1711,74962293214230104172232872),(1712,13208337187767973437478),(1713,8523359645636050149510),(1714,132502963716201),(1715,69520023853918002529812648),(1716,69520208325863988520140968),(1717,16175112368),(1718,6789226074625692450975),(1719,614091105974070521880817033383),(1720,1878063174201868348),(1721,75264635363083714307678375),(1722,69521130766643865874161798),(1723,101167352062118),(1724,75264635363083714307678358),(1725,9150666051476381884584),(1726,106113475526672),(1727,7121154843320854896670),(1728,13208796555480794775590),(1729,8855410050012246818960),(1730,1040432681274736809),(1731,1612380483001057383),(1732,6789226074074862731402),(1733,6752296548333794738314),(1734,564556275254132233777798439050),(1735,6789226076824111595666),(1736,7637740263321761865758),(1737,828762948898177171),(1738,9187523484988258820246),(1739,788221204389511303),(1740,564555066033151200969620537478),(1741,1116991675178483832),(1742,824250001945411719),(1743,7637780809464249835658),(1744,5050914272351927793952714355212432),(1745,824246153319178382),(1746,96217938968715),(1747,8412526040113959207050),(1748,313095338594822242568676439606424528617607),(1749,62266173752288553118916752),(1750,1085473625417834557),(1751,1085481871218172070),(1752,132505648357579),(1753,1085486271412428998),(1754,5030634338326197098432744436138151),(1755,9187523489936128270516),(1756,968375087236792473),(1757,1085497268139303088),(1758,911162559004888579685101207569),(1759,20106601897586539520666268628722851846),(1760,16644874357),(1761,1116991675178483829),(1762,124806650757288),(1763,68915413320611904489603206),(1764,8412526040113757872262),(1765,16443400372),(1766,13208413754460539248710),(1767,616568195126043881590753001672),(1768,1035947225669820618),(1769,113643749955257346237980728),(1770,936862533154881671),(1771,2373289537025348956958684753494050),(1772,1914091971220734000),(1773,65591568229887283272237190),(1774,101167351849095),(1775,9187455916698049331334),(1776,1085481873164337325),(1777,9187564041576442626221),(1778,7932924197298468274200),(1779,5829819707764255350814),(1780,968375087236792467),(1781,1040432681274720431),(1782,108204690571634287585837086),(1783,7600770183740147687454),(1784,136904768422068),(1785,1040456873080914127),(1786,8486430115490425069607),(1787,8154433776310594166982),(1788,75264524642109965081100456),(1789,85769020760091),(1790,963870386016215063),(1791,2744631),(1792,1035926881885814886),(1793,711647909116207119),(1794,1085495067438088337),(1795,28455084126),(1796,3367548648892260790728930442054176270729756678),(1797,11806492730053185994799),(1798,14905496164052754554914),(1799,231450888945686),(1800,316941062212147251161759662097),(1801,1630365194696540207),(1803,4169446097500835807249),(1804,10551960974367440191505),(1806,7895918079570966880271),(1807,1711438235266023484),(1808,411078048925814595148352666896638757109794),(1809,10847144907794660253719),(1810,74962256293718159898493070),(1811,1630414677014831202),(1812,963866537256673375),(1813,101167352037523),(1814,1914089222441812010),(1815,932341891634380939),(1816,824255500577259655),(1817,950373334453117079),(1818,114363101986955),(1819,114363102011531),(1820,14351864145615215878150),(1821,616567892747015025341299556520),(1822,136905573728409),(1823,680113918785609742),(1824,963856087935868955),(1825,9187564043776405405867),(1826,508965588342390826),(1827,38689906358740824411832362),(1828,487304456093550977346198510397108112375842),(1829,64685243020712723893370945),(1830,2329489012953784460739282682253810317252348277798042066971),(1831,9187564041576711315660),(1832,75264524637600870043344982),(1833,8892262955175685619768),(1834,1396207697397170198),(1835,96768768655375),(1836,126458200187085),(1837,96768768688167),(1838,1121528813870244016),(1839,508965588677935146),(1840,28411970559400859276591118),(1841,75264487744119317680513191),(1842,24764096606),(1843,117570950840342602534051855),(1844,1085473625216540847),(1845,1049465169229701263),(1846,1026941675816779983),(1847,10884029392041627942946),(1848,9187564041576107286704),(1849,576512433376911386),(1850,117269494126181939113377821),(1851,13872496542763753201720),(1852,62128715735087),(1853,616563056231976216197816041488),(1854,7895922583171802472495),(1855,13577380161132121882672),(1856,2028404384168011861222356397809670),(1857,1666390692912054322),(1858,1612380482799722566),(1859,4722848424660931526698),(1860,828762948831142057),(1861,103916131229862),(1862,9150548936445055975510),(1863,1441278886633922625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394391,get4 s2394391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17442778aab12b5 0x17242c6889b0c46 0x353c32089310a5a 0x235444c860d0ab2) (w 0x3a3c36e86df130a 0x5ec4218e8d0a22 0x2274434836d0c9e 0x17dc2e38e1e8a23)) (q (w 0xa4444d87a90922 0x2e0c3bf82870526 0x21a41b6864f11c2 0x1f1a367c511113a) (w 0xe543d4832f0362 0x224c43c80cb1256 0x32e1b6864f1042 0x1940438a390f51))) (q (q (w 0x42c49c841b08c2 0xc4c18a87c7040a 0xdd418d832f059a 0xdb432784831ca6) (w 0x2ef21bac17b10d2 0x78473e8aa591e6 0xdd44ad8ba919ba 0x32c44b82350ab2)) (q (w 0x1444367860d1132 0x32e0bd8869113a 0xa4c2e48b731779 0x183444c80cb1136) (w 0xdb4327889d0a22 0x101c32040cb90d2 0x101e2e4889a86eb 0x144c60184311609)))) (q (q (q (w 0x182c71d86311202 0x250468a864103ee 0x193c3fa4511912a 0x2cf23fac8690d9f) (w 0x17dc5228d570b1a 0x1cc1e084509283 0x129c3d48b9b0e52 0x119c37e84910d76)) (q (w 0x224c43c85dd1282 0xa1c0658821112a 0xdb41ca82150636 0x2a54487870b177a) (w 0x225c3c7892515b2 0x22640bd88431d1e 0x391235dc8690c9e 0x1aec44d85c91c9a))) (q (q (w 0x23843bf8511110a 0xc6c10a88970aae 0x2ef41ca8e8f050e 0x5540ab814f0fea) (w 0xdb432788211126 0x210c44c80cb10d2 0xa1c602451182f6 0x144447086db177a)) (q (w 0x210c434836d0c9e 0x248420386408a23 0x18cc31789010c16 0x1dfc49285790b1a) (w 0x155c47081e10f1e 0xa1c18d88971ada 0x1fd45de83951d1e 0x225442185111002))))) (q (q (q (q (w 0x32c434836d0c9e 0x344a203c89902f6 0x29642fb85570b8e 0x1ea418d889b0922) (w 0x24ac1ca82870526 0xdb432786cf177a 0x101c44c80cb10d2 0x2ad47258b48880f)) (q (w 0x39644808e511136 0x144644c836d112a 0xa1c2a98d191a09 0x2ad472585e70a5a) (w 0x16344dc85a30b92 0x27b428885711262 0x193c36e86e1130a 0x156444c886906da))) (q (q (w 0x78463a46bb82f6 0x34542ab89010efe 0xc6c44b8e590a22 0x2ef41ca8e8f050e) (w 0x22540bb895b0d76 0x2264434836d0c9e 0x1aee0bd80cb080e 0x263464d811d14a1)) (q (w 0x2cac2a946cf813a 0x129469a47f58c62 0x2254480850f1373 0x18cc2f887f4948b) (w 0x208c3658d89148a 0x1fd644a82ab0562 0x27c450f8445158d 0x111637089ed0db6)))) (q (q (q (w 0x29666f18ad71759 0x2b5e49c841d1571 0x36a456b809112f9 0x1bf424884890a6a) (w 0x208c6f188c114b2 0x35243678895068e 0x15e4287849e9047 0x35b44a081e10dfa)) (q (w 0x226c3fa849f9046 0x22543678885088a 0x1b744c286db1192 0x5ec44c88970aae) (w 0x324c6738938888b 0x1b3e0bd815f02c2 0x23243678895093d 0x155c36e89850db6))) (q (q (w 0x127e0bd8899112e 0x1ea41168e290501 0x226c2e482a30b82 0x11142ab8287093e) (w 0x21a41b6864f112e 0x1b6c4f886cf1132 0x67c52286cc888b 0x2744c68c9b022e)) (q (w 0x8045d485d119ba 0x127e0bd86cf0ab2 0x190c0e582d7138d 0x261414b8cb303da) (w 0x67c39b87a9145e 0x18c42c6860b0af2 0x193c41088930c66 0x1fd62ab886906da)))))) (q (q (q (q (q (w 0x2ca2411ca451b11 0x208c4ae86cb1bc6 0x7dc3e38c150fea 0x8546b6819b03c2) (w 0x2ef41ca82870636 0x1b3c24f8897088a 0x193c44a86bb1002 0x5ec065886906da)) (q (w 0x1ea2222c4071132 0x28e41438293149a 0x14440be8571122a 0x2374475898506c2) (w 0x8d41b686db0dba 0x5f64ad88011132 0x24ac14382931cf5 0x22544ad817d177a))) (q (q (w 0x199c03a854882fb 0xd740cf82d70f52 0x1b6c01e801711d6 0x2ef40968a37154a) (w 0x8d40be81771cfa 0x226420384451086 0x21e4327836d0196 0xa3201ec8691042)) (q (w 0x16c41dd40cb80ee 0x9c40f08d3c82fb 0x8d46308914880f 0x127e6ec86e0888b) (w 0xd0c2d182b51619 0x152619187dc8a23 0x16c61e188ed116d 0x136a35dc60d1425)))) (q (q (q (w 0x8da367c3a3074e 0x1940f0826b0506 0x1c449b426b850e 0x208e1e18a7a8feb) (w 0x24b2421c31d0cb9 0x279a12cc26104b2 0x24fc72a493780e6 0x25f603889e69283)) (q (w 0x1a3a3fac2910fe9 0x1c43cc49419282 0x284e2d58588938f 0x27e647086db13f1) (w 0x121c2d782bf0bf1 0x28e66a687f8857f 0x29165338b6f0f81 0x1c7e533871f0f85))) (q (q (w 0x130c6fe80f90f71 0x3cc03f8184949b 0xabc0fb828294b3 0x2a96149878894f7) (w 0x1bca56bc00b1b4d 0x7ac4bb414b8296 0x1ed419187a292ef 0xe5c1ca82911657)) (q (w 0x2d2602c8b94967b 0x1e925b7c1c30625 0x22ca5b9c86700ea 0x30c418b45b18b62) (w 0x33046618b56972b 0x1a7c0738b94980b 0x158c3114b9593ce 0x168c3194c318ace))))) (q (q (q (q (w 0x31d61118d3c98c3 0x324e0ae815b103d 0x22da5b7c1c716dd 0x1a0c0844a6d94da) (w 0x1a0e1b587988213 0x326e3298293168d 0x344e60886a303e9 0x1bc2552c6551549)) (q (w 0x7ac6b04d198216 0x354e1e1857c9a9b 0x1992553caa70c65 0x17244474da7807e) (w 0x15243f84da9911a 0x305c1918d9a8a93 0x1c00687169bb3 0x3437d47178016))) (q (q (w 0x1d3a6f1c00b000e 0x385641988a71102 0xcda70dc9f10b89 0x8d463d43379316) (w 0x31ee24b86b49317 0x2b5a714c2610be9 0x16c44484e3b84a6 0x392e0f58d468b63)) (q (w 0x220c4558425116d 0x39360a78182884b 0x22da669ccd31019 0x379c4054e51846a) (w 0x120413881831bcf 0x53c4fb4e5392f2 0x22d273dc7f1101a 0x7641624e7d846a)))) (q (q (q (w 0x242440542c583aa 0x295e11a8a569d1b 0x3a3e44782950f4d 0x1e62748c14f1681) (w 0x331414a8e93829e 0x25f64be87a89d2b 0x22c26f1c8a91bc5 0x1a045dc4e978786)) (q (w 0x330c4ac4bb98902 0x1c40c24e998f8a 0x1c43cb4e9b81e6 0x200274ec18312b2) (w 0x2dc270cc7a91c32 0xf0c4e14e9f98e6 0x97e12f83a09d43 0x38a615d8e290741))) (q (q (w 0x22da751cbf509d5 0x102c2954e7b9cf6 0x3a9e0ae852a9d4b 0x3a8e1ec8c791d45) (w 0x3aa630688df0fd5 0x348c56f8e33129d 0xf6463c8bc917ea 0x22e2719c5b90ae2)) (q (w 0x22cc45b8a6d1cbe 0x3a8e2b88ea29cbf 0x2e5c6418dd518dd 0x2e5c0158c6e9bab) (w 0x13a4755c4eb0fb2 0x36160ea8d849d5b 0x160a757c5c91949 0x257c45c4eb18ad6))))))) (q (q (q (q (q (q (w 0x3ad630688de9d67 0x13aa75bc33f1b09 0x1c6e34eb987b2 0x87c1d04dc78016) (w 0x23fa75dc313161a 0x169c66c4ebd87b2 0x219275fc1d3057a 0x1a4a432c02909c2)) (q (w 0x168c5c7469380e2 0xb1417d8b5a9d83 0xa544828cbe9d87 0x27a45948d3c9d8b) (w 0x3b2601589de9d8f 0x342a6b3cd671619 0x3b2e3d887b30b92 0x3b3645a860d1965))) (q (q (w 0x3b3e4588b0b115d 0x2e52768c5c915b5 0x18344784ed380e2 0x24a6494826e91e3) (w 0x29a238bc7e90e2d 0x106c5b74a6983a6 0x36dc761862e9dab 0x3b66049818e9daf)) (q (w 0x2aca6c8c09d1b21 0x6ec7064ab384ca 0x293617f8a4c9c1b 0x3332687c3b31a1d) (w 0x150c65e4ccd9142 0x25fe32a897e997b 0x24326cac33d1b29 0x16bc288490d8caa)))) (q (q (q (w 0x342e3288d0a8a23 0x2f0a4f0cd6b13c1 0x158c2cf4bc38766 0x360e2588d828b3f) (w 0x39c22e9c5650ba5 0x150c52c4e718762 0x2b2e2a28aca94b3 0x288a74ace951bcd)) (q (w 0x6fc3744a238c96 0x2eb60ed8bac8dd3 0x36da660c5471981 0x27a45944db78686) (w 0x398e4f48e629653 0x2f0a5b4c54716d1 0x35c68e44018802 0x2b861b68ae09787))) (q (q (w 0x206a329c653168d 0x3ad4445481b8c9a 0x3b344584b47911e 0x2abc44d4d1d9172) (w 0x2b5a75ac7d11172 0xcfc63a4ecd84ae 0x336263acced03aa 0x17ea76dc2871c52)) (q (w 0x3b7614384670b1a 0xf0c48a8cbd0aee 0xb443ca4edf80ea 0x18142e585cd092e) (w 0x18342ab8d1b1626 0x1e3c50186491512 0x1ecc74d880a9dc3 0x14bc4e24e9b8fa2))))) (q (q (q (q (w 0x4a419586410a62 0x20243dc87d50b92 0x2bc24e2c7f30ffa 0x1e643db8af180e2) (w 0x4a40b486409dc7 0x53c77141698b92 0x16644e28ee59d3a 0x2394311821b1d36)) (q (w 0x1dfc2408c310c1a 0x2716470869f0ede 0xcac198805f0155 0x19ec09880ef01d2) (w 0xa54470897d12be 0x20043d4889b00e2 0x208444988790fca 0x227202fc9c50f8e))) (q (q (w 0x20343da87d315e2 0x3a7202fc05f0263 0x1a7c240867b829e 0x271627c87b70f72) (w 0x3bc238814b1c31 0x1a7c4be8bb90902 0x13ec27e8071052a 0x1f9440087a91136)) (q (w 0x1f1c410889310f2 0x17e098805f138a 0x1ff43f98ee1100d 0x3dc118414b9012) (w 0x13641438c7701da 0x38a40f083bd19b2 0x20240a585850b06 0x30c43c7896b0ab2)))) (q (q (q (w 0x188c10d858d0636 0xcac3fe88e10ede 0x120477287b911ca 0x271402f869f0c1a) (w 0x19c40a78e1880bf 0x3b63f28801121e 0x6d40d9813100be 0x201a02fc1a1035a)) (q (w 0x13e43cb41319bde 0x3b7c3ff414b8f6a 0x1e6c1438de711fa 0x3b8c338867a8463) (w 0x3cc53a467b921e 0x25f61bb897491fb 0x346c34a85c70461 0x8c640489d9046a))) (q (q (w 0x27166ae8ec31d8d 0x1cec54483770461 0x201c3ea89510e12 0xd0c33d86490d3e) (w 0x17c0d981b5035a 0x163473f42318342 0x99476b8de71016 0x168c76d4af18686)) (q (w 0x202411a8af10d2a 0x1f544f683770686 0x8c433d86490d3e 0x17c0d981b5035a) (w 0x6d40d680ed0342 0xddc222405f8342 0x39f414a87b081db 0x24146854231846a)))))) (q (q (q (q (q (w 0x12c4295467b8b92 0x2416029852a8d2b 0x32f2578c5c91a15 0x11bc4844bb988de) (w 0x30c636788789213 0x1f3a6aec5311701 0x8da6f7c89909f2 0x6b41c54e19855a)) (q (w 0xe840e981d51cff 0x386619f805f1c32 0x236668588d911bd 0x225c2e485571c8d) (w 0x391e306889b1132 0x16e2518c5571461 0x28146854e9b8402 0x1f34502c5570b92))) (q (q (w 0x13e450288969d3b 0x13e43e84a059d3a 0x225c27c87cc9d3b 0x3b5c2c78c849daf) (w 0x3b3a75aceb512be 0x3aa41bd8edb86ee 0x37bc5788ed69d53 0x25644054ea99d52)) (q (w 0x3b5e44d87d1198a 0x1dbc3bf86711d52 0x3aa6470890f0eae 0xc6c470876f1d69) (w 0x3aa675482870742 0x1f4c4068b750fe1 0x6b47548b75913a 0x8da754c1a10366)))) (q (q (q (w 0x17c75485591d36 0x1df43124e199c32 0x3aa61008cac8efb 0x1dfc1bd8b0b1bdd) (w 0x23f43f7437b91c2 0xdec44d87d11016 0x243c3bf86711d9e 0xdee5ba836511c2)) (q (w 0x6841bd8d05046d 0xe6c1ce81ad0366 0x22721bdc05f1c32 0x357c4f045b18b62) (w 0x29ac4f082611617 0x2846438b8496eb 0xa0c69c89d304ae 0x120c6da4b8584fa))) (q (q (w 0xddc3db4d5f9ad6 0xddc3f24db589f2 0x23843bf8e1f1b6a 0x17546af85b112be) (w 0x7846b782010b8e 0x356418d8ccf170a 0x6cc0d68a9b1342 0x8dc15a8d6b036a)) (q (w 0x16c61bd805f0342 0x16c41cd8ea916e9 0xdec0d68237056a 0x23f4403405f80be) (w 0xdee44b87cd0fd6 0x35721cdc4730dd9 0x2dd44d045b18b96 0x88c6844a9b856a))))) (q (q (q (q (w 0x2e1666c8b0b16eb 0x35665ca80710f61 0x35763da8ed31019 0x36d64058ed30f65) (w 0x37be3d78ed3100d 0x3b2c769867b1011 0x1d5c6ae8db51bde 0x19ee0d081b511c2)) (q (w 0x3576143839f046e 0xa543068cab0f61 0x1c471f83149b6b 0x36d468e87b3059a) (w 0x1dfc33d81b51bce 0x36d656c8a2f11c2 0x22e40da82950f69 0xe841b281a11b6a))) (q (q (w 0x4d4311467b8cf6 0x1a0446a80af0c4a 0x11bc65f87610eb6 0x2b1c493857c826b) (w 0x11842328467077a 0x18342ab8d32924f 0x147c5788de29b6b 0x2bc61568287199a)) (q (w 0x33364058ded100d 0x3802578c2a715e1 0x378c6e186250b1e 0x2d7e1de8b5e9b87) (w 0x359a33dc67b046d 0x19ea6f6cd3d043e 0x3994578467b9aba 0x2bc615382ad1bc6)))) (q (q (q (w 0x20226aecedb0fd5 0x342c2e487ed14ea 0x1a7c24081ad1aba 0x3866470877f0eae) (w 0x28bc68e80e70242 0x119c71a4e1f95b2 0x342c65f85eb1b52 0x6b46ae8ecb0b1e)) (q (w 0x71c470877f0eae 0x387c5cb81ff04f2 0x17c16682d91a3a 0x28bc57882b3050e) (w 0x1bdc1e54af195b2 0x1ac605857907e2 0x1ecc2ab88ed126e 0x249444088b51162))) (q (q (w 0x38645ab89e70f1e 0x387c0f08ccd037e 0xc5418980e70242 0x19ec15984c315e2) (w 0x17c143878f124a 0x1a5c37f84108797 0x11c411982390b26 0x1d5c54485e70b7e)) (q (w 0x206c70b82df1c8a 0x155c4708e070b92 0x22cc45b8d9b0f6a 0xf2c41b88ab1172) (w 0xa1c15682b3054e 0x263c2bd43cb8cf6 0xb740f0830f01ae 0x1fb234bc2f11a7a)))))))) (q (q (q (q (q (q (q (w 0x263e28f8a75070a 0x111c1f686150de9 0x2ad452e8641084e 0x1fb2223c0190b92) (w 0x111c4c78a750706 0x15e42bd89e70ac2 0x4840f081f7199a 0x1a5c18a831301ce)) (q (w 0x1a7c24084c30b1e 0x1e3c49288e10efe 0x784724438386ca 0xb4458983130952) (w 0x172c2e68557059a 0x22d468e878d0c82 0xe0c41988810c1a 0x1dfc51789251d9e))) (q (q (w 0xd944708ad90f1e 0x164c2c8874e8707 0x8cc65681e10af2 0x170430986111736) (w 0x1cec54486410c8a 0x381c2e485570efe 0x22e445988b711c2 0xe0c41b88831156)) (q (w 0x17c33d83a106ca 0xf2e1cf83838796 0xe0c18d858f11e1 0x1dfc0d68d5c888f) (w 0x14c456d461591c2 0x6b43ca87ef0b96 0x347431284fb05a2 0x220430688b50fa2)))) (q (q (q (w 0x91430a84471066 0x257c3b78a2f1b86 0xce418d88e115b2 0x111e1c1833f0682) (w 0x19045cd84af1bad 0x1fc230ac3771702 0x164c2c88615035a 0x17244558883106e)) (q (w 0x23843bf82450aae 0x15e233dce071512 0x1704116867b1cb6 0x17242ab873b1512) (w 0x22dc72f8d9b1c0e 0xf2c22388b91166 0xe0e1c18339067e 0x20321cdc4710735))) (q (q (w 0x111e03883cb8342 0x202c6628b410f65 0x1a5e296878c8cf7 0x19ee0d081b50cf5) (w 0xe8237ac1d51d11 0x38ca3a7c385054e 0x2f246358ea30446 0x1e6c70b87fe91e3)) (q (w 0x279c4c7c8091bce 0x5a43cc4adb996e 0x2e520b4c7b10c1a 0x1a7c4c78e531d2a) (w 0x39c18b81e1196e 0x23c40d081b515b6 0x8dc1c1805f0ab2 0x2bc09987ce95e3))))) (q (q (q (q (w 0x5a42378e1712be 0x1dfc0c18e951986 0x23844c784810d02 0x2422099ccb70d3e) (w 0x4cc56d4169852a 0x6840da855911e2 0x8dc578831b0682 0xd7a099c38300be)) (q (w 0x35ec0994341928e 0x1eca099c3831d6e 0x6d4662880b0d26 0x4cc6bd82370342) (w 0x3a32099c3831d6e 0x379c3cd87ff08de 0xd7a340ccb71012 0x24261bb8693829e))) (q (q (w 0x202a099c1ad0265 0xab4682498f8d02 0x2bc66bd8adb867e 0xa542238a6d1251) (w 0x1fc440687b5029e 0x22e40d681a1036a 0xe0c5788133109e 0x52424a8ea48267)) (q (w 0x27dc58985c50707 0x1a7c3398557046a 0x3562494cad9152a 0x183430289d90aae) (w 0xa1c6f78ad9145e 0x359c16682f10742 0x2bc611b8a6b161a 0x20241bb86971251)))) (q (q (q (w 0x1a5e30688070faa 0x24a60c28d410bf1 0x1a5c49480e71d59 0x257c31284ef0b1a) (w 0x19c4470876f0c1a 0xc6c1cf8237121e 0x6840da81ad15e2 0x393234bc13300be)) (q (w 0x1ed448784470ce2 0x6840da87f1101a 0x111e34b884f035a 0x1946a089b1196d) (w 0x24a60d08ac88d2f 0xef401784fd07f1 0x199437684670b1a 0x72c2fb85f50b16))) (q (q (w 0x14bc29885c703c2 0xa3c06382d102a6 0x190413982870516 0x245436889f70f1a) (w 0x20243cd8377046a 0x200c3f987fd0f72 0x23843bf878f0faa 0x183434f867312f2)) (q (w 0x13b42bf8e28805f 0x181c17884950716 0xc5c14382cd0742 0x2b645178b95062a) (w 0x33ba063c9e701ce 0x163427483f9893a 0x23943128d6b09de 0x39c063831b073e)))))) (q (q (q (q (q (w 0x6cc306802f13ce 0x23843b781b50d2e 0x111c02f81a10ab2 0xbe0d682370266) (w 0x31e34689451cf5 0x203434b814f0306 0x6b40d081b50fe2 0x111c02f802f109e)) (q (w 0x343c1dd402f8266 0x29a2223c5350a6e 0x2afa34bc1d5067e 0xc346af8c7507f2) (w 0x2a6c6ab85d503fe 0x1a5c4f08d6b170a 0x4cc01783f9856a 0xcfc37a49b180be))) (q (q (w 0x26c60d689b094d3 0x31ac01281a10141 0x3b342fb80b70ab2 0x34e456d8d050672) (w 0x26c4100827d0506 0x4cc01782b51ad6 0x245c404402f80be 0x4ce5a98b0c80bf)) (q (w 0x294a48bce990ffd 0x6b433d49b183c2 0x201c53a87ea8cf7 0x7de0fb8d3895b7) (w 0x2d2a4cbc11b132d 0x35c5cb4af1865e 0x43c68c4b4b8632 0x23ce479839696a7)))) (q (q (q (w 0x369a5cacd930019 0x247263ac1cb002a 0x45c4c64ccd8122 0x2f4602c8bd09a17) (w 0x346643788ed10e1 0x7da6acc2911229 0x35643cb41f78562 0x6346c54d598f9e)) (q (w 0x2c5e06b8b169abf 0x264a6bdc7d918dd 0xec2528657094e 0x337c4334da78012) (w 0x76c1618d6a9b87 0x37be539845c9baf 0x32964388ca510dd 0x14aa70cc41b08b9))) (q (q (w 0x126463d4e1f882a 0x38ce2438e3698f7 0x140018d97172d 0x2ec62838bb09b2f) (w 0x4b21eec20507b9 0x1e6c1488809046a 0x38de0d680370356 0x26f271fc1ff1b2d)) (q (w 0x38de0a480811c6e 0x175a724c52908c9 0xac72445d7870e 0x264724c005172e) (w 0x191c4914e4d823a 0x6b42a2803c9247 0x38fc72680811c6e 0x23cc11a87649c6f))))) (q (q (q (q (w 0x1f8c3d3836b0522 0xf40f08543033e 0x191c0d08b97006e 0x256c0ac811d000a) (w 0x4746738e370f7a 0x38de0028e3712b6 0x1b844c283751879 0xdf42e483970dba)) (q (w 0x27641bac2930c8e 0x201c3ea88091016 0x22642ab83749c9b 0x151444b87e51136) (w 0x149c2744e4d9c9a 0x38de71b81230a0e 0x1408e8c81031d 0xb346074c819c6e))) (q (q (w 0x78436d831911d6 0x8d432388f3072e 0x20242a288989c6f 0x396e20a89009ca7) (w 0x27161a181b51389 0x191c70985c9140d 0x1e6c233875c940f 0x14e40d5880b0aa6)) (q (w 0xdc01e8e4d0a8a 0x240472989bd138a 0x36c457d49c59382 0x270472c8901138a) (w 0x2fc4640895b1c7e 0x2716640895b0ab2 0xeec29b8d1116a1 0x13ac2b7849d07ae)))) (q (q (q (w 0x48c2838bb109d2 0xdac71b43d7938a 0xa442a187e3138b 0x68401b803d032e) (w 0x2e5c3b281ff0f7a 0x67c3b3811d000a 0x32066c184a49763 0x25140f282d706c5)) (q (w 0x103c356837306de 0x155c52a8915088a 0x22d21b1cac3046a 0x22dc45787cf1962) (w 0x1fbc65887b686e7 0x38dc4e7836b0fe2 0x264724818e94ab 0x1db2561c11d1762))) (q (q (w 0x2a7657d8483153a 0x202c149858f140d 0x27044038557153a 0x15141eb89d712b6) (w 0x15645f88ac31ca6 0x26f44ad8037007a 0x379c5034bb19586 0x201c2c78557036a)) (q (w 0x394c1eb89d71016 0xddc7234a079586 0x8d40d686470fca 0x270454e8a070a8a) (w 0x394c4de83d713ae 0x2fc4561895b1762 0x281e561895b0ab2 0x281c0118021172d))))))) (q (q (q (q (q (q (w 0x28d2503ce3f000a 0x2362262c4c50992 0x320c22f44c98b92 0x30f43bb4a35882a) (w 0x163c46f85570b92 0x228445288a91b82 0x191c2928839115a 0x11dc51a4a9d89de)) (q (w 0x2b041eb8005153a 0x281c09183db09d6 0x7fc04d8a52946b 0x28d60018a35153b) (w 0x2b0640285471111 0x2bdc275849d1745 0x2bc43dc4ac38a4a 0xa4c46c4af19016))) (q (q (w 0x2234447860d0b92 0x222a46ccaf10a8e 0x2362578c8070a8e 0x132246cc50909de) (w 0x2234447860d1d1e 0xdc0da898f0a8e 0x2bda264c4ef11b2 0x275409184c91d56)) (q (w 0x339c4e48af107ae 0x281c0918005146a 0x20243078cb28993 0x202c2a3888e91b3) (w 0x48c0028ce6931f 0x233c293891c946b 0x145cb8c83119f 0x281c51a8ba38246)))) (q (q (q (w 0x148c57d44c98992 0x238e503812311c6 0x2ec63dc85470f89 0x223466189f70fc5) (w 0x251451788d90a8e 0xc5413882cd0d5a 0x6d40d6839f196e 0x23544f74c3d850e)) (q (w 0xcbc1cc89ef8dbe 0x24841438c3d006e 0x2e5c0f081fb19da 0x2bc44ea80050c8e) (w 0x14245d883d709de 0x2b0c29b83b51a22 0x27245038ac10246 0x2fea1ebc4c911c6))) (q (q (w 0x2e8c1eb44c993a2 0x30b21ebca071c7e 0x281c1eb820507be 0x238e1b6892287af) (w 0x23542bb8dbf0c51 0x11cc36d86df1192 0xa8c5c488db08e2 0x11c619786470b1e)) (q (w 0x135a491c36d181d 0xcbc27c83991312 0x58476c49898c8e 0x1bc42a3881e940f) (w 0x138406a845c9587 0x14c2314ba38a02 0x22dc4e287f0987b 0xe5446d8682938b))))) (q (q (q (q (w 0x24e42a286f08d07 0x225c2a2880699cf 0x226c2a2880a99db 0x1dbc26787129b07) (w 0x183c26288df11d2 0x275c2a2858f13b2 0x1d5c3bf877c8e27 0x13ec3a689f111aa)) (q (w 0x163c32389f3143e 0x394a3bec5570b92 0x13bc69f47138e26 0x4541a98b6e9a7f) (w 0x36fe1eb81cd03a2 0x188c1de84951605 0x1e2c46a8b1503da 0x191c3bf87851192))) (q (q (w 0x4a4581c58f0aae 0x39266e088ad1c8f 0x2284726c8a9114a 0x20242a3888c9cbf) (w 0x3a2624a81ec9ccb 0x34e2746cb6716a1 0x18345184e9983c2 0x28c6277850713aa)) (q (w 0x7b2723c60d1c8d 0x24f6323863f127a 0x2bca744ce8909c9 0x102c3bb8bcb13da) (w 0x191c27789f311be 0x5fa3bbc58f0b92 0x1a34032831501ce 0x261451d82cd0636)))) (q (q (q (w 0x102c6da86411446 0x39043f2877d06ee 0xf40d981ad0f8e 0x208443c88931002) (w 0x1c4c2e4858f0c1a 0x33b46c18e5313ae 0x1c4e1eb864712b6 0xc6418d81e111cd)) (q (w 0x13c4ce80d3062a 0x11741de84dd0a56 0x149420a84611746 0x1df627783d70c8e) (w 0x155c4f9875f11d1 0x1df43afc8a51b82 0x2baa3bec58f09de 0x191c4528dc10b92))) (q (q (w 0x119c06a88218b1e 0x1df628084ef0efa 0x5fc50f80ef1789 0x1cfc39b8481152a) (w 0x784545857d0472 0x34c3f8831906ee 0x13c39680bf02b6 0xef426e852b0292)) (q (w 0x11845d1845d00ca 0x14942ab841f082a 0x220c3e985c901aa 0x22b445b880d106e) (w 0x142422083d70efa 0x1d7c456477d8a02 0x13bc3be854b15a6 0x23bc313477d8a0a)))))) (q (q (q (q (q (w 0xc5418c831b03c2 0x2fac027899d01a6 0x11745d183bd09ba 0x191c292841508c2) (w 0x2b4c06a84ef07ae 0x22e445a860d0aae 0x1414280877d1152 0x35743b983148efb)) (q (w 0x13c4ce815b01a6 0x11745d184dd17d6 0x191c292841508c2 0x183445084ef07ae) (w 0x22cc4508ad301aa 0x1c4c28085050efa 0x58c0d68dbe8ee7 0x21e6140879e8efb))) (q (q (w 0x163c32385c914dd 0x239e3238b8c9127 0x191c143829510f1 0x5fc038879e90f3) (w 0x1d840f08481050a 0x1ec443c85eb0d7e 0x191c2c788931012 0x13f41988e148d7f)) (q (w 0x1894170824b0b96 0x24241b086410c46 0x232433989850ede 0x191c2bb873f0e6e) (w 0x1c545cc433186ee 0x1dfc11986990f16 0x36d43208a8b05a2 0xbb234cc5570c8e)))) (q (q (q (w 0xb4406e8b990f16 0x264c70a8aa10656 0x165434c85cd0b96 0xddc2ab83310b2e) (w 0x1f4445a880b0c1a 0x1fbc4198881114e 0x1df40ae80550d7e 0x115422c852b0292)) (q (w 0x13940738115077a 0x130c253849d09d2 0x12142338713132e 0x1fa2176c7730aa6) (w 0x21b41bb8331835a 0x163c2e4875d11ce 0x22a44528dc10f5a 0x165c17680d48b2f))) (q (q (w 0x1dcc2a98467090a 0xf3c72683ba85db 0x14dc29a851d09ca 0x30ac3cf46998a5a) (w 0x1fc443c8735124e 0x6b422c814900aa 0x127443a84e50a56 0x17242ab841b0eba)) (q (w 0x22dc39687b501aa 0x119c24288ad1172 0x191c34c855305da 0x1c4c3b9899707ae) (w 0x357443c8a4085db 0x14ac22c815d00aa 0x3543d7849d09ca 0x191c2a98467090a))))) (q (q (q (q (w 0x106c45888af1142 0x147426383ba8d33 0x1be434c85370a6a 0x265c17688b31142) (w 0xbb638983d70ee6 0x14ac64983770fc5 0x27cc24a84490816 0x155c2778a3111d2)) (q (w 0x1e2c74444498c1a 0x17945728757077a 0x1904224855308ce 0x391c2e48b030a5a) (w 0x27542c785570c1a 0xbb4578898f1cca 0xbb61eb86470e26 0xf42a2875d0f35))) (q (q (w 0x18647638343006e 0x121423e80d50cda 0x394c480855308ce 0xbb44e08d831cb2) (w 0x1bec3ae800e8893 0x6dc0ae84c78e5e 0x11541a1852b006e 0x13a42728ec7022a)) (q (w 0x354583849d0c32 0x15bc233848508fa 0x11242838b09132e 0x27fa224c2ed07ae) (w 0x270406a89011ab6 0x13942b78c708d7f 0x147429086bf0a0e 0xf5c22485370a6a)))) (q (q (q (w 0x147469b444985da 0x10044ff85530d7f 0x2b0465d8e8d0762 0xbb6176844912b6) (w 0x191c2e48a1b03d9 0x1c4e65887c48893 0x1f123b9c5431116 0x150c448477d8a86)) (q (w 0x1dda449c89d10f3 0x1cb439786f90c1a 0x8d451b47778df6 0xc64087835291cf) (w 0x7340e181c716de 0x133c22448ef83a2 0x154c26288e908ce 0x1ddc306858f0aae))) (q (q (w 0x24e4396872f0df2 0x27cc42744498df6 0x154c52a84ef1092 0x2ac4205845706e6) (w 0xdc01e852b191a 0x65c0cf87d900ca 0x342c0c781a10336 0x133e176811702be)) (q (w 0x11243bbc09314a1 0x112617683d7099e 0x163c2ab84c50f21 0x1be430685c90c7e) (w 0x1bec49c872d0e5e 0xdb447344c58c8e 0x191c27c832f0992 0x2ac41b98a55109e))))))))) (q (q (q (q (q (q (q (q (w 0x66c01b803d0106 0x27426281170342 0x28ec0328093011a 0x112429685390a42) (w 0x2faa1b9c2ed07ae 0x26743ec89970a9a 0x33ac503898d031e 0xf5c1b981210893)) (q (w 0xa8c3b9437385da 0x6840878037007a 0x21e401e44c5831e 0x14c262c1a1098a) (w 0x67c3b38c810a56 0xbb41eb874b02c2 0x2242267c3731032 0x18fe2a1888b0e26))) (q (q (w 0x1f1c2c7860d0269 0x18fc44b889d110a 0x19401b87670546 0x63c0d0819b033e) (w 0xbb4323811702be 0x206209ac3731032 0x5840cf8767098a 0xf5c09a874b05da)) (q (w 0x36f45a344c586e6 0x20643238a051aba 0x23543ab88930eca 0x1ab435788dd130a) (w 0x1d940878235122a 0x2443de829518de 0x14e43b384c500ca 0x4d43a584cf033e)))) (q (q (q (w 0xdcc17683d71032 0x23bc6668c6e826b 0x33ac55f81a10946 0xf5c1b981350242) (w 0xdd401b413585da 0x6846af87171022 0x7440e68901032e 0x26741eb8829039e)) (q (w 0x1cbc37c85571cb2 0x4d417683d70df6 0xdce17683d70eee 0x204428f89f11d5d) (w 0xe642eb86db1c02 0x2ac418d83451cb2 0x19401b8ec7191a 0x67c12182c705b2))) (q (q (w 0x19bc0c781a1032e 0x2408b815f1a16 0xbb41eb864706e6 0x281c6794243826a) (w 0xf5c12181210a0e 0x124a121c13505da 0x164c30a42c78802 0x27b42e085e70466)) (q (w 0x1b8423989f1130a 0x2ef43ae86db0dba 0x222c3f185571b52 0x150c4438877103a) (w 0xa8c323803d0eca 0x67c3b38819006e 0x90c17681a1032e 0x127459883e486e7))))) (q (q (q (q (w 0x141c55f856f09d6 0x4d412183730242 0x213a09ac2ed07ae 0x273c5fd4243938a) (w 0xdce323868285db 0xdd64808b6d1ba1 0x131624188271382 0x209c41a8ca71b66)) (q (w 0x133e09a848307ae 0x164e3b6856b17b9 0x175e41a856b0ee9 0x19bc18c82791709) (w 0x2fac027899d01a6 0x2e8c17b84dd0baa 0xedc29b865908c2 0x141c28285d70b26))) (q (q (w 0x133c09a848307ae 0x2f8c2b583ba876f 0x14dc29a8521106a 0x120c1db8aab0c7f) (w 0x2f721dbc4cf026a 0x10165e58593080a 0x117429083751555 0x396441a856b194e)) (q (w 0xdd609a848307ae 0xdd409083d70891 0x15b42f94375876e 0xdf44b243b78ad6) (w 0x1f8c3068b3e8893 0xf42a188910f8a 0x66c0cb81a1006e 0x1a0e27784cf92b6)))) (q (q (q (w 0x257436582ab1bd9 0x16bc315874b0bee 0xf5c5ee84190862 0xdd44ad86830e92) (w 0x9e42fc4713826a 0x28c58b8b4b0c56 0x45c0af818f0a56 0x1c4c0cf83d70e96)) (q (w 0x144c3a4850f0776 0x4d41ba895b0d06 0x240b089b88e27 0x144c3a483bb0e26) (w 0xdd44ad86830a1e 0x1d24341851315a6 0x13e443c468386ea 0x256c0d084cf007a))) (q (q (w 0x10242f08034899f 0x20c1dd84cf0b5a 0x14dc29a819b033e 0xfa409a86830aa6) (w 0xf5c1ba895b0e92 0xf4267877c87d3 0x133e4ad81a10336 0x2ae2341ce831115)) (q (w 0x256c3a5841d02be 0x386c36d47138a6a 0x18ca38bc92b046a 0x7dc1428c3b061a) (w 0x1640c787170f7a 0x12443b3840b00a6 0x222c3b28557006e 0x5840d0803d0a86)))))) (q (q (q (q (q (w 0x1bf42a884cf0e26 0x4d41f484890e92 0x7de1ba895b07ae 0xb8c16b81e50f79) (w 0x15e434181ed19b6 0x914464878b061a 0x12400586db031e 0x17c418d833d1432)) (q (w 0x18b4318892f0b1a 0x14ac24a84b515c6 0x2401d816103ee 0x1f8c3b285570e26) (w 0x150c44388771116 0xdc01e8387099e 0x14d42a881970342 0x1d241f484890dfa))) (q (q (w 0xdd409a83d712b6 0x27dc4a3817e8093 0x7de3ff87e31986 0x2e1413a827900b5) (w 0x34d426f8c6f172e 0xd8c3ea42e38832 0xa1c2a388030ffa 0x1a5c65b8b0b03ee)) (q (w 0x39945788135036a 0xdc1fc89c906ea 0x57455f80e717fe 0x4d417181490a4e) (w 0x2b0429284ef13aa 0x2ec41eb8c4f1586 0x10f402483750a12 0x141429282f70baa)))) (q (q (q (w 0x2b0409a8b090aa6 0x2922171c3750092 0x14941b1c51d1a6e 0x4d456082e30a6e) (w 0x320a171c04906ea 0x313c48e899d0122 0xf5c171812119d6 0x2d9a171c3750092)) (q (w 0xdd456086fd0a4a 0xb8c244848d0092 0x154427543e9826a 0x12341f283e90242) (w 0x4d41ba804905c6 0xddc549404987ae 0x4d62a28e410fca 0x183c1bb8a170b85))) (q (q (w 0x191c09a87d5046a 0x15145ff87b8826b 0x26f2171c037007a 0x3adc0d68e9b026a) (w 0x334295840b05c6 0x50c28c81270962 0x17244eb84ef07ae 0x27045fa83d11b06)) (q (w 0x2c5a1bac04912b6 0x12c42528519028e 0x106c02b852a87cb 0x14540d682e287d3) (w 0x256c2058415026a 0x4d64eb84ef1382 0xfe60da81b105c5 0x26f404f813508c1))))) (q (q (q (q (w 0x13bc4eb83f912b6 0x1a0e58d8e9a826b 0xf941f4813518ae 0x2fd42e483d106ea) (w 0x27041eb85591ca6 0x154c4ad80491b06 0x26f414989fa86eb 0xd0c0f08201006e)) (q (w 0x35c58b83190636 0x19432384a501a2 0xa4c4a947138092 0xd0c4de8037121a) (w 0xc540f082010636 0x339c06680d30632 0xf5c38983e90a56 0x105423080650a1e))) (q (q (w 0x1242a989c11202 0x37cc6c1837512b6 0xdd6024895b1382 0xb8c15d839f1729) (w 0x2f742fb85150afe 0x4d423085c7082a 0x394c4e089bf013e 0x2b344eb84ef07f2)) (q (w 0xf941f48ce70ab2 0x1241ba8aab0b4a 0xb8a09ac3d712b6 0x9f46c9833b056a) (w 0x8044e98241001a 0x2b341f48ce7026a 0xf5c2d2855907ca 0x2aac27780491382)))) (q (q (q (w 0x4d64eb837512b6 0x27c00484a507d1 0x2d4171c5591262 0x240421885f908c2) (w 0x4d459d85a30a1e 0x256c4e083d71556 0xdd422383750092 0x2fb209ac0491382)) (q (w 0xfa4477811702be 0x2fd219dc3d107ca 0xfe619d83759d62 0x199c10e805d0155) (w 0x12bc30986f30b3e 0x2b8432085e708e6 0x274407b85c9158e 0x211440787db107e))) (q (q (w 0x135c42587bf0f42 0x26144f6867d04e2 0x1b8412288dd12e2 0xe6400686db0dba) (w 0x2fc18d833d03c2 0x129458b8b4b083e 0x32342958901092a 0x1940c6818b077a)) (q (w 0x2b44230845d1562 0x13bc2b886471cb6 0xdc0cf81970336 0x2c74287861d007a) (w 0xf5c2a981a107f2 0x11ce02481350ab2 0xc341b68e37108d 0x229449885851176))))))) (q (q (q (q (q (q (w 0x11cc2b588a913d2 0x6840cf803707f2 0x1241eb85530ab2 0xdb452b43f9826a) (w 0x1c4e19789fc88e7 0x11cc45b87cf0f62 0x78447780d9059a 0xfa42948065031a)) (q (w 0x118c2c584bd0f3e 0xcec28c83e50cb2 0x67c55583d70c8e 0x1242d285590ba2) (w 0xfe40d080370336 0x974161433b826a 0xcec59d85a30bf2 0x17442ac81a1159a))) (q (q (w 0x12409a83f9033e 0x22ec1bb80e48677 0x22a445287e90342 0x2341e883bb1072) (w 0x2b44230845d00ca 0x14b402486470a42 0x39629c85350a6e 0xcec07283b7088d)) (q (w 0x23ca072c049026a 0x1f8c3de823506d6 0x33742a181e10402 0xa8c2ac803d0eca) (w 0x6840cf80370ece 0x4d40248647032e 0xcee072881907ae 0x33745d98bcf099d)))) (q (q (q (w 0x111c2ac85d10aa6 0x4d407287490676 0x31aa072c04907ae 0xf645f98c370392) (w 0x118c0298995026b 0xf5c63c894f07b2 0xcee07280490ae2 0x330c3f18e8f01d9)) (q (w 0x39944c786810a8e 0x3a6c65c40ed996e 0x6d42ac8eb701da 0xf9619d8049035a) (w 0x27541f28bff006d 0x154c2848bb109de 0x34921f2c33b01ca 0x14941dd83f987aa))) (q (q (w 0x2b041f285370a6a 0xf9619d80e50092 0x14c05186830b35 0x15641ba84dd0a56) (w 0x33ac48e819f0aa6 0x12419d80e507ca 0x1534507437587ae 0x3941f2812106ea)) (q (w 0xeec2d48bb486eb 0x15bc58485370a6a 0x39402483750a0e 0x1b9450c879886eb) (w 0x18a4264877913fa 0xdf452b43e58c8e 0x1edc3e787bf059a 0xf9418d832f062a))))) (q (q (q (q (w 0xa4412143e58242 0x16341f287b5109e 0x2e5c26e81e10b06 0x4840048d350122) (w 0x66c0cb819f1612 0xdc2a9852509de 0x1242ac83b70342 0x33ac48e806506ea)) (q (w 0x33a21f2c0e507ae 0x8042cd831905de 0x247456683e50146 0x154c0d08ceb0ab2) (w 0x48419d83d7033e 0x111c1ba804901ca 0xf960248375076e 0x8b42fb843d00b5))) (q (q (w 0x25e41388273050e 0x160c2c686230ef2 0x27543238d3509ba 0x149420c84ef1612) (w 0x1241db80e50aa6 0x10f619d83e506ea 0x11ce3ff89090fc5 0x19042398547185d)) (q (w 0x1ab41668945130a 0xa1c1cf8271062a 0x10fc2bf85c70bf2 0x10f4293804b1a1a) (w 0x8044e480a5196e 0x2420c8b9703c2 0x6d42ac860d0c8e 0x13bc4ea8bff006e)))) (q (q (q (w 0x154c29285091762 0xcec1f280e51612 0x2961ba8049076e 0x2f741cf8ba70a55) (w 0x3221ec4a30bf2 0xc5c16c839f1bc2 0x343421e857f0632 0xdc0528ac30946)) (q (w 0x2ec427789d517fe 0xf5c2a985250a12 0x2b340728b09076e 0x12419d83e50ab2) (w 0x25e413940a586ea 0x27243bc8cb7046a 0x784100843d8c46 0x13842c1858b0b1a))) (q (q (w 0xdc0d681b5014a 0x191c732855916f2 0x18342848bb109de 0x2c244ea80490aa6) (w 0x111c1f2833b01ca 0x2960248375076e 0x2b44fb81671a9d 0x25144c2867f06ee)) (q (w 0x1ab435987d50f36 0x7dc14382730a8e 0x38a466c8d41046a 0x804186857f1392) (w 0x39c272846703c2 0x6dc76089d51cca 0xeec24e84e9022a 0x12242928491091a)))))) (q (q (q (q (q (w 0x120c0248ac112b6 0x52475240e5814a 0x19cc4d589f7089a 0xe820b3c7790ede) (w 0x59c669831b195a 0x35040fb85470faa 0x16342f88d391392 0x6dc76080e50b0a)) (q (w 0x2b0c24884670c8e 0x4540738535132e 0x127427283bd09d2 0x1224292848d0776) (w 0x3994560895b07ae 0x29424180490ab2 0x1e9c2a3879a81cb 0x27246a08c8882cf))) (q (q (w 0x14ac02980591396 0x6b40ae8e65006e 0x2b0c24e804901ca 0x14d44ad8525132e) (w 0x1224560848d0776 0x120c248816707ae 0x278c31840e5814a 0x29a4691839f0712)) (q (w 0xdc10089311a72 0x59c076875d1972 0x3944c784670092 0x265c56185591cca) (w 0xf5c4ad80a50aa2 0xa4c11a88f28677 0x191c0f082011392 0x3994072898f0092)))) (q (q (q (w 0x27241498b0e86eb 0xdd42c28d390b1a 0x6d405e803706da 0x3944c784670092) (w 0x2942a889971586 0xda1bac3d712b6 0x59c19d875d035a 0x263c052846706ea)) (q (w 0xcee2ac8e6501ca 0x2b7c1bac49d01a9 0x2942ac88f10a0e 0x1242b88c7901ca) (w 0x242c56343e58676 0x379c2a287a8897b 0x12f22cdcd83052a 0x7842cd85a5846a))) (q (q (w 0x49c4e58b97137a 0x1241eb800900aa 0x29419d848508ce 0xda2e8c0e51b06) (w 0x13c2e8467f977a 0x174619d841b0a56 0x16e429580d30711 0x12f42e181e10816)) (q (w 0x27c42e4804901ca 0x2942338ac70eae 0x6cc75b85d119ce 0x2b1c3b086e50cfe) (w 0x1241eb859b046a 0x29419d848508ce 0x14aa2e1c0e51b06 0x11544e58a5300aa))))) (q (q (q (q (w 0x26f4100858b08b2 0x12419d80a50b86 0x19fa2e1c5591ca6 0x7843728b4b15aa) (w 0x8d456384bd0ec2 0x121423383d70b36 0x35425080e51b06 0x12f64e0833b014a)) (q (w 0x49c0a08e3d1d35 0x24c404a8b4b1a8a 0x339c25e89bd0402 0x15642e184a1096a) (w 0xf944e080d51ca6 0xcec07280a507ae 0x31e44a640e58092 0xf9605280490ae2))) (q (q (w 0x2941f289c11299 0x3442072c0e50676 0x1b945de433b9bae 0x1ec4389884a87cb) (w 0xf943b08ac70f9e 0xcec6468ab10486 0x7840fe857f0e36 0x267424e8ccd172e)) (q (w 0xdc4cb84eb09d2 0x15442a781970336 0x24740d08065016e 0x29423383d719d6) (w 0x2de02480e50242 0x1f8a121c5510149 0x168c2a18819170e 0x1d9c01b803d0b1a)))) (q (q (q (w 0x67c0d08401163e 0x1242678559032e 0x2dc07280a508ce 0x22e44c487d08677) (w 0x22dc4c487ce87cb 0x166e58d8d84897b 0x12f42dc81e10b49 0x20e4024846707ca)) (q (w 0x2ac423e864708ee 0xf9605284850906 0x54427b85b11b4d 0x2614036812d09ae) (w 0x1f446468e7d12e2 0x229c3d987ef116a 0x1b6c36e88331102 0x163418d83991712))) (q (q (w 0x2ac41f2862d0c62 0x2dc23386471072 0x11dc23e84850906 0xcec2ac859b014a) (w 0x3a6a036c4950092 0x2a6403682010d9a 0x39c232852b077a 0x24c50381610836)) (q (w 0x65c05284850906 0x68401e80370336 0x15642cd80b70486 0x131c02480e50676) (w 0x1214241846707ae 0x68401b833b014a 0x15ac06a406d81ca 0x116429585830942)))))))) (q (q (q (q (q (w 0x45c0af818f08ae 0x394052855900da 0x2942a780490676 0x1b64fb87dc8093) (w 0x1de40a4867314ee 0x163426e86231a6a 0x27245c58207046a 0x183427780490c8e)) (q (w 0x2b044ad85250006 0xb541bb87dc814b 0x1e2c4c28a4b0c82 0x34343b78771092a) (w 0x171c2c68d510c46 0xad42fb85f91a72 0xc0048125014a 0x142427780490c8e))) (q (q (w 0x1f72052c60d12b6 0x14ac1bb814914ee 0x17dc2e384310c82 0x19cc4c28915050e) (w 0x188c3bc877112f2 0x2e2c65b82350b1a 0x6b402486471392 0x2ec45bc8037036a)) (q (w 0x18342a984ef0a12 0x2de4ad8b0913aa 0xad41408d550bed 0x28429284a3016e) (w 0x2940da8ac11586 0x2ec45bc8037035a 0x275430684ef0a12 0x39942a9895b1612)))) (q (q (q (w 0x784101843c814b 0xf7c2c1858b0b1a 0x29205bc95b0c8e 0xdc0da80b71d7e) (w 0x18342848bb116f2 0x2c244ea855309de 0x2152052ce6512b6 0x2de02487f90a8e)) (q (w 0x2941bb8cab131d 0x32cc0788af10faa 0x1b243c5898514b6 0x6b43bc876f0ee2) (w 0x2de419280370c4e 0x13bc284860d1762 0x191c584855313aa 0x2dc16a8e6512b6))) (q (q (w 0x240668c52814b 0x4b63238a5e81cb 0x4b4191893513a9 0x6cc0a0803706da) (w 0x13a407380e5024a 0x1544688849d15ee 0x2dc560895b0092 0x1bf42928b670912)) (q (w 0x2b044ad848d0912 0x394216852a8407 0x1242748d01019a 0x2ddc2f2424392b6) (w 0x1da436489ed0606 0x191c1928a4b0ed6 0x2b0c11e82628677 0x2c445d08d43073e))))) (q (q (q (w 0x39c63f86310872 0x181c078860b058e 0x1d5c3ad878b16fa 0x275438d858d0bca) (w 0x90c24a84a30676 0x3b46948bb11972 0x191c0d681b50366 0x2dc16a895b0092)) (q (w 0x80c4c785c908ce 0x156405285511cca 0x6c424e824281db 0xdc3ae81670916) (w 0x2b044ad855101da 0x80c4c784671cca 0x1f52076c559014a 0x16440de83a50c2a))) (q (q (w 0x151c10c829b0ac6 0x2b1c2f285c1143e 0x27b4544877f08e6 0x1dac3b4878b0ce6) (w 0x59c12184950c12 0x191c0d681b50366 0x172423380b705aa 0x8662a88e650aae)) (q (w 0x2754305848f160d 0x1d746da8d3302ce 0x191c10c803706da 0x2dc16a8ac112b6) (w 0x155c4c785c908ce 0x80c0768e6515e2 0x52c559014a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(18,127008760782983),(22,7305734908138730094727),(23,1116998822741934174),(25,16617053857904990317674203731435069449),(27,12885680192),(30,14362869846),(35,126033247002113479417102347),(36,1499231),(43,114363102093451),(47,11142617133720371707918),(52,1012658830855501803807421095942),(54,94907392157211589857370138),(59,122406174417886809864421391),(64,86871888846983),(65,121506236194840),(82,120960104775775),(83,963870386419859607),(91,113260301639734),(99,10589548077888759070767),(101,16616688747293212372292601788047179791),(106,125358554357967),(114,8117513261617339621523),(126,1540278906014392339),(132,118477903405421912725274630),(148,1711434386438447196),(150,3505174140969701269526),(152,8486430102296889712670),(153,8486331036855090684078),(154,8523368657784717525126),(165,9150269686874108518416),(180,4169446089252350861326),(189,14362787926),(190,8892380107599735521449),(220,80273610948643),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(229,14905419600110310195234),(230,92918531571846),(231,95117554827398),(232,99515601338502),(239,194620672491619),(242,2089335797133173826439968242941962),(243,1360184397399375886),(246,1666395640982986834),(248,10846928735012546469894),(249,10847144907794660253702),(250,10847144912192706764806),(251,510079054511317530152456601614),(259,8523413684433464967302),(260,932356186829086879),(261,1035927981128999046),(262,1035927981531652230),(277,126456722907200),(279,1360113478899441702),(280,1080943078694838315),(283,11677712430),(285,10994736874783114616842),(287,11678351531),(288,11544125578),(300,1121528813870096557),(303,869295894964838541),(309,51680335159311),(326,122105197422654854925770786),(351,1121528812259319953),(354,1080963428250927248),(356,3023159),(359,21269676406271695824545494682793426975),(361,1396146123604934675),(365,12215287987),(366,12081062034),(369,2587200900494698076248199877487385150965801094),(374,69518990556983810836668472),(379,74962293209726508034818248),(382,7859263338288086687922),(408,15369510940),(409,2028399433919380983149711151349784),(410,614054529363309102598229131288),(411,2434136759790973803798492227059736),(416,157783945527322),(422,1360184397399408654),(424,1116994424628682904),(433,596756620582891845569813807310),(441,96719821601901806480793656),(442,1026938926702141647),(444,15089887047995372142626),(445,708171223601783476480765640798),(449,120951849705499),(451,12886450332),(452,1121502422369714342),(457,175926222979120),(461,122407908650548009959440401),(470,14794739153262386675778),(475,16175112400),(485,136352394838046),(486,6775131975356348764950071230414920),(494,127007486042247),(500,990907380702765195),(508,1040453024454729929),(512,16711819465),(514,74962293182697762505490639),(515,91280688606981318882222094),(520,1486230763086635018),(521,1486246156249423882),(523,8412670174545636294795),(530,74957828539144485997043759),(535,136903627743435),(538,125359158403281),(541,72846340947973834312122568),(546,3947873474142919671822),(547,132506655162589),(548,4464634531777360625693),(568,1349348909256789893604516292838374164492591110),(573,1026937277300465809),(575,132505044328590),(576,3547423),(589,1522263958689046546),(591,1445717609974202416),(597,96768768655403),(603,1121502422705234089),(610,72846267111454094946189407),(612,52594029082371304265809966),(613,544987787553079351),(615,136353804828767),(616,132506990542897),(632,122408203798455938494070850),(634,511804786775567017320404041085301027045410),(641,1121521666105204940),(648,75264524651099022461124785),(650,125358889861273),(655,98967590600810),(658,125358889951436),(669,125359158263965),(670,2150183021712667094620374800023562),(671,1080982672120594589),(676,9150404801458388541468),(684,227),(685,1884387),(686,136355079839911),(695,16711983320),(697,136903694032953),(704,15235342503),(713,9150670554527931392200),(715,614090803483982864733130448976),(717,127008761110697),(718,13282160193960348811304),(719,297137347494716228791800496162),(720,891425031574052344718489354278),(730,1080992019110232232),(731,1117020816129196200),(732,9150666051479267508390),(745,277331515939561726010775109666),(747,9150670554527931400392),(748,16108069036),(749,15906611372),(752,1121523865061089449),(775,136350046003230),(778,34714700495732396962055167619476091854772104347677),(779,208915330334773),(781,16443408564),(794,1121523865061097589),(799,1085489020661268687),(804,28455207006),(809,544987236320862256),(811,14351864145614343323654),(812,132505044336838),(813,14499438098204019736582),(814,14315123789751604543522),(815,105563585773629),(816,8523422700980246069390),(817,8855301946026721869968),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,316946806048744545341571121166),(822,75264635363109006095352008),(823,8486326530506415587462),(824,3514655),(825,3547451),(826,684627416971264024),(827,14499591230488700059682),(828,522468138672390173),(829,1288161447776223311),(830,3481873),(834,3449113),(835,3514649),(836,3416349),(837,3383583),(841,1414163271698866205),(842,990911229328965786),(843,1085473625350676636),(844,39881505372515223284170503849406939231),(845,14499591248083033849922),(846,1121523315305275561),(847,28992077918),(848,229255959691314),(849,3186983),(851,1040450275608092807),(853,7084297404314104045593),(856,750256347167884343290116620302),(858,2028448957264014187361744988487686),(860,2271877479334687806636249575604240),(861,544986136809275448),(862,3187043),(863,8597218687773478412494),(864,96768767647783),(865,3122240455364105195389349438561857214248787978),(866,963853886832238615),(867,2810167),(868,3547447),(869,68915560944106289157628051),(871,1540282755446235158),(872,4722848419710847303727),(875,87421510336535),(876,80273610948675),(881,316941062212147251711515475982),(882,3547457),(883,14647165200672710262850),(884,247607957162471252242194317318),(885,3318099),(886,14942313105852063088706),(887,80273610948709),(888,711649014735487006),(889,15052993570294320398402),(890,101167352111273),(892,1035908187906162790),(893,1080944184179867760),(894,132506453704913),(897,28411823044005510452027406),(900,3481935),(901,3514703),(909,136904768684244),(911,1116998270905163831),(913,3514711),(916,30226576963107594317611036),(918,1116972981198831736),(919,80273610948714),(920,1288077325875011610),(921,911181903773496907051444265040),(922,3984978658960615907354),(924,1508763056686776390),(925,3481959),(935,869295894897729693),(937,15571148998),(938,64685206127272410331078795),(942,508965587134193681),(943,614087478163499400184294334552),(945,119311374639250),(946,117661569466463),(957,36574286196933771651694657),(960,576512433376804890),(961,203426094538802),(964,576512433712496688),(965,3383667),(966,66526762467388),(967,28186771550),(969,1040453023917793481),(970,2454431560583041301546289728946210),(975,117109666349102),(1018,316941062212165265560269144081),(1019,16443449524),(1034,819735405792378934),(1036,1080981572138434655),(1037,508965588073840688),(1039,927821796849270862),(1040,614087474953342583097046794320),(1041,108202661326189092844003375),(1046,2914918868503522131982),(1048,121509995208902),(1050,132506722107596),(1056,1121523865061171369),(1057,960671696029278924051612762146),(1074,119310837670039),(1117,864786795631353905),(1118,196819561537603),(1119,196819561537571),(1120,136905372664009),(1121,113813011112078),(1122,1012721393541574235948121702410),(1123,11142049619144025038865),(1125,2629919),(1126,118208171499662),(1127,7932924202246808387719),(1128,576512433712398365),(1129,2941215),(1130,3449209),(1131,3088705),(1132,13651707594120987295774),(1133,11806425166163170754577),(1134,3383599),(1135,13872496542763753201752),(1136,27717009502),(1137,427877702083936282),(1138,4722911482202540408888),(1141,3383611),(1142,4722848424660931493926),(1143,74960485190077466081837190),(1144,9150666051479267893455),(1146,3088695),(1147,100615380738099),(1148,74962256293719262832951494),(1149,972895730972352647),(1150,10551960996357672771609),(1151,8412692695292820635790),(1152,136904500256972),(1153,3023183),(1154,990907377078362251),(1155,11142297321521979711530),(1156,172626681258013),(1159,28723642462),(1160,1292559484488859662),(1161,1080949679992610877),(1162,1360145914559586318),(1163,86445796872658867559522382),(1164,911162559004888571988586995760),(1165,113812742217870),(1166,968374535870169230),(1167,1121523865128206516),(1168,132506722082992),(1169,1414189111228907567),(1170,3449191),(1172,62871780463826073608839312),(1173,175926222905361),(1174,1121528814205984944),(1176,1044962122311065775),(1177,559606930624056423382736355374),(1179,4722789864667407892497),(1181,55011991514685236757053486),(1182,35062833747485958683197522),(1183,3449143),(1184,1292624905967648790),(1185,113643749955257344492765209),(1186,3416379),(1187,2580767),(1188,864771402066083904),(1189,118211594494102),(1190,125359158337743),(1191,1040449725382910154),(1192,3481903),(1194,28714386540302495658483734),(1195,6715398548333900587023),(1196,1288077324264357913),(1197,117661569892447),(1199,66526762434616),(1200,157783945461786),(1201,3383607),(1202,4464634531777360658488),(1203,2629943),(1204,614064202171868113228238471190),(1205,3449175),(1206,2810143),(1207,28413003779752411055472662),(1208,3383639),(1209,270246216762343446),(1210,3210003707894929006617),(1211,38689426680315922522431502),(1212,3547439),(1213,4340945744509329376183600873127950),(1214,391836259406028825),(1215,13577312602188029632529),(1216,1040432131183337622),(1217,170427993604118),(1218,3416445),(1219,1121530462063755417),(1221,1630414672719790127),(1222,932341340804694166),(1223,1080977170870698079),(1224,932341891634380959),(1225,14315123807345938333762),(1226,1026940026482188491),(1227,118761685704851),(1228,136903627784342),(1229,1040449725315760270),(1230,824241204979908742),(1231,788217356300238987),(1232,1085473625686343855),(1233,117570471175457090184601610),(1234,2213857014314992615446),(1235,172627352543258),(1236,9150301218122102784120),(1237,3383631),(1238,1400636528287465486),(1239,16644571265),(1240,96216798019623),(1241,136351321169966),(1242,2744607),(1243,1121523863249158325),(1245,131951596937240),(1247,62871780463815627174445190),(1248,125908443971679),(1249,3247018808625449869326),(1251,5756032695184325312527),(1253,1040432130981970062),(1254,16617114724944771795730637837180223498),(1255,1035913683047817277),(1257,1085481321395232934),(1258,1117005967889727583),(1259,1117010365936238687),(1260,86868331618334),(1261,28411527860064937010446350),(1262,972895731307430035),(1263,1035923583082487942),(1264,9150670557827942449320),(1265,16443138194),(1266,1035914786183626779),(1267,576512431430483982),(1268,16711983288),(1269,132505715417264),(1270,3481969),(1271,1445725857251000376),(1274,1040445877024710791),(1275,1414189110020775962),(1276,4722789856972504424465),(1279,1121523865866666196),(1280,1441222253865271325),(1281,3449203),(1283,113810125013131),(1284,1085469226834428073),(1285,1711438235265892412),(1286,968388282987135177),(1288,1715941831134904376),(1289,1121523314097201318),(1290,255044362479333145473217339406),(1292,175926222979101),(1294,51681408974877),(1295,1630365194696540234),(1296,15906472108),(1298,1121528813870252208),(1299,3505174138770610692122),(1300,932336942758183047),(1301,132505110650929),(1302,2028404384168011861222355525255174),(1303,3416435),(1305,1360145914492403726),(1306,118209782341767),(1308,7600878300365559554063),(1309,8486466158039661658246),(1310,931027632500442595834974445593),(1311,3948067141022061551642),(1313,936862532081139847),(1314,1116992773347090489),(1315,36574286115857430198239257),(1316,1085495068847743184),(1317,203417771982898),(1318,711652309847171095),(1319,229252201373738),(1320,8486466158035635101830),(1321,96218408665226),(1324,10551929466763308425241),(1325,170428060852246),(1326,508965588745044048),(1328,576496490189873174),(1329,427877702486646806),(1330,427877702419292182),(1331,1116976274834137143),(1333,1085473625417785500),(1334,136351119769643),(1336,113813212414094),(1337,1085492868750647503),(1338,1288081172555079702),(1340,125359158403287),(1341,824254950418817166),(1342,113643491664804369251631160),(1343,7084261359569871495198),(1344,203416228479031),(1345,3505174140969633914902),(1346,36572035410387666129330190),(1347,15302631624),(1348,3481963),(1349,3984978658961488429082),(1350,103915594293390),(1351,96218677321870),(1352,119311173214354),(1354,3416427),(1355,100059182391339),(1356,134704537428114),(1357,74962293182684566352421020),(1358,932345739924816007),(1359,7896026205551489368087),(1360,3187027),(1361,8376922398624015532873920360808514),(1362,508958439301939247),(1363,108208048306936699987705926),(1364,3187019),(1365,132505916866767),(1366,1121515068766748853),(1367,13872528070708178649113),(1368,1080959577744744497),(1369,1080969473349263407),(1370,1711429987989159996),(1371,1040449725517127830),(1373,8412710711340798935190),(1374,4361238061868040971532107659731082),(1375,8486470663288824971398),(1376,125907907100767),(1378,116009148268686),(1379,1657386792460615728),(1380,62871780463815627778539664),(1381,3247018808627060531226),(1382,1085494518957400233),(1383,936862535503896711),(1384,936862535503962271),(1385,125359158403272),(1387,1026919682631098536),(1388,27918336094),(1389,86446682316374402262614038),(1390,1855553423006335036),(1391,1040450275608510671),(1393,9187577559523492823249),(1395,576512433376870426),(1396,576512432705716250),(1398,4722789852024635015190),(1399,38690090763120168722120729),(1400,1035941174596911199),(1402,6420178590514285723782),(1403,118761685926023),(1404,114363102478471),(1405,132505044336775),(1406,1950088878576943126),(1407,136904768421977),(1408,8486475169637500305608),(1410,8486466158589753508040),(1411,75264635363109006095343816),(1412,136903963369680),(1413,9150670554525783654568),(1414,8486331036855090659496),(1415,508963937866752048),(1417,576524530555273298),(1418,13208413754460270772294),(1419,116010826260627),(1420,1121523315976634537),(1422,1121523315976364201),(1423,8560329705974331457736),(1424,1040455772629491847),(1425,13577853047339735679056),(1426,1121530463808970968),(1427,936862535235461255),(1428,9187559539074112323751),(1429,9150404794861318774800),(1430,116009685147786),(1431,1121528813870399686),(1433,7302553858654636807934968194465862),(1434,9187514494833246453960),(1435,11437373169657520209951),(1436,8117531279314249793682),(1437,1121528814205984976),(1438,792356585258722914493996171311),(1440,1288072926217846801),(1441,972895730904776839),(1442,1121530462130938039),(1444,130305953980587),(1445,116010759012502),(1446,72846488431799447537066040),(1447,17780452892580513814275791073520713762),(1448,75264487744119319828267208),(1449,6752197464743073595422),(1450,1085495067505451150),(1451,576512431430516758),(1452,100949106390483070995275783),(1453,1121502422705299632),(1454,977398780709626007),(1455,118761684787223),(1456,792729752087707787),(1457,203426093613138),(1458,792729753228730503),(1459,8486475169637701632200),(1460,576504185093308433),(1461,132506990542953),(1463,828762946549137542),(1464,1026919683100868776),(1465,7600923328665922953231),(1466,1049435481946030249),(1468,544999332492353561),(1469,75264524642109967228846280),(1470,127248629965811031174692886),(1471,114857140314786373384503353),(1472,1711438234393477149),(1473,6308765744),(1474,9150670554525783679148),(1475,34155991754766555199807505),(1477,8560329705972183711912),(1479,1121523865061171383),(1480,132506990485703),(1481,132506990485680),(1483,100616455241874),(1484,13652112894997371207764),(1485,1630361895557636173),(1486,1121530463808970936),(1487,127008761258150),(1490,1855553419583356976),(1492,127005875232903),(1493,136905574121529),(1494,9187564032779745624237),(1495,1121523315976560841),(1496,927828394858242072),(1497,8560329705974532849870),(1498,1121523865866707160),(1499,9187564043226448634072),(1500,100949475365900790123339790),(1501,175930450911288),(1502,21475369008),(1503,8194979881215310306588647251050566),(1504,132506990280785),(1505,8597218682273772396691),(1507,10551960978765486727193),(1508,1044962122311327951),(1509,8486479672687237652682),(1510,1103507267192979656),(1511,9187564044322335940742),(1512,114363102224523),(1513,123616834470152191827386402),(1514,1288077325875011598),(1515,819750800968704143),(1516,7464543302034975121872213387386988),(1517,8855486620551492485288),(1518,132506722107595),(1519,8006855317922267128010),(1520,9187564041576107335884),(1521,1085485721589465289),(1522,132505111461993),(1523,108207753123015370616922210),(1524,8117513262166759915663),(1527,1630361895557480459),(1528,1040455772629557383),(1531,100067437764751),(1532,111225898316026437949849648),(1534,66526359593016),(1535,66526359592985),(1536,15503925449),(1537,1121521666105155791),(1538,510079054511412114540724477974),(1539,8412683685340961161351),(1540,136351656615990),(1541,15089733908563597942790),(1542,175929981149237),(1543,1414189110893363247),(1544,117269494144196338226946082),(1545,1026939476256555165),(1546,1441222253865246745),(1547,819754099772031030),(1548,203417772114002),(1549,1085463728873414798),(1550,1085463729074946190),(1551,932356186829086859),(1552,8486322025257252274310),(1553,1044962122311000233),(1554,936862535235526815),(1555,1049465169229701254),(1556,1040428282691272873),(1558,15503769766),(1560,1540348726613663766),(1561,203417436569655),(1562,12212194965348715659298),(1564,51681408991274),(1565,70428415436174596618125454),(1566,936862535571259531),(1567,7933045803833653018759),(1568,3505174138219110014998),(1569,28714386544808844065030166),(1570,98416425255046),(1571,64684246752438998931751054),(1572,8486322025256245641350),(1573,62568368241640420567761031),(1574,96218408771726),(1575,8486470661088258187398),(1576,16616688737389691836617105506075492358),(1578,824254948606820487),(1579,1040432681274695830),(1580,788210208669253766),(1581,1085495065357689003),(1582,38688024552122086167093270),(1583,170428060852262),(1584,1121528813870317752),(1585,1441222253865205789),(1586,1630427866859126826),(1587,1040455773166289031),(1588,14765654105),(1589,1040455773166624934),(1590,69823804979453883109982342),(1591,8486326528305781686406),(1593,15369437304),(1594,16616688715104353277841031299877453839),(1595,4722789847626051567654),(1596,125908511481958),(1597,2028456387020017684960776139390982),(1598,128107534688406),(1599,9187577545776375971992),(1601,8486326528305781686415),(1602,1693423836756508728),(1603,15503319175),(1604,3948031109475726401550),(1605,576949579437753854169768378502),(1607,226507985788976),(1608,116009148244110),(1610,121510397894802),(1611,132506722099376),(1612,87421509361679),(1613,4464621024277013389359),(1614,828762947891486858),(1615,544983937785987101),(1616,1121528813870399654),(1617,277328795044833386145847509058),(1618,13356478642840375132207),(1620,11142869348493644128270),(1622,103916198355110),(1623,1035947225669755014),(1624,299615645461923308781659619353),(1625,1666395640982986802),(1626,711647911263723535),(1627,927828394320977935),(1630,12322888959833724805134),(1631,111225898279992691517685777),(1632,576504186167091222),(1633,927828395126538267),(1634,1080950782457413659),(1635,6774919088359350094984720541106190),(1636,1040427730720604295),(1637,7600923336362504347663),(1639,8412526042313250930856),(1640,810742502202261534),(1642,864790096045736000),(1643,7084337941660231131200),(1644,132506721845420),(1645,8892118868581690892434),(1646,8523413693231168536710),(1647,8486466149785069477952),(1648,7084265881866633003072),(1649,12416573609),(1650,968370137823658119),(1653,968374535870177414),(1654,1035945572643422303),(1655,1085495068847669424),(1656,136123913954110099019494177768791812939782),(1658,16443400371),(1659,1040449725315334291),(1660,788217355763310608),(1661,510085402036187522577743298694),(1662,1035927977034801206),(1663,86869002788894),(1664,65289927304997658451706002),(1665,1040455770549117063),(1666,1040432681274704047),(1667,9187577558973266985127),(1668,96768768704678),(1669,7637776301465502171283),(1671,16175128777),(1672,1085492869287575764),(1673,138851822372180542020913183647253517320198),(1674,7637780809464317075622),(1675,1103507267193020623),(1676,69520318754077916061499430),(1677,1630362445917470767),(1678,13651707639209487368242),(1679,113813010899089),(1680,118761685573767),(1681,1117024664621293736),(1682,121510532145350),(1683,1121528814004633821),(1684,1080981022584717456),(1685,91819892498566),(1686,752188559012774022),(1687,1103483076057931942),(1688,9187451444437322227862),(1689,4722888959806625251378),(1691,8597218685024632193230),(1692,96768768655499),(1693,12081062039),(1694,101167352152230),(1695,14764679249),(1696,1085482419764977679),(1699,1612347497450889254),(1700,136905372336297),(1701,1121514518809747640),(1702,108202698242195238399959087),(1703,208915330203708),(1704,128106460790951),(1705,13208332681419566997542),(1707,130303940485286),(1708,91279507839656994017574926),(1711,824254949747777674),(1712,13208337187767973437478),(1713,8523359645636050149510),(1714,132502963716201),(1715,8486331036855224877224),(1716,69520208325863988520140968),(1717,16175112368),(1718,6789226074625692450975),(1719,614091105974070521880817033383),(1720,1878063174201868348),(1721,75264635363083714307678375),(1722,69521130766643865874161798),(1723,101167352062118),(1724,75264635363083714307678358),(1725,8486452634044761030790),(1726,106113475526672),(1727,7121154843320854896670),(1728,13208796555480794775590),(1729,1080981568917209183),(1731,1612380483001057383),(1732,6789226074074862731402),(1733,6752296548333794738314),(1734,564556275254132233777798439050),(1735,6789226076824111595666),(1736,932341339932188702),(1738,1121523862846480534),(1739,100617059352711),(1740,564555066033151200969620537478),(1741,1116991675178483832),(1742,824250001945411719),(1743,7637780809464249835658),(1744,5050914272351927793952714355212432),(1745,824246153319178382),(1746,96217938968715),(1748,131955220652110),(1749,62266173752288553118916752),(1750,1085473625417834557),(1751,1085481871218172070),(1752,132505648357579),(1755,1121523863517585588),(1756,968375087236792473),(1757,1085497268139303088),(1760,16644874357),(1761,8486466157489234174016),(1762,124806650757288),(1763,1026919682631073959),(1764,8412526040113757872262),(1765,16443400372),(1766,13208413754460539248710),(1767,616568195126043881590753001672),(1769,113643749955257346237980728),(1770,69520909405721580576882834),(1772,74960116241692341310070841),(1773,65591568229887283272237190),(1774,101167351849095),(1775,9187455916698049331334),(1777,1080962878159519856),(1778,7932924197298468274200),(1779,8855148803289835233310),(1780,968375087236792467),(1781,1040432681274720431),(1783,8892357580805170086086),(1784,136904768422068),(1786,8486430115490425069607),(1787,8154433776310594166982),(1788,75264524642109965081100456),(1789,85769020760091),(1790,963870386016215063),(1791,2744631),(1792,1035926881885814886),(1793,711647909116207119),(1794,1085495067438088337),(1795,28455084126),(1796,3367548648892260790728930442054176270729756678),(1797,11806492730053185994799),(1798,1819518574713471015),(1799,231450888945686),(1800,316941062212147251161759662097),(1801,1630365194696540207),(1802,594245071879327059109264850984),(1803,4169446097500835807249),(1804,114363102445707),(1806,7895918079570966880271),(1807,990907380635639962),(1808,411078048925814595148352666896638757109794),(1809,10847144907794660253719),(1810,74962256293718159898493070),(1811,1630414677014831202),(1813,101167352037523),(1814,1914089222441812010),(1815,932341891634380939),(1816,824255500577259655),(1817,132505043869835),(1818,114363101986955),(1820,14351864145615215878150),(1821,1026919682966642856),(1822,136905573728409),(1823,12282355847),(1824,963856087935868955),(1825,9187564043776405405867),(1826,508965588342390826),(1827,64984227425317744529891420),(1828,614087478421330471154002681948),(1829,13208350699117684908079),(1831,9187564041576711315660),(1832,136347495292971),(1833,117658348240991),(1834,1396207697397170198),(1835,96768768655375),(1836,126458200187085),(1837,1121521666105139403),(1838,1121528813870244016),(1839,74962256289216212222337116),(1840,28411970559400859276591118),(1841,9187559539074112315559),(1842,113260301729887),(1843,117570950840342602534051855),(1844,1085473625216540847),(1845,1049465169229701263),(1846,1026941675816779983),(1847,10884029392041627942946),(1848,1121528813668868272),(1849,576512433376911386),(1850,117269494126181939113377821),(1851,13872496542763753201720),(1852,62128715735087),(1853,11585672257869074858031),(1854,131948911910955),(1855,106115557130412),(1856,2028404384168011861222356397809670),(1858,1612380482799722566),(1859,4722848424660931526698),(1861,103916131229862),(1863,8855364976073895190575),(1864,1288072926217871377),(1865,702640708787593232),(1866,72541379050645752696397851),(1867,8855473044873370263623),(1868,96768768434215),(1869,74962256293718160435437736),(1870,8855121769051915493463),(1871,6789212565475876470904),(1872,31133086873890274500878350),(1875,990907380299702411),(1881,9150665986049466630200),(1884,1040450275608486038),(1885,69520355917831526730317998),(1886,69823878775441777262977166),(1888,9187564043225643098295),(1889,616568195125877223662843969680),(1890,38689795660254835544285201),(1891,9187559539074112348340),(1892,1035937327380496551),(1894,1067478468093370536),(1896,4722888962556008579164),(1898,7637866378407462453382),(1899,86447051503458558722375792),(1902,1085497259615461425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394391 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b62c681e10b0d 0x59e3238a110c81 0x2ec4101c1b3006d 0x86605b83250646) (w 0x1cd441d82b51709 0x56c5bc87dd006e 0x20543e0885d0aae 0x18340a4804910be)) (q (w 0x201c54287cc8487 0x6d454d809e858f 0xcee18d871f035a 0x32cc46c80f10f9d) (w 0x1dbc364878b14b6 0xb1c19d86270ef2 0x191c306824305aa 0x296a121c14900ca))) (q (q (w 0x1f4c19d80f1135a 0x1241218863101a 0xfa4295814900ca 0x1374052846115f6) (w 0xbdc2eb85c70baa 0xedc4ca894f08ba 0x142428384ef014a 0xc8c3e042438a0a)) (q (w 0xdc1b68b7902ce 0x9841a8825d0742 0xb1e02485c70bb2 0x6dc1a8825b04bd) (w 0x10fc0b980b100c2 0x2654230852b0a4a 0xfa428485070092 0x22843af88a88163)))) (q (q (q (w 0x13bc30682c70162 0x29412188f10a12 0x213a12fc5070ab2 0x97451f820b1aae) (w 0x17641de814903a6 0x2c457c845d0a56 0x22b445988b7132a 0x23c4024825f10c6)) (q (w 0x141c2ac80a50486 0x2c42918bde8163 0x80c3dc40b1814a 0x1fe426583250646) (w 0x1612101c0490a8a 0x13142d1892117ee 0x90e4e089010092 0x179c54582870955))) (q (q (w 0x135c320858d0bfa 0x1c8c3bf8585013e 0x23ac0f081b513da 0x269401b86d30daa) (w 0x1f541bb8c41134e 0x14ac378814902b6 0x1fe416a864707d2 0x2be423080490a8a)) (q (w 0x97e2e4845d077a 0x179414d839b1c19 0x6d42c6879b0bce 0x78430880370b0a) (w 0x296c18486070642 0x1c7436489ed145e 0x125426b87250e42 0x360c1de85c904be))))) (q (q (q (q (w 0x1ee41218bcb08ba 0x396c28b8461149a 0x1fe416a820313ae 0x394c2a288030ffa) (w 0x191c058817b1382 0x13bc2ac80a50092 0x22a441088ac8163 0x140447880d51142)) (q (w 0x119c27785590a0e 0xb5452342438906 0x1fe4307880d0f72 0x27042a28c030a2a) (w 0x2c423b824302f6 0x5fa058c0a50092 0x1b6c3fc89570d16 0xdb4471839705aa))) (q (q (w 0x310a0bfc0490c8e 0x2c3a121c32303d6 0x1a6412188610b1e 0x69c01b8ab302c6) (w 0x3124680879f0366 0x116422a852b019a 0x2bdc27484e501ce 0x2aac0248647093a)) (q (w 0x2942a9848508ce 0x165c45041638162 0x1214233816301aa 0x2aac2ac88f10aa6) (w 0x14aa0b1c0a50162 0x11546808243819a 0xdc27484e50366 0x1ed406a875d093a)))) (q (q (q (w 0x58c45688b9116e 0x12142338aab0092 0x58e05880a50aa6 0x6cc01b8ab302fd) (w 0x3346248d010f3e 0x116422a852b0292 0x2b7c27484e501ce 0x15bc06a849d15ee)) (q (w 0x2aac024864702c6 0x2c40528553090a 0x27b4591858482c7 0xd7c4d286d303c2) (w 0xb24184417f8c8e 0x162c2c681e10bca 0x52429584550b06 0x5fe233864702fe))) (q (q (w 0x19b44ec860b1a65 0x17244e0864719da 0x2c8a12fce531b06 0x2a645be862d0eb6) (w 0x97c0bf84950942 0x6cc3ea8a4d06ee 0x1d744eb8037035a 0x1fe43cd82d50406)) (q (w 0x360c2a280d50b92 0x58c0bd89c11ca6 0x2aac233848508fa 0x191c2ac80b10aa6) (w 0x5ea052c0a50092 0x2a7a058c0490406 0x24f45784163949a 0x125430585a90b92)))))) (q (q (q (q (q (w 0x352c3188633131e 0x14b410c89d51182 0x18920bfc31b014a 0x1b2446a830701da) (w 0x4a407387870f0a 0x343c1ea898f09d6 0x2dc052852d0c8e 0x20d205bc60d1cca)) (q (w 0x14dc56085251a6e 0x2f9431240ed814a 0x12540f6878b0ede 0x191c723898f01da) (w 0x29430685370a5a 0xeec05b8e6515e2 0x14dc56085250a6a 0x16a435f40b7814a))) (q (q (w 0x2dc4ea89ff01db 0xeec732817f0ab2 0x14dc56085250a6a 0xedc53c40b7814a) (w 0x5fe2ac88f08253 0x7b64528e491141 0x80e1dd83cf1bed 0x14dc2968e5f0a49)) (q (w 0x4a40bf8507014a 0x4a605280b70a0e 0x7b20bfc3d91bed 0x5fc10188a90ade) (w 0x14d429b852d0c7e 0x2de05280b70252 0xeec1fd854b1a49 0x2b0405285350a6e)))) (q (q (q (w 0x392428f4129816e 0x76c454856f18f2 0x14b44a681dd03ae 0x29409484830a96) (w 0x2c605880b7816e 0x4a62d9852117b5 0x24044ff85a91182 0x14dc1dd80b113ae)) (q (w 0x256c05289c10a6a 0x146c22f40a5816e 0x2de47a8a5a8163 0x19d20bfcdcf0cd9) (w 0x5844d481ed97fe 0x68401b852b02be 0x23340e74203814a 0x17dc05185a70586))) (q (q (w 0x80c218841917ba 0x13bc024820709ba 0x2940d0819f0a12 0x2d3210cc5250ab2) (w 0x12443187c1065e 0x47c56284ec84bf 0x29410c83df004a 0x32243d142198ab2)) (q (w 0x67c024893b10be 0x19405281a1006e 0xb1e17688b28537 0x68401b8bfd0849) (w 0x132442742c9814a 0x1c7c16382c90677 0x149c0c7829b058f 0x13bc10184a309be))))) (q (q (q (q (w 0x68401b81970a12 0x155c39a42c9814a 0x1f7442e885f1076 0x65c0a482c70092) (w 0xd4605281a1006e 0x217c3d18c891075 0x68401b819f0092 0x194163839b814a)) (q (w 0xb2408f8351031e 0x8642c982f70b8e 0xdc0cb850909de 0x8662ee80a50342) (w 0x5842938c3f18b1 0xb1e052818f119a 0x29408f84df0405 0x1cb2164c50909de))) (q (q (w 0x24410184a303da 0x13bc16482c7012e 0x2940d080370a12 0x4fc06f86f283db) (w 0x1974226803108da 0x199c1198065077a 0xd740c784ed0cae 0x39c07a80eb02a6)) (q (w 0x310451382df05aa 0x23ac4d5868506ee 0x366c3e988b70f6a 0x20dc44188ab0fe2) (w 0x2d3436d86df1122 0xa1c155871f0732 0x14a42fb825f0b4e 0x164c2188bdd0a46)))) (q (q (q (w 0x191c10c81ed0816 0x67c0cb850909de 0x107c05281a1006e 0x1d41cd413f8a4a) (w 0x12442a87a31076 0x25920f6c0a5033e 0x1f04604837d0d56 0x65c02488630fba)) (q (w 0x86605281a1006e 0x285430684490f31 0xdc0cf819705da 0x1ed212fc0a50342) (w 0x67c12f88b3142a 0xcec05281a1006e 0x4fe1db813e84bf 0x1e8c163c46f0eb9))) (q (q (w 0xb26430885510be 0x65c306891312c9 0xcee05281a1006e 0x191c19d89ef06e5) (w 0x68401b819f032e 0xb1c45c4351814a 0xd4444888b70f6a 0x13bc02482c90e3e)) (q (w 0x68401b819f0a12 0x1d40b442c7814a 0x29f446b837282d3 0xdc0cf81970676) (w 0xb1a1a8c0a50342 0x12c030413f827e 0x18345bc87b68097 0x370422487e8858f))))))) (q (q (q (q (q (q (w 0x4fe2a6813e87ab 0x29121ebc1a10149 0x29402483df8336 0x2e621f2c3d7006e) (w 0x1af455085c903be 0x187c2c7899302ce 0x191c64241df8ac6 0x77e43f81de87d3)) (q (w 0xa8c46d846f093d 0x1fbc3f187990fda 0x4fe09f8552884b 0x19e221cc60d02cd) (w 0xdc3f4843d9b82 0x14d429c83bb07ae 0xf9409f852d0a6e 0xf961518cb0827f))) (q (q (w 0x286209fc13f099d 0x294024819b148a 0x7bc07a8c5c8893 0x1eb401b82a308e2) (w 0x66c0cf81a10f96 0x216c2af80a50c8e 0x19e43cc44578092 0x1c7c21e44718c1a)) (q (w 0x2a1c0cd87e910b6 0x154c01b852d0a72 0x10f6052804907ae 0x117457c84dd0405) (w 0x2654569850909de 0xda239c43d027e 0xc940cb81a107aa 0x11cc456885b0f96)))) (q (q (q (w 0x12421e84ef0a12 0x1b942244473814a 0x2f742c686290ef2 0x291421e84ef0c8e) (w 0x2940cd81a1006e 0xc1c604448b8092 0x18a42c6858503c2 0x39c4b188d50c4e)) (q (w 0xdcc0c786db0dbe 0x122c47c833b08b6 0x65c3238529058e 0x68401b8a45033e) (w 0x27d410185590092 0x66c23985190962 0x13bc052813f150e 0xd441764203887a))) (q (q (w 0x65c2778203080a 0xdc522843d08e6 0x124052819b0342 0x3e4620413f827e) (w 0x218c3e987f10407 0x68401b813f113a 0x29402481970336 0x66c28c413f88e6)) (q (w 0x29421e84730772 0x7342dc413f827e 0x14141fc41cd8386 0xbb64898a0a858f) (w 0x310219dc4710f69 0xb2455d842501ce 0xecc1d7851d06c6 0xdc522819f032e))))) (q (q (q (q (w 0x66c041804907ae 0x14142a982c7014a 0x1f8a163c4cf027e 0x1b721a8c7e50a86) (w 0xdce40c83639ae2 0x1243ee8c090cf1 0x154a1fcc0a5032e 0x118c0c684e70a36)) (q (w 0xf3c28280a508ba 0x1faa202c13f058e 0xdf448987e507ca 0x2940d08037032e) (w 0x67c0cb837d0f32 0xf9605281a1006e 0x10f61638793027d 0xecc52483ff1061))) (q (q (w 0x1aea238c2c7027e 0x68401b8a4507ca 0xf9602480a50336 0x22e41be83630891) (w 0x11c41f287f1116e 0x10142968083087a 0x68401b819b032e 0x35643df4363814a)) (q (w 0x83412f821887cb 0x19404c818d1802 0x13bc1fe8c2511fe 0xecc1d883630aa6) (w 0x29140cb82c7027e 0x2940cd81a1006e 0xdf40b3413f8092 0x83607c895482cf)))) (q (q (q (w 0x4ec09e80dd0065 0x215c2a188548067 0x150c3e340dd8092 0xd3c4f442198f8a) (w 0x217a12fc1dd03ae 0x3b4543406d80da 0x15340d0825f176a 0x3b602480a50336)) (q (w 0xc8446083730729 0x3743b28a8706fa 0x65c32380ed06a2 0x20c2a6852d006e) (w 0x2940cd81a104be 0x25fc43040838092 0x4fa076c8550f46 0x168c5d940838106))) (q (q (w 0x124101817a858f 0x2c241a8821901ba 0x66c0cb813f0106 0x20e05281a1006e) (w 0x2ed454385a90251 0x68412f8be10a9a 0x14d402480a50336 0x4a609f80830a6e)) (q (w 0xda101c3b717c1 0x83605281a1041a 0x168c2c2821f1a91 0x3e41f243519bf2) (w 0x323c46e897109ae 0x14ac24a83511562 0xef4032818b0736 0x2c1422e846102f6)))))) (q (q (q (q (q (w 0x191c12f8e5b15a2 0xdc0cf819b0092 0x2c2404180a50342 0x4a42a9851309de) (w 0x292041c559027e 0x66c05241298d4e 0x18641a78632827f 0x62e5928b190b46)) (q (w 0xe5c190837d0f6d 0x2b1c3b086e511b6 0xa8c04184670c8e 0x66c5228a6284bf) (w 0x4da1b1c049014a 0x1bc10e865701b6 0x113431282df0396 0x1a1400586ed1326))) (q (q (w 0x173427e89ab11aa 0x14c436d86df0556 0xa04547816712ca 0x30241fc837d0892) (w 0x218c3e087dd03da 0x214c409885910aa 0x107402c803b06c6 0x6240c6852b0816)) (q (w 0x139427483bd01ce 0x122437e84a7093a 0x15440cb84670c8e 0x66c52280830a9e) (w 0x1a2037c049014a 0x25a405780eb01ea 0x1674109829d043a 0x14c437686f30e8a)))) (q (q (q (w 0xbb427e84fb0c4a 0x235433e8c9f0c1a 0x1b7436f86e1130a 0x1fbc48987d10892) (w 0x22e44198881114e 0x191c037888f10c2 0x66c522819708ce 0x20c2b88049014a)) (q (w 0x13a4073812c80d3 0x59c31e806f893a 0x183419d87990dfa 0x1a43d187b50f66) (w 0x20c2a8819f032e 0x124052819b148a 0x12345b386fc80d3 0x2a8a075c0830aa2))) (q (q (w 0x13ec33c86db0a62 0x1834224855709fa 0x1fbc3e888b1193e 0x3ac45c8881114e) (w 0x29140cb84c300d2 0x1a602480a50336 0x1fb437e837d00dd 0x65c034885f116a)) (q (w 0x66c52280830aa2 0x25a2034c049014a 0x17d46958bf70dae 0x167409485850426) (w 0x18945cc85571142 0x1e2c46a87450e2a 0x1b7c27e86ed075a 0xf5429785310db6))))) (q (q (q (q (w 0x1f2c33c837d0892 0x22944548dc10fd2 0x15b443d88ad10b6 0x1564034855f0ad6) (w 0x65c0cd8551148a 0x20c05280490c8e 0xfec27240698986 0x3ae1eb803680df)) (q (w 0x14bc0ef406980d2 0x353c2cc85cf0b92 0xdf41f48c9f0872 0x2940cf8197084a) (w 0x97c3da40f58bba 0x1e2c16480f5116e 0x235436e89850db6 0x291421284490dbe))) (q (q (w 0x67c0cd81970092 0x1a426185dd014a 0x2534041406981d6 0x11540c4852a81d7) (w 0x149424e84e909ca 0x11f423b80a50776 0x1a4075c0eb0106 0x22842ab845681eb)) (q (w 0x22b445288a91792 0x120c07a85690ad6 0x130c04180690882 0x20c2008a8680d3) (w 0xeea07ac5070ade 0x14ac21784930316 0x12459a84e90312 0x4fc2b780eb0106)))) (q (q (q (w 0x141c07a819f07ae 0x267c42640f5814a 0x310416a80e71246 0x28640b086db11d6) (w 0x1fbc3e883210df6 0x4fc0248861116a 0x2940cb83d7006e 0x1bf45a881290946)) (q (w 0x100407a849d0ade 0x1a428385590106 0x59e5328796825b 0xa8c5c38c5d0f6d) (w 0x162c16481e102ce 0x12432380e709c6 0xdc09f80eb08ce 0x2940cf819707ae))) (q (q (w 0x27fc2c686fd16a2 0x20c20080f5093a 0x1a4283856f0ab2 0x22ec58740eb825a) (w 0x20c23380a519f2 0x97c3f641df806e 0x63c14d81df170e 0x4fc23380eb0a4e)) (q (w 0x67c0cb83d7006e 0x27fc2c684a3014a 0x15bc37e8b510252 0x20c20080f5093a) (w 0x4b403485070ab2 0x3ae12f879680d3 0x37410c80f914c9 0x376024806902f6)))))))) (q (q (q (q (q (q (q (w 0x1f4448980f91505 0x2940cb804910c2 0x3ae07587ce81eb 0x59c15182d50419) (w 0x1a40bd80eb01f2 0x3ae05281970092 0x217c094c75d0f45 0x20c233804901d6)) (q (w 0x124034817b01ea 0x20c06e84850906 0x1240d080368093 0xde052819b014a) (w 0x2382024c099031d 0x1c7c4284069806e 0x29612d82ca8107 0x376325864d1171))) (q (q (w 0x1782075c037005e 0xd1c6dc40f58b5e 0x4fe2b7866c825b 0x59e326864f10e5) (w 0x21420efccff1015 0x7b601b808315da 0x21ca106c3290cb9 0x29141cc42199226)) (q (w 0x7e60fc8a12843b 0x224212fccb704dd 0xdc0c0429b8c1a 0x61601b81848303) (w 0x60a164c03709a5 0xdc0c34183806e 0xbb601b84d8830f 0x135219dc03709b5)))) (q (q (q (w 0xdc2274363806e 0xe6e01b845086e7 0x114a1eac0370895 0xdc4f343d7806e) (w 0xfa601b86b087cb 0x1b8a1fcc03713b5 0xdc50e43fd806e 0x109601b895e880b)) (q (w 0x2bb2217c03714e9 0xdc5774439806e 0x112601b88e4887b 0x1a7a225c0370ef5) (w 0xdc3c7444d806e 0x114601b8ad8889f 0x1922229c037121d 0xdc1e64455806e))) (q (q (w 0x115e01b8ae8879b 0x2d62238c03716ad 0xdc11b4473806e 0x11de01b8cc6846f) (w 0x30e2245c0371705 0xdc52e4493806e 0x129e01b88ec893f 0x2342255c0371625)) (q (w 0xdc3c644bd806e 0x131601b8ae68987 0x194a263c037178d 0xdc70b44c9806e) (w 0x133e01b8e068997 0x1b42269c0371c89 0xdc40d44d5806e 0x136601b8e7889af))))) (q (q (q (q (w 0xb3a26dc0370f11 0xdc73042cf806e 0x141601b8e8689cf 0x25da28dc03718ed) (w 0xdc135451d806e 0x147e01b878084d7 0x1fd2293c0370d9d 0xdc7084543806e)) (q (w 0x151e01b89368a8b 0x1c0a2a5c0371935 0xdc5524587806e 0x166601b8e728b2f) (w 0x3b422cec0371d65 0xdc76245a5806e 0xdee01b837a8b63 0x30122e1c03711f9))) (q (q (w 0xdc61845cf806e 0xbe01b802e8ba3 0x34622ebc03713f1 0xdc4b745e1806e) (w 0xde01b8ada8c0f 0x8da303c0f30c0d 0x19403a861f8502 0x18a62d788408c4f)) (q (w 0x18a21a4c3491559 0x7542d7834b123e 0x18a639182ec8697 0x21bc2bb80f90e7a) (w 0x18f66e187c310a2 0x58e6fe81630ff1 0x396a31fc64f10d1 0x141c2418bcb076e)))) (q (q (q (w 0x96c0b9804a8c8f 0x12e2fb843f0172 0x3e41828dff0735 0x222442d80750786) (w 0x1eb445088950f96 0x5ce23384910dfa 0x1f0a324c64f10a1 0x193c43746538c9e)) (q (w 0x154413085f68cdb 0x32da33cc2bb16b6 0xef4654806508c6 0x1a444b5895105da) (w 0x193c436467f8d1e 0xb0c56887fa8d03 0xef403280b51386 0x2dca05ac45d08c2))) (q (q (w 0xaec5d646838c9e 0xf0c39c83d68d33 0x1a9e32788668d3f 0x8da358c64f0ff5) (w 0x35040f086bb8506 0x1cec65e857b00ca 0x1af61e184670e12 0x21c43ef8377181d)) (q (w 0x1b3e4b6833a8d9b 0x2232368c3770fd5 0x230454341f783ee 0x1b566b48b0c8da7) (w 0x1b5e6fa83f90ffd 0xcea36fca870aa5 0x1af635e83c30e42 0x1b86457823512e9)))))) (q (q (q (q (q (w 0x1b8e3e687eb100e 0x8da011c0230415 0xc6c16a8bb302e6 0x305c28382b50906) (w 0x35ac1db89e91b6e 0x76c1dc856b0ade 0x15640d9834b03ba 0xe7c2a8863282e7)) (q (w 0xf0c1f4439f8be2 0x19fc36b8ca906f6 0x6840d68163196e 0xee6277850702f6) (w 0xee41f4c8c10dbd 0xe7c16082870366 0x191c1f443b982e6 0xe7e0b9839f0772))) (q (q (w 0x6143fc89d91045 0x1c343838481124a 0x1b4437043b9997a 0xee43e687eb100e) (w 0x2d9c0bd816303ee 0x6b40da8467196e 0x344455585530342 0x35343fc43b9950e)) (q (w 0x1c84240873b030a 0x1b8c1e182ed0e4a 0x32dc0b1836503ee 0x18ac0d081ad0742) (w 0x5ec67781b50b1a 0x13bc28785070c8e 0xd441cf8e710772 0x8dc0b985590366)))) (q (q (q (w 0x279422288ae873f 0x18dc68d43b98da2 0x1ab44a28a9506ba 0x11162ab8235122a) (w 0x22643e78ea11011 0x3cc0fb4445888a 0x111444287ff0f8a 0x6840d68cb70772)) (q (w 0xb345ad82870582 0x13bc1638b0d0daa 0x8dc2ac81b30696 0x359a0fbc39f0686) (w 0x3b045a28b0d05e6 0x68417143b98686 0x111c10284610582 0x396c72e85a30b0a))) (q (q (w 0x141c0fb84830c8e 0xd2c1cf83b90a1e 0x2aaa0fbc1730ab2 0x39c472e8647150e) (w 0x284027890485c7 0x34f454684b503fe 0xe7e1a18b5b168a 0x82c69c80a10505)) (q (w 0x1ffc4be87c48773 0x25d43f544458fc6 0x1af43e686d1100e 0x12740b1817b088a) (w 0x31fc2c68263045a 0x125425a862d15c6 0x20420e80630a56 0x333c1cf83b90006))))) (q (q (q (q (w 0x6b40da83b50692 0x2a1c68885530342 0xb8c73881b30696 0x18e0b981f7056a) (w 0x49c2188bc30485 0xbc42fb83151442 0x2d942a881a10a9a 0x19e46568ccf19b2)) (q (w 0x6cc1a5834316b6 0x36ba040c507056a 0x1a62121c2b50aa2 0x90c1058b650dfa) (w 0xd2c031850f0102 0x18e0fb82b502e6 0x13a40d080e51a01 0x2a1c6778901093a))) (q (q (w 0x16141008921163e 0x39c417180630b46 0x15640b981f7056a 0x39ac14040638366) (w 0x234c2bd408184fa 0x7de70e87a882e7 0x612121c1e10b41 0x9442cf434980e6)) (q (w 0x6121a5c5eb0bd2 0x2d7c1cd439f80e2 0x318417c8dca8773 0xbe41a74445964a) (w 0x62e2ac818a869f 0xa1c2f4cd05046d 0xa542f446378636 0x18dc1ca4679850e)))) (q (q (q (w 0x368233fc3971c16 0xd22129c2530ab2 0x34bc318469981ce 0xa41f146bd867a) (w 0xd140fc851318ae 0x1a6418b41f98d3a 0x19ac3b081e10902 0x272a1f1c07f197e)) (q (w 0x94e1008d3904a6 0x53c63188cb0305 0x1a7604384628cd7 0x2772368c2d91bd1) (w 0x48c5a146d78236 0x18c42d68bcc8dc3 0x1fc1cd46e38c66 0x2ee05d82ca8ddb))) (q (q (w 0xe6a381c4e10c65 0x31f42da4713936a 0x1c5e0a781828e2b 0x61238ec2250de9) (w 0x2e7238fc0711222 0x49a392c33d1a5e 0x1ad239ac0030012 0x9b235ac4a90192)) (q (w 0x84462847398422 0x9bc06180410036 0x25e40c2818304e2 0x28923a2c2e50902) (w 0x388212ecb3b04ba 0x1d141cb47398e72 0x6023a2c6e50732 0x306074813b0182))))))) (q (q (q (q (q (q (w 0xba3a4c4810899 0x24460e474b971e 0x1d764c284508eb7 0x11323afc00916c1) (w 0x8d422b47658dca 0x1da61be8e0a8ecf 0x71a3b6c295118d 0x120c5f34771812a)) (q (w 0x1dd61da84a48ee7 0x9723bbc2010b15 0x4644a4425d8906 0x1b3c0c34119823e) (w 0xef403289c2823f 0x2ce20c3c65908c2 0x96c05c80610012 0x143c02585f7087e))) (q (q (w 0x26bc48084890a0e 0x61a025c1670d02 0x1e92030c489082a 0x61e3ef80b98356) (w 0x181c4e1814f00e6 0x18435382c71b86 0x194c283863f09de 0x24042ac864f0a2e)) (q (w 0x1860b38681135e 0x25ca21fcc910949 0x7840ff885101f2 0x5840af8a531292) (w 0x193c1bb852b0292 0xaac6c6863c8d9f 0x17dc2c6862b0b5e 0x1b3c218841917ba)))) (q (q (q (w 0x194341883d087e 0x141c31f850f09de 0x1f7c0cf85170ca6 0x2a1c03086b1032e) (w 0x1a0448084890a26 0x193c438886f0aae 0x1a7a20cc9af02ce 0x10fe205843116d6)) (q (w 0x24542bb82871ac9 0x1d443a68979124a 0x21c44378557194a 0x214234fc64f02ce) (w 0x1b3e07380f91b2a 0x2ccc3a182130ced 0x8cc2bb857d07ea 0x1c8439d8a890b82))) (q (q (w 0xb7c36782ed12f6 0x177449082b119aa 0x20f440b886b0c3a 0x12c2e385d50d3e) (w 0x21bc4388557087e 0x194c24481970d4e 0x13bc480863f0a2e 0x144c3408a8702ce)) (q (w 0x370c20c80610d62 0x1b3e32789af0a0e 0xb43658d2b1671 0x17bc31e80391ada) (w 0x1b3c2c6862b0b5e 0x171c2ea869f107a 0x155c20c843f0096 0x13bc4378dc307c2))))) (q (q (q (q (w 0x145c283863f0a1e 0x65c0cf864f10e2 0x144c54380610d62 0x1a044d789010912) (w 0x141c16386a702ce 0xb64d781670ab2 0x28942c2821f0169 0x105432385a304ba)) (q (w 0x12243278559005a 0x145c480863f0ca6 0x59c34084ef0a0e 0x2ed4555402d935e) (w 0x26bc0b3802d0d02 0x59c3408aab1a4e 0x21c201cc02d135e 0x1a041f4404b8c9e))) (q (q (w 0x1864d78167005a 0x59c2468681150d 0xf861388236816b 0x36621f4c64f0f49) (w 0x19b2003c00b000e 0x59c1de83c3165e 0xe4353863f135e 0x6244c5852a8833)) (q (w 0x296416686b10632 0x182c25a86530c0a 0x78405a862d068e 0x208c2be858d0c92) (w 0x18fc01685570aee 0x120402586810dfa 0x1c145178a950e1a 0x10641cd8707124a)))) (q (q (q (w 0x1a0c35389af0ab2 0x119c01c81670922 0x2c6af40b580c2 0xc64072812719b6) (w 0x7843248d97068e 0x18142be82cd05aa 0x1c143838a2f124a 0x12c2ab84190912)) (q (w 0x12d430c860b176a 0x1a0437e802d0c5a 0x19b405a823719c6 0x184246855916f6) (w 0x10fe0b389af0072 0x1c1558c5b1839 0x338c21f839b00ca 0x8dc20c84670d4e))) (q (q (w 0x15645bd866d016a 0x18b430c8039091a 0x18437e89af005a 0x34b221fc68102ce) (w 0x317c32481ff061a 0x1cc14186b103c2 0x1b24385839b00ca 0x17c42bb873f0e7a)) (q (w 0x2d411b843f0b1a 0xfa423386a70636 0x19b42ab84190922 0x184246855916f6) (w 0x26bc0b3804b0072 0x57c6c48648816b 0x2b5c29582d5047a 0x189c20582370d62)))))) (q (q (q (q (q (w 0xf54302868300e6 0x1cdc3858a2f0736 0x12fc30c85770e7a 0x16342d785f10c16) (w 0x2d431986e30c62 0x10645bd866d0aae 0x119c01c86a7005a 0x1a0437e848d0912)) (q (w 0x1564030849107d2 0xe602589af02ce 0xe4460849d1669 0x1bf424189af005a) (w 0xd22025c68102ce 0x62a030c0730e26 0xef403086b10242 0x13a427280e70282))) (q (q (w 0xe4025844518c2 0x1bf423389af005a 0x1a9c24883e90d02 0x230436f81670906) (w 0x59c4d78681005a 0xc04a8d74805b 0x16a01cc23f0482 0x106c02b8bd1012a)) (q (w 0x1f0c07c88508097 0x9441258360816b 0x20e52280828283 0x218462b862b1261) (w 0x3cc03041679162 0x62e69b862c80c3 0x182125c6fd0be5 0x34c0c740618786)))) (q (q (q (w 0x2400280a30cde 0x1a45d240a3822e 0x94603283e481a7 0x38d21f4c06514a5) (w 0x1d941ca44198126 0x12fe0028d9c887f 0x189e3028a03089d 0x1d5a31ec0f118b9)) (q (w 0x160a31fc5eb00d2 0x24621fdcb1f07f6 0x192622a80d313da 0x34a329c7230675) (w 0x1a84228466d8526 0x1a0e1de85888d03 0x18ca34fc70908a9 0x17da350c31716ba))) (q (q (w 0xbd44db46a7890e 0x18b41a7863285eb 0x1ac65448454869f 0x1724326806915b9) (w 0xa04011827c8d9f 0x19b632a866c8047 0x118a224c3250891 0x192c4064705811a)) (q (w 0x3b607688508e0f 0x1f72386c75d0c89 0x6b43fc87a31d22 0x9ca389c1a1036a) (w 0x1042390c2710462 0x2c5443747378842 0x541198a2c8e7b 0x11c40c18361007e))))) (q (q (q (q (w 0x11444a284530ce2 0x11ac23486f28e7f 0x11ae3a4818288d3 0xf0c3a4c62908a5) (w 0x1d461bb84c28e9b 0x28b23aec2a30915 0x85c009824d05d2 0x4f41cc80c10276)) (q (w 0xdb43864013830a 0xa5c14e820c8183 0xb209dc397072a 0x8b44be413d8342) (w 0x226c06e8b8f1842 0xf441ff83d3079e 0x6cc3e881ad0fde 0x22a4543854d005a))) (q (q (w 0x141c06e420d9016 0x13bc66286071136 0x118c1de820d0aa6 0x1c4039884d111e) (w 0x6b40d987b30fa2 0x119c09e880b036a 0x218209ec065005a 0x12a40b6420d8632)) (q (w 0x854055421781be 0x37c70a80330062 0x5c40b6837f0702 0xc645388331102) (w 0x22d2019c37702e1 0x60c34680470472 0x202c09e814d00ba 0x1fbc0da87b30342)))) (q (q (q (w 0x270a023c02d035a 0x4e2055c3f307da 0x154c44d84ef01e6 0xddc0b7414d9612) (w 0x1fbc0b7c52f01be 0x1a240d987d1035a 0x202c09e81830d1a 0x22c20b8c02d0342)) (q (w 0x36c2d48667078e 0xc6c54381390c66 0x39c01886c30152 0x2c2428384eb0a5a) (w 0x22a4419889b09fe 0x1fbc0da87b308ce 0x18740d987d1035a 0x1a143468689008e))) (q (q (w 0x60c348867d0d1e 0xef41d687270de6 0x1a6c3888475105a 0x229c44080dd02e2) (w 0x4f401681a11016 0x16a4543814c8063 0x4dc277831b0c66 0x4de07988a90272)) (q (w 0x2a40b6863902d5 0x11dc32b80db026e 0x11044168031078a 0x1a6c4c9871108ea) (w 0x119c45388331102 0x6b43f781b50f66 0x1a2402381b30fa2 0x1c2434786850d1a))))))))) (q (q (q (q (q (q (q (q (w 0x202c09e81830d22 0x3740b8802d0342 0x11e5438b088063 0x22a41f580ab1136) (w 0x10a401940a988ce 0x1a240548031084e 0x202c09e81830d1a 0x1f440d687ef0342)) (q (w 0x331406e802d0366 0xc601681ad0342 0xb40d681a11989 0x2a6079811e8067) (w 0x110c2bb85570825 0x16342d98bdb111e 0x36e45884210816 0x36a08fc3b10e35))) (q (q (w 0x2494018811f0b52 0x4f401981830d1e 0x144c01681a11016 0x253c44d40db81ba) (w 0x119c23680ab111e 0x4de39b8030823f 0x226c30384ef0dbd 0x110c023880b1152)) (q (w 0x119c45480db026e 0xc406e81b30fa2 0x36e01681a10066 0x47c09bc16f0dcd) (w 0x6d43d988a71102 0x6cc3e881ad0fde 0x1a2401884210816 0x4f401981830d1a)))) (q (q (q (w 0xb437f81a11016 0x220423681368273 0x1a3434487ef114e 0x5fa09bc13d0306) (w 0x2ac44d8b090a0e 0x4e409b847507d6 0x22a437f8aa90e1e 0x6b40da87b308ce)) (q (w 0x108406e81b30fa2 0x202c09e80330062 0x5fa09bc02d0342 0x5b406f8ca307d6) (w 0x220458485070a5a 0x6cc3e888a9114e 0x1a34344842101ba 0x202c09e80330306))) (q (q (w 0x6b43f7805d0342 0x119c09b80db0f66 0x37e018802d036a 0x328c10b84f306c5) (w 0x37c44d80f30156 0x6cc3e888a71102 0x1a3434480310842 0xcc0c1868f12d6)) (q (w 0x1740d0880b027a 0x6b43f7813701b6 0x2ae01681b50f66 0x2ac06fc40f1169) (w 0x2ae09b80db0062 0x117444d83bd0151 0x223c651894f042e 0x174055811f01be))))) (q (q (q (q (w 0x1a34344813701b6 0x102c21080330306 0x1ecc3f787d10062 0x6d40d681b31016) (w 0x2204016813d0342 0xd2018c467114e 0x884059801f028a 0x18cc204858908c6)) (q (w 0x7e28985a907a2 0xe52019c0251395 0x13bc55340138026 0x46c09186fa806b) (w 0x2a6016845080bb 0x278c18a80e7085d 0x341c07540ab85f2 0x141c5c740b38672))) (q (q (w 0x15e40d9858d0e6a 0x2ac18a868f124a 0x22c419c80b31cc6 0x3ac004817703c2) (w 0x223c47f871a8157 0x15f41e1858d077a 0x174492889b0af2 0x1fbc21780ab0d1e)) (q (w 0x39c1d08279035a 0x1864731831505f6 0x3ac1a18ec71ae6 0x78445885571152) (w 0x1ac42e240ab916a 0xb406987fa8167 0x9c44bc844c81b7 0x9842ed40df83c2)))) (q (q (q (w 0x47e57e844c81d7 0x2422091c29304d9 0xb542638137928e 0x15c02a8c3a8273) (w 0xe46454057813a 0x367c0018057123a 0x7640ea809d067a 0xda474081828073)) (q (w 0x1204080831d063e 0x11341f280d309b6 0x197202bc38d005a 0x5e44d1835f06ce) (w 0x10e471c8842827b 0x19cc374813d08e2 0x4f61c6802d089a 0xda418f807900fa))) (q (q (w 0x1b6c1cb839900ae 0x15e1c6802d00d2 0x49a0a2c3210b0d 0x2dc20a6c5071c7a) (w 0x155c313416b8556 0x5be559825e82db 0x118a0b8c5d504c5 0xb4229417f8aa2)) (q (w 0x202a110c629042f 0x534318424d8b2e 0x97e0738470829b 0x2ca2131c4e107cd) (w 0x39c1f242e98402 0xe06079818486ff 0xe663488951080d 0x39c18a82cd0989)))))) (q (q (q (q (q (w 0xf1665b83f8875b 0x18ca1e3c46f0735 0x1bf21e9c3470a2e 0x2e746308a250976) (w 0x1dc1f243e79ad6 0xf9c45381cb07d7 0x6fc14382370526 0xe4417082150636)) (q (w 0x399c23843f381e6 0x8b44ba440787ca 0xa1c0d5827f0fba 0x149c2038855011e) (w 0x2bfc176427f81e6 0x121423183bd0afe 0x101c42a808f04fe 0xf9c43082a30f46))) (q (q (w 0xfcc68288590cba 0x85418d81bf050e 0xe3c1c8852705c2 0x8da13fc0f30642) (w 0x22ac68281cb07d6 0x6fc143827f10c6 0x149c17082150636 0xe44190832f01e6)) (q (w 0x218c1f38860837f 0xa6414482371a0a 0xa1c1978321037e 0xfc42f241bf8636) (w 0x106c62c427f87da 0x166c12985b88723 0x240431942538402 0x32bc25d88fe87d7)))) (q (q (q (w 0x27401c874b0c5e 0xd0c6cf800313d2 0x376c0bf4039805e 0xbcc59441438286) (w 0x35e462b8317062a 0x3b1a1f6c02f0686 0x1f8a153c2a71a0a 0x114c338842f035a)) (q (w 0xfcc0d087fe87e7 0x3b1a1f9c3ed01ce 0xe846568d7305f6 0x101e01783431a0a) (w 0x23fa01cc1210071 0x27a4645874b195e 0x2f6a204c02f0686 0x37a40a1874b1daa))) (q (q (w 0x3b1c30c80390812 0x8046b9827504f2 0xbc1a18027061e 0x6840a14039855a) (w 0x1dc20a1c17f0052 0x33c35e81430042 0xd0c01c83891a7a 0xfb41f98407005e)) (q (w 0x18bc2bf817e8073 0x50e0178343168a 0x1d240fb83f91001 0x5fc75e83bd0342) (w 0x39c11b84ef0976 0x19c42f58ed682ff 0x2b7c03484530eae 0x12d40d081ad0366))))) (q (q (q (q (w 0x118c53884670776 0x1d2c2c685a90afe 0x372415c814302fe 0x27a41438133043e) (w 0x9c0f0802f0686 0x684405417f861e 0x3a5213cc7ef085e 0x6846be8181036a)) (q (w 0x19c413c85eb052a 0x8dc03484530eae 0x118c23383a1070a 0xd0c3a5858d0afe) (w 0x186c0a14279805e 0x7f46e482790a1e 0x5fc07389e9004e 0x11c20bfc02f0686))) (q (q (w 0x88c6f84279829e 0xbc1a1817f161a 0x3b0c0a1417f861e 0x7544ef81b5005e) (w 0x3b1a0a1c02702fe 0x345c56f417f8686 0x377c0a68735129e 0x27c00480530366)) (q (w 0x9c1a189e9031a 0x341c17d817e8447 0xc3c1a182231d76 0x50e0178143036a) (w 0x23fa09bc137085d 0x5342878ddd0052 0x34f20bfc9e3168a 0xbc1a18b5b058a)))) (q (q (q (w 0x5fa111c143036a 0x33c017834313d2 0xd0c656822282ff 0x1c820a1c143005e) (w 0x2022111c26d1c06 0x2514607835f1bf6 0x34c2136c2230d5a 0xe02156c02f0a0e)) (q (w 0x1e643db87e500e2 0xddc13642b98faa 0x88c35986710572 0xa1c0da81ad0342) (w 0x147a111c1b316b6 0x6d413682311d2a 0x7f40d08dc9070a 0xbc416e8e63000a))) (q (q (w 0x8dc4f4822306ca 0xc54166831703c2 0x50c156802f0686 0x32dc1cc87168287) (w 0x6b40d087e30ffe 0x50c747802f0686 0x1c5a0fec039046e 0x1ffc6618cb70682)) (q (w 0x6b40d083650fc6 0x7f2111c3430742 0xbc1668223058a 0x7f601c82370286) (w 0x7840d083c50ffd 0x7f418a838901ce 0x50c01783431d1e 0xe60da8039046e))))))) (q (q (q (q (q (q (w 0xe820a1c1a11bbd 0x74c0ea821f1cfe 0xcfc6bb81fd867e 0x88e06e8038843f) (w 0x1a344a289f71169 0x1ecc11b80710306 0x1fbc4058cc5054e 0xd0c0ec81ad0342)) (q (w 0x2ae10080aa8463 0xc5c16680e7026d 0x2b22136c3430712 0x18bc6838c030afe) (w 0x9b40558ec3168a 0x1fbc1a189e91016 0x8c46f181a1035a 0x88c10f81b5111e))) (q (q (w 0x118a01cc0390c9a 0x2ae25f818d04c6 0x1c5a10fc0630071 0x1ed43f88071018e) (w 0x1c1c0d681b50c96 0x5fa063c21f0342 0x3a2c5ad85f10156 0x2d1431785ad1a76)) (q (w 0xc5c06789e3173a 0x31c01783430712 0x17c46ea40ab8072 0xb641798d95173a) (w 0x2d52063c343061e 0x50c0048117013e 0x3b045ce861914e6 0xc540998511004e)))) (q (q (q (w 0xd0c4f482c1018e 0xbec5ce8b0c818f 0xd0c0638b5b05e2 0x9c12c8dc8818f) (w 0x1b52067c315161a 0x2d6c0678e9f04b2 0x33e1a189e90c3a 0x27a406782bb1b8d)) (q (w 0xae2063c0c70686 0x9c435986710e2e 0x33c0328b54819f 0x16042ae8ec91792) (w 0x6b40d087071592 0x8dc14382c10366 0x31c017848303c2 0x15740da892882ff))) (q (q (w 0x31c241817f192e 0x2ae01c82370156 0x31e4ef8ec9164d 0x52e038814b03ed) (w 0xe405581ad0d2d 0x5fe32588908157 0x27dc44641f7805e 0x32dc38b868d128a)) (q (w 0x6843f187ff1986 0x2ac11b81b5035a 0x87e1d684708157 0xd0c734825f0629) (w 0x1ffc0d68cc30156 0x88e01c802f0342 0x1d7c02986e30a55 0x2842a884890a9e))))) (q (q (q (q (w 0x333c1308a8d0bee 0x1ffc13681ff0446 0x6b40d087e30d2e 0xbc1a18b5b036a) (w 0xe405582b51ad6 0xe403181f68447 0x27ac55541f78446 0x80432c85b70a42)) (q (w 0xd0c64b89d30aba 0x35ac19c833f199e 0xb8c5854223856a 0x6b42fb82610d2e) (w 0x88c4d08d050906 0x2ac15a8d6b03ee 0x46c27640398072 0x202c56388088157))) (q (q (w 0x21c40b6886e83ef 0x5f4677416d805a 0xeec4f58d1082fb 0x8c62b68ecc8447) (w 0x2d4a12fc69d137d 0x18c01642618226 0x7e23e801e80c7 0x313a131c3b31ce1)) (q (w 0x193c5dd42a7800a 0xb6611e875a8573 0x2aba171c6550ed1 0xedc52443398c96) (w 0xbde1db82f6867f 0x3921a0c56f1769 0x6f429e40e581a2 0xe263278a60870b)))) (q (q (q (w 0x97a0a5c1770295 0x19342d2425f8006 0xeb632a867e8733 0x31ea1d9c3a70d69) (w 0x15bc5a843b7874e 0x7b601681ec878b 0xfb6242808d08c1 0xfce1c6802d072d)) (q (w 0x3021fcc02d0bc1 0x1fc11b40c18c9e 0x10262d18cd8880f 0x395a209ca7f0ff1) (w 0x6d465a4421850e 0x1c5c0a789608853 0x68438384290887 0x11d6325802e8853))) (q (q (w 0x1fc453683770851 0x14e401c823708ea 0x5cc2e14429805e 0xc3463e889d0786) (w 0x26843e9870703c2 0x3ac0d981a104fa 0x16344598b0b04ae 0x33bc0be8d0f1726)) (q (w 0x14d401c87f1150e 0xad46b585370a72 0x192c01780dd0852 0x34fc4e140eb805e) (w 0x18603983c300c2 0x14ac44e849d0445 0x1d7c02980610baa 0x35bc05088b31616)))))) (q (q (q (q (q (w 0x38fc13e82810402 0xd8442789b3045a 0x53c34689451cf6 0x1cc34b83770e2e) (w 0x1f4c38387f10f6a 0x6cc0d081ad036a 0x37407580390882 0xbc32588ad005e)) (q (w 0x18632587b4805f 0xc4a075c1a11afd 0x18746398e9f1b8e 0xe20b9c02f0686) (w 0x594662417d8cf6 0x14aa0b2c64d0342 0x15346ef80cd162e 0x3360d0802f0686))) (q (q (w 0x2bc056847319e1 0x80416b82871162 0xb7c17d8ec30742 0x20cc453888102e6) (w 0x7f433e81b30fa2 0x9b401380cd168a 0x251448482cd062a 0xdcc20583430d1a)) (q (w 0x1cc0be86910e12 0x68440581b50f66 0xbc32680310072 0xbc1a182e88063) (w 0x2b473e8236815b 0x9b41b0803103b2 0x1a344a2816506ee 0xbc0d0880b02fa)))) (q (q (q (w 0x19343f740318c9a 0x19340d687ee815b 0x4dc40340318062 0x4dc40040af8fd6) (w 0x2be057874d0fca 0xe43d485471001 0x27945b48806819b 0xc4066874d0f5e)) (q (w 0xe40d681b50342 0x336017850709de 0x39c18a8e63062d 0x3360178343019a) (w 0x110469484030789 0xbc1a186330072 0x39c6b0803682cb 0xc540f086710e76))) (q (q (w 0xbcc35e845308aa 0x2d1401c80311d8e 0xbc1a186330b1a 0xde06681ad0342) (w 0x6b4720837f0559 0x5f601c807316d2 0x53c0fec377043d 0xd0c0be87990447)) (q (w 0xc40da81ad006e 0x1afc584417d805e 0x18cc220817d1002 0x3340b280370686) (w 0xe401781a1036a 0x202c66281fc806f 0xbc01883430fde 0x1902066c1ad0342))))) (q (q (q (q (w 0xd243ea837703be 0x1d843ac8481130a 0x39c305858d197e 0xab45a286330cf2) (w 0xbc1a180390a0e 0xdc0d681a10062 0x135c4044165819a 0x68401783430cf2)) (q (w 0xe4066846f006e 0xd0c1bf8c5682fb 0x1a842c441fd805e 0xf8c067858d03c2) (w 0x1cc0fe8237052a 0xd0c220816502fa 0x68401781b30062 0x11bc01b81ad036a))) (q (q (w 0x35f201bc039019a 0xd0c01b87990446 0x6d40d0802f0062 0x1a7c5dc4031835a) (w 0x33612c8408806f 0x1d4a067c2f51b6d 0x4cc2888ec110ca 0xd0c01c8441062a)) (q (w 0xb72099c031005e 0x1b8a0b2c0311cd2 0x49c0238b350912 0x240b283150286) (w 0x98c68281a10142 0xe422082b5036a 0x6cc018861d18e6 0x50e01783431bba)))) (q (q (q (w 0x4ce01882b50265 0x1af42778507015d 0xe4073830f0e4a 0x5cc0d6802f00c6) (w 0xc40d082bd0576 0xc5a057c133059a 0x8dc65b80af01be 0xe42208287056a)) (q (w 0xbc0318343036a 0x307201cc0310342 0x2d6c12a80310286 0x359a057c02f0072) (w 0xe2c057834314d6 0xbc5ad82f1035a 0xe2c12c80310072 0x2d6c0d6803105e2))) (q (q (w 0x2d6a06fc02f0072 0x33e0178039019e 0xa040a680090481 0x2f3c0b9814305f6) (w 0x68401880cf0b5e 0xc4c013803916b6 0xbc1a180df062a 0x74c0578b0c819f)) (q (w 0x2d6c06f80cd019e 0xbc1a180310072 0xc63fd87f9005f 0xe661182271851) (w 0x28600280090141 0x2032057c2a30c91 0xc8c45c40cf8826 0x203206fc86110e6)))))))) (q (q (q (q (q (q (w 0xae2099c8071ba6 0xa8c3cd41438646 0x5ce3fd81659016 0x5f6405807f111d) (w 0x5aa086c10d01b1 0xf0c164416b8562 0x88e0b08ce083fb 0xcec24a894d0a55)) (q (w 0x21b4016844f12d6 0x9660f0898284ab 0x9b604e8a2914a5 0x9b6136809d1895) (w 0x47a156c09d14a5 0x2634073802d05aa 0xab40f088510446 0x9b411189491a16))) (q (q (w 0x21a2136c161023f 0x354295849d04aa 0x106460f83bd129a 0x263408f80e70836) (w 0xcea08fc86d04da 0x223a12ac3090d8e 0x10d421d426d9d2e 0xbc0bd42ad8972)) (q (w 0x1434274403d807a 0xaf62c68e848577 0xe1216ecab109b5 0xd7c1ae8041048e) (w 0x1ee4197880c85bf 0xc546dc812105d3 0x4846f242f58636 0x29cc61e8be285f7)))) (q (q (q (w 0x18343674343879e 0xe2e215872886e7 0x136a1e2c6470dbd 0xab45db43e382ca) (w 0x2fe443a42ad8b46 0x100e016887310de 0x102622a870907ad 0x219a209c3c31b99)) (q (w 0x3182214c7e306d6 0xa44202443b8a2e 0x11de11a851e88eb 0x22040168ab30e89) (w 0x12e64398833114e 0xf8e01683e30ff5 0x12ee4338a590f85 0x13ce40684f90f71))) (q (q (w 0x253c23180530269 0xbc3ef44ff91f6 0x143e192832f0fba 0x22740f083c3094d) (w 0xb418d82f50622 0x203408b802f10ea 0xc4628787b685eb 0xc7c608822f0cb9)) (q (w 0x3fc169422f863a 0x86c108857881ff 0x24b421b8a2485a7 0x144667e885e8a1f) (w 0x1022289c235120d 0x2aca204c02d19be 0x14f624285278906 0xa0a2c0c5371c9d))))) (q (q (q (q (w 0x22448d45a59ade 0x2e5a044c02f1292 0x2524044802b0052 0xb343b3402b805e) (w 0x47402483190292 0x22654e82368093 0x126017802d0091 0x2e5c017802d06fd)) (q (w 0x21c402487fb00e2 0x149c0634049805e 0x78410281fb0a36 0xb413282350092) (w 0x22401788710f4a 0xae015802f1292 0x12614880710e89 0x202a044c60f0265))) (q (q (w 0x34a063c7b300e2 0xc62a41339562 0x124226437f8136 0x149e18d82b88093) (w 0x2e5a2d7c5070dc1 0x4740028e5b159e 0xa8c20245b38aa2 0x16cc3d687e91152)) (q (w 0x1401583dd0c8e 0x16ce0cb819f0006 0x16de1438e311561 0x16dc2eac36d09b5) (w 0x14015802f005a 0x17860cf80990006 0x15bc2f085811555 0x1754015456f8b66)))) (q (q (q (w 0xbc0168003000a 0x16ce2908af88b03 0x3cc4ac81570025 0x27a440287cb0636) (w 0x4e2af882510f6 0x145c0098e591201 0xf42d9855309de 0x1b9422986710d0e)) (q (w 0x14015856f089a 0xbc01683dd0006 0x26c55840138b5e 0x160400984850b6e) (w 0x4e00180050056 0x2aac72c85350405 0x16bc00984830c8e 0x84521401387ba))) (q (q (w 0x80e0ea86628137 0x8a62c282290b71 0x1fb21eec36d087d 0xe663f8860d0732) (w 0x6cc3cc875d0fbd 0xf642c4455f8362 0xc1c1a481e10fc6 0x6d43ea879901e2)) (q (w 0xf343f143078342 0x1bdc37984850846 0x2bc6068bd30f32 0xbfc18387df043a) (w 0x1b6c3f087d70fce 0x1b24229870b0ce2 0x1fac27e84fb089a 0x1dbc312858d1ba6)))))) (q (q (q (q (w 0x119c306865100d2 0x1edc27c87e50aa6 0x109427783990a5a 0x2be3f8855f0622) (w 0x1f7401783dd0fbd 0x19442af8311015e 0x127c40540af8fe2 0x1ec41518870843b)) (q (w 0x371c6e28ca0860f 0x2f5c0138c068733 0x2c021e6cc6b18da 0x13644a4406f80de) (w 0x21941a743dd8df6 0x240c65f434f8b06 0x17042ff849289f7 0x1b3c2678a890b92))) (q (q (w 0xc7415c44fd86da 0x15be22686e50abf 0x1cac16a89090a65 0x109c226867317a6) (w 0x2d3a299c56f0182 0xc7c21384fd07ea 0x27b41c984d70bce 0x12bc22686e5099e)) (q (w 0x1724060836d0d9e 0x2244478803c87eb 0x16f42fe83d50592 0xbb2213c7230e16) (w 0x126c332839b002a 0x182450f80c90822 0xfdc2c888b3084e 0x220c41b86f307e2)))) (q (w 0x114c391870b1156 0x114451784cf1512 0x1b3c25785dd01ba 0x8e42e480c106da) (w 0x64c7190e02 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(3,8412526041763293757582),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,136903090692231),(15,136904701501641),(17,8486322025807343861928),(18,127008760782983),(21,932345737978658880),(22,1572993),(23,1581239),(24,86865714003998),(25,8523413676186657964167),(26,108208048162776981355307078),(27,38689795655747387625971726),(28,1040455770481967273),(30,1753174),(35,1121521665970929864),(36,316942875637810693649788559377),(37,936862533691736203),(43,247611886577276425851256455199),(46,8855405529915917942896),(47,11142617133720371707918),(48,136349106577424),(49,16712081537),(52,3383424),(54,11585375019187311075354),(55,8486475169637500330190),(59,122406174417886809864421391),(64,8597218666330316988586),(65,1116998272919207993),(68,931005871429635986756819419166),(77,114363102060679),(80,927828394523099279),(81,69520835510653945872801936),(82,8855301943827094438029),(83,963870386419859607),(84,3408064),(85,968389381894627475),(86,131951865372700),(87,136349911752732),(88,8154411254464099434638),(89,576519582752784426),(90,7084369463005371957271),(91,207261700382742),(92,105563652882448),(93,72543260780689007853240461),(96,7248511041),(99,8855148803294063091727),(100,305338843057671274299399889518685139014131761035960347),(101,16616688747293212372292601788047179791),(102,1121528813870096560),(103,9150449851754554531870),(105,70373106712624),(106,125358554357967),(109,864777993632219166),(110,16644964481),(111,9150666030035837517881),(114,990905181410615443),(117,869256855925940254),(118,911196412064140109638250856502),(122,1121528812863414441),(126,1540278906014392339),(127,1396163716931960851),(132,118477903405421912725274630),(134,64987511238522682488291475),(140,7932964730244871307328),(143,932350687727312960),(145,11142342363015744405542),(148,55011437963724442934190134),(150,1121514516997619865),(152,8486430102296889712670),(153,8855220860889174908984),(154,8523368657784717525126),(155,27489871306774),(156,30238650376217),(157,7870367246532081557997141132328977),(158,136123914217833421882641177194013288120326),(159,9187577558973267247304),(160,172630640795674),(161,175929981149239),(162,2398324455051618361358),(165,614082942625356764696279244815),(166,75264635110867839376048262),(177,963870386419859479),(178,8855148803290908991518),(179,5050914270840438401461761145094198),(180,508965587066937361),(181,8892357563211104788655),(182,1035933475196633138),(183,747788326878469900157426458666),(184,72845344643625127272333452),(185,8855301933380122583070),(189,14362787926),(190,8855364983772758269967),(191,136353267327054),(192,157232243359766),(193,157232243359758),(194,157232243326990),(195,105557411463184),(197,75264635318065312367788238),(220,80273610948643),(223,56829182271844811085889124122568630290),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(229,14905419600110310195234),(230,74962256293718157952106630),(231,95117554827398),(232,99515601338502),(239,131951999426590),(242,2089335797133173826439968242941962),(243,1360184397399375886),(246,74960485185570012660121622),(248,10846928735012546469894),(249,10847144907794660253702),(250,10847144912192706764806),(251,13577884589027586605086),(252,75264155630656302175609001),(254,12618036865563303231567),(257,1080969475833340048),(259,8523413684433464967302),(260,932356186829086879),(261,1035927981128999046),(262,8855238887383789076534),(267,3506368),(268,1080969474155085885),(270,8855148782952561377310),(271,6789226048229694758938),(272,864739512805802006),(273,864778550032515136),(276,9150666051479267647654),(277,126456722907200),(279,7870322672226120318008302663680034),(280,130304208887976),(283,1425454),(285,10994736874783114616842),(287,11678351531),(288,11544125578),(289,891425033308082321392344514600),(293,1085497268139491540),(294,8855148759859864133662),(296,78623671574550),(297,4868350301485943929640145283825803),(298,26297162157928486757777430),(300,170435509936150),(302,1121528813870244013),(303,7674777888649368551563),(304,824242854582894622),(305,136905372541104),(309,3288653839),(310,8855473096552094556231),(316,70370824790038),(319,13577380161132188737607),(326,122105197422654854925770786),(333,136353267228750),(339,1035946125621125267),(342,9187564043226448634056),(348,21475369016),(349,1121514518809354390),(350,1612416770911297606),(351,1121528812259319953),(354,1080963428250927248),(355,75264524642109967430238414),(356,1540279456911474758),(359,2596396037224576281015540133412895),(361,1612345298024603689),(364,1085463729074856075),(365,12215287987),(366,8855220860889174908988),(367,6368939089060312347606961734664232),(369,1441214007527989277),(372,9150296712868308394014),(374,1540279456911376406),(378,41209779991040946752872336182506627102),(379,9150670557827942711496),(381,968374535332282392),(382,7859263338288086687922),(387,864770300876505137),(392,702645112874147868),(408,15369510940),(409,2028399433919380983149711151349784),(410,614054529363309102598229131288),(411,2434136759790973803798492227059736),(412,1693419986183716889),(413,1540278906820018198),(415,132506722214096),(416,136904768725208),(417,72846193315469501341966475),(420,1288072926217814033),(421,4103511361042210280158765329497078970909524002),(422,1360184397399408654),(423,41376927459830163791246613628914434199),(424,9187564043226314096814),(433,1540279456911474710),(441,66528037658684),(442,1026938926702141647),(444,15089887047995372142626),(445,86446682568577084531343462),(447,113811735830663),(448,1288077324264349710),(449,120951849705499),(450,262473513392659557448776220682),(451,12886450332),(452,35737886449686),(453,32946918352194336587268124),(456,7637866373457177067654),(457,175926222979120),(460,75264524642111064458494120),(461,1504246261309030414),(463,1288055334031769617),(470,11806956639300933394492),(473,2028471242300489109506482273075206),(475,247614305056154502556540813318),(476,100953275899579284265820174),(482,75264524637607466710458568),(483,12322933991431280402446),(485,136352394838046),(486,571997215260460429914624344232),(489,136904768413849),(490,1504246261309063238),(491,1504245711217672206),(494,8855301926782650859567),(495,1116992773816852537),(496,1360182748199043086),(497,8855301933380122673182),(498,70370824732686),(499,1121528813870055600),(500,96218408632335),(501,1121523865866567864),(502,113813010768017),(505,175926223011888),(506,21269940109793260593043545507160784930),(508,1035933472109625382),(509,8560329705974331482318),(510,38688024556625685324677134),(512,16711819465),(513,911198831170329078187952701488),(514,4362469405),(515,95662813470735),(516,69521130699039289364709390),(520,1486230763086635018),(521,108203325476540737525571663),(523,8412670174545636294795),(524,114363102126219),(528,96218407903247),(530,8120893496),(532,927847086824210493),(535,157232243384342),(538,125359158403281),(540,576491542320398358),(541,1121528813870055577),(542,4722911466257004249113),(543,70373106745400),(545,270239069467025422),(546,1121528813870317779),(547,132506655162589),(548,4722911482202137485337),(549,4464634545524142047297),(550,3539072),(551,3440768),(552,3408000),(553,3506304),(554,3473536),(555,70372099964954),(564,123314603015258981840576578),(565,70370824765454),(568,70370824765462),(569,12322888955985366491143),(570,35737282256913),(571,576519580202426394),(573,1026937277300465809),(575,132505044328590),(576,3547423),(581,532528),(585,4362485802),(589,1522263958689046546),(591,62129588469840),(595,576519583088295974),(597,70376529608786),(603,1121502422705234089),(604,1072128616654514500039738646542),(605,708163969235181989925675720735),(606,70373106647069),(607,100616455315591),(609,8120926268),(610,70372771119130),(611,1288059732078338073),(612,66524816007216),(613,508965587066945553),(615,3473521),(616,132506990542897),(617,62129588420650),(618,576519580202450991),(619,62129588273200),(620,7583834159),(621,70373106745392),(627,2213798457073670995982),(632,122408203798455938494070850),(633,9150296712869919252510),(634,511804786775567017320404041085301027045410),(637,101252260268172000826359825),(638,62129588150314),(639,8523368657784785199302),(641,1121521666105204940),(642,576519583088328746),(647,1121528813870227632),(648,126456051818550),(649,11142315362309238030383),(650,125358889861273),(653,576487143736950822),(654,4722830383871055749134),(655,70372771053594),(658,125358889951436),(659,21476352065),(665,174243349399708805822620924332444001517599),(669,125359158263965),(670,941366134459211823),(671,1080982672120594589),(673,38688024574639534078345233),(674,38688024556625135568863249),(675,576504185093275665),(676,9150404801458388541468),(677,544997681681326127),(684,227),(685,1884387),(686,136355079839911),(687,175926222970933),(697,136903694032953),(707,2066283061724846432270),(713,9150670554527931392200),(715,62126769537071),(716,70372771160090),(717,127008761110697),(718,1117024656500129848),(719,297137347494716228791800496162),(720,891425031574052344718489354278),(722,614091105974070521880817033358),(728,4722875446807444709393),(730,1080992019110232232),(732,9150666051479267508390),(737,1288077324264382489),(743,62265509583912608484024342),(744,188030850195478),(745,277331515939561726010775109666),(747,576496490189807633),(748,16108069036),(749,15906611372),(756,1040432681274703918),(775,136350046003230),(778,34714700495732396962055167619476091854772104347677),(779,208915330334773),(781,16443408564),(783,96768432914478),(794,1121523865061097589),(795,1040432123062132782),(798,38688024552122086167142425),(799,576522881690370096),(803,1121528813803217103),(804,38690090848689662831632432),(809,1932092074401251350),(811,14351864145614343323654),(813,14499438098204019736582),(814,14315123789751604543522),(815,105563585773629),(816,8523422700980246069390),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,4722659243235783974926),(822,62126769504303),(823,8486326530506415587462),(824,3514655),(825,3547451),(826,684627416971264024),(827,14499591230488700059682),(829,1288161447776223311),(832,70376529477682),(833,127558852329543),(837,3383583),(841,1414163271698866205),(842,990911229328965786),(844,1288112511857713169),(849,3186983),(851,1085497266461343889),(853,7084297404314104045593),(860,2271877479334687806636249575604240),(861,96768164479022),(862,1121515066753458342),(864,96768767647783),(866,963853886832238615),(868,3547447),(869,68915560944106289157628051),(870,11585420055184255893551),(871,63779258589244),(872,968375087236817043),(873,1121528813669032152),(875,972895731307700371),(876,80273610948675),(880,972895730905047175),(882,3547457),(885,3318099),(886,12322785372643577421855),(887,80273610948709),(888,711649014735487006),(889,15052993570294320398402),(890,101167352111273),(892,1035908187906162790),(893,1080944184179867760),(894,132506453704913),(897,9187523502031762817175),(898,936862535235395729),(899,136350046101534),(900,3481935),(901,3514703),(905,1288135608514502710),(906,8855486620552029077654),(907,157232243384334),(909,136904768684244),(910,100617193644201),(911,1771099123350428106769),(912,11142914363599129722894),(913,3514711),(918,1116972981198831736),(919,80273610948714),(920,1288077325875011610),(921,911181903773496907051444265040),(922,963857191877664907),(924,411078048925822023393198867443441444667426),(925,3481959),(926,886434588447054839993682411584),(927,174242352316368503129206535781290673913874),(930,71947061667895796566125446952206458894),(932,576509136654090262),(934,4722830402015615115286),(935,869295894897729693),(936,8120926237),(938,64685206127272410331078795),(942,7583834129),(943,96768768565387),(945,119311374639250),(947,576519579531337754),(950,11142342353119804121105),(953,13208954238095219023970),(954,117661905821842),(955,1040455772025577647),(961,203426094538802),(970,2454431560583041301546289728946210),(1019,16443449524),(1034,819735405792378934),(1039,927821796849270862),(1048,121509995208902),(1050,132506722107596),(1056,1121523865061171369),(1074,119310837670039),(1117,864786795631353905),(1118,196819561537603),(1119,196819561537571),(1120,136905372664009),(1121,113813011112078),(1122,1012721393541574235948121702410),(1126,118208171499662),(1127,7932924202246808387719),(1130,3449209),(1131,3088705),(1135,13872496542763753201752),(1143,74960485190077466081837190),(1144,9150666051479267893455),(1147,100615380738099),(1152,136904500256972),(1155,11142297321521979711530),(1156,172626681258013),(1162,1360145914559586318),(1163,86445796872658867559522382),(1165,113812742217870),(1166,968374535870169230),(1168,132506722082992),(1170,3449191),(1173,175926222905361),(1174,1121528814205984944),(1176,1044962122311065775),(1177,559606930624056423382736355374),(1183,3449143),(1184,1292624905967648790),(1185,113643749955257344492765209),(1186,3416379),(1187,2580767),(1188,864771402066083904),(1189,118211594494102),(1190,125359158337743),(1191,1040449725382910154),(1192,3481903),(1195,6715398548333900587023),(1196,1288077324264357913),(1203,2629943),(1205,3449175),(1212,3547439),(1215,13577312602188029632529),(1216,1040432131183337622),(1217,170427993604118),(1218,3416445),(1219,1121530462063755417),(1222,932341340804694166),(1224,932341891634380959),(1227,118761685704851),(1228,136903627784342),(1229,1040449725315760270),(1230,824241204979908742),(1231,788217356300238987),(1232,1085473625686343855),(1233,117570471175457090184601610),(1235,172627352543258),(1240,96216798019623),(1242,2744607),(1245,131951596937240),(1249,3247018808625449869326),(1251,5756032695184325312527),(1253,1040432130981970062),(1254,16617114724944771795730637837180223498),(1255,1035913683047817277),(1260,86868331618334),(1263,1035923583082487942),(1264,9150670557827942449320),(1266,1035914786183626779),(1268,16711983288),(1270,3481969),(1280,1441222253865271325),(1281,3449203),(1283,113810125013131),(1284,1085469226834428073),(1286,968388282987135177),(1292,175926222979101),(1295,1630365194696540234),(1296,15906472108),(1298,1121528813870252208),(1301,132505110650929),(1303,3416435),(1305,1360145914492403726),(1306,118209782341767),(1308,7600878300365559554063),(1309,8486466158039661658246),(1310,931027632500442595834974445593),(1314,1116992773347090489),(1317,203417771982898),(1318,711652309847171095),(1319,229252201373738),(1320,8486466158035635101830),(1321,96218408665226),(1324,10551929466763308425241),(1325,170428060852246),(1331,1116976274834137143),(1333,1085473625417785500),(1334,136351119769643),(1336,113813212414094),(1341,824254950418817166),(1344,203416228479031),(1347,15302631624),(1348,3481963),(1351,96218677321870),(1352,119311173214354),(1354,3416427),(1355,100059182391339),(1356,134704537428114),(1365,132505916866767),(1369,1080969473349263407),(1370,1711429987989159996),(1371,1040449725517127830),(1374,4361238061868040971532107659731082),(1375,8486470663288824971398),(1381,3247018808627060531226),(1382,1085494518957400233),(1391,1040450275608510671),(1402,6420178590514285723782),(1403,118761685926023),(1408,8486475169637500305608),(1411,75264635363109006095343816),(1412,136903963369680),(1414,8486331036855090659496),(1419,116010826260627),(1420,1121523315976634537),(1422,1121523315976364201),(1423,8560329705974331457736),(1424,1040455772629491847),(1426,1121530463808970968),(1429,9150404794861318774800),(1430,116009685147786),(1431,1121528813870399686),(1433,7302553858654636807934968194465862),(1435,11437373169657520209951),(1437,1121528814205984976),(1438,792356585258722914493996171311),(1440,1288072926217846801),(1444,130305953980587),(1445,116010759012502),(1457,203426093613138),(1463,828762946549137542),(1465,7600923328665922953231),(1466,1049435481946030249),(1469,75264524642109967228846280),(1471,114857140314786373384503353),(1472,1711438234393477149),(1477,8560329705972183711912),(1480,132506990485703),(1483,100616455241874),(1485,1630361895557636173),(1487,127008761258150),(1492,127005875232903),(1493,136905574121529),(1494,9187564032779745624237),(1495,1121523315976560841),(1497,8560329705974532849870),(1499,9187564043226448634072),(1500,100949475365900790123339790),(1502,21475369008),(1503,8194979881215310306588647251050566),(1504,132506990280785),(1508,1044962122311327951),(1512,114363102224523),(1513,123616834470152191827386402),(1514,1288077325875011598),(1516,7464543302034975121872213387386988),(1522,132505111461993),(1523,108207753123015370616922210),(1524,8117513262166759915663),(1527,1630361895557480459),(1528,1040455772629557383),(1540,136351656615990),(1541,15089733908563597942790),(1542,175929981149237),(1543,1414189110893363247),(1544,117269494144196338226946082),(1545,1026939476256555165),(1546,1441222253865246745),(1548,203417772114002),(1549,1085463728873414798),(1551,932356186829086859),(1552,8486322025257252274310),(1555,1049465169229701254),(1558,15503769766),(1561,203417436569655),(1562,12212194965348715659298),(1570,98416425255046),(1571,64684246752438998931751054),(1574,96218408771726),(1579,1040432681274695830),(1580,788210208669253766),(1583,170428060852262),(1584,1121528813870317752),(1585,1441222253865205789),(1586,1630427866859126826),(1587,1040455773166289031),(1588,14765654105),(1589,1040455773166624934),(1590,69823804979453883109982342),(1591,8486326528305781686406),(1593,15369437304),(1594,16616688715104353277841031299877453839),(1601,8486326528305781686415),(1603,15503319175),(1608,116009148244110),(1610,121510397894802),(1611,132506722099376),(1612,87421509361679),(1614,828762947891486858),(1616,1121528813870399654),(1620,11142869348493644128270),(1623,1035947225669755014),(1627,927828394320977935),(1630,12322888959833724805134),(1631,111225898279992691517685777),(1632,576504186167091222),(1633,927828395126538267),(1634,1080950782457413659),(1636,1040427730720604295),(1637,7600923336362504347663),(1640,810742502202261534),(1642,864790096045736000),(1643,7084337941660231131200),(1644,132506721845420),(1646,8523413693231168536710),(1650,968370137823658119),(1653,968374535870177414),(1658,16443400371),(1659,1040449725315334291),(1661,510085402036187522577743298694),(1664,65289927304997658451706002),(1665,1040455770549117063),(1666,1040432681274704047),(1668,96768768704678),(1669,7637776301465502171283),(1671,16175128777),(1672,1085492869287575764),(1673,138851822372180542020913183647253517320198),(1674,7637780809464317075622),(1677,1630362445917470767),(1678,13651707639209487368242),(1679,113813010899089),(1680,118761685573767),(1681,1117024664621293736),(1685,91819892498566),(1691,8597218685024632193230),(1692,96768768655499),(1694,101167352152230),(1696,1085482419764977679),(1699,1612347497450889254),(1700,136905372336297),(1701,1121514518809747640),(1703,208915330203708),(1704,128106460790951),(1705,13208332681419566997542),(1707,130303940485286),(1708,91279507839656994017574926),(1711,824254949747777674),(1712,13208337187767973437478),(1713,8523359645636050149510),(1715,8486331036855224877224),(1717,16175112368),(1718,6789226074625692450975),(1724,75264635363083714307678358),(1725,8486452634044761030790),(1726,106113475526672),(1728,13208796555480794775590),(1731,1612380483001057383),(1733,6752296548333794738314),(1735,6789226076824111595666),(1736,932341339932188702),(1738,1121523862846480534),(1745,824246153319178382),(1746,96217938968715),(1748,131955220652110),(1749,62266173752288553118916752),(1750,1085473625417834557),(1751,1085481871218172070),(1752,132505648357579),(1756,968375087236792473),(1757,1085497268139303088),(1761,8486466157489234174016),(1765,16443400372),(1772,74960116241692341310070841),(1777,1080962878159519856),(1779,8855148803289835233310),(1780,968375087236792467),(1781,1040432681274720431),(1783,8892357580805170086086),(1790,963870386016215063),(1792,1035926881885814886),(1794,1085495067438088337),(1796,3367548648892260790728930442054176270729756678),(1799,231450888945686),(1801,1630365194696540207),(1802,594245071879327059109264850984),(1804,114363102445707),(1807,990907380635639962),(1809,10847144907794660253719),(1810,74962256293718159898493070),(1811,1630414677014831202),(1813,101167352037523),(1814,1914089222441812010),(1815,932341891634380939),(1817,132505043869835),(1820,14351864145615215878150),(1821,1026919682966642856),(1822,136905573728409),(1825,9187564043776405405867),(1829,13208350699117684908079),(1832,136347495292971),(1834,1396207697397170198),(1836,126458200187085),(1837,1121521666105139403),(1841,9187559539074112315559),(1846,1026941675816779983),(1847,10884029392041627942946),(1850,117269494126181939113377821),(1851,13872496542763753201720),(1853,11585672257869074858031),(1854,131948911910955),(1856,2028404384168011861222356397809670),(1864,1288072926217871377),(1865,702640708787593232),(1868,96768768434215),(1869,74962256293718160435437736),(1870,8855121769051915493463),(1875,990907380299702411),(1884,1040450275608486038),(1902,1085497259615461425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394391 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac5cd85570b3d 0x133c54485e30192 0x72c2e48bd30182 0x22ac14f88370532) (w 0x20344c888908193 0x32424f853308d2 0x8b416a89a70ab2 0xa4c27e8bd3046e)) (q (w 0x220c41b83f5050e 0x37422686731156 0xdb436784af0bba 0x157c45b85c90182) (w 0x177406e844d0dca 0x22e04582808183 0x2af425383c30079 0x45c21f82f501ae))) (q (q (w 0x7fc04888b30e5a 0x9f414081e10402 0xbc01688750116 0x26444488359116e) (w 0x29b4406822d050e 0xf7c0d088748117 0xa1c13e81e10606 0x22c22686c910c6)) (q (w 0xf2c016887509b6 0xd6c536822d101a 0x1ac71c408b86b2 0x3a02035c1850302) (w 0x9d466c40c9982a 0x24244a387168303 0xd6e0e98b7485eb 0x26021d5c3470629)))) (q (q (q (w 0xb9c21f43cb85de 0xb9e5e983790d9e 0x118a1bcc5a31c85 0x17e41efc2831aa2) (w 0x168c22c858287eb 0xd5c21c43f7944a 0xe340168471087e 0x1ddc22c85f6884f)) (q (w 0x13f668282010452 0x11543848bc10735 0xb411484fd10ce 0x1943bb83bd0402) (w 0xbc41e8d050ab2 0x8044cb8cdc89fb 0x21a2299c02f107a 0x27463587fb0702))) (q (q (w 0x1f0c22684810a66 0xb427e83470c56 0x9403289310402 0xbc41e8d050ab2) (w 0x946ab8241039e 0x1564100827700a2 0x1af2012c02f107a 0x73e3bb820110ca)) (q (w 0x21a43a484ef0d79 0xef401681cf18d6 0x20f410085590eee 0x1fea0e7c0e7005e) (w 0x113448e84810692 0x1e94025886719ba 0x73c2dc82b70be2 0x1540268b9701ce))))) (q (q (q (q (w 0x294c71d80030012 0xb42cd80250506 0x1564498820110da 0x1fea012c02f107a) (w 0x25404888670a8e 0x1e9407389cb005a 0x156401c85b9056e 0x20f4100802504fa)) (q (w 0x13e44e1404b805e 0x45c43487c30ff6 0x12c0e8811b0216 0x21d42dc82ab19aa) (w 0x80413e8777077a 0x1942ac80330072 0xbc41e80251396 0x45c1f287fa8097))) (q (q (w 0x39c032802f005a 0x42e27d83c6809b 0x25404288670f4a 0x1874499804d1292) (w 0x15c401682ff0096 0x1ddc1de89310b1a 0x272c03285590066 0x804012827d050e)) (q (w 0xf92019c02f107a 0x31ac3fd886901e6 0x1f0c0858867013a 0x21cc11487a5068e) (w 0xbbc66a816b0552 0xa1c0198c571302 0x272c13e803900ca 0x1ddc2c683bd004a)))) (q (q (q (w 0x21b401685591262 0x96017883d0402 0x2452019c4f90441 0x171c12540399566) (w 0x1b3c320858d0fa2 0x13bc30687cb0c46 0x1dbc28387d30a02 0x12e3e780690efe)) (q (w 0xdb43db81ad0f85 0x1f4c325804b06ee 0x1274037404b8a0e 0x1be1488796809b) (w 0x2163e180830571 0x190c1bb81ad0f6d 0x3a443dc410b8a5a 0x6843e287b70f2e))) (q (q (w 0x42c55581ad036a 0x1b94240877f010a 0x192c025844d00d2 0x42e3e9860d0fa6) (w 0x1f4a0b5c3b10685 0xbc3e1836d0986 0x3442085c52d0216 0x2aac2a981cf809a)) (q (w 0x42e02587cb0216 0x12c3e581cf1611 0x12c3e586d30216 0x23041e241cf8216) (w 0x1f2c08581cf0906 0xf6427f410b8096 0x111c2a941cf8906 0x746025810b0f96)))))) (q (q (q (q (q (w 0x2e2c1cc82d91a01 0x328458c82f9061a 0x13a42d18c61164a 0xbec0d080848443) (w 0x11342a386e50f72 0x1f1407384910f2e 0x39457b86750442 0x2a1c27481cf0912)) (q (w 0x1bf424e8559091a 0x1f2c025810b03a2 0x19d411087d30c96 0x12240e7855901ca) (w 0x2bdc274848d150e 0x1f2c0e886fd093a 0x12f2025c10b0096 0x65c3cb87b70546))) (q (q (w 0xb402587d1033e 0x53c3db40858f86 0xa8c3cb821f0356 0xb402587d1072e) (w 0x1f0404287b90f86 0x28040a7831b0b32 0x1d743cb81ab0f6e 0x1f441b680690db6)) (q (w 0x1ee43e1802d0096 0x80469c4085810a 0x42e151879681cb 0x73e1b68b7f0571) (w 0x74603983b90691 0xb5432683770989 0xbc3e0804b0fa2 0x1edc0d087b9029e)))) (q (q (q (w 0xd72025c085035a 0x19cc110cc5f0d82 0xd72114c2d50d92 0x92e16a8c5f04ce) (w 0xb3a133c2d50925 0xb3e16a8277846a 0xd0e3d1807310a9 0x3e63e880f910c1)) (q (w 0x9e61f28279138d 0x29b21c0c0631169 0x193413283810c96 0x19343d94381846a) (w 0xbc3268860872f 0x193440543b1805a 0x6cc32587d28773 0x1d042d0448d805a))) (q (q (w 0x13ee3258862897b 0x1c1c030871f01e2 0xbc0d08063091a 0x3c402544fd805a) (w 0x2cdc182817b0097 0x1c413786af127e 0xb6a27fc02d005e 0x161c3e8450185e6)) (q (w 0xa5627f8071052a 0x1234038858709f5 0x684017870700c2 0xe5a27fc02d036a) (w 0x18c1d883b9052a 0x6cc0d081b509fe 0x33d42744295805a 0xb401784fa89ff))))) (q (q (q (q (w 0x14ce64c830889f7 0x1c40a780f109cd 0x12340d087f10e0e 0xe04016864b035a) (w 0x18c03084fb06ca 0x110e0388442891b 0x123624681b50059 0xc6c14a82d509f5)) (q (w 0xe0401683a100c6 0x120c2304295891a 0xe0414384fc891b 0xa5601682950582) (w 0xe5c1c083770885 0x6841dc81ad015a 0xa560168295036a 0xb061b782d106bd))) (q (q (w 0x1b121c0c10502f5 0x1cc5dc404b8096 0x5fc24183f4872f 0xad4017806500e6) (w 0xb414a823701ba 0x96612c827c82ff 0x5fc0c28a4f0d19 0x12c01681b500c2)) (q (w 0x8b412c444389f6 0x37415a83650886 0x1a3c49f8295046e 0x6d4030817f030a) (w 0x96627d804b005a 0x9644d0831b14b5 0x5fc0c2868f127e 0x13ec02581b500c2)))) (q (q (q (w 0xb414a823701ba 0x1c1a030c02d0366 0x18601680610342 0x18c01681a10771) (w 0x18c03040dd80c2 0x26ec09c83b080c3 0xb2031c0dd00c2 0x6cc03140dd835a)) (q (w 0xb403080dd015a 0x1860328c20805b 0x21ca031c02d04a1 0x36a056c87106e6) (w 0x33c06ec7fb02ca 0x21cc10c84da8273 0x2b443a4165805a 0xb403f846a815b))) (q (q (w 0x946016845282ff 0x21ca12cc02d0c7d 0xc7416f42958e7a 0x3a9a1b2c21505aa) (w 0x188a1b9c41b0a76 0xb431243b1805a 0x110e01686448773 0x1902229c02d0bcd)) (q (w 0xb4321446b805a 0xe56016839489cf 0xff21f2c02d07c9 0xb421c43fd805a) (w 0x10f6016843c8873 0x1132034c02d00d1 0xb4227444d805a 0x11460168450889f))))))) (q (q (q (q (q (q (w 0x115a22ac02d08a9 0xb42384457805a 0x13ee0168c1488e3 0x129a27ec02d18c5) (w 0xb425544a7805a 0x157e0168cbe8957 0x13122b7c02d1285 0xb426a44c5805a)) (q (w 0x136e01684da89ab 0x146a282c02d0a09 0xb428e451b805a 0x16060168cc08a3b) (w 0x150a28fc02d0a3d 0xb42a24543805a 0x151e01685468a8b 0x18522c3c02d0b31))) (q (q (w 0xb42d84599805a 0x16be0168b808b3f 0x175a2d8c02d0b9d 0xb43a245b3805a) (w 0xd2e016834a8b6f 0x18f2069c02d01a5 0xb433545bd805a 0x1756016873e8b9f)) (q (w 0x19222ebc02d1679 0xb409d45e1805a 0x178e016874c8277 0x2f62059c02d0165) (w 0xb43a445e5805a 0x87e016821e8bcf 0x1a0213fc02d04fd 0xb401b45eb805a)))) (q (q (q (w 0xb7601682dc806f 0x1d9a21fc02d087d 0xb42244607805a 0x12601680488893) (w 0x4ca23bc02d08ed 0xb40444133805a 0x32601680c88113 0x73a173c02d05cd)) (q (w 0xb413b41cf805a 0xb3e01682ce84ef 0xf82016c02d04f1 0x2cac3d242799176) (w 0x45428684fe87c3 0x4b61a38987025a 0x10fa27fc36b087d 0x140c09a461586da))) (q (q (w 0x198209ac009000a 0x3344d04619813a 0x24fc22740cd856a 0x3b62c680ec8c47) (w 0x10fa0e9c1d31411 0x188c18446258642 0x7b42d1834e8c47 0x44407382d50ab2)) (q (w 0x67c1654111823e 0x7540ec8111069f 0xabc154800a8c4f 0x21cc15881108017) (w 0x21c408f88670996 0x189c00587a5050e 0x383c227400b90da 0x39c005828303c2))))) (q (q (q (q (w 0x3322005cda50122 0x14aa088c94919ae 0xef41eb840b0a9a 0x128c03284ed09d2) (w 0x1c2c088815f119a 0x46430c886704a2 0x70a005c86d0016 0x34a088cce5133e)) (q (w 0xb5421c4119948a 0x11542ab8e2c8553 0x34e46138cd8855f 0x10e6001802f056a) (w 0x124c1b685ff08d5 0x17042ab843910de 0x1a422a877f1512 0x171c120823f0bb2))) (q (q (w 0x14aa276c257045a 0x95c2ed8a210eea 0x9042a6c0550012 0xdb4235461984ae) (w 0x176421c860d10e2 0x95c11f82410b8e 0x10e627680690efe 0x28841d78437008d)) (q (w 0x2d2430c82570ada 0x10de2768439116e 0x8c42f786bd1d35 0x166c1418b9709c2) (w 0x156410089310eee 0x95c11f80510012 0x8c64bc844c80a3 0xde221cc31b1b59)))) (q (q (q (w 0x218a1bccca104ea 0x1dfc235426784ce 0x1612270c36d00d2 0x183427041818302) (w 0x36b443a426784ce 0x317c525835d0636 0x10e423544e185aa 0x302443188510772)) (q (w 0x2354501877f09c2 0x113c03486c90ce6 0x34e40f08267089a 0xde40c0858d0bde) (w 0x15342958051092a 0x8b42e385db0bb2 0x15421b85591692 0x95c1208257047e))) (q (q (w 0x11e45e8824080a3 0x60602882571442 0x8fe3f684a70fd5 0x60612b81810bb1) (w 0x17aa12bca8908a9 0x19cc1688c0f05d6 0x6cc0254267889a 0x10de2c78d4685d7)) (q (w 0x5b2113c22706b5 0x21421adc85105aa 0x10e643788711c96 0x1f4443083210551) (w 0xb5430344e190e6 0x10942848a4489db 0x1536283886309de 0x217c288822d0165)))))) (q (q (q (q (q (w 0x11841ed840b1842 0x1944ab866114e2 0x2154217871701ce 0x15440d087130ff2) (w 0x14941288671036a 0x153442887dd10b6 0x15360d9816287b7 0x3b42c1456d8342)) (q (w 0x178c389885d1676 0x13bc72d842d10aa 0x2152076c85b1202 0x4410483b7077e) (w 0xd8440a82370472 0x5240b0815f00da 0xef440988590a56 0x1f741bb885f092a))) (q (q (w 0x82421880ec8413 0x156421787f9033e 0x216c480841f0a6e 0x19c403487570fba) (w 0x1c8c1b1844d0ce6 0x13bc2f383bd04a2 0x1682076c3db02f6 0x1d0c42e851103e2)) (q (w 0x19dc2448a250d46 0xa5c19388610cba 0xa1c151829d0522 0x68442884051432) (w 0x204c42c819f0f46 0x249403486db0fba 0x58c07b861d089e 0x3b448085170f82)))) (q (q (q (w 0x3b61ed817b10b6 0x8260cd81a10105 0x177c2e38dbb10c1 0xdf4202846b050e) (w 0x6cc42843618b1a 0x10921b0c51506c2 0x3b427788630412 0x1f742e187c086fb)) (q (w 0x5ec1288671077f 0xd841be87f907b6 0x3b44318c090762 0x1f74034876f0efe) (w 0x69c076c4ef10b6 0x353c1c5846a86c3 0x6b4041437d8c1a 0x13bc30e842506c2))) (q (q (w 0x387c42a436181da 0x1e8c4ac83490292 0x1c8c1b184950356 0x15043e082510ce2) (w 0x240428b817b1bfa 0x216c1b088630a0e 0x65c3fc80ed09de 0x25ac22740ed81da)) (q (w 0x39c75c816286c3 0x21443ae87a28717 0xf6e43081ad0356 0x1c2c2a9846703a1) (w 0xf9412881630ce2 0x1fe455588550686 0x65c0d385390f46 0xf6e1ed81ab01da))))) (q (q (q (q (w 0x107e36e898508d5 0x1f8a045c08b06b9 0x1142218c86709fe 0x388c1814489928a) (w 0x16244374537860a 0x163413c83c70aea 0x94412c89790e16 0x20f42ee8ab3089a)) (q (w 0xec22a0c7a508de 0x12bc255458997ca 0xef41e344af892e 0xbc617882da8bb3) (w 0x8822edca03089d 0x39c176422185aa 0x2c9417c839885db 0xac615882ab18c2))) (q (q (w 0x94217cc3230729 0xb1c46043998ca6 0xdb432f42c796f6 0x2ad44c284508bdf) (w 0x189e1438d6a8c33 0x77418d89e91bb1 0xbfc30a81db03ae 0x76c0ee81d719aa)) (q (w 0x31cc21b88a48c53 0x189c69e88a903c2 0x113c26d831b124a 0x15a44988e01087e) (w 0xdb4314885b0ad6 0x75c0ee81db19aa 0x15ae27783b08ad3 0x33546b582870915)))) (q (q (q (w 0x189e0ee81db03ae 0x7740eb84db19a9 0xc6c69e462983b6 0x8dc14986288c5f) (w 0xdb431388a90ad2 0x76c0ee81d719aa 0x19cc48483308ad3 0xbc42d82d5089a)) (q (w 0x76c0eb8cd10ad2 0x75e2b481a103ba 0x201c28e82e30061 0x6146f387d51016) (w 0x98400984f28063 0x69c39a41db8de2 0x25ac3ea836303b6 0x8dc148844f080a))) (q (q (w 0x1fec068849501ce 0x7763cd8801005e 0xef40ee841b183d 0x2004227896b0676) (w 0x9840d880e7092a 0x76c1b0836283bb 0x125407381dd0e6a 0x38620edc80101a2)) (q (w 0x1b8437884e301aa 0x75c06881db09be 0xc6c0a682e883bb 0x53401780da829b) (w 0x2aac2a9848502e6 0x1fec0ee84b50966 0x137c3708115005e 0x37ba06dc0d103b6)))))))) (q (q (q (q (q (q (q (w 0x5360eb816b082e 0xf920b5c06308c9 0x19406d81db81ce 0xc6c14383fc83bb) (w 0x252404f8b6f04fa 0xf920e2cb2d038a 0x774232426180e2 0x98420d800e83bb)) (q (w 0x36c26f86e103ba 0xe42130c0e701a2 0x8dc06884df0dc2 0x712130c1dd04c2) (w 0x39c130806500a6 0x1b8406d802f01a2 0x172029c1dd09be 0x316424382370cda))) (q (q (w 0xbc4a4831b08c6 0x18c06884df0dc2 0x106c02980db01ce 0x106c0ee405383ba) (w 0x1b840298b6f00bb 0x52a029c0d109be 0x113c4b58363090a 0xf41bf823707ca)) (q (w 0x39c09380130136 0x14c06d80d1092a 0x19448d800e80a7 0x1bbc01583e50092) (w 0x3162015c6d90372 0xac11b406380c6 0x39c029811300c6 0x154a015c0db01a2)))) (q (q (q (w 0x17401540538162 0x39c1cc803c8057 0xac27183bd092a 0xa429184648057) (w 0xac068812f0042 0x1941f28d9080bb 0x118a031c0d101ce 0x174271806306ea)) (q (w 0x354029406383ae 0x49204dc1d7093a 0x18c04d802115ea 0x138c26f802b01a2) (w 0x138c12f402180ba 0x1741ba805d0042 0x25404d402b83ae 0x137c27180210056))) (q (q (w 0x75c1ba402180ba 0x2740cd8c468057 0xae068802b0042 0x46403487570805) (w 0x3440958c6d027e 0x464201405d8ab2 0xa40138c2d027e 0x66c02e80690eae)) (q (w 0x12d4241847d08ce 0x35425881a10a7a 0x75c01582370042 0x3440cd812a804f) (w 0x138c0c6809a8057 0x14a02ec02109be 0xac04c80290ec6 0x9c01080d100ba))))) (q (q (q (q (w 0x34464a8552804f 0x1d8c01080270242 0x84013812101a2 0x1f0c01988748053) (w 0xbc2f782dc8057 0x135c4394033832e 0x8dc29e803310e2 0x120c2428467005e)) (q (w 0x14e5288c588067 0xa0c02ec71d0595 0x14c4e58201047a 0x120c0c6803318b2) (w 0x4740908029090a 0x840688027005e 0x9e07383988043 0xeea014c1d71825))) (q (q (w 0x75c06a403383ae 0x18e0eb852480a7 0x2c1a04cc1d70df9 0x75c480409b83ae) (w 0x3560eb85148163 0x2eda006c1d70019 0x75c28140db83ae 0x4660eb84348227)) (q (w 0x1982092c1d70a75 0x75c688412783ae 0x4be0eb894c8257 0x111a0a5c1d70d95) (w 0x75c72d41b983ae 0x7760eb8a86838b 0x38ea003c1d7000d 0x75c023426183ae)))) (q (q (q (w 0xb8e0eb847a808f 0xfaa198c1d70789 0x75c156436183ae 0xd8e0eb83cc855b) (w 0x16921bac1d71cd9 0x75c1b9439183ae 0x4d60eb813486e7 0x39d20ebc1d70561)) (q (w 0x54426a865706de 0x7a427682d502a6 0x5cc1f9415183c6 0x137465741738ff6) (w 0x95e12b8a1e83c7 0x280c1d383a91831 0x8d405942b1889e 0xdbe1d483a5046e))) (q (q (w 0xeee56f80211d71 0xdb415c83651779 0xe9c1d48a8086cb 0x2e4417b43c58bb6) (w 0xf3628383ba85ef 0xe9c1d485db0c11 0x100e1b5869287d7 0x6121b7c36f10fd)) (q (w 0x1b9424083930842 0x108603283fc882f 0x2202158c2b11105 0x21fc2ac8ca104ae) (w 0xdbc10083a9074a 0x95e15883c510a6 0x18b407385070ba1 0x22f40f0858d0632)))))) (q (q (q (q (q (w 0xb3430589250afa 0xfac255844f0e46 0xe8c12b887d04a2 0x214c15883a70752) (w 0x3cc1fe4257878a 0xdbe11580b28563 0x207c3788c59080d 0x46c67b43a380ca)) (q (w 0x15dc1f783b0874b 0x2d2c29543a78b2a 0xd161a286f48753 0x6ec0e08d531055) (w 0xfae3388250878b 0xf21f7c2571399 0x2ae1de83c90156 0x195c3a1813b0b41))) (q (q (w 0x7842be80ab0cb6 0x95c05f8b171c56 0x18e03184e48157 0xf261dd850d11e1) (w 0x286410a84fb0ba9 0xbc439821902ca 0x113407886e510c2 0x202c453883308e2)) (q (w 0x10fa1fec2570fde 0x1c5a203c8730432 0x59428f867104d2 0x8643f7880b04a2) (w 0x85463a8716886b 0x59433882d1048e 0x11c4262851f080e 0x202c453883304a2)))) (q (q (q (w 0x59612b82190fde 0x57c0a480bf005e 0xddc262444782b6 0x56c3f7814905aa) (w 0x13120adc44710c2 0x8660178219198a 0x111e0cd82cd034e 0x66c405807305e9)) (q (w 0x69c3d9888f0fde 0x11ee09b87ee85eb 0x68e40582cd0346 0xbd40cc880b020a) (w 0x226c2238861059a 0x944338867a85eb 0x226c07c84e1111e 0xfa41eb40f985ea))) (q (q (w 0x16ec6bc83ef0616 0x110c30888b90b96 0x20cc05f84e71a9e 0x140048c45114e) (w 0x8e4017887306da 0xc6c21f4239916a 0x14641f4cd7907af 0x10b41d783b50aa6)) (q (w 0x8e4296852b083a 0x1dfc385849306da 0xb340ad806904a2 0x35c0028009188a) (w 0x21cc17a889b111e 0x33ea11cc0f9005e 0x19c452c880b033e 0xbc11c8237042e))))) (q (q (q (q (w 0x226c17a87d101f2 0x223c0ad8009000a 0x8dc0b38e9a81f3 0x15642cd84931cfa) (w 0xa9c4cb88730ae2 0x311416682ff005e 0x16720b3c0050012 0x13a4277899901be)) (q (w 0x19ec4394239871a 0x944338823905eb 0x311407c8167111e 0x3e606b80050012) (w 0x33dc4a5809b1a39 0x3e42288a2f059a 0x140048c4501ae 0x59e23d880a8137))) (q (q (w 0x2fc0b2ccc502c9 0x294c0928be88473 0x8043bb8e9b0b52 0x1564004859b1262) (w 0x28bc1f48d1c871b 0x263411c838d08a2 0x21cc1b684d5046e 0x2462282cd116a)) (q (w 0x35c0ad80f9000a 0x2f544a08d0887d3 0x414032808f0406 0x1f421f7c1d91016) (w 0xa1c16585bd0346 0xfbc529828103c2 0x4140ea81d90482 0x202c1f4886105b6)))) (q (q (q (w 0xdb426a8237131a 0x2462282cd10e6 0x56c07c88b5000a 0x59a0d1c09b1136) (w 0x26344058105035a 0xbc430889b02b6 0x6740d48cc483ab 0x75411b82c509da)) (q (w 0xbc416d82ef0742 0x26c0d1802f10c2 0x311416680f9116a 0x95204dc0050012) (w 0x11941de8a5303c2 0x260443082d5020a 0x1403285231476 0x226c06b84950012))) (q (q (w 0x56c4c6880b0946 0x183445c40f981a2 0xf9407987d10756 0x22c440585570956) (w 0x35c24a8981116a 0x56c4c684a31136 0xf920cec0f901a2 0x674430810501f2)) (q (w 0x3440ad898d1016 0x31a07cc4a31136 0x3e411b80651922 0x22d41188914818f) (w 0x8dc559819d846e 0x6720d1c0c701f2 0x202a0cec0c701f2 0x54471c87ef032a))))))) (q (q (q (q (q (q (w 0x19744a88a3303d2 0x22d413384ed08aa 0x21840ce828b051e 0x1ecc06381a3005e) (w 0x8dc24a88a71066 0x832063c25701f2 0x202c19d81e1020a 0x19404683bd1466)) (q (w 0x1254291846108ba 0x28cc065851a833b 0x32e12b845512a2 0x115439189510339) (w 0x35c06888b504a2 0x3e411b84a31136 0x31e25080c705c6 0x32c0328da31015))) (q (q (w 0x229c41980bf1466 0x56c22a8951116a 0xbc439849305a2 0x784293831281a3) (w 0x21cc24982cd01a2 0x1b6c11b8e7d005e 0x9dc40540d180d2 0x35e12b88a71066)) (q (w 0x3e6249819510e5 0x1fbc0a885331465 0x218416a80d701f2 0x113c4a8893f01a2) (w 0x20cc11b8e7d08aa 0x95c0ad88b5114e 0x294c0f0862281af 0x244c6809d01ce)))) (q (q (q (w 0x3e616a80d702b6 0x24fc184801707c9 0xc7432e8e39089e 0x202c4538833063e) (w 0xb54154825710e6 0xd7c1ae88b50466 0x3e416a80e70912 0xe220cac87306da)) (q (w 0x140404d419d81e2 0x1f44190819c8347 0x21cc0ca80d901c2 0xbfc0d180f91016) (w 0xaa20cac15b018e 0x36407087d101e2 0x56c06382ff0346 0x12da0cec0f91016))) (q (q (w 0x22e43a78de302ea 0x1f440ce831b064a 0x56c06c80e301c2 0x65417f81a3018e) (w 0x116c61040e381ae 0x1054089813509ca 0x1d3c09282410a56 0x29c19288b91a96)) (q (w 0x31c00480050fa2 0x65407c82ff02b6 0x69418d80e301ae 0x38c07382a9032a) (w 0x33141fe88b4814f 0x8b4030871681c7 0x18612884570ce2 0xf2444d8105026d))))) (q (q (q (q (w 0xb5417f855900c2 0x331407187d10fde 0x1407c880b014e 0x8e2030c0d7017e) (w 0xbc0ad80d71a16 0x1192053c06110c2 0xef404782811c4e 0x78405584a70f66)) (q (w 0xc6c10f8d1502ae 0x136c21f8287042a 0x342c40588a71066 0x155c017887306da) (w 0x22d445880690db6 0xe3422a8a890e76 0x35c0308861014e 0x14fa030c15b018e))) (q (q (w 0x68c10c861b0fee 0x184166809b05e6 0x29e2ab88b48137 0x22c42288a2f0c0a) (w 0x105c3b586048157 0x37ac66e831b0aaa 0x160411b80ab0402 0x226c44787d101e6)) (q (w 0x2efa055c02f10e6 0x1f430080c78cca 0x13dc27c873b02ae 0x115423883e50732) (w 0x20cc458826d0bc6 0x95c079888f114e 0x1f42fe80c681af 0x13dc27c873b02ae)))) (q (q (q (w 0x11c41f283990156 0x9b406b85e308aa 0x20cc05f80051162 0x26c030888f114e) (w 0x202c3e8889b01e6 0x160411b8d6304ae 0x223c00287d101e6 0x1644d880b00c2)) (q (w 0xbc05f81a702c9 0x69c0b34005800a 0x1ecc03981448157 0x223c0d681ab10e6) (w 0x11c2063c86105aa 0x1f4406380d7998a 0x218416a81050156 0x226c4058061000a))) (q (q (w 0x21cc2938de8800b 0x1b6c002809b005e 0x6a43d940ab80d2 0x131c1a484e10fde) (w 0x19c440587d101e2 0x1eca063c86104a2 0x33140b28b41035e 0x2ac063810d01c2)) (q (w 0x56c05f82510ce2 0x26c4058061111e 0x66c002c0050946 0xc547318c9c8137) (w 0xcbc1438d051172 0x1fbc20384fd0636 0x1f4403486db0012 0x34401788730136)))))) (q (q (q (q (q (w 0x140cb8005022e 0x160cb80048157 0x184447832105e9 0x26c3e882510ce2) (w 0x101a04dc0ab10c2 0x184447809b0cf6 0x1600282510ce2 0x199204dc25709e1)) (q (w 0x95c33340ab84ae 0x34612b88c4818f 0x195a070c2570de5 0x95c32d40e384ae) (w 0x43612b8c0a81f3 0x1e5209ac25703c9 0x95c27a413784ae 0x56e12b8e08828b))) (q (q (w 0x268a03bc25700ed 0x95c71c416784ae 0x65612b859882eb 0x17520cec2570b6d) (w 0x95c09e41a384ae 0x15e12b8056827b 0x20d2c25708d1 0x95c024400184ae)) (q (w 0x32612b80c88093 0xb3a035c25700d5 0x95c13b41a984ae 0x75612b837c835f) (w 0xe520a8c25702a1 0xbc2b641d98db6 0x7a6017871283cb 0x2a106c02f11dd)))) (q (q (q (w 0x5dc2d8400b85fe 0x11dc0bc8a328433 0x784100836d046e 0xbc4398b97116a) (w 0x5e622a89511016 0x21c118c48508c1 0x202c0bc839f0f66 0x106c2268481140e)) (q (w 0xdcc06b406180c2 0xe7c3d980871186 0x1134240841b1016 0x35e030802101ce) (w 0x10640b0854f0a55 0x106c030802101ae 0x1f7c1f5871680c3 0x1220bcc7fb01af))) (q (q (w 0x8e63cc87e70fae 0x9061f9835904dd 0x19c437289790306 0x97a12ac217089a) (w 0x17c4230425787a2 0x80404a89311a72 0x9de20d848c84cf 0x171c27c86170665)) (q (w 0x18342fb83b10772 0x21d401e84590b1a 0x21ac635858b0b0a 0xa3c0f081bb07ee) (w 0x28cc14382910516 0xbfc13b806504de 0x25e411b8235005e 0x1a43bf876f089a))))) (q (q (q (q (w 0x1f3a145c41b04ce 0x1fb401e80f3034e 0xdb42a182910b9e 0x532147c02f10e2) (w 0xa3c1ec8ab7093a 0x24c404854301ce 0x21c41b6848d00ca 0x99c11b802f0516)) (q (w 0xe620a6c41b0ab2 0xf41b9828b892a 0x2e7c3cc801d0036 0x7840a780ab18d6) (w 0x2454519879b051a 0x1e7401d80650126 0x11344bc8e330f56 0x11dc16882d7091a))) (q (q (w 0x1e943d8836d09aa 0x8dc719802f029a 0x53620d855904ce 0x1fec3cd829100bd) (w 0x39c6414267846e 0x19c44bc8267030a 0x24c04a8251089a 0x38cc017800900ca)) (q (w 0x1fea0a6c277029a 0x136c1fc424d849a 0xa141de828703c2 0x106c60f89cb0ebe) (w 0x13e0278055005e 0x5240a685970869 0x17bc027823702c2 0x11dc4384267805e)))) (q (q (q (w 0x13c11b8267005e 0x13e0a4802f0bde 0x35a126c5ef0499 0x1fba06bc02f0b2e) (w 0x93406b88730b9e 0x24c04a82371566 0x17bc0a68065010e 0x119c26b40d7805e)) (q (w 0x165c133c87108c2 0xa3e01785ef1566 0x172129c02f04a5 0xcf4381405d805e) (w 0x53c28f42c59b2a 0x78411f83e3059f 0x8b411e805d1a72 0x38ba11fc3bd005e))) (q (q (w 0x8fc02d8a8f014a 0x307c1298a3b123a 0x1564017841b0006 0xa3c16e8872814b) (w 0x53420d80a5046e 0x13c06b802f0bde 0x29620d8230809f 0x28ea027c0d7009e)) (q (w 0xdd206bc41b0006 0x80406b81e3093a 0xdcc09280211696 0xc04a8c1f1186) (w 0x18a092c04f0836 0x18e1b983af079e 0xc03180211af5 0x39c0c2805e83c7))))))))) (q (q (q (q (q (q (q (q (w 0x320c33889791566 0x113403280870126 0x240f180d704a2 0x160a06bc237005e) (w 0xf445d7845d1a46 0x194043872083c7 0x146c2f08a6c8463 0x119c11b8ab304ce)) (q (w 0x15fc164862d0356 0x8c42328461077a 0x2a645a584b103c2 0xdcc24a8021094a) (w 0x1134391897903c6 0x15642cd806104a2 0xbc20d8009007a 0x13c09280d7046e))) (q (q (w 0x12c40294061829a 0x1841dd894f00c6 0x106c027812501ae 0x161c428404f829a) (w 0x154610406189b6 0xc20d899b009e 0x12742954055812a 0x118446181dd00a6)) (q (w 0x2caa031c41b012a 0x1b9426d83950546 0x15403140d7889a 0x217c094885080ab) (w 0x17bc030406390c2 0xa1c027815d0292 0x1d5c0fb41258ebe 0xad42a6806908e2)))) (q (q (q (w 0x5843af8287024a 0x1184233804f0292 0x49602a841b012a 0x68429581630515) (w 0xef446181dd0366 0x25420d8125183e 0x4a6027805502f6 0x16a0a6c09504ed)) (q (w 0x2ea0f1c23d04b6 0x2540f1805b151e 0x2ee08c869480b7 0x38942d580bd0595) (w 0x78c02d82750b0a 0x1540018a3b08c2 0x254092841b0ab2 0x347a02dc14d0252))) (q (q (w 0x4141cc41198836 0x18c4c6862d0272 0x2ec24a80211532 0x4640ee80530a56) (w 0x53402d8d391aa2 0x1540bd81250252 0x230c23083bd08ce 0x106c0048095183e)) (q (w 0x69c1264055809e 0x18c1cc8163020a 0x154c2328467077a 0x12742588a0702f6) (w 0x14d429584950042 0x106c2468237009e 0x14c230402180aa 0x22da010c41b0042))))) (q (q (q (q (w 0x16e42f88710286 0x12540b1839902f5 0x14c29581b3093a 0x230c010804f03ba) (w 0x106c23283bd08c2 0x8605280210342 0x1540ee812f04ad 0x379c0f2816a80c7)) (q (w 0x11344bc8ca91566 0x120c0298207093a 0x8dc027800308b2 0x24c043806500aa) (w 0x106c2ac852b0042 0x97c548855280a7 0x106c004852b00a6 0x26010809300aa))) (q (q (w 0xc465481e51565 0x19c43728979067e 0x20c4128844d07fe 0x21c0328055046e) (w 0x13c09781dd0a72 0x84049800900c6 0x240ee812f141a 0x74c53540098836)) (q (w 0x5740a4806c8043 0x13c004844d0ce6 0x2422018c055046e 0xc427687ed05aa) (w 0x5740a4844d0ce6 0xc60048055046e 0xc43fc84ed1011 0x52402a8237009e)))) (q (q (q (w 0x361a004c00902c2 0xc63198e2b0b1a 0x13e148807504dd 0x14e6a3873b08a9) (w 0xd2a02ac14908e1 0x136c3ab821b06ce 0x18e034825901a6 0x21cc3fd83970f49)) (q (w 0x331421a406d90de 0x24e2078bee810f 0x2961ae804106bd 0x2ee262830108e1) (w 0x21c208cc03f0709 0x38c32e4125846a 0x4be2e382ae8253 0x4e628781131649))) (q (q (w 0xc0a0a1c3cb18ad 0x17a20a6c31b03c2 0x2aa0aec287051a 0x3e4084416181d2) (w 0x4261028c6681f3 0x1fba0b5c19d0899 0x18341d840af815e 0x796529823683a7)) (q (w 0x982044c0891015 0x7de1418285044a 0xeea102c5ef0b0d 0x17dc559420789de) (w 0x1d4443a421b850e 0x26d437642258fbe 0x8fe00286fa8463 0x382126c08f046d)))))) (q (q (q (q (q (w 0xadc11b42538cd2 0x5ae149816a84af 0x4320c0c18113c1 0x26c4184410d80fa) (w 0x11341f286c900ca 0xde41fb828084b3 0x2104105425b856a 0x82e0178d21184e)) (q (w 0x129a12fcd57046d 0x2ca00cc0170032 0x8da020c0410086 0xdb431240438556) (w 0x9861b487388167 0x1a92020c0410305 0x7ce0f982678156 0x260a13ac59b1d35))) (q (q (w 0x17642a04277820a 0x1c2c25c819d0f4a 0x2acc13881e104a2 0x6762268979046e) (w 0x251403486db06c9 0xa0e26c828188a2 0xa160de81bb04e5 0xf820fbc1f718ad)) (q (w 0xa2e1f983950546 0x3042147ce6f0a6d 0x50c0fb42ab981a 0xcbc50c41f78402) (w 0x39c03281f68593 0x94433884710306 0x2860508b968597 0x31aa103c2070079)))) (q (q (q (w 0x108452942db8386 0xb8e6d78755050e 0x1f0a0a1c0e70285 0x19451942ef81e6) (w 0xbc62c5846303c2 0x16345de88d70761 0x18342fb85f3050e 0x2ef451583b085eb)) (q (w 0x1e1c3c286e511aa 0xdb417a85c708d6 0xb2c11b42f58c1a 0x19720bfc17f0597) (w 0x1594229416782ce 0x13fc3ee43018ac6 0x2840fb430387b6 0xaac24540a18402))) (q (q (w 0x1ec443881d02ea 0x2ac35442ab80fe 0x9d411b423b8476 0xd9c14f828e8627) (w 0x1f409e433b86d2 0xf9414c829f00f2 0x4141c4434b80ae 0x1f1419782b086bf)) (q (w 0xa442e787e3034e 0x5dc6a084910f4e 0xd962f7843e8563 0xd7e3ee854906bd) (w 0x341411b84c31cf5 0x10fc33982870636 0x17bc0bb844d09b6 0xde63bb823686e7))))) (q (q (q (q (w 0xdf64e5805914a5 0x83c00d826703e9 0xe1600d83e484cf 0x28ca19dc33b05f1) (w 0x55c0aa891504ce 0x940bf8ccb0b02 0x205c2b8817705fe 0x99e226897910ce)) (q (w 0xa2416881bf0669 0x854682823709aa 0x122c15c82870636 0x94436d872306da) (w 0x2fc1d2803d00d2 0x156417f8bf10e5a 0x1cb20dfc8b70012 0xc2459080e719ee))) (q (q (w 0x31ac2d381e106c6 0xd8e43180091792 0x4f41b4823306b9 0x2cdc0ab8017063e) (w 0xf413b873117aa 0x19c449f867306c6 0x944227844d05aa 0x20dc45b81bf10c6)) (q (w 0x7d20dfc5591156 0x1ec03b815b0d4a 0x31ac1d281c280f7 0x136a0e1cbf10012) (w 0x32a03dc25500f6 0xcb4194807b1a26 0x136411b407b846a 0x245f88275047e)))) (q (q (q (w 0x8047158b6e83eb 0xdac05d8a1886c7 0x2ee03486db029e 0x20ca1c6c1010309) (w 0x11c2091c1bb0246 0x31a086c3e5021a 0x31e086810101f6 0x8dc05580ef0b01)) (q (w 0xa1c18d8d0502ba 0x1f4c27d848b0572 0x55c0aa87f1034e 0x20dc448817f029e) (w 0x3ee03486db1156 0x406296853906e5 0x154c274849d0131 0x8da086c509022a))) (q (q (w 0x6146a083a301ca 0x4ac24e84e901ce 0x3960bb8553132e 0x39427785511479) (w 0x21419780d3050e 0x1b6c2ac8109021a 0x94433880690ede 0x35041c8823681cb)) (q (w 0xac411b410980ca 0x39c26680a10736 0x17b42f8810907ca 0x13bc2a984670922) (w 0x74c128870b02ee 0x2c7c2c680690ede 0x343c08080e5007a 0x5aa072c55901f6))))))) (q (q (q (q (q (q (w 0x224445c80fb80fe 0x32da080c8ab106e 0x61410c810d8356 0x456128867102ee) (w 0x90414281751821 0xaac238415d8306 0x19c403486db030a 0x13640be416b84a2)) (q (w 0x6c519417f82ee 0x229c45a82b900f6 0x90414281550526 0x4040b5817f0306) (w 0x25e40728275046e 0x94422686db0ce2 0x156417f857100d2 0x396133887080f7))) (q (q (w 0x50c171407b80f6 0xd8c18d814706a6 0x2b345f880090402 0x77455585590386) (w 0x40603d84831a1e 0x13bc41a858d03a5 0x2bd424641438ede 0x241da84150a32)) (q (w 0x1a40a181be828f 0x2aac2418101028e 0x2fc468781c303ba 0x4060bb807b0ab2) (w 0x18343b781470b11 0x21d4012806904ca 0x77455584ef0202 0x5dc2418d0f0386)))) (q (q (q (w 0x40603d855917e2 0x40403d855903e9 0x17bc3b680b88287 0x50c43880ad046a) (w 0x8fc11b844d12f2 0x2fc4004810104ea 0xd0a03dc07b0ab2 0x152438b81b10176)) (q (w 0x94421f8671148a 0xaa205cc5ef00f6 0xf6c0d380830096 0x68a05cc07b0172) (w 0x216440982e1018a 0x53c05d8403085e 0x10fc26d8549042a 0x19cc12886710bde))) (q (q (w 0x12c0f64101889a 0xb5448487df034e 0x50e226867310a2 0xe5205cc0b900f6) (w 0x20c025830512ce 0xef40a78aca828f 0x105401e845d06be 0x17bc0a380d50a12)) (q (w 0x3b416a84ef0906 0x2e468781dd1556 0x12c1c440d580f6 0x3b406a81a70106) (w 0x2e468781dd1556 0x40442f40d580f6 0x3020a3c07b07b6 0x41421380df0646))))) (q (q (q (q (w 0x354478803d028e 0x2e605c807b0ab2 0x50a060c42f0fbd 0xb3a03dc07b0172) (w 0xb5c09a40b986d6 0xc8c2a5833a81ab 0x20ac42e82d50992 0x1a436d88b1113e)) (q (w 0x197206fc44f127e 0x36e401e414382ea 0x8cc2e685c0828f 0xb4409a80ca82d7) (w 0x11dc26a815702aa 0x20dc455823714da 0x155c1d34135916e 0x8cc12785c082ff))) (q (q (w 0x1fac0d387cc837f 0x2ac03381828387 0x1ac07780e90192 0x1ae0e5865d0d72) (w 0x7c4310801b0bc5 0x155c1e184a70aee 0x2e408c87168037 0x8ea055c2510ce2)) (q (w 0x91c01f801505ae 0x1c5c20181bd04d2 0x94433880b9085e 0xe5200ac44d0ce6) (w 0xbd201fc5c7083e 0xc9c03540c998d2 0xb0419a406b842a 0x4043f882ff029e)))) (q (q (q (w 0x99403587d3034e 0x19cc54a81bf026a 0x10fc10a86710db6 0x1a42ab844d0152) (w 0x22dc1b6848b04a2 0x1ec45588371166 0x12bc07040e98bba 0x155c334803d074e)) (q (w 0x1f3c3dd87cd010a 0x113c49280690ede 0x4d641785d28233 0x17ec2a9858d0ad5) (w 0x32f423980f8837f 0x1f5c3f1879902ae 0x1c5c0c180c30386 0x5dc080810907ca))) (q (q (w 0x944385867100f6 0x69c248848308ce 0x93c08c8135037e 0x11ac2e385650856) (w 0xc8c194832f0a5a 0x1dbc3bf8287042a 0x1a4245843f0986 0x3a41b6860d0bba)) (q (w 0x9fc2bb40c380f6 0x2e6c30880e10b22 0x155c30c86cf05ce 0x2a2410a88b70b92) (w 0x122c21f89ed0e76 0x22cc45c836d099e 0xf2074c8ab106e 0x21446f81cb0136)))))) (q (q (q (q (q (w 0x3e63e887bb0f9a 0xec4166809b028d 0x13642ef81cb05be 0x15941b688b11056) (w 0x20cc2e9409b849e 0xb340a281468203 0x237c16f88bf095a 0x26c08084d90b1e)) (q (w 0x1dbc00a80af07b6 0x1134339844f124a 0xca4191831b042a 0x130c2158565087e) (w 0x1a43bf846b049e 0x122c074860d06da 0xe9c2548e14802b 0x172445885570956))) (q (q (w 0x10ac12780f9002a 0xca4197846b0aca 0x1dbc3bf8925042a 0x113c245843f0986) (w 0x3a41b6860d00d2 0xcca00ac07b0186 0xd64124847102ce 0xb4c2df82af008a)) (q (w 0x26e172844f124a 0x11c40e580ef02c1 0x26c02283590492 0x249416985bf055e) (w 0x68a022c2e5089e 0x11c426280c505a2 0x130c25481d48137 0x306a057c14f06ae)))) (q (q (q (w 0x1e9453d82b70302 0x219c6658b41046e 0x1dcc0c1806502ee 0xd6c057818300ca) (w 0x113c492876f074e 0x5b411584ab10de 0x21d4034877f0c1a 0x54128867110d6)) (q (w 0x172402240af80f6 0x2bc43980ad1cee 0x1dbc54a822b10e2 0x21ac40b80690152) (w 0x21d4306807b10de 0xc6c10f4015802a 0x2be1bf8236808b 0x1232022c045087d))) (q (q (w 0x30e241847f0b26 0xe4a062c36d0d9d 0xe32074c31f053e 0xcf436840ef80fa) (w 0xab428580da81f3 0x44c6e584e881b7 0xf9a080c50f0272 0x2ef415c82870636)) (q (w 0x14a084c0690db6 0x142c46041198b1a 0xa940ba86b6826b 0xae40b58045042a) (w 0x22d42ab836d0916 0x4e603486db1066 0xae42ab816b00d5 0x90c18b406b8916))))) (q (q (q (q (w 0xf9406880e70e8e 0x113c49282510ce2 0x9ac0ba84bc828b 0xb4c0ab81450032) (w 0xae42ab80450636 0x2074446836d0916 0x113c49280690db6 0x303c44641458bba)) (q (w 0x40c0ae82d106ce 0x25e4128867107ca 0x40e443844d0ce6 0xb341ab83d70629) (w 0x39c55f84950c12 0x94433883e50306 0x20a3c44f1406 0xdb43ae804502aa))) (q (q (w 0x22342ab81470032 0x99451a881f0076 0xa9c447881d1116 0x182c01f892c8003) (w 0x2c940eb836d0636 0x15da00cc0ed18c2 0x228c140403b8ae6 0x11611a8492807f)) (q (w 0x2c0409f849516c5 0x704269882e82bb 0x91c0a14161837a 0x124c2c3831f063a) (w 0x229c02b836d0572 0x3bc03486db1066 0x15e16a82510ce2 0x59e10881bb03e5)))) (q (q (q (w 0x296c184807902aa 0xbac08a83e508e2 0x113c49f82d50ae2 0x1e6128867101de) (w 0xbac23881ad1985 0x7a203cc07902ee 0x1e442a82510ce2 0x59c1844079805e)) (q (w 0x3be16a8a5b02aa 0x33dc64381c905b5 0x41401e81270012 0x962093c07901ce) (w 0xb411b816785aa 0x49c00481ad036a 0x6cc1c5412780f2 0xbc03c80ed02ee))) (q (q (w 0xf6c3ee4079824e 0x9443388079085e 0xd4203cc02f024e 0x49e017855904b6) (w 0x1a0a0c0c4230765 0x157c1e381e10b1a 0x2a5c269418384e2 0x68e288885f10c2)) (q (w 0x6fe12c8e990611 0x23e243808f07e9 0x74e168837109a9 0x6fe227893f037d) (w 0x6b43f183490f31 0x19c416a81bf0566 0xbac238814f04a2 0x241758166837f)))))))) (q (q (q (q (q (q (w 0x82c21b886282cf 0x19452980ed03c2 0x1f74217871702c6 0x59c42e885f10c2) (w 0x19c40bb80090366 0x1e4227892504a2 0x6fc0b1c1ad005e 0x1c5c0da834282cf)) (q (w 0x6b40b181670fba 0x58e01782510ce2 0x218454b876d0f45 0x6b40da802d05d6) (w 0x8dc017844d12f2 0x6d4016416382c6 0x9ec040402d835a 0xad46d78c9707ea))) (q (q (w 0x1e62418079005e 0xbac3ee89570e2d 0x8dc0da81ad005a 0x58c03c82510ce2) (w 0xd24749402d805e 0x19c40bb84711986 0x7a442a407984a2 0x19c40da807905d6)) (q (w 0x6b4017802d04a2 0x161411385b8805b 0x84011416383c2 0x8d411b82b5005e) (w 0x5340664021845a 0x156416a83511942 0x33622686c9005e 0x201c4ec860f1865)))) (q (q (q (w 0x287c1c18608829b 0x280c4ec82d50b0e 0x20242288a95089e 0x1f541bb85af0a5a) (w 0x202c40381df035a 0x684034877f005a 0x154c2d6833e82cf 0x6fe24186470662)) (q (w 0x202416a802106b9 0x1f541bb844d0ce6 0x860d081ad005a 0x32dc02f416782ce) (w 0x81a02fc2371bce 0x183c19284490ade 0x6cc3dc80690ede 0x317a0eac02d101a))) (q (q (w 0x75402f855902c6 0x6d422686c912f2 0x20340d987b9064a 0x58e0b3805f805a) (w 0x8da0dac1c90399 0x25c11b41c983fe 0x27e132809e812f 0x8da0e6c27d046d)) (q (w 0x99416141d5856a 0x7a6100823683af 0x8da048c091046d 0x25411b41ed84f6) (w 0x27604e8236812b 0x8da0f8c2650e65 0x9944ef41f3847a 0x7fe3aa823683eb))))) (q (q (q (q (w 0x19ba100c26518dd 0x316411b420784ca 0x8461328c828417 0x8da10ccd1f046d) (w 0x263411b42279a72 0x8ee6c582368467 0x8da11ec9cb046d 0x35b411b42419262)) (q (w 0x9261328b0c8487 0x8da127c2651acd 0x357c11b4259933e 0x99e132835084b7) (w 0x8da134cdaf046d 0x20411b41f983f2 0x1e00382368103 0x8da051c2650145))) (q (q (w 0x260411b427185b2 0x8e011823684eb 0xb7208fc11f046d 0x994099427b84ca) (w 0x9f668182368267 0x8da13fc3df046d 0x99413c42298452 0x446088823684f3)) (q (w 0x8da110c221046d 0x313411b400b8016 0x17602e82368503 0x6720f1c1e3046d) (w 0x23c11b419d84ca 0x2860508236811f 0x8da132c345046d 0x36ac11b428586fa)))) (q (q (q (w 0x7de0fb8236854b 0x8da154c363046d 0x411b42ab946a 0x6600c82368003) (w 0x7842f2839d0399 0xd74184831b045a 0x1d5c16a8a5b09aa 0x113433986c900d2)) (q (w 0x29341bb86cf0c16 0x6b40bd87d50366 0x17c40581df079a 0x17e0168809005e) (w 0x49c30784491019 0x1ee40ee8aab09de 0xb402f81b31a1e 0x58a02fc1670342))) (q (q (w 0x75411441278342 0xddc3648c5f02a2 0x1ee419281ad0faa 0x1fcc4018809101a) (w 0x49c01681a1089a 0x2eac11041278366 0x19cc143858d0c16 0x132c10e86cf0d92)) (q (w 0xddc4058169089a 0x6b46be80eb0faa 0xb440487ff1016 0x17e0d0812700be) (w 0x49c02f80cd0041 0x840d087f88043 0x34da010c02f005a 0xb631986310f06)))))) (q (q (q (q (q (w 0x3fc0de810702b5 0xd540f589070612 0x159c2b08604805f 0x33623781d080bf) (w 0x1cc400b81bb0285 0xb2075cbd504ee 0x163431a402d8a0e 0xef424a857b0bd6)) (q (w 0xc2407384eb09d2 0x113c492844d0d92 0x56e26c880a824f 0x1e92093c50d024d) (w 0x33628381ab019a 0xba0b1c59104a5 0x34c48382e5063e 0x1134364897909b6))) (q (q (w 0x23e12b808e805f 0x1f0a0b3c11f0ff5 0x6ec14741698322 0x317c1b48367041e) (w 0x1134364843f01a6 0xb542278a0300be 0x2d405b83388343 0x5ec0cd80830f86)) (q (w 0xe4a05bc2ff0016 0x1b9436486730496 0x65c2f741ad86da 0x6ee0af82328367) (w 0x5aa0e6c50702f5 0x55c077813d0aae 0x12040828bd50e62 0x114454a844d0d92)))) (q (q (q (w 0x113c50182d500be 0x37e06f88b2827b 0x840a481590409 0x7940738e5482b3) (w 0x75604e80090466 0x152053c0a71161 0x69c29c852b0096 0x182420587df092a)) (q (w 0x21c41158a1f1212 0x19cc010887302ce 0x2a542278a03089a 0x70a025c2d508a2) (w 0x68440383210176 0x2ee075817a80ab 0x5ac30987b9010a 0x1b2424082ff0166))) (q (q (w 0x17c2288a95089a 0xb542278a030c0a 0x261c14c80ba8387 0x136c1f1831b063a) (w 0x6c42f7843f0516 0x120417f8021034e 0xb5402f844d0d92 0x1b6c074844f1406)) (q (w 0x5430740bb80d2 0x2ec0e141df8042 0x1a436d802101d2 0x280c2ab86050c16) (w 0x161a05dc2d5089e 0x184c10a80110286 0x8fc1b682b902d6 0x2ec419880b0916))))) (q (q (w 0x1b6c02a85570c0a 0x17c2288a9500d2 0x242278a0305aa 0x752008c04b007e) (w 0x1134364801102b2 0x164424f401185aa 0x103406380e1034a 0xd6c50f80930c22)) (q (w 0x219c3fd88710456 0xbfc40b886f10e6 0xb5402f8451152a 0xe02025c44f1406) (w 0x37c18d834b005a 0x155c0d088071116 0x17c17f81c1014e 0xb62278a0305aa)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4868347822281835863720097506246687),(2,16107331696),(3,810742502202130478),(4,1695883),(5,69823399047475073871437870),(6,98967590600851),(7,657604719695413264),(8,1080990368298098734),(9,136903090692231),(10,16644571167),(12,75264524642085767972569134),(13,487333201014065487681190789789440178241576),(15,136904701501641),(16,193),(17,8486322025807008301102),(18,127005874454574),(19,83018967040070),(20,118761216082077),(21,74960485050426290113871894),(22,4868347819559981539894078938210350),(23,31133529595740348559523887),(24,886440331730425490283040694375),(25,14228750536),(26,108208048162776981355307078),(27,4169428079254035374094),(28,91282754682830183748460558),(29,108208048306892169431007289),(30,1753174),(31,58278478798894),(32,10552019549200142417931),(33,132503030833198),(34,58828234571823),(35,136903627768008),(36,3689641574558494613521),(37,72544035606998743834427447),(38,8486475169637701656782),(39,11142189240628413808657),(40,15906488491),(41,58830852251686),(43,8854941601973922095135),(45,1441288233086795882),(46,8855261411430716538926),(47,24831107122),(48,864791188040187930),(49,297139765346391497843694501922),(52,413),(53,4036870489885874333987851506813480131459538969),(54,6774919088358833793343727323439168),(55,5608458752491461664792),(59,14942074387581001416719),(60,927827294809219094),(61,136354945564703),(64,8597218666330316947502),(65,1116998272919207993),(66,118210386133016),(67,8855301933380928405551),(68,113648177709826067369754654),(69,94909826965273894141018139),(71,1085481321864765486),(72,87420772114478),(73,1630361895557521419),(74,113809051181102),(75,87420772081710),(76,16174973137),(77,32342455293744042490454042),(78,113810124955694),(79,5829819724262903169071),(80,69823066965548806469451822),(81,69520835510645698730262575),(82,172627352502283),(83,131956831289443),(84,3408064),(85,2150183025641897378304553142968349),(86,1117024661868642364),(87,113811735502894),(88,16711885004),(89,4362526745),(90,7084369463005371957271),(91,614088082035897224354773524526),(92,35736946728989),(96,10552402387056520847382),(97,1117025214175764622),(98,63779258589249),(100,1085488470434979905),(101,17780452845531537844068355078585835538),(102,55501070209726008482655708472150589471),(103,9150449851754554531870),(104,123623216985037856336625674),(105,4362534960),(106,255045873156969795446852870154),(107,9150404794864540065852),(109,1121528813870358743),(110,8855301933380122640414),(112,1837523629186318408),(113,1751918947952836614),(114,8523323609142448881695),(116,1441214007528054825),(117,6288255109060844540502014788173855),(118,14564114486),(119,6287799533524459308782093082902534),(122,1121528812863414441),(124,1121514516997644435),(125,34155844108748123940339743),(126,1540278906014392339),(127,1396163716931960851),(128,75264524642103917632946326),(129,792343888032438314671616024590),(132,136905372786753),(133,5608458778880814489624),(134,927828395193393167),(136,64985924732963950345469998),(137,136903762043084),(138,113252852031510),(140,128100286128166),(143,932350686652792878),(145,11142914320168420458531),(146,105557411618859),(147,616559126116014589714547228710),(148,247603725516224686323537100806),(149,132505916866772),(150,136903627563161),(151,130299309383722),(152,8486430102296889712670),(153,1080943079768653871),(154,136905372655817),(155,299613227610234533879222730786),(156,60152435040692227751519445498760134662),(157,960738189015586725194300145681),(158,2170433248804638309303595848425478),(159,9187577558973267247304),(160,172630640795674),(162,4888570801089022078710116644298783),(163,4665486585323208733046685112197134),(165,6789226072426199376019),(166,13651707633707096924190),(168,32342455271229892979867677),(173,1080950776349974558),(174,7505108120034717828284770453880930),(176,925731),(177,18777475348516194467834798091572412450),(178,8855301933380928405522),(179,932350680277303326),(180,864778550166159384),(181,199018786078765),(182,1035933475196633138),(183,747788326878469900157426458666),(184,72845344643625127272333452),(185,96722920871103714099167262),(186,1751918948825391110),(188,864778000343236622),(189,14362787926),(190,8855364983772758269967),(191,113652235457531252229070921),(192,2028471242300452216018334853971974),(193,61151262878699353175269125449089949710),(194,157232243326990),(195,105557411463184),(197,75264635318065312367788238),(202,517289347477400918497127154218438469369885),(206,4868253717376505698524505139568654),(208,459402899878240302),(209,1080990366620368943),(212,3948053621976305254431),(214,1950094376537874479),(215,32342455271231542784180255),(217,12886204477),(218,9150666051473898553478),(220,16175128797),(221,932332544107634734),(223,136905372778703),(225,475416733263752940861929218088),(226,136903761977547),(227,98416089710726),(228,100616522227758),(229,14905419600110310195234),(230,136903761772630),(231,14020966784803711713345),(232,827030392408698227366784393233),(233,7181082671),(235,7084346956007787855919),(236,226503757889592),(237,10133692430),(238,1810632),(239,16644292725),(241,61057284817148273964965934),(242,91268995694638),(243,1360184397399375886),(244,127005875298350),(246,94019452526638),(248,911181902666588675438723858479),(249,95119232557102),(250,1035920284480225327),(251,1040432129304018990),(252,75264155630656302175559726),(254,12618036865563303231567),(255,64685206127272410330783790),(256,8486326515111373619247),(257,1080969475833340048),(259,8486326530504804843567),(260,136351656960057),(261,657603620183785518),(262,9150409306712719835270),(264,8486326515111373692975),(267,3506368),(268,113813010653230),(269,8707800057076181770287),(271,828762940776898586),(273,864778550032515136),(274,1116998271173886016),(275,96768164454446),(277,126456722907200),(279,7870322672226120318008302663680034),(280,10588791429714879569951),(284,5756032705081003728924),(285,6752224486341106286638),(286,1040432130646196270),(287,131950657454192),(288,1044962122311065646),(289,6789226074625088413742),(292,8486331036855090610223),(294,113809185431598),(295,8486331036855224827951),(296,428),(298,7083842484671680339982),(299,132503030603822),(300,716157013214715950),(301,824246153117777966),(302,1121528813870244013),(303,130303940411438),(304,3367551376800496292246586264113355109792301090),(305,136905372541104),(306,136901479964718),(307,9187564043226314096687),(308,1085481871218098222),(309,3288653839),(310,8855473096552094556231),(312,1085462628623540270),(314,1040432131183132718),(315,1396163716931960863),(316,91280983579209279060885518),(317,1080943079768686639),(318,1040455770548789294),(319,70427603770432002836250670),(320,91269868142638),(321,508965038720557111),(322,8523310093394624233518),(326,122105197422654854925770786),(330,886437612163876186140134916160),(333,136353267228750),(338,62266173711751757956251694),(339,1035946125621125267),(340,8523224524999825080366),(341,118209782013998),(343,59380809392170),(348,21475369016),(349,1121514518809354390),(350,1612416770911297606),(351,1121528812259319953),(354,9187523502031762809013),(355,9187564043226314358990),(356,1441218405574352921),(357,1040432122323787802),(359,32988167659549),(361,1612345298024603689),(372,9150296712868308394014),(374,1540314091594899526),(375,7084234319280879165463),(376,747785607533317614725862613039),(379,9150670557827942711495),(380,1441218405574606903),(381,968374535332282392),(382,7859263338288086687922),(384,202317723639856),(385,100059920662582),(387,864770300876505137),(392,702645112874147868),(393,9150666051479267631150),(411,2434136759790973803798492227059736),(412,1693419986183716889),(415,132506722214096),(416,136904768725208),(420,1288072926217814033),(422,1360184397399408654),(423,8855301943827363070111),(429,1035933479626244160),(432,136904768585912),(434,105563585781816),(439,8486367023863687544874),(442,120960776306895),(444,1040455772025577518),(445,86446682568577084531343462),(450,21442557231111),(451,12886450332),(459,100949475365900790123454481),(468,8117477220173386825878),(470,11806956639300933394492),(472,1693419988130267224),(475,247614305056154502556540813318),(479,86444911419933926860701727),(482,1612415116274950179),(483,12322933991431280402446),(486,136904701567183),(489,136904768413849),(490,1504246261309063238),(491,12415672380),(493,12215099446),(494,8855301926782650859567),(497,8855301933380122673182),(498,2080555022),(502,113813010768017),(505,175926223011888),(508,1035933472109625382),(509,8560329705974331482318),(512,16711819465),(514,4362469405),(515,1080969474155085880),(516,69521130699039289364709390),(520,1486230763086635018),(521,108203325476540737525571663),(530,8120893496),(532,927847086824210493),(536,927847086824210488),(540,108207347222574408523055151),(541,1121528813870055577),(542,544983387359035417),(543,4362567736),(546,1121528813870317779),(549,4464634545524142047297),(550,432),(551,420),(552,416),(554,424),(565,208914994790460),(568,2080587798),(569,12322888955985366491143),(570,35737282256913),(571,58827899002906),(576,3547423),(581,532528),(582,132505044336782),(585,4362485802),(589,1522263958689046546),(591,62129588469840),(595,58830784872486),(604,1072128616654514500039738646542),(605,708163969235181989925675720735),(607,100616455315591),(609,8120926268),(610,4026941466),(613,508965587066945553),(616,132506990542897),(618,58827899027503),(620,7583834159),(621,4362567728),(639,4362534941),(642,58830784905258),(648,126456051818550),(649,11142315362309238030383),(653,26391433527334),(655,4026875930),(659,21476352065),(671,1080982672120594589),(674,2398328957001978265617),(675,43432789852177),(684,227),(685,1884387),(686,136355079839911),(707,4026982426),(715,62126769537071),(717,127008761110697),(719,508963937799495697),(729,35737886384145),(730,1080992019110232232),(732,9150666051479267508390),(737,1288077324264382489),(745,277331515939561726010775109666),(747,96723215973965195295293487),(753,463919145969901590),(755,48384350666774),(757,7785300018),(759,12886179901),(771,58827227914266),(778,532536),(783,96768432914478),(791,100617394896953),(795,1040432123062132782),(820,15089887040847405711394),(822,62126769504303),(824,3514655),(825,3547451),(837,3383583),(844,1288112511857713169),(849,3186983),(851,1085497266461343889),(853,7084297404314104045593),(860,2271877479334687806636249575604240),(861,96768164479022),(868,3547447),(870,11585420055184255893551),(871,63779258589244),(875,972895731307700371),(882,3547457),(885,3318099),(892,1035908187906162790),(893,1080944184179867760),(898,936862535235395729),(900,3481935),(901,3514703),(906,8855486620552029077654),(907,157232243384334),(909,136904768684244),(912,11142914363599129722894),(913,3514711),(919,80273610948714),(920,1288077325875011610),(925,3481959),(936,8120926237),(942,7583834129),(950,11142342353119804121105),(1127,7932924202246808387719),(1130,3449209),(1147,100615380738099),(1156,172626681258013),(1162,1360145914559586318),(1163,86445796872658867559522382),(1165,113812742217870),(1166,968374535870169230),(1168,132506722082992),(1170,3449191),(1173,175926222905361),(1177,559606930624056423382736355374),(1188,864771402066083904),(1191,1040449725382910154),(1192,3481903),(1212,3547439),(1215,13577312602188029632529),(1218,3416445),(1228,136903627784342),(1230,824241204979908742),(1255,1035913683047817277),(1260,86868331618334),(1266,1035914786183626779),(1270,3481969),(1281,3449203),(1292,175926222979101),(1295,1630365194696540234),(1298,1121528813870252208),(1305,1360145914492403726),(1308,7600878300365559554063),(1309,8486466158039661658246),(1324,10551929466763308425241),(1325,170428060852246),(1331,1116976274834137143),(1348,3481963),(1354,3416427),(1355,100059182391339),(1369,1080969473349263407),(1375,8486470663288824971398),(1412,136903963369680),(1419,116010826260627),(1422,1121523315976364201),(1431,1121528813870399686),(1433,7302553858654636807934968194465862),(1435,11437373169657520209951),(1440,1288072926217846801),(1445,116010759012502),(1465,7600923328665922953231),(1483,100616455241874),(1487,127008761258150),(1492,127005875232903),(1494,9187564032779745624237),(1497,8560329705974532849870),(1502,21475369008),(1512,114363102224523),(1514,1288077325875011598),(1523,108207753123015370616922210),(1544,117269494144196338226946082),(1562,12212194965348715659298),(1583,170428060852262),(1584,1121528813870317752),(1586,1630427866859126826),(1589,1040455773166624934),(1611,132506722099376),(1614,828762947891486858),(1616,1121528813870399654),(1627,927828394320977935),(1630,12322888959833724805134),(1633,927828395126538267),(1634,1080950782457413659),(1637,7600923336362504347663),(1646,8523413693231168536710),(1653,968374535870177414),(1677,1630362445917470767),(1685,91819892498566),(1696,1085482419764977679),(1699,1612347497450889254),(1700,136905372336297),(1708,91279507839656994017574926),(1712,13208337187767973437478),(1728,13208796555480794775590),(1735,6789226076824111595666),(1745,824246153319178382),(1748,131955220652110),(1752,132505648357579),(1761,8486466157489234174016),(1794,1085495067438088337),(1801,1630365194696540207),(1813,101167352037523),(1822,136905573728409),(1832,136347495292971),(1836,126458200187085),(1870,8855121769051915493463),(1902,1085497259615461425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2394391 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4f202ac36d02e5 0x1545ea8277002e 0x6c428b818b02f6 0xbfc0b080e90386) (w 0x1b2424080690db6 0x182c3048495089a 0x12c01f802d0c0a 0x2ee16a844f1406)) (q (w 0x2ec4058057111d 0xfc016860503be 0x113c50180210096 0x58a016c01105aa) (w 0x132c206849f0542 0x287c309861108de 0x8ac1ad87a502d6 0x21bc439886710e2))) (q (q (w 0x12e2288a95102e 0x122a02bc75d0f5d 0x12c0cd80b30216 0x17c008802d033e) (w 0xbfc2278a0305aa 0x66c3e840bb8042 0x67c02580bb0166 0xb5402f8011005a)) (q (w 0x113c50182ff0042 0xb6283818a8023 0x1b6c17c808b0b0d 0xb54226867300d2) (w 0x22e00a814c8097 0x126410981ef0251 0x182430984a70aee 0xd6c6e1816b0126)))) (q (q (q (w 0x21bc43388710456 0x2a5449282ff102e 0x280c16a805f08a2 0x177c68d40b3889e) (w 0x21c411584390a26 0x2ee17f886f10e6 0x7ac289838f18bd 0x2ea063c2d509aa)) (q (w 0x249422689790042 0x442288a95089e 0x37e26c88b48177 0x112074c0bb0022) (w 0x2ec074810b85aa 0x5c07740118022 0x2f54398801782ae 0x1fc205dc277020a))) (q (q (w 0x299c067836b0322 0xbfc010807b0096 0x1ee2b881a10646 0x5ec1e680cd10cd) (w 0x5448480bb0fbe 0xbfc01088730ff6 0x1b2424080110ae2 0x944385844d0ce6)) (q (w 0x5c23840cf85aa 0x1b2416a830907ca 0x3144054017889a 0x12544cc80e7002e) (w 0x21471e860b0bd6 0x684190831b05aa 0x1540d887b8802f 0xc8400b817b0176))))) (q (q (q (q (w 0x33c0d0803f00f6 0x442b882ff0042 0x1b2424080690db6 0x5a42f74017889a) (w 0x8443a80ad087a 0x2ecc1a08552810b 0x11bc24f858d07f6 0x59c0cf88670f4a)) (q (w 0x2c438817b010a 0x156417f802110e6 0xb5400b81770022 0x182c71e87968017) (w 0x8fa042c6cf0546 0x9f430f80850122 0x122c2498287045a 0xc6c190819f06da))) (q (q (w 0x2c0d0803f00f6 0x15c42ac801705aa 0x6a43fd400b8022 0x8440b886b10e2) (w 0x6bc45a40118016 0xfe0de8122802f 0x56c02f84d9002d 0x25e4008803f05aa)) (q (w 0x2c2278a03089a 0x840cb86cc8023 0x44005844d0ce6 0xa0c45a401185aa) (w 0x113c50182d500be 0x2c16a8011008a 0x65c0a887de8017 0x1b24435881718be)))) (q (q (q (w 0xe3c0524011889a 0x41c07f802f01c6 0x1f3c117812702f6 0x7ac0638309105e) (w 0x19cc364897905fe 0x280c16a805f089a 0x5e190831b089e 0xbe43a860d02d9)) (q (w 0x102022c36d0095 0x106226848100ce 0x3c40bd82bb0f85 0xbfc52d8b3701ce) (w 0x55424d404b85aa 0x72c07886eb08e2 0x12c169833701d6 0x184c0b58609092a))) (q (q (w 0x21bc11587fb0c22 0x120440b887102da 0x2a54492844d0d92 0xb5402f861d08a2) (w 0x8a025c44f1406 0x124c143822d1a92 0x18ec68d405f8916 0x21c40b6822b09aa)) (q (w 0x19e16a8451152a 0x5e45780170359 0x182c01680b302f5 0x12a016c2ff06b6) (w 0xbc24a802d023e 0x8411582d50c12 0x22a016c44f1406 0x2c17f805f0042)))))) (q (q (q (q (q (w 0x113c50182d5005a 0x17c0bb8044805f 0x2c17f82d5005e 0x5c02d402d805a) (w 0xbfc01080670216 0xb422680690db6 0xb60218bac802f 0x5c3fd80b710e9)) (q (w 0x5c03d8021002a 0x20c0d386cc805f 0x1fec17f801105aa 0x11343398021002a) (w 0x8403486db00b6 0x112008c02f05fe 0x460088021002a 0x10ec63080b50399))) (q (q (w 0x78462f83090636 0xbfc2ac82d51942 0x113436480170022 0x99a017c00b0042) (w 0x42401740438ab2 0x2e00880170016 0x122a008c2d30135 0x6ec1054017860e)) (q (w 0xbe04e80090476 0x7cc5e880bd00b9 0x11611e81e50d76 0xb84055404b83d2) (w 0x131421f8247053e 0x53c1b580b909b6 0x16fc2ef857680b7 0x93448d840b077a)))) (q (q (q (w 0x2a5415187a30432 0x113c2288405124a 0xf6c3ee885d0aae 0x84428886110be) (w 0x240f2405d8016 0xba40d387d480bf 0x9341f180dd06d6 0x24946a381e100be)) (q (w 0x201c405844f0b1e 0x5440687fb1012 0x128c4cc405f8042 0xc3406c40678236) (w 0x4fc1b084c10616 0x154c1ba84010b6a 0x71429485230a42 0x82c0338a3b1cb2))) (q (q (w 0x994057800903ca 0x25243ae800e80f7 0x21604a824d0042 0xc41f2834705dd) (w 0x84438886f0ff6 0xc2045c44f124a 0x22c02b80170a4e 0x113c05886e5124a)) (q (w 0x19c01e8e59089a 0x93404a823f010a 0x8402f807b00ca 0x2bc017805d015e) (w 0xa7c04d403180ba 0x84428806100bb 0x53c00588591026 0x1f741b588610ff2))))) (q (q (q (q (w 0x217c010885107b6 0x824181405f8016 0x17c005802110a2 0x1e8c242827e80c3) (w 0xc6c14382a30c66 0x2184076830309b6 0x21441ed87dd06d6 0x2c02f809d0042)) (q (w 0x1564189405f80c2 0x1ee018805f00cf 0xd1c3158029036d 0x93404a84590552) (w 0x156402583790482 0x7c02f80af0042 0x11200fc03100f6 0x17c0f4801f013a))) (q (q (w 0xb4461a401f8062 0x17141ae85cb0822 0x8a014c16b055e 0xa1c6a48029045a) (w 0x2a545de836d042a 0x10436d86150ce6 0x1444034844d08a2 0x217c42c881310a2)) (q (w 0x8400a800b10ba 0x7c220808f0f46 0x28643ee40238016 0x8442883db0412) (w 0x1a436d80230ff2 0x78408c40298016 0x2418d81e50c66 0x214407680290c2a)))) (q (q (q (w 0x27442e885f0042 0x8e00580230ff2 0x1fe404e8db10919 0x7c0768019002a) (w 0x8c005802110a2 0x44c36b80328047 0x171c17b4029826a 0x1234231840b0b7e)) (q (w 0x14b406440318906 0x1fec241836d0986 0x7c0108015101a 0x10638b87b68067) (w 0x11600f81bf0065 0x11401180af005d 0x89c2f881fe805f 0x79404e8032808b))) (q (q (w 0x9046358b9f008a 0xbc0f4801f0ab2 0x156465040338046 0xbc0f4801f0066) (w 0x1364430401f8046 0x7c010800b10a2 0xbe0ad87fa8047 0xce00f8021002a)) (q (w 0xfb422f846703e1 0x141414a840b077a 0x21bc43a822b046a 0x1d5c010887310e2) (w 0x7c227892500d2 0x4cc2028310808b 0x65c0cd819f1566 0xcc00f80450042))))))) (q (q (q (q (q (q (w 0x10140cb87f08097 0x11402588b90526 0x492022c033003e 0x245406f404b8042) (w 0x234559826f0096 0xcc010804500ca 0xce00f844d12f2 0x81c0a482cd0c0d)) (q (w 0x23401c4045831e 0x6ac3cd403980ca 0x1fec0d382e90b66 0x1e6a02fc021002a) (w 0x1ee403dc2910362 0x1f541b582c907e6 0x1fec406801f00be 0x8400a80690db6))) (q (q (w 0x1e8c04185b280bf 0x8442881930322 0x6643e040858016 0x1f741b582c90bae) (w 0x218c0108851010a 0x7c03486db0016 0x8ac018408580be 0xc64388451152a)) (q (w 0x23448a812f0435 0x21c4025803100ca 0x21bc226848312f2 0x17c019801f0042) (w 0xce06180328063 0xcbc16485b30f31 0x9ba045c0690db6 0x23e72887b50522)))) (q (q (q (w 0x65c045819b1ab1 0xcc032808d011e 0xc402f844d12f2 0xd9c1304031803e) (w 0x11342cb866d12f2 0x102c63240338526 0x8d41ec894f05e2 0x19404687208117)) (q (w 0x7846958da312f2 0x7c2dc81b5089a 0x17c2ac859b1752 0x1092046c0090062) (w 0x234042409591ee 0x45c27c8094811b 0x66c10687c30d9a 0x17c0188ba90012))) (q (q (w 0xf40cb801f0042 0x25e43398a950116 0x84438844d08a2 0xc402f8483003e) (w 0x120c0dc80c88117 0x214046808b0062 0x242ae8c9c810b 0x2864143831b192e)) (q (w 0x1b6c0cb87f1080a 0x194047408b80d2 0x120c04584630e0a 0x113401989791172) (w 0x22ac43a88371ca2 0x2c010808510c6 0x17c0188571003e 0x122c14386a68063))))) (q (q (q (q (w 0xabc2e380490f46 0x214442e88591026 0x217c00f8a970042 0xc400f80430016) (w 0xce00587f90046 0x8fa02fc1ab0bdd 0xcc00980858012 0xb3c3ef408b8062)) (q (w 0x1db43d281ab0bde 0x11344bc80210096 0xa4c5de408d803e 0x22c03486db011a) (w 0x84017408b803e 0x38aa017c08b003e 0x1ec418d82bf03ea 0x20bc39780490572))) (q (q (w 0x4c01088711146 0x1b6c004802f0066 0x126018801f00d2 0x11e404f80291475) (w 0xd32014c013090e 0xa45f385f700ca 0x2524157840b0b8e 0x4c437822b06de)) (q (w 0x249422689790012 0x24ac007408b889e 0x141449587ae801f 0x121c00780290816) (w 0x1a9a014c2350026 0x122c15782870b8e 0x1a436d86f9001e 0xa1c12a400f846a)))) (q (q (q (w 0x2f9c2e380650bee 0x113c4928557055e 0xe140ba408d846a 0x32c608847700ee) (w 0x74c245836d051a 0x2fc046882b113e 0x8d40458029001e 0x8403486db0092)) (q (w 0xc401780330026 0x1e92007c009003e 0x146c03882871c0a 0x84438804b1466) (w 0x4242268979003e 0x168c2ac8ca103c2 0x3e017800f0062 0x2401484d10915))) (q (q (w 0xabc2e380690db6 0x1fec018802f0066 0x202411a88070042 0x1fea014c00f003e) (w 0x8400780290212 0x68a007c02f0062 0x2522014c01f0016 0xe402281170012)) (q (w 0x4c007802110e2 0xc400f844d12f2 0x45c00483dc805f 0x25e406f8039008a) (w 0x3c010844d005e 0xc40148013003e 0x240df80308013 0x1b3c2ff8e128013)))))) (q (q (q (q (q (w 0x2a5443885ef0d9a 0x65c22684510ce6 0x3c00f802110e6 0x17bc2cb80848053) (w 0x8c0098029032e 0xc4007801f0042 0x2c740cf81d68027 0x7c01085590086)) (q (w 0x120c512825d001e 0x2600980310012 0xc0e4809703c9 0xa9c67581108007) (w 0x2afc5a5800f8242 0x4e09082ab0012 0x4845cb81e9001d 0x71a007c0090556))) (q (q (w 0x7dc13a80970122 0x7841538b96803f 0x20242098053007a 0x201c406858f0ffe) (w 0x1cec01080151016 0x8e004806108aa 0xf417d832f0111 0x1fec40688090826)) (q (w 0x1a43b7880b0ffe 0x1cec0108015100e 0x8c004806108aa 0x1cec20988708047) (w 0x219c437887508aa 0xa601e80090042 0x112a017c4050fe1 0x163c209829b1b52)))) (q (q (q (w 0x1ed2018c4550e76 0x15c00b80310eba 0xf400480210052 0x67c03080230026) (w 0x25c37d40298046 0xc600282270d76 0x80c069831b1b1d 0x21cc0cf8031050e)) (q (w 0x178a019c0050042 0xcc073810f1d3a 0x9b445a84a703c2 0x8c0308013007a) (w 0x22e44588009111e 0x155c00840238052 0x53c50c836b0e76 0x1f7422a86db00b6))) (q (q (w 0x1fe41ed885d00d2 0x84428881310b2 0x127438d40118016 0xa628389990e2a) (w 0x1fec43380cd0181 0x115438480090042 0x1ffa01cc44d0902 0x1fb2000c0090002)) (q (w 0x10e451880900b6 0x2c24022c52d039d 0x10c2ab815d091e 0x113437285070356) (w 0x113c50180690efe 0x20241a487b08093 0x574200855280a7 0x15e2278a030a0e))))) (q (q (q (q (w 0x15c29c807900a9 0x402480530aae 0x113437284810072 0x99401480e70042) (w 0x601180090022 0x151c4f281ab0f5d 0x24445880708e2 0x99401480e70002)) (q (w 0x1f7a000c0230022 0x6c43e185c30356 0x843fd886700da 0x6c448b40298012) (w 0xc6c1b240398012 0x18ca024c021062e 0x39c2f184ef0a4e 0x15dc0f0858d0092))) (q (q (w 0x155c01c83c3094e 0x115439d81ab0086 0x4422684810dca 0x10e3ae87a68073) (w 0x129c0f08527062d 0x10c1e183970f62 0x1b9422a87090012 0x8402a4053889a)) (q (w 0x1c6a030c44d0dca 0x39c2f184ef0a7e 0x155c2bb858d00a6 0x1cec38483970f62) (w 0x2402183c308aa 0x124073807880a7 0x1ec425381e100a6 0x18402183c3072e)))) (q (q (q (w 0x1c2401e80290072 0x4226848108aa 0x4601180090022 0xa60d581b106f5) (w 0x25fc1e383f100c5 0x1ebc151807308de 0x21bc415888b0052 0x18740108011100e)) (q (w 0x120422a870913da 0x240118001089a 0x1f403981388003 0x8443982ab028e) (w 0x2a24458888f1016 0x2184053800908aa 0x1eca008c0010016 0x7840d58b970d32))) (q (q (w 0x9b407e84a702ca 0x8445a8011007a 0x22c444780051016 0x1134240800b10c2) (w 0x2400082510e46 0x1b6c3bf80448003 0x2144288806900ae 0x2c01085070026)) (q (w 0x4600080230012 0xf0c50c85110075 0xf6c07688550fba 0x24005802110a2) (w 0x113437284550e76 0x63c1db80268073 0x11cc1ea8065081a 0x67c3d2846f006e)))))))) (q (q (q (q (q (q (q (w 0x15dc25f85910446 0xfe411581e10126 0x21ac4338dc310e2 0xf40048021102e) (w 0x1154544873b0e12 0xde0048042804f 0x1e642c885df0329 0xa6415185770f56)) (q (w 0x5c26d8557053e 0xf141e181970bde 0xe4013819f006e 0x1cec01e80010042) (w 0x1a43bf84551512 0x136a008c0230022 0x1ebc0cb82a3139e 0x84008886f033e))) (q (q (w 0x65c20340118002 0x179c27786330636 0x7842c6803301ce 0x22d405384a70aee) (w 0x115401e873b04da 0x218400288b1001e 0x8401180010022 0x219a000c0090016)) (q (w 0x32dc43587fb033a 0x11544a8816f037a 0x4600480210002 0x32dc008825500a9) (w 0x401081ab1566 0x4600480690db6 0x1fec66587170fbd 0x1f5200bc0090042)))) (q (q (q (w 0xc04214836b01f6 0x5c01f82930b2e 0x25443388011010e 0x8422a825113da) (w 0xf1a008c0010012 0x2dcc2cf82790aea 0x219c437819f0f4a 0x8e004802110e6)) (q (w 0x8c0cf81b304f5 0x8422a89510e12 0x1fe2000c0110002 0x8400a800b00ce) (w 0x67c06b40118002 0x21841ed87dd06d6 0x8e005802110a2 0x4401180670001))) (q (q (w 0xdac02e84048023 0x1fe43ee805b029e 0x204c42c886107b6 0x8e005802110a2) (w 0x34a013c02100bd 0xa9414382030c5e 0x7a400480210142 0xce0008023004a)) (q (w 0x1a436d83ad004e 0x9e0008023004a 0xb2c66281ab0065 0x9c40580230002) (w 0x9e0cf87a28047 0x1f741b584db0546 0x84428886107b6 0x6ca019c0230016))))) (q (q (q (q (w 0x1a436d83ad0042 0x40198023004a 0xa140f1834e806f 0x1bec0fc80910502) (w 0xc400f811d0242 0xcc0f48037000a 0x2401080110046 0x2dcc0c140058002)) (q (w 0x460cf8ab30f4a 0x844398ab30915 0x6ac0ce401f833e 0x1fec4338ccb002e) (w 0x85c338881710d6 0x136400480050042 0x440004017800a 0x25444f682170e16))) (q (q (w 0x219c00b800508aa 0x165a000c0210012 0x8400b80010366 0x6ac25c4001800a) (w 0x84405817d010e 0x400f8009089a 0x1fc0204001800a 0x1564120400594b2)) (q (w 0x69c17482b88023 0x543fd80690db6 0x5fc07040178042 0x11ac298852f0ba6) (w 0x201c2ee81df0ea2 0x115439d80a9130a 0xa5c334844f11aa 0x417481b10f36)))) (q (q (q (w 0x200c3f9832909b6 0x1fec1b5843f065a 0x7e0108015101a 0x8e21f863709b5) (w 0x1f5400f87fb06d6 0x8400a87f9002e 0x1ec26d401f8016 0x8400a87fb06d6)) (q (w 0xc601080150faa 0x7c01882e9087d 0x1fec00b87d506d6 0x87a00ac021002a) (w 0x1f7c1a3814f0bde 0x69c005802110a2 0xb845a086b8802f 0x13142408247042a))) (q (q (w 0x113405c843f09b6 0x21543ee814f06d6 0x24005881310b2 0xc5a00fc0010bba) (w 0xc60f0826b03b6 0x87c6618d6113c9 0x115426d873b0062 0x16342f7803d0012)) (q (w 0x7c1a383d3025a 0x5400b81a70042 0x846658178802f 0x6c43d3401f8012) (w 0x6c411c40318012 0xa44018807f0e2e 0x17bc22684db0902 0x8400b81a7003e)))))) (q (q (q (q (q (w 0x7442338b08802f 0x219c0d587a50a72 0x1154384844d0902 0x5428380210012) (w 0x12441318046803f 0x53c5a087a504ae 0x219c000801f0fbe 0x84004844d0902)) (q (w 0xd240c3401f802a 0x7c01e80f30b86 0x1f0c433844d0902 0x7e0108009002e) (w 0xc602385ad0681 0xce28380011612 0x24019804d0131 0xce00a85070002))) (q (q (w 0xde00583db077d 0x400481451115 0x1ac3d84039807a 0x1b6c3cb87af0f56) (w 0xee226848100d2 0x1d1c2ab846d1665 0x1f243e78cbd0786 0x55c07987cd01a2)) (q (w 0xec0398b410692 0x113424080010bba 0x1c2401080a9152a 0xf422a873b078a) (w 0xf0c15e82688077 0x95c01484910bf2 0xe422a873b0076 0xf42268481006e)))) (q (q (q (w 0x5c00a861d0002 0x4aa00fc033003e 0x424e80990062 0x39c014c9990a0e) (w 0x2400f8015022a 0x2401084ba8063 0x245c0868102806f 0xdc03486db0012)) (q (w 0xe601082170ce2 0x296412a81ab00dd 0x85c338807f000a 0x85c33880370072) (w 0x7c00b80058042 0x17d200bc031007a 0x15dc0f0858d04be 0xa1c40489d9094e))) (q (q (w 0x1cec01087fb0916 0x35200fc00108aa 0x74c26a84a70126 0x122c144880913b2) (w 0x2a543fd880306da 0x4c400f80210152 0xf440380090ffe 0xd8200bc0170066)) (q (w 0x94428401f9242 0x2142012c00b0042 0x84004800b01ca 0x2c00c4031802e) (w 0x168c00880250002 0xc6c0ec40118002 0xdac38b8c610d16 0xf6c51c87dd01da))))) (q (q (q (q (w 0x24005802110a2 0xf200cc0110002 0x8c43d34005800a 0x39c1de8545030a) (w 0x350418d899909ca 0x318422284670922 0x2406d85071612 0x400a80170022)) (q (w 0x641e980050062 0x5c00a85a30022 0x42400040058002 0x843fd8015002e) (w 0x11d43f64005800a 0x11d43f140158f62 0x23dc1ae40178f4e 0x13c3cc836b1432))) (q (q (w 0x1b6c00a8235002e 0x1134339897900d2 0x20c27f40158012 0x67c00240178fba) (w 0x21441ed80168033 0x1200bc00b0042 0x54c0a04031832e 0xcac2ca8137076e)) (q (w 0x10941d8846b0a62 0x125c2f7860d0ea2 0x13e42f181fd01ee 0x94009886f007a) (w 0x24433886b102e 0x1dbc002819b0f86 0x944391844d0ce6 0x1a43bf80310fbe)))) (q (q (q (w 0x2e5a012c02110ea 0x4841008211119e 0x7ec12281d68067 0x8042c681370bf6) (w 0xec4233832b0d56 0x13e465e833901ce 0xcc01e8dc30056 0x205c000886f0146)) (q (w 0x1c24034876f0f86 0x24433807508aa 0x8443a860d0f4a 0x337409083188057) (w 0x1b3413982cd03c2 0xac5d485590096 0x14c4297846b0b8e 0x1d411285ef0c1a))) (q (q (w 0x19cc01887df004a 0x1a4226877f12f2 0x8443388750f4a 0x66c00b80190012) (w 0x6c2e94025800a 0x1d44351846b0a62 0xf409d82970c1a 0x1f343dd87c50f2e)) (q (w 0xcbc18880130f92 0x136c0118329065a 0x1dfc39d85ef087e 0x8403484550db6) (w 0x642ee80090016 0x66c00b8197004a 0x1ba00dc0050002 0x17bc21f84db065e))))))) (q (q (q (q (q (w 0xc401280190042 0x6e002819b0036 0x2ccc135846d1979 0x1d1c45b8557094e) (w 0x22cc334803d0786 0xa7414b83270026 0x10fc01187090e76 0x22ac2ee8455080a)) (q (w 0x1ed40048891106e 0x1fc41b587d30032 0x40cd8017032e 0x4e00d8025000a) (w 0x4c0188291005d 0x64012801b0f6a 0x741e081808027 0x180c2bb85c5039e))) (q (q (w 0x54c288885f0af2 0x1634040822d0a3e 0x280c31886330c16 0x1b6c3bf873b1512) (w 0x115422782870636 0x217426d843f00d2 0x3b43ee801106d6 0x2144409885910aa)) (q (w 0x5e004800b0042 0xc695815f172d 0x140098031002e 0x3404c802c8033) (w 0x3c28380f90dae 0xc400b82650002 0x3602006c013000a 0x90c00f81e10b1a)))) (q (q (q (w 0x10c426d831b050e 0x84433888b0852 0x1401880170012 0x4c22a873b0002) (w 0x163419f83a8801f 0xfe42bb846703c2 0x370c1158cbd0816 0x2c01089330812)) (q (w 0x156c00085dd0012 0x115439d8709007a 0x107421981708037 0x52c58b81dd0a56) (w 0xa1c18d81ed04c6 0x6c26d843f0092 0x9640c7899d00ca 0x99430e80090032))) (q (q (w 0xe1c007800d0006 0x4c00b80010bde 0xe0108031000a 0x370c11580350bc5) (w 0x2400580211266 0x156c000861d0bba 0x6622a873b007a 0x17dc29582fd0131)) (q (w 0xc3c0ee805100b2 0xa1c12182630c3e 0x1c19e801909b6 0x96c0c4818d04e2) (w 0xe1c2f7800301ce 0x99400080090042 0x4c0028031002e 0x4c008800f001a))))) (q (q (q (w 0x136c14880268007 0x8442887dd06d6 0xc01880050016 0x924179824e800f) (w 0x3600080f50c62 0x4c00281210051 0x171c76e400f800e 0xabc2bb8cbd04de)) (q (w 0x8ac4388b731b86 0x84433886f0096 0x1c2422689790002 0xf400484550e76) (w 0x5427782ec8023 0x1ebc3d3800d0786 0x136c21f82910636 0x3c01e80110bde))) (q (q (w 0x1c0188021033e 0x4c1288723000a 0x3182003c0090006 0x3b43ee836b07ae) (w 0x4005802110a2 0x40403281e68017 0xb140908979123a 0xb1c22681e11a56)) (q (w 0x242ac8ca1165e 0x4c5d485a30006 0x2c0008005000e 0x98031000e) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h55 h57 h59 h61 h62 h80 h95 h97 h109 h111 h112 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u48 := (R u112 Z2435 112)
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have good : Claims4 f s2394391 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3970,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z961,(R u98 Z1836 98),(R u57 Z2932 57)⟩,⟨⟨Z323,Z4095,Z323,Z323⟩,(R (R Z1179 u95 95) u119 119),Z2044,Z3399⟩,⟨Z529,Z1344,(R u112 Z2250 112),Z3670⟩,⟨(R (R Z747 u16 16) u31 31),(R u62 Z1520 62),Z2636,Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3995,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),(R u34 Z1906 34),Z3091⟩,⟨⟨Z348,Z4142,Z348,Z348⟩,Z1201,(R u109 Z2097 109),Z3496⟩,⟨Z557,Z1400,(R u125 (R u109 Z2310 109) 125),Z3721⟩,⟨(R u112 (R u80 Z813 80) 112),(R (R Z1654 u95 95) u128 128),Z2673,Z3900⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4022,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1074 u93 93) u117 117),Z1958,(R u62 (R Z3199 u61 61) 62)⟩,⟨(R u1 Z411 1),Z1228,(R u98 Z2163 98),Z3574⟩,⟨(R u80 Z597 80),Z1426,(R u112 Z2370 112),Z3793⟩,⟨(R u18 (R u1 Z840 1) 18),Z1752,(R (R Z2722 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4046,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1120 82),(R (R Z2008 u111 111) u119 119),Z3323⟩,⟨Z486,(R u18 Z1290 18),Z2205,Z3617⟩,⟨(R u109 Z659 109),(R (R (R u29 Z1471 29) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨Z917,(R Z1793 u97 97),Z2875,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3976 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,Z966,Z1850,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z333,Z4107,Z333,Z333⟩,Z1184,(R u112 Z2051 112),Z3452⟩,⟨Z536,(R (R Z1367 u31 31) u59 59),(R u112 Z2256 112),Z3684⟩,⟨(R u80 Z751 80),(R (R Z1550 u93 93) u126 126),(R (R Z2645 u119 119) u123 123),Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4004,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),(R u34 Z1918 34),(R Z3096 u59 59)⟩,⟨⟨Z366,Z4146,Z366,Z366⟩,Z1211,(R u34 Z2122 34),Z3524⟩,⟨Z561,Z1407,(R u125 (R u109 Z2322 109) 125),Z3745⟩,⟨(R u80 Z817 80),(R u34 (R u1 Z1669 1) 34),Z2681,Z3907⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4028,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1081 18),Z1969,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u1 Z424 1),Z1233,Z2175,Z3579⟩,⟨Z618,Z1433,(R (R Z2404 u45 45) u48 48),Z3801⟩,⟨(R u82 (R u65 Z866 65) 82),Z1766,(R u62 Z2755 62),Z3932⟩⟩,⟨⟨⟨Z304,Z4068,Z304,Z304⟩,Z1132,Z2014,Z3328⟩,⟨Z513,(R u18 Z1305 18),(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨Z681,(R u29 Z1502 29),(R u98 (R u82 Z2577 82) 98),Z3839⟩,⟨Z934,(R Z1798 u97 97),(R Z2883 u55 55),Z3954⟩⟩⟩,⟨⟨⟨⟨Z88,Z3982,Z88,Z88⟩,(R u18 Z972 18),(R Z1874 u45 45),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z340,Z4112,Z340,Z340⟩,Z1190,(R u112 Z2057 112),Z3464⟩,⟨Z545,(R Z1388 u95 95),(R u112 Z2262 112),Z3690⟩,⟨(R u80 Z804 80),Z1624,Z2653,Z3884⟩⟩,⟨⟨⟨Z158,(R Z4008 u117 117),Z158,Z158⟩,Z1027,(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u80 Z381 80),Z4154,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1215,(R u98 Z2145 98),Z3540⟩,⟨Z573,Z1414,(R u62 Z2349 62),Z3763⟩,⟨(R u112 (R u80 Z821 80) 112),(R u98 Z1736 98),Z2692,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4035,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),(R Z1983 u55 55),(R u63 Z3269 63)⟩,⟨(R u65 Z447 65),(R u57 (R u29 Z1242 29) 57),Z2183,Z3593⟩,⟨(R u29 Z624 29),Z1444,(R u112 (R u80 Z2479 80) 112),Z3809⟩,⟨(R u82 Z903 82),Z1778,(R u62 Z2768 62),Z3936⟩⟩,⟨⟨⟨Z308,(R Z4074 u117 117),Z308,Z308⟩,(R (R Z1154 u31 31) u55 55),Z2027,Z3337⟩,⟨Z518,(R u82 Z1319 82),Z2226,Z3639⟩,⟨(R Z695 u16 16),(R u62 (R u29 Z1507 29) 62),Z2594,Z3859⟩,⟨Z938,(R u34 Z1802 34),Z2904,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3988,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),(R u109 Z1887 109),Z3007⟩,⟨⟨Z344,(R Z4119 u117 117),Z344,Z344⟩,Z1197,(R u57 Z2080 57),Z3489⟩,⟨Z551,(R (R Z1393 u95 95) u123 123),Z2273,Z3706⟩,⟨(R u80 Z808 80),(R (R Z1631 u16 16) u31 31),Z2664,Z3896⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4014,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u29 Z1043 29),(R u98 Z1944 98),(R u62 Z3193 62)⟩,⟨⟨(R u80 Z393 80),Z4163,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1222,(R u98 Z2154 98),Z3546⟩,⟨(R Z587 u16 16),Z1421,(R u112 (R u109 Z2359 109) 112),Z3787⟩,⟨Z830,(R u98 Z1742 98),Z2699,Z3919⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4042,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),Z1991,Z3318⟩,⟨Z455,Z1264,(R Z2195 u59 59),Z3613⟩,⟨(R u109 Z648 109),(R u29 Z1455 29),Z2511,Z3827⟩,⟨(R u82 Z910 82),Z1789,(R (R Z2801 u117 117) u126 126),Z3942⟩⟩,⟨⟨⟨Z315,Z4081,Z315,Z315⟩,Z1161,Z2040,Z3385⟩,⟨Z522,(R u82 Z1329 82),Z2233,Z3654⟩,⟨Z735,(R u62 Z1513 62),(R (R Z2616 u55 55) u59 59),Z3864⟩,⟨Z950,Z1824,(R (R Z2910 u119 119) u128 128),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3973,(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,(R u98 Z1837 98),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z328,Z4099,Z328,Z328⟩,(R (R Z1180 u95 95) u119 119),(R u112 Z2045 112),Z3424⟩,⟨Z530,(R (R Z1363 u31 31) u59 59),Z2252,Z3680⟩,⟨(R (R Z748 u16 16) u31 31),Z1538,(R (R Z2641 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3996,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1000 82),(R u34 Z1910 34),(R Z3092 u59 59)⟩,⟨⟨Z349,(R Z4143 u117 117),Z349,Z349⟩,Z1202,(R u109 Z2103 109),Z3498⟩,⟨Z558,Z1401,(R u125 (R u109 Z2319 109) 125),Z3722⟩,⟨(R u80 Z814 80),(R u34 (R u1 Z1663 1) 34),Z2678,Z3901⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4023,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1075 u93 93) u117 117),Z1959,(R u62 (R Z3200 u61 61) 62)⟩,⟨(R u1 Z417 1),Z1229,Z2170,Z3575⟩,⟨(R u80 Z598 80),Z1427,(R u63 Z2399 63),Z3794⟩,⟨(R u82 (R u65 Z859 65) 82),Z1763,(R (R Z2724 u55 55) u61 61),Z3925⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4048,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1126,(R (R Z2009 u111 111) u119 119),Z3324⟩,⟨Z491,(R u18 Z1297 18),Z2211,Z3618⟩,⟨(R Z665 u93 93),(R (R (R u29 Z1473 29) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨Z922,(R Z1794 u97 97),Z2878,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3977,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,Z1852,Z2965⟩,⟨⟨Z334,Z4108,Z334,Z334⟩,Z1185,(R u112 Z2052 112),Z3460⟩,⟨Z541,Z1369,Z2257,Z3686⟩,⟨(R u80 Z752 80),(R (R Z1551 u93 93) u126 126),(R (R Z2646 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4005,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,(R u34 Z1922 34),Z3117⟩,⟨⟨(R Z374 u16 16),Z4149,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1212,(R u34 Z2125 34),Z3536⟩,⟨Z562,Z1410,(R (R u109 Z2324 109) u111 111),Z3749⟩,⟨(R u112 (R u80 Z818 80) 112),(R u34 Z1719 34),Z2682,Z3910⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4029 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1083 18),(R Z1979 u55 55),(R u63 (R u62 Z3265 62) 63)⟩,⟨(R u1 Z426 1),Z1234,Z2177,Z3582⟩,⟨Z619,Z1438,(R u112 Z2472 112),Z3803⟩,⟨(R u18 (R Z900 u2 2) 18),Z1768,(R u62 Z2761 62),Z3933⟩⟩,⟨⟨⟨Z305,Z4071,Z305,Z305⟩,Z1135,Z2017,Z3331⟩,⟨Z515,(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),Z3633⟩,⟨(R Z692 u16 16),(R u29 Z1503 29),(R u98 (R u82 Z2583 82) 98),Z3841⟩,⟨Z935,Z1799,(R Z2884 u55 55),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3983,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),(R Z1877 u45 45),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z341,Z4116,Z341,Z341⟩,Z1191,Z2060,Z3465⟩,⟨Z546,(R (R Z1389 u95 95) u123 123),(R u112 Z2266 112),Z3697⟩,⟨(R u80 Z805 80),(R Z1628 u31 31),Z2654,Z3885⟩⟩,⟨⟨⟨Z159,Z4009,Z159,Z159⟩,(R u29 Z1032 29),(R u98 Z1938 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u80 Z384 80),Z4156,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1216,(R u98 Z2148 98),Z3542⟩,⟨Z574,Z1415,(R (R Z2351 u45 45) u48 48),Z3765⟩,⟨(R u112 (R u80 Z822 80) 112),(R u98 Z1737 98),Z2693,Z3914⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4036,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1103 82),(R Z1984 u55 55),(R u63 Z3271 63)⟩,⟨(R u65 Z449 65),(R u29 Z1247 29),(R Z2191 u59 59),Z3594⟩,⟨(R u29 Z626 29),Z1446,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3813⟩,⟨(R u82 Z906 82),Z1779,Z2776,Z3938⟩⟩,⟨⟨⟨Z309,Z4075,Z309,Z309⟩,(R (R Z1155 u31 31) u55 55),Z2030,Z3339⟩,⟨Z519,(R u82 Z1323 82),Z2227,Z3641⟩,⟨(R u80 Z699 80),(R u29 Z1508 29),Z2598,Z3860⟩,⟨Z940,(R u34 Z1810 34),(R (R Z2906 u119 119) u128 128),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3991,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),(R u109 Z1893 109),(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z345,Z4120,Z345,Z345⟩,Z1198,(R Z2086 u45 45),Z3491⟩,⟨Z554,Z1394,(R u109 Z2307 109),Z3716⟩,⟨(R u112 (R u80 Z810 80) 112),(R u80 Z1644 80),Z2665,Z3897⟩⟩,⟨⟨⟨Z194,Z4017,Z194,Z194⟩,Z1046,(R u98 Z1948 98),(R u62 Z3195 62)⟩,⟨Z395,Z1223,(R u98 Z2157 98),Z3547⟩,⟨(R Z588 u16 16),Z1423,(R u109 Z2362 109),Z3789⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2710,Z3920⟩⟩,⟨⟨⟨Z244,Z4043,Z244,Z244⟩,(R u82 Z1114 82),Z1997,Z3319⟩,⟨Z460,(R (R Z1283 u93 93) u121 121),(R Z2196 u59 59),Z3614⟩,⟨(R u109 Z651 109),(R u29 Z1464 29),(R (R Z2538 u97 97) u121 121),Z3828⟩,⟨(R u82 Z912 82),Z1790,(R (R Z2804 u117 117) u126 126),Z3943⟩⟩,⟨⟨⟨Z317,Z4088,Z317,Z317⟩,Z1167,Z2041,Z3392⟩,⟨Z524,(R u82 Z1332 82),Z2239,Z3658⟩,⟨Z737,(R u62 Z1515 62),(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨Z951,(R u98 Z1826 98),(R Z2911 u128 128),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,Z963,(R u98 Z1839 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z329,Z4103,Z329,Z329⟩,(R (R Z1181 u95 95) u119 119),(R u112 Z2046 112),Z3434⟩,⟨Z531,(R (R Z1364 u31 31) u59 59),(R u112 Z2254 112),Z3682⟩,⟨(R (R Z749 u16 16) u31 31),Z1540,(R (R Z2642 u119 119) u123 123),Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1007 82),(R u34 Z1911 34),(R Z3093 u59 59)⟩,⟨⟨Z350,(R Z4144 u117 117),Z350,Z350⟩,Z1205,(R (R Z2114 u97 97) u121 121),Z3505⟩,⟨Z559,Z1404,(R u109 Z2320 109),Z3724⟩,⟨(R u80 Z815 80),(R u34 (R u1 Z1666 1) 34),Z2679,Z3903⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4026,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1076,Z1960,(R u62 (R Z3201 u61 61) 62)⟩,⟨(R u1 Z420 1),Z1231,Z2171,Z3577⟩,⟨(R u80 Z608 80),Z1429,(R u63 Z2401 63),Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),Z1764,(R (R Z2726 u55 55) u61 61),Z3928⟩⟩,⟨⟨⟨Z300,Z4065,Z300,Z300⟩,Z1129,(R (R Z2010 u111 111) u119 119),Z3325⟩,⟨(R Z511 u66 66),(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3619⟩,⟨Z671,Z1500,(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨Z924,(R Z1795 u97 97),(R Z2880 u55 55),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3979,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,Z1855,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z335,(R Z4109 u117 117),Z335,Z335⟩,Z1187,(R u112 Z2054 112),Z3462⟩,⟨Z542,Z1375,Z2259,Z3688⟩,⟨(R u80 Z755 80),Z1606,Z2647,Z3882⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,Z1023,(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z377 u16 16),Z4150,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1213,(R u34 Z2128 34),Z3538⟩,⟨Z563,Z1412,Z2329,Z3756⟩,⟨(R u112 (R u80 Z819 80) 112),(R u34 (R Z1729 u2 2) 34),Z2690,Z3911⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4030,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1087 18),(R Z1981 u55 55),(R u63 (R u62 Z3266 62) 63)⟩,⟨(R u65 Z443 65),Z1235,Z2179,Z3589⟩,⟨Z620,Z1439,(R u112 (R u80 Z2474 80) 112),Z3805⟩,⟨(R u82 Z901 82),Z1770,(R u62 Z2762 62),Z3934⟩⟩,⟨⟨⟨Z306,Z4072,Z306,Z306⟩,(R (R Z1151 u31 31) u55 55),Z2018,Z3333⟩,⟨Z516,Z1311,(R (R Z2222 u111 111) u123 123),Z3635⟩,⟨(R Z693 u16 16),(R u62 (R u29 Z1504 29) 62),(R u98 (R u82 Z2586 82) 98),Z3854⟩,⟨Z936,(R u34 Z1800 34),Z2897,(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),(R u109 Z1880 109),(R u62 Z2977 62)⟩,⟨⟨Z342,Z4117,Z342,Z342⟩,Z1192,Z2064,Z3467⟩,⟨Z548,(R (R Z1390 u95 95) u123 123),(R u112 Z2267 112),Z3703⟩,⟨(R u80 Z806 80),(R (R Z1629 u16 16) u31 31),Z2655,Z3886⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4010,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u29 Z1038 29),(R u98 Z1942 98),(R Z3123 u128 128)⟩,⟨⟨(R u80 Z387 80),(R Z4158 u117 117),(R u80 Z387 80),(R u80 Z387 80)⟩,Z1217,(R u98 Z2151 98),Z3543⟩,⟨Z585,Z1418,(R u112 (R u109 Z2356 109) 112),Z3784⟩,⟨(R u112 (R u80 Z823 80) 112),(R u98 Z1739 98),Z2696,Z3916⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4038,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1107 82),Z1985,(R u63 Z3273 63)⟩,⟨(R u65 Z450 65),(R u57 (R u29 Z1248 29) 57),(R Z2193 u59 59),Z3595⟩,⟨(R u29 Z630 29),(R u29 Z1452 29),Z2488,Z3823⟩,⟨(R u82 Z907 82),Z1780,Z2795,Z3940⟩⟩,⟨⟨⟨Z310,Z4077,Z310,Z310⟩,Z1156,(R Z2032 u48 48),Z3341⟩,⟨Z520,(R u82 Z1325 82),Z2231,Z3644⟩,⟨(R u80 Z709 80),(R u62 (R u29 Z1509 29) 62),Z2604,Z3861⟩,⟨Z941,(R u34 Z1811 34),(R (R Z2907 u119 119) u128 128),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3993,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z986 18),(R (R Z1901 u97 97) u117 117),Z3071⟩,⟨⟨Z346,Z4122,Z346,Z346⟩,Z1199,(R u109 Z2091 109),Z3493⟩,⟨Z555,Z1395,(R u125 (R u109 Z2308 109) 125),Z3718⟩,⟨(R u80 Z811 80),(R u80 Z1646 80),Z2670,Z3898⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4019,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1052,(R u98 Z1950 98),(R u62 Z3197 62)⟩,⟨(R u80 Z399 80),Z1226,(R u98 Z2158 98),Z3563⟩,⟨(R Z590 u16 16),Z1424,(R u109 Z2364 109),Z3791⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,Z2719,Z3921⟩⟩,⟨⟨⟨Z249,Z4044,Z249,Z249⟩,(R u82 Z1115 82),(R (R Z2005 u111 111) u119 119),Z3321⟩,⟨Z471,(R (R Z1286 u93 93) u121 121),Z2198,Z3615⟩,⟨(R u109 Z653 109),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3829⟩,⟨(R u82 Z914 82),Z1791,Z2859,Z3944⟩⟩,⟨⟨⟨Z318,Z4091,Z318,Z318⟩,(R (R Z1177 u95 95) u119 119),(R u112 Z2042 112),Z3395⟩,⟨Z525,Z1337,Z2243,Z3661⟩,⟨Z739,(R u62 Z1516 62),(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨Z952,(R u98 Z1827 98),(R u57 Z2920 57),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R u98 Z1840 98),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z330,Z4106,Z330,Z330⟩,Z1182,Z2047,Z3437⟩,⟨Z532,(R (R Z1366 u31 31) u59 59),(R u112 Z2255 112),Z3683⟩,⟨(R Z750 u31 31),(R (R Z1549 u93 93) u126 126),(R Z2644 u123 123),Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4003,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1009 82),(R u34 Z1916 34),(R Z3094 u59 59)⟩,⟨⟨Z351,Z4145,Z351,Z351⟩,Z1210,Z2117,Z3521⟩,⟨Z560,Z1406,(R u125 (R u109 Z2321 109) 125),Z3729⟩,⟨(R u112 (R u80 Z816 80) 112),(R u34 (R u1 Z1668 1) 34),Z2680,Z3906⟩⟩,⟨⟨⟨Z218,Z4027,Z218,Z218⟩,(R u18 Z1077 18),Z1965,(R u63 Z3235 63)⟩,⟨(R u1 Z423 1),Z1232,Z2172,Z3578⟩,⟨(R u80 Z610 80),Z1430,(R u63 Z2402 63),Z3800⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,Z2753,Z3929⟩⟩,⟨⟨⟨Z302,Z4067,Z302,Z302⟩,Z1130,Z2011,Z3327⟩,⟨Z512,(R u18 Z1303 18),(R Z2218 u111 111),Z3620⟩,⟨Z680,(R u29 Z1501 29),(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨Z926,(R Z1796 u97 97),(R Z2881 u55 55),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3981,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),Z1868,(R u57 Z2968 57)⟩,⟨⟨Z336,Z4110,Z336,Z336⟩,Z1188,(R u112 Z2055 112),Z3463⟩,⟨Z544,Z1381,(R u112 Z2261 112),Z3689⟩,⟨(R (R Z776 u95 95) u111 111),Z1617,Z2652,Z3883⟩⟩,⟨⟨⟨Z146,(R Z4007 u117 117),Z146,Z146⟩,(R u29 Z1025 29),(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z378 u16 16),(R Z4153 u117 117),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1214,(R u34 Z2134 34),Z3539⟩,⟨Z564,Z1413,(R u62 Z2348 62),Z3757⟩,⟨(R u80 Z820 80),(R u98 Z1735 98),Z2691,Z3912⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4032,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),(R Z1982 u55 55),(R u63 (R u62 Z3268 62) 63)⟩,⟨(R u65 Z446 65),(R u29 Z1236 29),Z2181,Z3591⟩,⟨(R u29 Z621 29),Z1441,(R u112 (R u80 Z2476 80) 112),Z3806⟩,⟨(R u82 Z902 82),Z1777,(R u62 Z2767 62),(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z307,Z4073,Z307,Z307⟩,(R (R Z1153 u31 31) u55 55),Z2021,Z3335⟩,⟨Z517,(R u82 Z1316 82),Z2223,Z3637⟩,⟨(R Z694 u16 16),(R u29 Z1506 29),(R u98 (R u82 Z2587 82) 98),Z3858⟩,⟨Z937,(R u34 Z1801 34),Z2898,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3987,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),Z1882,(R u62 Z2978 62)⟩,⟨⟨Z343,Z4118,Z343,Z343⟩,Z1196,(R u57 Z2067 57),Z3488⟩,⟨Z550,(R (R Z1392 u95 95) u123 123),(R u112 Z2268 112),Z3704⟩,⟨(R u112 (R u80 Z807 80) 112),(R (R Z1630 u16 16) u31 31),Z2656,Z3895⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4013,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1039,(R u98 Z1943 98),(R u62 Z3192 62)⟩,⟨⟨(R u80 Z388 80),(R Z4160 u117 117),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1218,(R u98 Z2152 98),Z3545⟩,⟨(R Z586 u16 16),Z1420,(R u112 (R u109 Z2357 109) 112),Z3786⟩,⟨(R u80 Z824 80),(R u98 Z1740 98),Z2697,Z3918⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4039,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),Z1988,Z3317⟩,⟨(R u65 Z452 65),(R u57 (R u29 Z1254 29) 57),(R Z2194 u59 59),Z3596⟩,⟨(R u29 Z632 29),(R u29 Z1453 29),(R u57 Z2499 57),Z3826⟩,⟨(R u82 Z909 82),Z1781,(R (R Z2800 u117 117) u126 126),Z3941⟩⟩,⟨⟨⟨Z314,Z4079,Z314,Z314⟩,Z1158,(R u112 Z2039 112),Z3363⟩,⟨Z521,(R u82 Z1328 82),Z2232,Z3651⟩,⟨Z724,(R u62 (R u29 Z1510 29) 62),(R (R Z2615 u55 55) u59 59),Z3862⟩,⟨Z948,(R u34 Z1813 34),(R (R Z2909 u119 119) u128 128),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3994,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z997 82),Z1905,Z3085⟩,⟨⟨Z347,Z4141,Z347,Z347⟩,Z1200,Z2094,Z3495⟩,⟨Z556,Z1399,(R u109 Z2309 109),Z3719⟩,⟨(R u112 (R u80 Z812 80) 112),(R u80 Z1649 80),Z2671,Z3899⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4020,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1071 u93 93) u117 117),Z1955,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z406,Z1227,(R u98 Z2160 98),Z3572⟩,⟨(R Z591 u16 16),Z1425,(R u112 Z2368 112),Z3792⟩,⟨(R u18 (R u1 Z838 1) 18),Z1751,(R (R Z2721 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨Z261,(R Z4045 u117 117),Z261,Z261⟩,(R u82 Z1119 82),(R Z2006 u111 111),Z3322⟩,⟨Z472,Z1288,Z2200,Z3616⟩,⟨(R u109 Z657 109),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2541,Z3830⟩,⟨(R u82 (R Z916 u66 66) 82),Z1792,Z2872,Z3946⟩⟩,⟨⟨⟨Z320,(R Z4093 u117 117),Z320,Z320⟩,(R Z1178 u119 119),Z2043,Z3397⟩,⟨Z528,Z1341,(R Z2244 u48 48),Z3665⟩,⟨(R (R Z745 u16 16) u31 31),(R u62 Z1519 62),Z2630,Z3873⟩,⟨Z960,(R u98 Z1828 98),(R u57 Z2921 57),Z3969⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
