import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2569703 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 66524816023577) (lf 1657386792527724592) (lf 138555109113976)) (node (lf 1812127763) (lf 118210990497927) (lf 1949918) (lf 1812127763)) (node (lf 51131384569883) (lf 1761367) (lf 3342661) (lf 51131384569883)) (node (lf 1071953480082833550) (lf 16242229475) (lf 102265050841116) (lf 1071953480082833550))) (node (node (lf 11208417415) (lf 4094124059) (lf 134706483585203) (lf 11208417415)) (node (lf 954848893111279762) (lf 15772262603) (lf 3490065) (lf 954848893111279762)) (node (lf 106113677861009) (lf 66526426882073) (lf 3359079) (lf 106113677861009)) (node (lf 132504104607889) (lf 1908841) (lf 117659958689846) (lf 132504104607889))) (node (node (lf 10403045515) (lf 35738221912093) (lf 1693419988130267224) (lf 10403045515)) (node (lf 118209782145159) (lf 1712209) (lf 3227941) (lf 118209782145159)) (node (lf 126456052375686) (lf 14832787659) (lf 3252619) (lf 126456052375686)) (node (lf 102816619585683) (lf 130307900334283) (lf 126456722931776) (lf 102816619585683))) (node (node (lf 96216999387271) (lf 175926222979120) (lf 2072701) (lf 96216999387271)) (node (lf 1946378251) (lf 16309199059) (lf 3506487) (lf 1946378251)) (node (lf 3288702989) (lf 12839492372788570325020) (lf 136349106503696) (lf 3288702989)) (node (lf 1396146674501730326) (lf 132507057873101) (lf 136353804124246) (lf 1396146674501730326)))) (node (node (node (lf 9799024774) (lf 12416639129) (lf 1085498367919587536) (lf 9799024774)) (node (lf 5570453523) (lf 126458200121478) (lf 3227907) (lf 5570453523)) (node (lf 121508719763613) (lf 122610110881943) (lf 3424599) (lf 121508719763613)) (node (lf 62125695688749) (lf 1612345298024710182) (lf 126454307012636) (lf 62125695688749))) (node (node (lf 40133852274697) (lf 11584825526706189451290) (lf 133605831098546) (lf 40133852274697)) (node (lf 5838675991) (lf 7315529805) (lf 3490073) (lf 5838675991)) (node (lf 19596148776) (lf 136903762043081) (lf 3539303) (lf 19596148776)) (node (lf 131954281685136) (lf 132506789404873) (lf 136351656640566) (lf 131954281685136))) (node (node (lf 13624369291) (lf 139101174472891) (lf 136905641238745) (lf 13624369291)) (node (lf 963870386017198214) (lf 5436416017) (lf 3162411) (lf 963870386017198214)) (node (lf 32438747504683) (lf 14967005339) (lf 3473785) (lf 32438747504683)) (node (lf 1515699) (lf 131407411962027) (lf 136352327729216) (lf 1515699))) (node (node (lf 10035389090457605750792) (lf 106115490054320) (lf 8389500989) (lf 10035389090457605750792)) (node (lf 10404224881745549475850) (lf 16309182611) (lf 3359035) (lf 10404224881745549475850)) (node (lf 26941189316623) (lf 14832738461) (lf 102264782405656) (lf 26941189316623)) (node (lf 100617327796375) (lf 138554371817676) (lf 133056342933606) (lf 100617327796375)))) (node (node (node (lf 2617368583) (lf 136901614297241) (lf 1990771) (lf 2617368583)) (node (lf 12013723795) (lf 14027399367) (lf 3350935) (lf 12013723795)) (node (lf 1812127759) (lf 999917878962176150) (lf 3318163) (lf 1812127759)) (node (lf 62126769446959) (lf 131407277777063) (lf 136349911810076) (lf 62126769446959))) (node (node (lf 110511187435657) (lf 103366643826858) (lf 139104933028083) (lf 110511187435657)) (node (lf 5838659591) (lf 15906480331) (lf 3522845) (lf 5838659591)) (node (lf 10846928735012546469894) (lf 136903761928345) (lf 3441009) (lf 10846928735012546469894)) (node (lf 1378164161762451474) (lf 131957033582792) (lf 117660227125306) (lf 1378164161762451474))) (node (node (lf 112160656171146) (lf 12953559197) (lf 136904768684216) (lf 112160656171146)) (node (lf 88520954929301) (lf 114912656949392) (lf 3506479) (lf 88520954929301)) (node (lf 129204361715851) (lf 122060556288154) (lf 3383707) (lf 129204361715851)) (node (lf 1548473) (lf 1071986469458493610) (lf 1917034) (lf 1548473))) (node (node (lf 114910844559501) (lf 178126521466952) (lf 139104664395965) (lf 114910844559501)) (node (lf 12550643867) (lf 7852499029) (lf 3473729) (lf 12550643867)) (node (lf 1360113478899384334) (lf 1827031) (lf 126454038577176) (lf 1360113478899384334)) (node (lf 101167352037526) (lf 16175194287) (lf 133056611369066) (lf 101167352037526)))) (node (node (node (lf 11208302727) (lf 136902151184537) (lf 64329148424243) (lf 11208302727)) (node (lf 14161436819) (lf 15638077641) (lf 3547567) (lf 14161436819)) (node (lf 157231907782670) (lf 5973401685) (lf 3490145) (lf 157231907782670)) (node (lf 62126769446929) (lf 8781695141208057757862) (lf 131953073193006) (lf 62126769446929))) (node (node (lf 2885804043) (lf 1548349) (lf 139104933028053) (lf 2885804043)) (node (lf 100615582834823) (lf 15906611405) (lf 3490079) (lf 100615582834823)) (node (lf 127005875298439) (lf 1117012018828214424) (lf 3539313) (lf 127005875298439)) (node (lf 16308953267) (lf 7315742819) (lf 133053390143546) (lf 16308953267))) (node (node (lf 3154255887) (lf 1581121) (lf 1024059) (lf 3154255887)) (node (lf 7969822186296669536392) (lf 63227757748243) (lf 3326259) (lf 7969822186296669536392)) (node (lf 128654538793098) (lf 6241820701) (lf 105562780467216) (lf 128654538793098)) (node (lf 1098981675520901268) (lf 68727060930637) (lf 2064508) (lf 1098981675520901268))) (node (node (lf 7674566190327676371080) (lf 14228750536) (lf 139104597278908) (lf 7674566190327676371080)) (node (lf 1286173) (lf 16443416787) (lf 3178821) (lf 1286173)) (node (lf 131403519221931) (lf 1859683) (lf 136349643374616) (lf 131403519221931)) (node (lf 35737953558553) (lf 1080995317913796782) (lf 136355548954736) (lf 35737953558553))))) (node (node (node (node (lf 1138823) (lf 11511308765289750265880) (lf 1657386792259289136) (lf 1138823)) (node (lf 5570224147) (lf 127008023044231) (lf 3162371) (lf 5570224147)) (node (lf 10478164998020038606860) (lf 1540279456911474758) (lf 3162439) (lf 10478164998020038606860)) (node (lf 1071952929991475342) (lf 16242262243) (lf 105563585773596) (lf 1071952929991475342))) (node (node (lf 13355901063) (lf 3959840811) (lf 134156727894226) (lf 13355901063)) (node (lf 1237015) (lf 15772246155) (lf 3178773) (lf 1237015)) (node (lf 88521156264080) (lf 8120901657) (lf 3424615) (lf 88521156264080)) (node (lf 105564995960976) (lf 66528037642343) (lf 128655075131446) (lf 105564995960976))) (node (node (lf 11476787339) (lf 68723839311901) (lf 1693419988130267192) (lf 11476787339)) (node (lf 819738705199775878) (lf 7583965261) (lf 3309861) (lf 819738705199775878)) (node (lf 3825541159) (lf 14832787611) (lf 3375481) (lf 3825541159)) (node (lf 133603213631667) (lf 130307900334251) (lf 128655746220096) (lf 133603213631667))) (node (node (lf 1187857) (lf 106115557171377) (lf 8389566557) (lf 1187857)) (node (lf 3959660571) (lf 16309215443) (lf 3522871) (lf 3959660571)) (node (lf 4094009357) (lf 16980353237) (lf 138548129792016) (lf 4094009357)) (node (lf 1396146124410372118) (lf 139104127639757) (lf 138552827412566) (lf 1396146124410372118)))) (node (node (node (lf 1105927) (lf 16711622839) (lf 1085498367919587504) (lf 1105927)) (node (lf 10134659219) (lf 5436416071) (lf 3260675) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 119311441649815) (lf 3490135) (lf 6936696433977169445004)) (node (lf 35737416622121) (lf 131407277777123) (lf 128653330300956) (lf 35737416622121))) (node (node (lf 9740205152083657170950) (lf 103916399583387) (lf 2007157) (lf 9740205152083657170950)) (node (lf 47832447000599) (lf 6241755149) (lf 3522841) (lf 47832447000599)) (node (lf 1368103) (lf 119311441666201) (lf 3244397) (lf 1368103)) (node (lf 1466419) (lf 136904835915977) (lf 138550679928886) (lf 1466419))) (node (node (lf 13624500363) (lf 12685107357) (lf 136905574121688) (lf 13624500363)) (node (lf 1253401) (lf 7583965201) (lf 3359023) (lf 1253401)) (node (lf 10994736881380184383498) (lf 14966939803) (lf 3539321) (lf 10994736881380184383498)) (node (lf 1548467) (lf 131407411765419) (lf 138551351017536) (lf 1548467))) (node (node (lf 88520417992845) (lf 106115490054304) (lf 8389369917) (lf 88520417992845)) (node (lf 10537361555) (lf 1089988771796639890) (lf 3350935) (lf 10537361555)) (node (lf 11142049619144025096206) (lf 16980353181) (lf 105563317338136) (lf 11142049619144025096206)) (node (lf 101167352135846) (lf 138554573168844) (lf 136354877866086) (lf 101167352135846)))) (node (node (node (lf 2617434119) (lf 12953526425) (lf 7852679267) (lf 2617434119)) (node (lf 14161207443) (lf 14564270279) (lf 3449251) (lf 14161207443)) (node (lf 19193348118) (lf 999917878962077846) (lf 3375457) (lf 19193348118)) (node (lf 62125695688721) (lf 131407143526567) (lf 138548935098396) (lf 62125695688721))) (node (node (lf 1138699) (lf 103366643826842) (lf 16712114419) (lf 1138699)) (node (lf 5838921751) (lf 13758980237) (lf 3359007) (lf 5838921751)) (node (lf 100617059360903) (lf 977398781112287384) (lf 3457393) (lf 100617059360903)) (node (lf 1378164162030886930) (lf 136355080093896) (lf 126456320278586) (lf 1378164162030886930))) (node (node (lf 1171471) (lf 16980123837) (lf 1121530463204868280) (lf 1171471)) (node (lf 119307817394327) (lf 1728595) (lf 3522863) (lf 119307817394327)) (node (lf 129205167022219) (lf 120960373571738) (lf 95667175669776) (lf 129205167022219)) (node (lf 2007225) (lf 1062978719843958954) (lf 1966192) (lf 2007225))) (node (node (lf 97317584773257) (lf 1679561) (lf 139104127525053) (lf 97317584773257)) (node (lf 12550627475) (lf 7852433429) (lf 3506497) (lf 12550627475)) (node (lf 1360112928808026126) (lf 23623073880) (lf 128653061865496) (lf 1360112928808026126)) (node (lf 100617260679318) (lf 16040943847) (lf 136355146301546) (lf 100617260679318)))) (node (node (node (lf 10134610055) (lf 1531963) (lf 7718199347) (lf 10134610055)) (node (lf 46731190542357) (lf 15638143177) (lf 3383707) (lf 46731190542357)) (node (lf 88521223381137) (lf 5973401673) (lf 3514795) (lf 88521223381137)) (node (lf 106114751783057) (lf 1044962122311188646) (lf 102266795671606) (lf 106114751783057))) (node (node (lf 2885902347) (lf 35738222026797) (lf 16980582645) (lf 2885902347)) (node (lf 118207768879239) (lf 14832738445) (lf 3522847) (lf 118207768879239)) (node (lf 100067236438150) (lf 14967087315) (lf 3277173) (lf 100067236438150)) (node (lf 12550824083) (lf 131407546245347) (lf 136351925076026) (lf 12550824083))) (node (node (lf 3154239499) (lf 35738222010417) (lf 942187) (lf 3154239499)) (node (lf 7969822190145161560200) (lf 1522279351851835410) (lf 3359031) (lf 7969822190145161560200)) (node (lf 128655344099466) (lf 8389369933) (lf 1179664) (lf 128655344099466)) (node (lf 1499191) (lf 68727060930605) (lf 128657222615126) (lf 1499191))) (node (node (lf 7674638247921714299016) (lf 1630279) (lf 139104060407996) (lf 7674638247921714299016)) (node (lf 33537051025429) (lf 14832836821) (lf 3227973) (lf 33537051025429)) (node (lf 131403384971431) (lf 194621209395299) (lf 138548666662936) (lf 131403384971431)) (node (lf 66524816023607) (lf 1974385) (lf 138554572243056) (lf 66524816023607))))) (node (node (node (node (lf 1204359) (lf 11511308769138242289688) (lf 132507192107185) (lf 1204359)) (node (lf 3422773267) (lf 126458200129735) (lf 3187075) (lf 3422773267)) (node (lf 121506840682651) (lf 1540279456911474710) (lf 3342675) (lf 121506840682651)) (node (lf 1450033) (lf 1612345848116297766) (lf 1277980) (lf 1450033))) (node (node (lf 13356032135) (lf 3959840795) (lf 134156727894194) (lf 13356032135)) (node (lf 1677910035) (lf 128656552321162) (lf 3375385) (lf 1677910035)) (node (lf 105563922071704) (lf 136903762043093) (lf 3457383) (lf 105563922071704)) (node (lf 131954281685166) (lf 66527500755017) (lf 131953610063926) (lf 131954281685166))) (node (node (lf 13624270987) (lf 12953559227) (lf 1693419988130136120) (lf 13624270987)) (node (lf 963853893275631750) (lf 5436448785) (lf 3326245) (lf 963853893275631750)) (node (lf 3825541129) (lf 14832722075) (lf 3424633) (lf 3825541129)) (node (lf 133602945163411) (lf 130307900137643) (lf 131954281152576) (lf 133602945163411))) (node (node (lf 10035244958226898321416) (lf 106115557105825) (lf 8389566525) (lf 10035244958226898321416)) (node (lf 3959644179) (lf 14430134419) (lf 3178809) (lf 3959644179)) (node (lf 7315365933) (lf 14832803997) (lf 85772107743256) (lf 7315365933)) (node (lf 101717107957911) (lf 139104396091597) (lf 128658296356966) (lf 101717107957911)))) (node (node (node (lf 1006706695) (lf 106115288719513) (lf 1085498367919390896) (lf 1006706695)) (node (lf 10403094675) (lf 5973286921) (lf 3293443) (lf 10403094675)) (node (lf 8117414157133615939732) (lf 122609976533143) (lf 3539287) (lf 8117414157133615939732)) (node (lf 62125695688745) (lf 128108608643239) (lf 131951865233436) (lf 62125695688745))) (node (node (lf 110510650499207) (lf 102816351084699) (lf 68727597867123) (lf 110510650499207)) (node (lf 3691175955) (lf 14027432139) (lf 3244315) (lf 3691175955)) (node (lf 30239724199943) (lf 136903762043033) (lf 3285391) (lf 30239724199943)) (node (lf 32439284424723) (lf 136905372803273) (lf 105565599039546) (lf 32439284424723))) (node (node (lf 7453250302387237781643) (lf 16980091067) (lf 136905574121656) (lf 7453250302387237781643)) (node (lf 10330573028832560988180) (lf 132505178579089) (lf 3440943) (lf 10330573028832560988180)) (node (lf 102816082649227) (lf 122060556353738) (lf 3187075) (lf 102816082649227)) (node (lf 1466517) (lf 1071986469458690250) (lf 1753174) (lf 1466517))) (node (node (lf 97317584773263) (lf 106115489988768) (lf 68727329235005) (lf 97317584773263)) (node (lf 102814874558603) (lf 6241820755) (lf 3375425) (lf 102814874558603)) (node (lf 1360113478899417126) (lf 139103053652125) (lf 1245208) (lf 1360113478899417126)) (node (lf 101167352135830) (lf 16175194347) (lf 138553901154406) (lf 101167352135830)))) (node (node (node (lf 4765048839) (lf 16711688377) (lf 7852679251) (lf 4765048839)) (node (lf 12013756563) (lf 15638012103) (lf 3482023) (lf 12013756563)) (node (lf 19193348110) (lf 999917328870719638) (lf 3440993) (lf 19193348110)) (node (lf 62126769446957) (lf 1071984270166999238) (lf 105564793733166) (lf 62126769446957))) (node (node (lf 1006739467) (lf 103366643761306) (lf 139104664576213) (lf 1006739467)) (node (lf 100615582834835) (lf 14832771277) (lf 3440927) (lf 100615582834835)) (node (lf 127005875364007) (lf 1117012018962530456) (lf 3482023) (lf 127005875364007)) (node (lf 12550856883) (lf 136355549880520) (lf 128655343566906) (lf 12550856883))) (node (node (lf 1140973579) (lf 139101174472861) (lf 1024115) (lf 1140973579)) (node (lf 119307280507017) (lf 63227757764691) (lf 3277107) (lf 119307280507017)) (node (lf 102266259726474) (lf 122059885199514) (lf 100065222246416) (lf 102266259726474)) (node (lf 1548437) (lf 1071985919098699946) (lf 1982578) (lf 1548437))) (node (node (lf 114910844690577) (lf 1745097) (lf 139104597410012) (lf 114910844690577)) (node (lf 12550627467) (lf 14564368595) (lf 3522881) (lf 12550627467)) (node (lf 97318524510375) (lf 23623073872) (lf 131951596797976) (lf 97318524510375)) (node (lf 1515577) (lf 16040943791) (lf 138554169589866) (lf 1515577)))) (node (node (node (lf 11208351879) (lf 4094124083) (lf 134706483716307) (lf 11208351879)) (node (lf 1243039678521843730) (lf 15638012041) (lf 3211529) (lf 1243039678521843730)) (node (lf 106113677893785) (lf 8120901719) (lf 3539297) (lf 106113677893785)) (node (lf 132504104607919) (lf 1071984270166769830) (lf 105565330604086) (lf 132504104607919))) (node (node (lf 11476770955) (lf 35738222026781) (lf 16712114389) (lf 11476770955)) (node (lf 118209782161559) (lf 15906480269) (lf 3178789) (lf 118209782161559)) (node (lf 126456052433063) (lf 14967087307) (lf 3309941) (lf 126456052433063)) (node (lf 16308986035) (lf 131407546245323) (lf 138550948364346) (lf 16308986035))) (node (node (lf 3154239495) (lf 175926223011896) (lf 942139) (lf 3154239495)) (node (lf 1269787) (lf 14430150867) (lf 3424567) (lf 1269787)) (node (lf 4094009387) (lf 6241755165) (lf 128652524994576) (lf 4094009387)) (node (lf 1396146674501828646) (lf 13429788191944845393964) (lf 131955757547606) (lf 1396146674501828646))) (node (node (lf 1812111379) (lf 1468229558448218118) (lf 1139544861982818492) (lf 1812111379)) (node (lf 51129237069845) (lf 16443449557) (lf 3260741) (lf 51129237069845)) (node (lf 1071953480082866342) (lf 133606435250403) (lf 95667980976156) (lf 1071953480082866342)) (node (lf 66524279136281) (lf 62129454063665) (lf 136355683172466) (lf 66524279136281))))) (node (node (node (node (lf 1204363) (lf 12953526455) (lf 132507057856689) (lf 1204363)) (node (lf 5570256915) (lf 126457260597382) (lf 3195139) (lf 5570256915)) (node (lf 121506840682645) (lf 1540279456911376406) (lf 3359063) (lf 121506840682645)) (node (lf 35737416622125) (lf 1612345848116068390) (lf 117658213859356) (lf 35737416622125))) (node (node (lf 7305658333200028598407) (lf 3959775259) (lf 134156727763122) (lf 7305658333200028598407)) (node (lf 3691192343) (lf 6241787981) (lf 3424537) (lf 3691192343)) (node (lf 105563922071696) (lf 119311441764505) (lf 3506535) (lf 105563922071696)) (node (lf 131953275027600) (lf 136905372803303) (lf 133053121708086) (lf 131953275027600))) (node (node (lf 11476885643) (lf 106115557187741) (lf 1693419987324829752) (lf 11476885643)) (node (lf 963870386017198226) (lf 7583965257) (lf 3211559) (lf 963870386017198226)) (node (lf 1400875) (lf 14967005387) (lf 3449251) (lf 1400875)) (node (lf 133603213598867) (lf 131407411962059) (lf 133053792796736) (lf 133603213598867))) (node (node (lf 10035389090457605750796) (lf 106115288670369) (lf 8389501021) (lf 10035389090457605750796)) (node (lf 3959644171) (lf 133605092909203) (lf 3211577) (lf 3959644171)) (node (lf 1433647) (lf 16980353229) (lf 100065759117336) (lf 1433647)) (node (lf 101717107859607) (lf 131957302051020) (lf 131956831289446) (lf 101717107859607)))) (node (node (node (lf 4764803079) (lf 136902151184567) (lf 1085498367650955440) (lf 4764803079)) (node (lf 10403111059) (lf 7047028745) (lf 3326211) (lf 10403111059)) (node (lf 8117414155484147122316) (lf 999917878962176198) (lf 3244381) (lf 8117414155484147122316)) (node (lf 35737416622097) (lf 131407277777095) (lf 133051376877596) (lf 35737416622097))) (node (node (lf 110511187370119) (lf 846779546229620890) (lf 1675407238955417684) (lf 110511187370119)) (node (lf 5838659603) (lf 14832738507) (lf 3326235) (lf 5838659603)) (node (lf 56628540203047) (lf 136903762026649) (lf 3375473) (lf 56628540203047)) (node (lf 63225610002451) (lf 136355549880550) (lf 1523770) (lf 63225610002451))) (node (node (lf 112159850864778) (lf 139100906021021) (lf 136905573990584) (lf 112159850864778)) (node (lf 10330573028832560988168) (lf 132505178546321) (lf 3457327) (lf 10330573028832560988168)) (node (lf 129205167055019) (lf 122060556353690) (lf 3219847) (lf 129205167055019)) (node (lf 2007219) (lf 1071986469458690218) (lf 1884262) (lf 2007219))) (node (node (lf 97316510998665) (lf 106115221553312) (lf 139104664527069) (lf 97316510998665)) (node (lf 10537361547) (lf 5704933397) (lf 3440961) (lf 10537361547)) (node (lf 1360113478899417102) (lf 1135028616360984732) (lf 117657945423896) (lf 1360113478899417102)) (node (lf 828762948696850582) (lf 16175194343) (lf 131957099724906) (lf 828762948696850582)))) (node (node (node (lf 10134560903) (lf 16711622809) (lf 7852679219) (lf 10134560903)) (node (lf 14161240211) (lf 14564335817) (lf 3514795) (lf 14161240211)) (node (lf 19193315342) (lf 1777753) (lf 3473761) (lf 19193315342)) (node (lf 62126769446953) (lf 1071984270166999206) (lf 1425454) (lf 62126769446953))) (node (node (lf 1812062219) (lf 102816283967642) (lf 16980549875) (lf 1812062219)) (node (lf 118207768879251) (lf 15906513101) (lf 3473695) (lf 118207768879251)) (node (lf 127005338427527) (lf 1117012018962432152) (lf 3506545) (lf 127005338427527)) (node (lf 12282388627) (lf 1925227) (lf 131953878499386) (lf 12282388627))) (node (node (lf 1140973575) (lf 16980091037) (lf 1024107) (lf 1140973575)) (node (lf 119307817394313) (lf 47834460741651) (lf 3309875) (lf 119307817394313)) (node (lf 128655344124075) (lf 1810525) (lf 102264245534736) (lf 128655344124075)) (node (lf 2007229) (lf 1941613) (lf 2031736) (lf 2007229))) (node (node (lf 6493974569610265067656) (lf 1745101) (lf 139104597409980) (lf 6493974569610265067656)) (node (lf 837755303000948874) (lf 14832804051) (lf 3547567) (lf 837755303000948874)) (node (lf 97318524510351) (lf 23623041104) (lf 133051108442136) (lf 97318524510351)) (node (lf 35737953558569) (lf 16040911023) (lf 133057014022256) (lf 35737953558569)))) (node (node (node (lf 13355835527) (lf 4094124075) (lf 134706483716275) (lf 13355835527)) (node (lf 10537345173) (lf 8560262142083443769480) (lf 3457297) (lf 10537345173)) (node (lf 106113677893777) (lf 5973401625) (lf 3342691) (lf 106113677893777)) (node (lf 132503030849681) (lf 1071983720075411622) (lf 1490998) (lf 132503030849681))) (node (node (lf 13624254603) (lf 68723839311931) (lf 2039929) (lf 13624254603)) (node (lf 118209782145171) (lf 8707854109071898132620) (lf 3195173) (lf 118209782145171)) (node (lf 126455515504774) (lf 14967087259) (lf 3342709) (lf 126455515504774)) (node (lf 16308920467) (lf 131407546245291) (lf 1572928) (lf 16308920467))) (node (node (lf 96216999387275) (lf 175926223011888) (lf 876603) (lf 96216999387275)) (node (lf 1946378259) (lf 133605092925651) (lf 3473719) (lf 1946378259)) (node (lf 7315234859) (lf 8389369885) (lf 131951059927056) (lf 7315234859)) (node (lf 1396146674501828630) (lf 139104396091627) (lf 133055269191766) (lf 1396146674501828630))) (node (node (lf 3422724115) (lf 127008023060679) (lf 1958111) (lf 3422724115)) (node (lf 33537051025421) (lf 14832803989) (lf 3293509) (lf 33537051025421)) (node (lf 1071953480082866318) (lf 15705358563) (lf 100066027552796) (lf 1071953480082866318)) (node (lf 66524816023593) (lf 1657386792527921200) (lf 138554706460786) (lf 66524816023593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1652301c2e3061d 0x1562302c1930332 0x154e30285530322 0x5ba302c29704f1) (w 0x1544290460780b2 0x182e2a884b28c13 0x183e089860d89da 0x13b2308c5470999)) (q (w 0x12542a446138aa2 0x13d22a4c5250886 0x125c27944f58932 0x8ca30ac4b904c2) (w 0x151c2a2461781ba 0x14c230dc4ef0c33 0xce2298c5450a8e 0xdf41ca461d852e))) (q (q (w 0xcae19582788c3f 0x1452310c5510995 0xddc2a2c5450a8e 0xe8c2204623888a) (w 0x189e30585128c4b 0x15442a14629822e 0x18b62a885128c57 0x132a274c55109d1)) (q (w 0x18ac26d46138c26 0x15262a483848c57 0x12ea317c5510a5d 0x150429544bb8932) (w 0x12821eec3dd0982 0x53c0c144a18a36 0x14ae097816c8983 0x5bc06e81470469)))) (q (q (q (w 0x126c25984cb022a 0x2e409981f08967 0x18ce0e182308c63 0x12da31ac19104c1) (w 0x163231bc4cf0a6a 0x2ec1894639847a 0x7760fd81dc8c77 0x18f614882970625)) (q (w 0x452290c62f0a41 0x8e430b462f8c6e 0x12dc12e81150c2f 0x133c24d849509da) (w 0x13a4276449b8996 0x13a61ef84088997 0x45a31fc431084d 0x112a320c25f0c1a))) (q (q (w 0x146c28c4643875a 0x1372323c4f30c8b 0x189c1ba44938926 0xcae193832a8c93) (w 0x97a325c13502f9 0x1254267464d8c8e 0x193e2788171099f 0x1112328c55109b5)) (q (w 0x194427646538c36 0x138232bc1e10cab 0x12e40f08659892e 0x14262a385088cb7) (w 0x197e183865d896a 0x12d2283c5510a0d 0x19640f145518926 0x126426946618972))))) (q (q (q (q (w 0x134e09a81f28933 0x12e2331c36704f1 0x153c25f4497892e 0x131225cc12909ce) (w 0x1404248c1290922 0x10c422744bf84e2 0x139e219844e898b 0x22332c2490465)) (q (w 0xb941884667829a 0x19ae0a783d08cd3 0x4a2336c19d04d1 0x10c422543dd87ba) (w 0x137630884dc8cdf 0x45a308c1cb03d5 0x4d430846718cbe 0x4d41fb839c8c23))) (q (q (w 0x19d609a81828ce7 0x16262d9823d0b11 0x45a1c3c3a3070d 0x12e410146778c2a) (w 0x5c431b81168407 0x102c14c83b28973 0x6d411843b3881a 0x7040f64679848a)) (q (w 0x1254299467b816a 0x19fe0c782608cfb 0x1a060e481d10465 0x120a26ec4dd02e5) (w 0x425e86838a9a 0xe8422146858252 0x5bc309825e8d0f 0x121424180008d13)))) (q (q (q (w 0x78431584468907 0x13b411c825c890b 0x7ec2bc462b8466 0x7f4222468b83f2) (w 0xe2609783888d1b 0xf5226fc49509bd 0x982347c0470092 0xe8c223469183f6)) (q (w 0x1a561ef83ce8d27 0x11d224ac49509e1 0x125429946978856 0x14ce1ef8474892b) (w 0xd34331c3630cc5 0x3cc17283548d33 0x97432a81de8d37 0x1a7e0e784788d3b))) (q (q (w 0x11e234bc3d70d2d 0x11d2350c3570856 0x1492351c47b03ae 0xd5c34b44df89be) (w 0xbe617c82ea8a4b 0x176234bc3a90811 0x92423c46a5885a 0x16640c7855e8d4f)) (q (w 0x7f42e445538aa6 0x1aa617183548b33 0xc52291c5470a45 0x9e2355c021004a) (w 0xac415246ad85f6 0x112c0e984508d5f 0x1ace19084448d63 0x7ca35ac3b10895)))))) (q (q (q (q (q (w 0x124c0ef46b7827e 0x9bc0e8826c8d73 0x434184f884db 0x109c2ea44f984e2) (w 0xfdc1fa837e8d07 0x6b60d686848d77 0x8da35ec1c303e5 0x19341b946bf8386)) (q (w 0x1b0616583768c9b 0xc4229bc51b0a6d 0xa841a846c385c6 0xcac31d46c586ce) (w 0x1b1e18f83728c77 0x1b2618a82930621 0x1b2e22e82e30bed 0x1b3615a82bb00f5))) (q (q (w 0x1b3e089865d0609 0xabe1aa82af069d 0x10a2368c0a90225 0x6dc0f646d38386) (w 0xa64148839c8dab 0x1b5e1be8422873b 0x1b660ef8551022d 0x97236dc1d1089d)) (q (w 0x194c12e46dd8486 0x1b7e08e826a8ca7 0x8c2370c3a1081d 0xdda371c1cf03ae) (w 0x38c08946e58c4e 0x2a418f865e8dcf 0xf8c1e646e98da2 0x146629b85188dd7)))) (q (q (q (w 0xf5229bc1c30849 0x196428546ed8546 0x8e411a465983be 0x15462a881de8ddf) (w 0x1b42378c1c9089d 0x45a379c51d0976 0x44a32ec3050cba 0x197c08946e58dca)) (q (w 0x1afa37ac0b30cbf 0x7d432946f782a6 0x140628082708df3 0x44a37dc1b9084d) (w 0xd5c1b946fd81ba 0x136e31684da8dff 0x1b72285c51b0a15 0x138a316c51d09ea))) (q (q (w 0x8c18844e389ee 0x8409f430f861e 0x10a236ec1eb03da 0xdf4380c423039e) (w 0x1c1605981128e07 0x1c1e28a85090609 0x9c236dc6db08f1 0x10cc21244fb89f6)) (q (w 0x1c2e1d3844a8e13 0x198c386c43108e9 0x1bee21986fa8e1f 0xd3227fc4ff04e1) (w 0xa8434c47118542 0x1c562a284408e27 0x120238bc1cb08ed 0xbec1a6471987da))))) (q (q (q (q (w 0x1c7607a83548e37 0xd3238fc0b303bd 0xd8c23a4721878e 0x18b6316837286c7) (w 0x1c8e223861b04b9 0x8da392c0910011 0x804329472781ba 0x7b401081ea8e53)) (q (w 0x1cb6107844e8e57 0x154a354c3710d51 0x98c308455384b2 0x1236246800084c7) (w 0x2247c48f0001 0x12240004487890e 0x624580008913 0x4a2245c4bd0251))) (q (q (w 0x13f413841298986 0x129e2a384a684e3 0x12a224fc535093d 0x13dc25544a98a36) (w 0x12c627b84b08957 0x132225ec54d0a05 0x153c24344c38a9a 0x12262a08488890f)) (q (w 0x2264c54109f5 0x14b413840018a5a 0x1236288848c84e3 0x12ba27bc51109fd) (w 0x13ac26c44af89d6 0x123e275848e89b3 0x562275c23d04b9 0x24c35b44fb808e)))) (q (q (q (w 0x56411b44fd800a 0x140e003809709ff 0x111a288c48d09ad 0x120228dc4b50c32) (w 0x2bc247452d87de 0x147a29ac1170162 0x186c2234541891e 0x6141d0854784c2)) (q (w 0x11ea2a6c40d0812 0x56435f454f8492 0x186e05486ce8c23 0xc1235fc2830629) (w 0x74004472f8156 0xc84054865c8e63 0x1cce04780088cbb 0x12fa39ac0bb0011))) (q (q (w 0x11e21ecc3db07b2 0x10e423a43db83a2 0x1cde06e87048873 0x8ca27ec09909f9) (w 0x21c24747398356 0x1cf61d483948e77 0x102239fc1cf0465 0x102a148c2950522)) (q (w 0x187a3a0c40d0532 0xb7c211461f87e6 0x10bc2204743886a 0x1d1e21b84248e8b) (w 0xc0c183808305b5 0x1d261ef86a28107 0xd823a5c25304d5 0xf321b0c4c90a1e))))))) (q (q (q (q (q (q (w 0x13a21f0c3e10542 0x30435f44c987da 0x974323837289d3 0x1afe1b884808a1f) (w 0x1b0a3a6c0ef0d51 0xfcc240474f817a 0x3d415183508ea3 0x1d5612684788ea7)) (q (w 0xc123abc24d08ed 0xa541cb4759882a 0x92411a475b873e 0x1d7e12682328ebb) (w 0x8ca383c70706e5 0x8f4326476181e2 0x1d9612984768ec7 0xdca3b3c1d70849))) (q (q (w 0x72c11a476986be 0xa04189476b846e 0x1dbe32481128edb 0xa5e14b829b0991) (w 0xd4204cc0990a05 0x70c0f544c9854a 0x1dc61af83748a07 0xd961b4836504f1)) (q (w 0x11d23b9c0250275 0x1dcc1ca477587ca 0x7240f84773872e 0x11cc11a477783e6) (w 0xca4192827888e7 0xcc41978278864b 0xbec15a86048ef3 0x181610c8450856b)))) (q (q (q (w 0x11ea3bdc23f04b9 0x82c226477d84aa 0xa84375477f8876 0x1e0621d87548dd7) (w 0x1e0433183ab0d61 0x11ec11583d28d63 0x11fc15086c507c6 0xfcc1c0422b8dd6)) (q (w 0x8ae11584810dd7 0x113a3c1c1c103e5 0x6d411947858416 0x1e123c4c24b0f0f) (w 0xba421447858866 0x1e3605381128f17 0x1e3e15c82b10699 0x7c23c8c3670e19))) (q (q (w 0xc9209cc0b90272 0x1e3e17183710f1e 0x109a3c9c1c30465 0x1e423cac433037a) (w 0x1e023c7c3250f1e 0x19141ba47918cc6 0x1e6610b844e8f2f 0x1b723cdc1d108ed)) (q (w 0xc061479d8386 0x1cbe18f872e8f3f 0x10e6331843904f1 0x14d608a80e10a69) (w 0x10023d0c1d70465 0x73c23e47a38a32 0x58401a868488fb 0x5862a28372806b))))) (q (q (q (q (w 0x45a20cc41903bd 0x47c13545458166 0x1e9e109826a8f4b 0xc423d4c0f50ded) (w 0x8da3d5c2e7017e 0x13dc29e47ad838e 0x1ebe18e83768a7b 0x1a8a38ac71506ed)) (q (w 0x146420147b187ca 0x1ed616586c10f67 0x113a216c42d0ca5 0x29c36c47b78876) (w 0x1eee21b84788f73 0xdda3dec43708ed 0xacc02747b38f66 0x8404980088567))) (q (q (w 0x104c1dc837a8f7f 0x1f060a883d08773 0x5ba3e1c14d0469 0xd7c31647c5828e) (w 0x90c1af864c8c5b 0x16a610085a88f8f 0x143a3e4c4590b35 0x168a287c3230402)) (q (w 0x3c411a47cb88ae 0xbf417a84228f9b 0x1f460a782348f9f 0x11e23e9c37d0f9d) (w 0x56c0c147d58396 0x19c605486708faf 0xcda3ecc1bd0461 0x1d1219ac33504ea)))) (q (q (q (w 0x9443d343378a7a 0x6441d185468a7b 0x1d1630c86248a8f 0x1c223edc29b04f1) (w 0x2541184709837a 0x144c1b947dd846a 0x1f86331834e8fbf 0xe123f1c12b02e1)) (q (w 0x4ac24245218a42 0xe561ca839f0742 0x1f960a3849902dd 0xd3a156c2ad05a1) (w 0x9823f3c27905f6 0xa4c14346578cae 0x10a2143c3150622 0xb8c38047e985c6))) (q (q (w 0x5760ae86848fd7 0x7c23f3c2af0fcd 0x7e432b47ed826a 0x1fbe09d839e8caf) (w 0x1dda3f8c36b0b09 0x130c24547f3827e 0x184e309816c8987 0xf4a3fac3c70e35)) (q (w 0x1fde15083510572 0x7e00e801f073d 0xc54188827f0fcd 0x1fe613f83128fcf) (w 0xd423f2c7e50a39 0xbde38e82eb05ee 0x1f823fdc3210c49 0x10223fec27905c2)))))) (q (q (q (q (q (w 0x1f6c2264409875a 0xf8c38b47db8392 0x1f3c21884250fb6 0x1bc621884250de2) (w 0xac61e782b107a9 0xec238bc0590ab5 0x2cc18247db8536 0x16bc07185848fff)) (q (w 0x16dc071858c9003 0x200e05986d88b1b 0x16fa402c2e30845 0x20261ff88078322) (w 0x202e1fa81510305 0x20361eb83570a9d 0x5fc0be80410e61 0x1f7611a87dd0e63))) (q (q (w 0xfa2407c1d30849 0xade205840f056e 0xe7a0b0c1610889 0xdf41cb43e986fa) (w 0x7240e882309023 0x205616585d29027 0x102a40bc6bb0849 0xb9c143481987be)) (q (w 0xd5415782a49037 0x207e09981f2903b 0xdfa352c6a50ba9 0x9aa410c3ed07de) (w 0xae41f34823848a 0x11e423b814f104b 0x13061fa84c0904f 0x171a414c14f07a9)))) (q (q (q (w 0xba4213482b884e 0x11dc4128478905b 0x30a417c1d3104b 0x602418c311061e) (w 0x60200fc01f026e 0x11fc419c01b0042 0x20d60f881eb0e4a 0x113a41bc66308f5)) (q (w 0x20ee22688398fb6 0x75c37180470465 0x10c0ad483d839e 0xe8c1ff415b8302) (w 0x1f3612787cc907f 0x198a420c24904d1 0xfbc34b48438756 0x21161b581228d2f))) (q (q (w 0x198a3abc43b0ead 0xf7c23b43ad875a 0x212619f8480908f 0x11e2425c2cf04f1) (w 0xa4c30f484d84ae 0xdc43f3484f8536 0x21461be86f08fcf 0x114214cc2990769)) (q (w 0xc7c2bc4853841e 0xc8c2b74579863a 0x15e62bc85e110ab 0x5f22f0c1cf03d5) (w 0xfd424048578086 0x216e1b8831290b3 0x13a42bc8570301 0x53439242bd857a))))) (q (q (q (q (w 0x120242ec233046a 0xd5c1a7485f87ee 0x864123826a90c3 0x21960a786e290c7) (w 0x36a21ec43d04f1 0x36e3bc8217013e 0x180a01fc03f0565 0xfb41f042b386e2)) (q (w 0x180e1fa866a87c3 0x215229ec11d0a79 0x474431466b863a 0xd8e21a836290ab) (w 0x207a40cc3ed1031 0x14064481f8182 0xd9c11540c7818e 0x31e09080c68193))) (q (q (w 0x3de001800501ed 0x13da115c3f70ce9 0x94c13442d785ae 0x56e0ad817c8ceb) (w 0x602431c20704d1 0x178a433c0530256 0x6c0f8486988b2 0xe5c3ad83b490d7)) (q (w 0xf340258154872f 0xe4c212486d879e 0x21c60eb844c90df 0x21ce2f483a30bf9) (w 0x8ca43ac08f0465 0x91433c887789f6 0x21ee0e1880e90f3 0x91433c817504d1)))) (q (q (q (w 0x21fe1d0845290fb 0x22060a783f50fb9 0x123a187c2e3061d 0xd42441c0e101be) (w 0x6d443c488581e2 0x222607a8236910f 0x8da38ec2a30e39 0x6d4117488b836a)) (q (w 0x1bac1e9488d8496 0x23c11b43d387a2 0x140c01081ec8dd7 0x6d40f6488f8386) (w 0xc52449c0211123 0xa4c356489586e2 0xce2356c311062a 0x7443542938526))) (q (q (w 0x225e099818290d7 0x2222076c0ed1119 0xfd41ea4889836a 0x223609a81ea87ab) (w 0x1212430c2d310c1 0x12160fe83210156 0x1aa23d0c7a10a6d 0x7a354c0470096)) (q (w 0xc6425f401f88fe 0xaac0b18145051a 0x97c130837706ea 0x13b4289806700d2) (w 0x1a625b860b093e 0xb420b1c1d103d9 0xa36205840f07ca 0xaae2e7812f0b3d)))))))) (q (q (q (q (q (q (q (w 0x48a205c1b703d5 0x11e224fc1f10172 0x101c2298779108a 0x684135847707ca) (w 0x12fe129843b04d2 0x9e244cc4310899 0x924118489b859a 0x1a561f68694913b)) (q (w 0x16d225fc215097d 0x15ba44fc45d08b6 0x16c22b7c0b3014e 0x1682450c5690152) (w 0x16862b785670152 0xb8c15786ad069d 0xa6c15946ad86e2 0x2cc0f04295852a))) (q (q (w 0x5b401c815c9147 0x104c1c2403982e2 0x6f43a344138886 0x137e26f83848887) (w 0x7aa452c19104bd 0x2dc39a48a7841e 0x20f443a80088e6b 0x7ac0f6802103ae)) (q (w 0x19da454c1cf03a6 0x14fa455c18f00b2 0x70c21344d989b2 0x1aec1e481588a7f) (w 0x22be07a8008915b 0x5fa458c12f0709 0xe9c22648b382a2 0x161e0718586916b)))) (q (q (q (w 0x113a45bc3f10901 0x19b245cc433042a 0x1a1a45dc1cb0392 0xcec21346878856) (w 0x22fe3058114917b 0x230630582250225 0x44c25a821d0d71 0x1ae612b87ba843b)) (q (w 0x230e2d8845d0bbd 0x11e2462c3670ef1 0x21a42d848c78862 0x5cc08881e290d3) (w 0x232e10a826a9193 0x1d0444dc3631135 0x14ee29d842e919b 0x233e02e805b0919))) (q (q (w 0x23461ef83ed0819 0x7b2469c63702dd 0xb34425480f901e 0x18843f181f09097) (w 0x97c32084ed0146 0x23560dc86dc8fc7 0x7ac42b88330e49 0x22f23f6c1350fda)) (q (w 0x1e6a419c1b9086e 0x215c41a479b83a6 0x10e61f08438906b 0x226245ec0b50011) (w 0x20e23edc4c50fb6 0x1d1a41cc77f0876 0xb3c20747478372 0xf5c38643a98752))))) (q (q (q (q (w 0xe8432683ff06ae 0x235e2628899062e 0x23660e581d103d5 0x7c23c5c1c50f15) (w 0x236e08b812b0146 0x23762f984570c01 0x15fa46fc1fb04b9 0x14440d948e183f6)) (q (w 0x92c39c81dc8a23 0x147427181810256 0x16aa39cc5bf06e6 0x118c32948e38f96) (w 0x239611982390ca7 0x150c12e846d0889 0x77432884ed11cf 0x4ac0fd88e50356))) (q (q (w 0x115c2e141dd8302 0x17640bf814f03ba 0x5fc0a788e30e72 0x3c40bf814f11ba) (w 0x77418e88dc83bb 0x776093817f029e 0x200c30581ab0c55 0x8d2315c1fb0a8a)) (q (w 0x15143e5814f0496 0x146a39cc51d0976 0x103c0fd85450742 0xb0440a85bf0b3e) (w 0x146e029873906ee 0x146c2e5862b0b55 0x146e2eb80f100a6 0x175a15ec2bd021d)))) (q (q (q (w 0x77428d862b863a 0x63c34841dd824e 0x13b430585448a37 0x1a4428d85be8d23) (w 0x165c2eb859f0e2e 0x1cec3ff41dd83ba 0x140402a80570e0a 0xddc178835b0592)) (q (w 0x1864322844506e6 0x13cc348860b0a0e 0x7ec13084ed09de 0x15e314837680ab) (w 0x6142cf80550b7d 0x77431585d70bb2 0x51c095816a80ab 0x374051823503e2))) (q (q (w 0x97c08a81170472 0x77627a84990976 0x146e1d084630881 0x20d409986671115) (w 0x103a348c0f10cf6 0xddc16088150a36 0x77428e854b06e6 0x146e3488597031e)) (q (w 0x6040bf81330ccd 0x146c02987170b2e 0x146e2eb85bf0cf6 0x3b6004814d01d9) (w 0x3b228dc51b0bb1 0x1752076c6310cf6 0x3b40d1469188aa 0x11542e340ed8a36)))))) (q (q (q (q (q (w 0x15431580ec8a37 0x11b41b94739824e 0x144c236c44504ba 0x12d4305861909da) (w 0x13b42a1846c8e77 0x11b627086510c8a 0x200e2a288671145 0x8e426a842d0365)) (q (w 0x6ac04282330002 0x77c06e80370022 0x2cc2a287051146 0x15540fd873b08da) (w 0xc742ac85630436 0x135612582328003 0x49c2acc0f10f11 0x1ce639c85610002))) (q (q (w 0x13b4340860b0e6d 0x1e260fa818504c2 0x602a80010ac1 0x202ac62b06e5) (w 0x972000c7390412 0x13b438283730202 0x138432884970c8a 0x20d622a85a68e73)) (q (w 0x6f411b814f0f95 0x2c405780348f97 0x37408a81130206 0x12c422a85a70f96) (w 0x1f1c1b9851d0976 0x7fc2bf835f0486 0x169a01ac31d03f6 0x15fc12187cb085a)))) (q (q (q (w 0x130422b858a8207 0x14c0c2812b0f8e 0x40c2a288031146 0x1cdc18e846d0e76) (w 0xd439d862d0afe 0x103c2fd4035863a 0x9841d083fd030a 0xb0430c84ed088e)) (q (w 0x44c37284b50c16 0xd601a85d88207 0x10b6000811b0bae 0x122624484ad01d1) (w 0x44c096805b010a 0x4b645181df022e 0x2cc39d846d0c5a 0x12b618e859f03f6))) (q (q (w 0x175c258c21b0bb2 0x10b62df842d0b2e 0x1cde004814d1111 0x1cda333c667046d) (w 0x1bf239bc6310cf6 0x18dc0b946fd8146 0x51c3e5c1170c6f 0x7b411b812b0146)) (q (w 0x37c342486783d6 0x45c089805b00ba 0x12ec0da81ed0146 0xdcc0c581870a3a) (w 0x165c2c2835f0f8e 0x61e2ec831d0e6e 0x175a0c5c4550bf9 0x17ca342c11b030e))))) (q (q (q (q (w 0xb4c415473788b6 0x28c0eb830508aa 0x20ae2e581ed0466 0x20aa444c1c30a35) (w 0x12ec44481ed0dfa 0xdcc28985070a3a 0x172c2c1835f063a 0x46c21686850b92)) (q (w 0x1e24401442d8002 0x86c256857f0afa 0xc74316873b08da 0x15f62df820903ea) (w 0x2cc08180dd0d01 0x40e2e5831d03ea 0x16aa2c1c45b0be9 0x175c2be81030412))) (q (q (w 0x6000811b085a 0xb6c07484af0a09 0x6042cb40e9810e 0x614029812b02d2) (w 0x21604285108207 0xcbc0b4c2eb06a5 0x6ec087844f007e 0x92c04f81bd039e)) (q (w 0x165c0a785d0807f 0x234c2a241818e2e 0x1354180803e85b7 0xfe07880010236) (w 0xbae05985510e09 0xfe0008217007d 0x17c2197c0590c81 0x1612216c45708aa)))) (q (q (q (w 0x1e5434842438486 0x12be2ec80010692 0x113c16983170e0d 0x2cc26ac4330f2a) (w 0x15f60a7876a8a23 0xafa288c5110d21 0x24166802700d6 0x1de409e82850762)) (q (w 0x34c035c33101ae 0xdf40a783c302a6 0x20b4227844d068e 0x10cc3ca8709046e) (w 0x11542c5858f037a 0xc04288835f08ae 0x401f8127095e 0xf0c0a9806a850b))) (q (q (w 0xd1c1be80a3029e 0x8dc416844f089a 0x10cc3ca870909aa 0x11542d185a7037a) (w 0xa142bf835f08ae 0x49c25780010602 0x17640008217007e 0x75c069844e807f)) (q (w 0x1ae108823303da 0x6d40f680b90011 0x844142c67b01ea 0xafc0da806a857f) (w 0xfe000803f00d7 0x2215fc21709a9 0x1ac00042cd907a 0x1ae0c7832e8003))))))) (q (q (q (q (q (q (w 0xcbe11a826502fd 0xc5c24180870609 0x73c102844f09ca 0x77c01b81430022) (w 0x2cc2a2870503c6 0x4621f81ab04b2 0x1762102c31d06e5 0x154257c58506be)) (q (w 0x139640a855a89ab 0x181427283a70b9d 0xe9e1ba8373062e 0x4bc1d3835f0b09) (w 0x182c249851303c6 0x14460598545096a 0x1c5c28881bd0b4d 0x22ec27245118356))) (q (q (w 0x442cf45f586ea 0x144c25d84e30a0e 0x6f42c740118a3a 0x165c00885f506be) (w 0x86406584550a22 0x51c37140118bb2 0xc5c097844f02e6 0x133c2898373074e)) (q (w 0x8642a284b70c16 0x14461228232874f 0xe9e38b83a70b3d 0xdd427282450cd9) (w 0x60439342198432 0x12ec2cf85450e0a 0xe9c2cb82190a3a 0x4425785d908ae)))) (q (q (q (w 0x165a008c121023a 0x1c5c0c080dd065e 0x167c2a2870500a6 0x147425d85d908ae) (w 0x48408e801109aa 0xfc0c0c1b50023 0x2e4166872c8433 0x19ec10c81ed01a6)) (q (w 0x86601f8011041a 0x1c5c06e86670b2d 0x147425d81170226 0x2e40f680a309aa) (w 0x47410c81b503da 0x44106867b0242 0x6f42ea4011807e 0x4762ec8455007f))) (q (q (w 0x77a081c1030a89 0xd42cb421989b6 0xb362df821b095a 0x42608481050465) (w 0x1b340c2864d0a35 0x147425d854500a6 0x176441a835706e6 0xc5c17d80d706de)) (q (w 0xcec0938795089e 0xcfc11981d70472 0x35e008811d0212 0x165a0c5c2cd0315) (w 0x62c30080350962 0x75c21380d70b7e 0x42419d833f0466 0x1a0201ac011023a))))) (q (q (q (q (w 0xd60088035067e 0xd206bc5830bfd 0x14440c080018002 0x60088001067e) (w 0x460fc80ab0d39 0xbec01ac29b0665 0x159a084c44f089a 0x15aa08ec68b0b52)) (q (w 0x15da0c0c68b0b32 0x10ec3cc418b88aa 0xbee24a83fe859b 0x191422286a106e5) (w 0xcbe27784f30c32 0x97c0ff82410251 0x19fa1b7c1910c6a 0x63c27a81dd03ea))) (q (q (w 0x17e41ef85f283bb 0x12ec0818260874f 0x7b2081c47f09ea 0x10ec41244958412) (w 0xb32258c24d095b 0x12c41f284db8ef2 0x136a258c47f0002 0x11fc00084b107c6)) (q (w 0x174422d85d48963 0x4258875689b7 0x21dc11844b188fe 0xe8410b844c8a23) (w 0x97c278867d1012 0x116c2fb451b8322 0x11ec19f82328acf 0x1e0446282cc8b1f)))) (q (q (q (w 0x3c439f84788b33 0x1a0a2d4c36b049e 0x1114169841b0856 0x6ac286854b0ffe) (w 0x1ce40f081df0206 0x161405981fb063a 0x11e2081c59f0bae 0x16a408145f58dc6)) (q (w 0x11fc00084b10b7e 0x12c1e286ae8963 0x11ec17c8353078b 0x93c0788479118e) (w 0x144217cc7cd06d6 0xa8c1e84605836a 0x1e1a333c47f0c5b 0x1cdc2fe4285850a))) (q (q (w 0xa1612682848d0b 0x824258847f0002 0x92c39f44b18962 0x1a861b885cc8d17) (w 0x12cc27644b18962 0xd6428044b384c2 0xd5c1ba46af86ba 0x176e22d85da8d9b)) (q (w 0x1aa37ec1b50929 0x22c2393c23f0166 0x176239bc3790742 0x167c2d7855b0e4e) (w 0x87c0b747278b9a 0x156c0c7806b0e73 0x2cc2a284b7099e 0x146c2d2473f8e2e)))))) (q (q (q (q (q (w 0x1c34299823907ae 0x168c2d38431118e 0xdac39f845f08ba 0x173409385af0a37) (w 0x1c9e25885970e4e 0x16bc3c3c4590bb1 0x113439b85ce8f13 0x10c442886f103ea)) (q (w 0x13b42e885d504ba 0x182c22f845d0a46 0x161411e86e7096a 0x1e242d7859f0166) (w 0x1c9c08d87378b2e 0x167a393c4b10b9a 0x165c2e685af0e7e 0x2334468473f8962))) (q (q (w 0x46c08185cc8f33 0x1c9e2df87270e7e 0x80a39fc4b10b5d 0x9840b882410286) (w 0x80e26884f304be 0x117411c88c70ba9 0x2132401c7170fc6 0xb34198828d0892)) (q (w 0xdac40181850aa6 0x165c108847f024e 0xa36393873f0f0e 0x1de42e983e50e1d) (w 0x175426288d70662 0x97c278867d08ba 0xf961088585047a 0x13141ef83310e1d)))) (q (q (q (w 0x117c278c5d50ba2 0x20260c885d308ba 0x34c40ac1b903d9 0x13c410885f7098a) (w 0xf940c8845d08be 0x165c3c3828d0236 0xa3639f87270422 0x1a242768227117d)) (q (w 0xa2c04144f184be 0x20e24785050d5e 0x1abc051862906e5 0x7fc095849103e2) (w 0x9840b8824103ea 0x133c39c450584be 0x88408a4629896e 0x13c438b87278c52))) (q (q (w 0xb0438a47398e2e 0x2064468842b0742 0xdac22f855d0a66 0x158418e84590ac6) (w 0x1ce40c2818f0aa6 0xa342d785cd024e 0x1612093c4b10b2e 0x11740414553847a)) (q (w 0x1b9c1bb8359015e 0x175c2c2831d0ec6 0x1914278805d00b6 0x13b4279860b0a0e) (w 0x1e62041c55304be 0x17642ea85d107be 0x174c22c845d08be 0x1742278c18508fe))))) (q (q (q (q (w 0x13c22a9c5d311a2 0x49c08d80830322 0x12c42e685970b5e 0xb3c44d411b851a) (w 0x46c2df412787be 0x63c3f1411b86e2 0x1f1411a428d80b2 0x1ac25b8239099e)) (q (w 0x1c5c2cf80b30a8a 0x1a42167c55b031e 0xbe42ec88670386 0x165c07882110cf6) (w 0x111c0d186e085f3 0xddc0fa85d30582 0x16a418e80ed0d82 0x14742a582f90bae))) (q (q (w 0x156c07882cf03ba 0x165c23f85cd0e2e 0x13dc18c837281db 0x4a416282c90d5e) (w 0x9040fb80690922 0x182c03588ab0a26 0x167c2a2818f0166 0x173438b855b0b0a)) (q (w 0xaa034c0ed0b2e 0x19424e82c9028a 0x384058848700ce 0x45c25980df01fe) (w 0x128424b8239022a 0x10fc1088203051a 0x63c2e681db0196 0x13b4282402b8b2e)))) (q (q (q (w 0x14d425b860b099e 0xc741bb82c90d5e 0x147401585d700aa 0x156c2c2818f03ba) (w 0x3b403485cd0e2e 0x1954451402b8b2e 0x19e0de851080cb 0x42c22782bb0ef1)) (q (w 0x85c125868b021a 0x1941304069813e 0x37e235865280d7 0x1752034c0f100d1) (w 0x17641af8455057e 0x16642c2859f0166 0x1a62e6811b00d2 0x176439d846d0259))) (q (q (w 0xc740fd80f90b52 0x2cc03485d70206 0x86c2cb85cd0b3e 0x3860da86dc80d3) (w 0x1742076c1b50ebd 0x2e437e40ff88ae 0x42e07980088207 0x69403b410d81ea)) (q (w 0x1b7445a80d500ef 0xf4021844f0dfa 0x4340da88a9046e 0x1a4081867b0012) (w 0x61a015c11b0056 0x156401585d7050a 0x1a410480690b9a 0xf60e785108057))))))))) (q (q (q (q (q (q (q (q (w 0x16da021c42d01ad 0x113a034c5fb08b2 0x36c3bc8031087a 0x35601587888063) (w 0x95c018836d08f1 0x146c018c2170876 0x165c08d80d50b5e 0x16ba06bc02b0b9a)) (q (w 0x63c40140db88b2 0x16bc1b580310ab6 0xac2cb811b01aa 0x22018c0d70422) (w 0x1cdc2e640d581d6 0x16e206bc0310056 0x20241f2410388aa 0x35c10887890b5e))) (q (q (w 0xc601585970062 0x233a06bc32f04c1 0x18a416182c705ae 0x88436781130dca) (w 0x8f43f8847a8237 0xf7c2e8412d8472 0x2bc08d845f0ba6 0x7fc0948727119e)) (q (w 0x8e411d812d01ae 0x187c2e740d7863a 0x189413d83a10237 0xbb417883030882) (w 0xa9c18e82c706c2 0x4b43a485d2825b 0x141c30c864506ee 0x13bc27985d50ba2)))) (q (q (q (w 0x193422e845f09da 0x1e1c1b580d704be 0x20c07c8459063a 0x49c2a940838b2e) (w 0x117422f85d50ba2 0x174c2ad84590bb2 0x20c0c78191030a 0x173401885af0bae)) (q (w 0xae1b885970056 0x139a018c4dd03c5 0x6f41194083842e 0x49e470859081af) (w 0x4b62cf81fb0bad 0x10920a2c47f10d9 0xac2df41878392 0x68e0d581e28057))) (q (q (w 0x8c20d2c4330899 0xb5427c41a38346 0x80e20f844c83bb 0x17c2108c4590b59) (w 0x90644f85b908be 0x12fc12082490959 0x1f943ae424b8056 0x95e1ab833f06e6)) (q (w 0x11e2142c5db0bbd 0x1a1418e8257007a 0x6140908717050a 0xdc4124884104d6) (w 0x165c015824b0482 0x160a01ec02b0426 0x115c2ff424b88aa 0xf412542578be2))))) (q (q (q (q (w 0x174201ec03d04ae 0x95e2d7824b88be 0xa162dd845f0be5 0x19a146c2531049) (w 0xac01e82570492 0xafe25d81148577 0x16ba162c1cb0ecd 0x11642da42c988be)) (q (w 0xaec167c5d908ae 0x166c22f85a28577 0xac122806685ab 0x11e201ec2bb007a) (w 0x11ea033c4371066 0x181215dc6450d9a 0x4840d342d78492 0x1e243a5802a85f3))) (q (q (w 0x198c3d882d08607 0xf7c23f88d10e82 0xc09d839c85a3 0xf441c081550d2e) (w 0x11dc19e8663086e 0x11fc168826508f6 0x4843c483df028a 0x4ee015803d0606)) (q (w 0xaa0aac6750055 0xc0c09d815505f2 0x11642ff413b8f12 0x40c2de415588ba) (w 0x84c09d410382aa 0x73c2c7413b8056 0x4ec12483df08ee 0x1a82168c02b007a)))) (q (q (q (w 0xb44122826b0002 0x84c015813b08fe 0xbe413440018056 0x4ec015824504d6) (w 0x601582130002 0x4ee01582530f11 0xb460f8849f0e49 0x5ac160879709a1)) (q (w 0x7ac0a386970256 0x10dc0e783d10702 0x11dc1ab833d0cc6 0x11fc1ef814508f6) (w 0x51613481850b2e 0x7ac051812b0971 0x1c5c134818503da 0x4ec2cb826b0242))) (q (q (w 0x5ae0158001041a 0x214c26a81550b61 0x51c33384070372 0x144c1b8818502de) (w 0x45c25b860b099e 0x28c06981210e2e 0x48410681f105a2 0x1de41c083e085a3)) (q (w 0xbe610688b50e5a 0xbe2181c5870b61 0xc0a17cc1cf0372 0x125c322811509aa) (w 0xc0c26881708607 0xb4409582f90e2e 0x61436f814502d6 0x9ac090871704d2)))))) (q (q (q (q (q (w 0xf4000820d0276 0x69c1b885970056 0x4ec13582690242 0xf60158001041a) (w 0x6d4395810d0465 0xf40a2c2450277 0x60158001041a 0x11e2015c4371049)) (q (w 0x5ae21d803d8212 0x9ac13481a10245 0xbe628986fe85a3 0x16da181c45f0ad1) (w 0xe8c08d432f88be 0x1b1c1ac83370742 0x9ec30c85130baa 0x182c16382c308ba))) (q (q (w 0x1b9c37286e9096a 0x16142eb88010ba2 0xb2208dc0a90b5e 0xedc41281cf10f2) (w 0x11742fb433d82ce 0x15b408d85b706c3 0x19c09d88c306db 0x15e412982d1067a)) (q (w 0x19e23081670002 0x4033825302d5 0xb2408d406782ce 0x81c033411b8ba6) (w 0x15b419185d680cf 0x19e1b8806682d7 0x5c2164c3230b75 0xcf624c84bb11b6)))) (q (q (q (w 0x9021cec16b06e5 0x11e43a4843705ae 0x69c25f839d06ae 0x47c28e81670002) (w 0xcf412a826904d6 0x9a408f81850e2e 0x19c12a820704d6 0xb5e1d187b480cf)) (q (w 0x1eda033c0670b7d 0xb242b4433d8416 0xf961b885788593 0x10b62b688010da1) (w 0x1a8421ec51d0976 0xdca220c1670002 0x11742bb446b895e 0x4ec3c4446d8ad2))) (q (q (w 0x21b4152413b840e 0x1c04783eb06a6 0x314084827705ea 0x22d41d583090666) (w 0x1cac396844d071a 0x75c46c81ed0dba 0x59c000847f0396 0xd7c2c042a58276)) (q (w 0x24c21381550b7a 0x1a841b98301018a 0x11040b3800107ca 0x72c0eb81ed0e56) (w 0x914152813b04a2 0x172a09dc2070276 0x4ec2df41558422 0x139402b406780ce))))) (q (q (q (q (w 0x9543d240578e2e 0x95612988c68277 0x1eb436983c90c21 0x31400384fd011e) (w 0x10c40848254854b 0xd7e22e85ae86a7 0x1e241a983e58baa 0xc0610783010196)) (q (w 0x46a197c32f0bdd 0xc7c29680570276 0x96403384610152 0x1e24180816711aa) (w 0xf7c436411b840e 0x14b41c0844187da 0xdb4103813a88f7 0x9041db847b00ae))) (q (q (w 0x32c12c806702ce 0x46c18080a9063e 0x1e7208dc78908c2 0x19c180c751040e) (w 0x115c2e8816704b2 0x17621b6c11b0bb2 0xdb61b684578d22 0xb4c23dc8ad0da5)) (q (w 0x8cc06e80470c36 0xc7c0e184810c66 0x81c16844918492 0x9240da823301e2) (w 0x12d420a8744893b 0x8cc06e86d10c36 0x105612485d7036a 0x174c20a820f01c1)))) (q (q (q (w 0xc7c0b387510b9e 0x96403384910baa 0x19c248849d09b6 0x32c08d836d04b2) (w 0x9ac08282d08237 0x8cc10388790e92 0x1792168c249036a 0x23521b6c5b308be)) (q (w 0x9414344158a5a 0xe72248c1f1062a 0x3741ab81130c4e 0xe4c214449d869a) (w 0x80a250c8a7093f 0xe3c15942038716 0xc2c1cd42b390a6 0x2014159844903d2))) (q (q (w 0x80e17184a10406 0xd52159c49f03d5 0x6e4159438b893a 0x12041fc886905c6) (w 0xe3e12c806702ce 0x109a224c8010225 0x1c843e7449d83a6 0x3dc140833906ca)) (q (w 0x1ab418a8311050e 0x12043a8849d03ca 0x1d4446a449d85c6 0x19c08d8415071e) (w 0x12721c7c16704b2 0x1c6c19c4415841e 0xc44004827f0092 0x79427486ad062a))))))) (q (q (q (q (q (q (w 0x108c213837f038a 0x21a4171841503a6 0x964033838f041e 0xec21c7c11b0196) (w 0x83c396844d0652 0x70c1808878882b 0x2fc06080088603 0x59c180838e893b)) (q (w 0x10521c7c25900ce 0x1c6220ac7510e32 0x127e120825900ce 0x1fca250c4550bb1) (w 0x40a256c777004a 0x1d44443438f871e 0x1d440b388868963 0x964033838f0967))) (q (q (w 0x139e0b380e089bb 0x13741c784e9840e 0x96403384b2871f 0x120441087468967) (w 0x124226ec25900ce 0x94c34f44f185c6 0xe3c26e849e8a0b 0xe3c065816705a2)) (q (w 0x127e38c828485a3 0xe441a9820303e1 0x12439242039132 0xacc1a9c38b069e) (w 0xd5c06080a305c6 0x1124305851306e6 0x28c2e680570276 0x96403384810406)))) (q (q (q (w 0x46c0658207102a 0x1b72101c38f05a2 0x28c12a82e306a6 0x144c1b983570182) (w 0x15c09d84490c16 0x96403381670b9a 0xf1c1c542b38146 0xfe42e682e30fd2)) (q (w 0x79405180cb02ce 0x46c06582b3041e 0x964033848105a2 0x16da101c203071e) (w 0x80c40a42b38d96 0xc4414983148407 0x80e10382028527 0x81c18b84c502d5))) (q (q (w 0x80e1c780cb0406 0x19c24083f30481 0x10521a9c20304b2 0x19c0b386dd039e) (w 0xfe4240439184b2 0x96403381670722 0xd5c28286dc8723 0x1124305851306e6)) (q (w 0x59c05180570276 0x16bc22e88728277 0x145c159867d07fe 0x11dc0c2837307ae) (w 0x1414129886306ae 0x4ec0f68491039e 0x81c1c8825900ce 0x11742fe413b9186))))) (q (q (q (q (w 0x83c3db42c98592 0x4ec18b83230592 0xb441c7811b0196 0x13a2065c3530406) (w 0x15ea065c0cb0966 0x2d436a411b88b2 0x16cc22c85ec8277 0x83e0b381a68407)) (q (w 0x1f6a164c0cb0ad9 0x2f427842d1841a 0xeac331825486a7 0x956106889905a2) (w 0x175a168c4bf093d 0x19c16482d104aa 0x1e2212ac78904b2 0x1d4412b42d189ba))) (q (q (w 0x1d2a1c7c25900ce 0x205202bc0570242 0xb2410680570146 0x173202bc2d10f12) (w 0x15e12a8057063a 0x19c02b820d06a5 0xf941c782c904b2 0x96403384b100af)) (q (w 0xc040c5425582ce 0x15c12c806702ce 0x139a0c5c0cb0af6 0x15c0c5820d04aa) (w 0x8363fb83ea8317 0x69a12ac62f02dd 0x96403381670a5a 0x38402b818b1082)))) (q (q (q (w 0x15b212cc05702ce 0x32c13582590242 0x81c0c580570492 0xa4c3fa87ce80af) (w 0xc3a065c2e3061e 0x744417418b86e2 0xb261f783a884b3 0x1e82168c09110e9)) (q (w 0xfdc3f64301836a 0xd4e1a28234861f 0x1d2a1c7c20710f9 0x32c1434391840e) (w 0x11742b440cb85c6 0xc0e18185728753 0x15b21e3c2071045 0x174c2eb85cf0ff6))) (q (q (w 0x20fc2988624882b 0x1246049881c8893 0xe5a24fc1c10011 0x16c2258c13507ee) (w 0x216402144b3863a 0x137602b8597097f 0x139e2cb819d04d9 0x1aec43d838f0a05)) (q (w 0xb3a1c7c4810b2e 0xc742f144e990b2 0xe3c274859689e3 0xc121c7c4dd00ae) (w 0x17ea26ec5b11142 0x15c2cb450588aa 0x146e42c859680af 0x15a296c2e30699)))))) (q (q (q (q (q (w 0x99c070453190be 0xf1c1c7824910c6 0x218c0bc867881c3 0xe3c07082490902) (w 0x94c43140e18482 0xf1e22e85b682f3 0x16ea29ac45d0b75 0x216407044b38966)) (q (w 0x21641bf874700ae 0xcda070c38f00ae 0x14c407043378c32 0x314047885c81c3) (w 0xb8c151838a871f 0x154e02f88b28a63 0x2fc21382fd0525 0xb9e17387ab038a))) (q (q (w 0x151a17ec0bf0cd1 0x201c0b645598402 0x140c0bd86e28abb 0x70c35d881710f6) (w 0x1bdc1bf830082f7 0x158609f86bc8603 0x115c240817b054a 0x15a615183f8854b)) (q (w 0x3bc23586f30ad9 0x15ce06e85cd0af2 0xc1426e80a90235 0xd5c1b985130a0e) (w 0xa8c1aa835105a6 0x15e415285cd059e 0x186420a411b8ae6 0xd3c1ab83730a2a)))) (q (q (q (w 0x71417484270856 0x3ac21e846a882b 0x173408d8009082a 0x46e2bc8457054a) (w 0x15a40a9820d07a5 0x1ada106c38101ea 0x1202152c1c1017e 0x8360048043041a)) (q (w 0x10c42c811b054a 0x2407a8300854b 0x46c15282e7082b 0xa8c051838a854b) (w 0xb8c17380090196 0x46c08182cf0d7e 0x4fc3c140cb854a 0x32c10680b5816a))) (q (q (w 0x118c326411b897e 0x2d420a420d88ca 0x32c08d848102f6 0x17ba08dc103016b) (w 0x119c326417b90b2 0x8342d9844908d2 0x1e1c2de420d88b2 0x165c0aa8191041a)) (q (w 0x2d427480b501c2 0x173205ac0b500d2 0x2d418b831d0e9e 0xd4205ac0cb0236) (w 0xdfc025853708e2 0x70c37b8233046e 0x151c100856c8197 0x7043af411b8b9e))))) (q (q (q (q (w 0x51c11c868882ab 0x7c2106c2370466 0x3b405a42a5827e 0xe2e24f823285cf) (w 0x13da20ac0f505cd 0x18941b7837305e2 0xb1c30c84ed0a26 0x1b9425a860b0586)) (q (w 0x105408542f18226 0x184c12f42e785ce 0x16fc0b5811a86df 0x1c1a08dc59701c2) (w 0xd541a882d306ae 0x1056151825686ab 0x173418e844986aa 0xb9c051811b017a))) (q (q (w 0x118e22e85c68237 0xd5c1b587630b09 0x117c2e882a306a2 0xf92233c1910b5e) (w 0xc742e6831105c6 0x119e2cb8467062e 0xd5c1b585890c99 0x46c23385be88d7)) (q (w 0x46e17380b501c2 0x7ba233c0e10b7d 0x11742ea81c5027e 0x15b445e80090b5e) (w 0x165c2a381f50402 0x173417e8008838b 0x7160e28317063a 0xc5c18e87ab0b99)))) (q (q (q (w 0x17a4174834f08d6 0x7142d9800908ba 0x64408d82e7016a 0x173208dc59708ce) (w 0x71618b831d0622 0x151c10082f10ac9 0x182c17c834c83df 0x1734367811305a6)) (q (w 0xa9405181ef017a 0x12406e854703ea 0x3842cb85bf01de 0xc0a077c5cf0236) (w 0x28c05e846d0a62 0x7bc256831283df 0xc5c18e83230b9a 0x13ba077c2e701de))) (q (q (w 0x1d8c12f8359066e 0x16bc2c2845d047a 0xb0c16380d50746 0x64423083a30f66) (w 0x2206ac5970b9e 0x35439981c5012e 0xb9c08d85bf01de 0x3562e980e1016a)) (q (w 0x3be0a6824d0469 0x46e1c3812b0eed 0x16b422f88590b85 0xe141dc883e83df) (w 0x131c28f8131032a 0x121c24781ff0916 0x186431284470906 0x145c28a86090cfa)))))))) (q (q (q (q (q (q (q (w 0xd42098c3a30a26 0xa961b98357082a 0x112405880af0261 0xc0a019c2a50066) (w 0x1b1419540b190b2 0xc4c18a82e30482 0x2c405e811b04f6 0x111c10080330b9a)) (q (w 0x18240b381db0746 0xa9428a86190a26 0xcc42c836c8067 0x544376403383de) (w 0x904098c3f50237 0x2f40e282e30702 0xc7419185cd0162 0x2d407080ef0066))) (q (q (w 0xb7c213403381aa 0x3be1fa82568163 0x7be1bf87470481 0xf5c1bc852107fd) (w 0x4ac0f783d107aa 0x3bc3988183030a 0x10402480070746 0x35401980f5008e)) (q (w 0x1e0a019c5cf016a 0x1e2c12040ef817e 0x240aa885906fe 0x55601980d5016a) (w 0x4ac0fa83790a91 0x7cc0f684290856 0x7be1d183e5084e 0x109c0f6842b0df1)))) (q (q (q (w 0x117407585e90b12 0x7140f785c10b66 0x254047809701e6 0x38401981550012) (w 0x3861b5834e8067 0x3ae2db845f02f5 0xcc06a80b501da 0x2d408680ea816b)) (q (w 0x154a019c03301aa 0xcc2eb40b587ea 0x3563e1838a8067 0x22075c1cf0fa9) (w 0x32c27f41558602 0x115a065c1c30e32 0x110412040ed81da 0x115c1c0803301da))) (q (q (w 0x552076c033116e 0xdfc167870105d2 0xcc065825682ab 0xcc45b80ed02aa) (w 0x42a065c0330e32 0xfb41c080cb0d1e 0x10e08180330086 0x3b6120810d0195)) (q (w 0xf7c1e683450e91 0x10c076810b87da 0x10e06580330702 0x3b612b88af0195) (w 0x25e04a80970851 0x32c021837f01da 0x10c38c80328087 0x32e23185ac8087))))) (q (q (q (q (w 0x2c2076c2d903b9 0x3d417b40b1886a 0x6443274155800e 0x7d443f417b8c6a) (w 0x1e60288078838b 0x16720c3c187089d 0x7f41ca41818302 0x7be140863a83bb)) (q (w 0xb22152c65b0225 0xfb43a042c3833e 0x3043b642c987be 0xb9e31c85c485b3) (w 0x1f72121c2430bb1 0x98412e81850472 0xbde1ef883685e3 0xbe63c980470c65))) (q (q (w 0x175a17ec60d1149 0x2fc00443018d4a 0x7b2181c1f3103e 0x60a19bc1b51026) (w 0x7040f480090036 0xdb600d8896868b 0x502018c12f0061 0x1784227438b803a)) (q (w 0x234c08b43b98416 0xc00380c4879b 0xbb404384f887ab 0x4c0a1815c810f) (w 0x5c40b780810076 0x12ec24c8117022a 0x1427e82868027 0x984009825e8077)))) (q (q (q (w 0x1f4089401389ea 0x6ca03ec0a5019a 0x181a040c42f09b2 0xe0408d40a58326) (w 0x50e0a788128237 0x57644781d30a7d 0x1baa0b7c5070609 0xdb406241938382)) (q (w 0x70607984908367 0x11321b6c43b0db5 0x12c0aa44158536 0x4740c0404b82b2) (w 0x12e025815682ab 0x1c2a0abc3df0871 0xeb423a41818876 0x55c26d43ad8896))) (q (q (w 0x61e218818682af 0xeb61c084310759 0xdbc26882390575 0x53c2cb82ab02da) (w 0x11740c282c10b5e 0x17540a382c90812 0x16fc378869502ae 0xf7c1d683ed07be)) (q (w 0x136a0abc181067a 0x6040ab837f030e 0x136c384825682af 0x1d5c2d7418186fe) (w 0x60437885d508ba 0xaee409844e830f 0x195a1d6c78108de 0xeb42d74409814e)))))) (q (q (q (q (q (w 0x61c37885d508ba 0x1e042d743ad8302 0xffa217c5d508ba 0x13b42978261038a) (w 0x5b419e82aa838b 0x10bc23781c50c42 0x51c0a785970322 0x16bc0c383d7075a)) (q (w 0x16fc37885d508ba 0x5b60c081570ba6 0x15bc2e6831f06a9 0x109c14a83430676) (w 0x7242cf856d118e 0xf04105821703a2 0x1ad43cd83810862 0xe04262866f0862))) (q (q (w 0x55e0ab818102da 0x1e420b6c43b0575 0x136c12b866f0756 0x117435885ae8303) (w 0x55c0c088510baa 0x60609685be82af 0x61e19080a90609 0x12ec12e86170da1)) (q (w 0x72c21341c589ea 0xff41bb429583ae 0x13b4289844704c2 0xaee25a860b0c32) (w 0x6921d5c1d110e1 0xd2421441a5842a 0xeb60de82c50466 0xe2e0bf838b02f9)))) (q (q (q (w 0xdd21fec1910811 0xfd417844098596 0xa8430142f1829e 0x1de40b6442987c6) (w 0x10020b6c14f0852 0xb2e1658409101a 0x11da200c1cf1049 0x114a204c24d0dc6)) (q (w 0xf7c27d44298ef2 0x10be3cd88130d02 0x1d7c3538343084d 0x120221cc1bd086e) (w 0xa8444244498002 0x20843b385108897 0x58a226c1bd07da 0x4cc06a4163836a))) (q (q (w 0x356099810d02c6 0x35606a81b503e5 0x215c0c1805f0351 0x6c077838e82c7) (w 0x10411740ef81aa 0x6c0778009029a 0x74406a81e503ce 0x8be0a6881281df)) (q (w 0x3740ae82d30c35 0x116c340838f0bee 0x8bc18185dd0642 0x74407784c10bde) (w 0x3540f281e70bf2 0x3be10582090aea 0x7aa0aec60f04b9 0x4cc45741e581de))))) (q (q (q (q (w 0x3540c9823703ca 0x1041a241e5836a 0x1b4a0f3c1e90306 0x140c09a87bf06fe) (w 0x3bc2b3814d029e 0x7940a785ef01aa 0x954110868881ab 0x45410f82fc81df)) (q (w 0x2072077c19101de 0x26600380f30132 0x3620a6c36b1109 0x9cc0f7402f805e) (w 0x7e4053867681b3 0x7a60e4826a83cb 0x8c406e814704a9 0xbf408a41ef841a))) (q (q (w 0x8340f780dd0472 0x1e8c1ba41ef8322 0x836283872e83f3 0x1d5c21d83e30851) (w 0x193c33f4217842e 0x104a0c7c18f00b2 0x20a210fc5290a96 0x59c1fc422f87ea)) (q (w 0x95640385d28463 0x22139c5a90245 0x81c0a242d185a2 0xe041e78240828b) (w 0x73c0f5888d02ea 0x11fc21b879b02f2 0x108a0bac14508ee 0x94c0ba42fd8676)))) (q (q (q (w 0xc0e05c884482eb 0x45a0fcc4e503f1 0x202c02984e50c92 0xd141818008868b) (w 0x28c20581790336 0x73c146839103e2 0x3ac1ab82530cda 0xaf2181c20703d6)) (q (w 0x23c04581d908de 0x6dc09d81ed0246 0xac120408b8012 0x81c33683e3036f) (w 0x9060ba814504a6 0x11fc23c84370235 0x41c06881228237 0x7b408d846f03b2))) (q (q (w 0x3ac1ab81f881a3 0x61412083e701a2 0x4cc336808b026a 0x81c0bc819b0606) (w 0x5d412983d70722 0x3440dc8360820f 0x22c08385b7036e 0x66c1818133026a)) (q (w 0xe4410381790cda 0x22e0a2817504a6 0x1efa068c1b90929 0xa541bf83470f82) (w 0x12c2083c47f058a 0xee440581b90706 0x46e1038135111a 0x7b40dc808b0205))))))) (q (q (q (q (q (q (w 0x158a0bac207028a 0x6de27885fb05ae 0x16dc2ab84b305ad 0xdc410181b708b2) (w 0x6140a2808b0bae 0xd20dbc19b033a 0x6941b882e101a6 0x51408186fb0f0a)) (q (w 0xc24069803c806b 0x6dc01a833d0876 0xf60ba820704ca 0x182c28984d510d1) (w 0xf0c0bf8053022e 0x40c16782c5020e 0x94446c814508fe 0x28c01e817904d2))) (q (q (w 0x5d401a820702ea 0xd61b8803d02f2 0xfac13b82b902d1 0x5dc022838307a2) (w 0x46c020808b0962 0x2f406980090772 0x67420581750c62 0x6e409a847f061e)) (q (w 0xf61038035111a 0xe7c1e184770205 0x6cc43580230fae 0x98c0a280c507aa) (w 0x22340dc81cf0816 0x11fc1878175007a 0xdc41038035026a 0x98c41d81b6806b)))) (q (q (q (w 0x139c137826b03ae 0x15c0b38207006a 0xc7c0558306806b 0x10604a8008807b) (w 0x92444e835301d5 0x15c42c82568117 0x31621d828c80af 0xd60a2803500ad)) (q (w 0x113202bc0ff0bb1 0x11ea069c481116e 0x40e00381930126 0x70c0f681d10f25) (w 0x1aec1c98560820f 0x40c0f98107012e 0x204a081c1c3000a 0x12041c9837f0792))) (q (q (w 0x41e0e181f303da 0x41e08381c3101d 0x236440b886f027d 0x46e24081c303ae) (w 0x46e08d81d1111d 0x12040e181d3102d 0x46c17c82d1111e 0x1854368413f820e)) (q (w 0x16fc2b685cd0322 0x7d409f85970ba6 0xb4444780b90182 0x46c3c982f901ba) (w 0x34e01a80d3020e 0x7aa083c31d0c49 0x141c3ac411b836a 0x9d416e87e0827f))))) (q (q (q (q (w 0x9e419282d8828b 0x3407d848882d3 0x33c0668221006e 0x12ac12e811700fa) (w 0xc1428684f50976 0xa4a0bac0a90d9e 0xb84213417786e2 0x93c3b04179886a)) (q (w 0x64e1b8852c82ff 0x11320d2c3f31021 0x82409d41b387e2 0x1e00381c08277) (w 0x10a0dbc22d03cd 0xdc40a24043887e 0x7061058838828b 0x151201dc0bf0075))) (q (q (w 0x2020ebc489006e 0x3340ef82f300fe 0xc8405581fd0d1a 0x150c28684e30956) (w 0xc5c0b7407f8a0e 0xc740b0408189da 0x79e14f866282df 0x8ca0bac32102e9)) (q (w 0x93402b84790686 0x136c21b825700ae 0x10dc21341f980ae 0x7e626d81f900ae) (w 0x1eea101c6470409 0x7ec3bd420784a6 0x175c0b585588483 0x9462e785d30ada)))) (q (q (q (w 0x169a0e3c1c71059 0x16aa131c59b08ba 0x21441d842658f92 0x72431f426f8756) (w 0xf9445c815684eb 0x15b4055835484ef 0x9d41a083430b3e 0x173408483e50efe)) (q (w 0xc5c19883290536 0x198c1f2843104ee 0xa4e151874c84ef 0x131213bc2770f11) (w 0x9d408442b984ea 0x10c41b882b90ef2 0xf9413b833b06ce 0x9de0e4810884eb))) (q (q (w 0x164a13ac2750f11 0x9ba15cc58108b2 0xeac0fc829b07be 0x231c386836d01d6) (w 0x9be13a83e50f12 0x175a13ac7ff0b3d 0x58a15ec5cf107e 0x62c2e6416382a2)) (q (w 0x16fa0c5c317063a 0x128a11ec585047a 0xa404e827d097a 0x129c06680cf05de) (w 0x45c32e84b50112 0x129c06740298642 0x45c01484b5001e 0x7f419080a70f72)))))) (q (q (q (q (q (w 0x2260e983da8053 0x27600283711035 0x6f626d81bd03f1 0x74646381d10989) (w 0xdc416f83270621 0xb463ba84c884fb 0x1f6216bc3f307d1 0x213c13c42d9848a)) (q (w 0x1642af42ef8fa6 0xc0e335872885f3 0xe5a184c27b0079 0xa741da430f826e) (w 0x141c27a88e6853b 0xdc438c43218a1a 0xca618e8768864f 0x29c3c681fd0aa1))) (q (q (w 0x53c045822e867b 0xaa615483dc8117 0x6e010801b0981 0xbda1a0c1fd03c1) (w 0x198c3a442f78592 0xdc07443458592 0x4cc09a8042868f 0x6d4409888c8267)) (q (w 0xc341ea4353829e 0x101c1048673116e 0x134c01a83d10352 0xfdc446813502fa) (w 0x24115804500be 0x74c21380ca808b 0xd41a980450126 0x32a022c4d3111a)))) (q (q (q (w 0x2404981d30dae 0xd41a9804502a2 0x32a022c88d09a6 0x134c022802305ae) (w 0x8e1a98135006a 0xd42ca83530195 0x1140dc8022808b 0x136c011c0350b2a)) (q (w 0x8c0dc81f8808b 0x75c0894023808a 0x24e16b85d4808b 0xb2a065c7e90ba9) (w 0x7e20d4c52f0a26 0x92444087dd045a 0x110a0ebc24901ae 0x209a0ebc1d70d76))) (q (q (w 0x75c0ce82d9086e 0xcfc3a841d78492 0x20943e8808b0702 0x6740eb82490d4e) (w 0x21940e781f88117 0xcfc044408b8116 0x96445b81d78d02 0x22c1348813029e)) (q (w 0x10ec13b408b8492 0xbfc04680a084b3 0x23410a81d8811b 0x96411988cb020a) (w 0x2363c082490876 0x1a9c2a783bf0dc5 0x51c24981a28143 0x4bc08b87cb096a))))) (q (q (q (q (w 0x20941df8848820b 0x1e6c40986810d4e 0x924135842f03a6 0xd42d041a38116) (w 0x1914357837283b3 0x78415284e11106 0x7f402e8585074a 0x175c082811f090a)) (q (w 0x924155855b0b9e 0x2342bc81a30b2e 0x76404580350b9a 0x9de02c810484b3) (w 0x17ac02c80290ce1 0x18c09180f904ee 0x68c2cb824904b2 0x22c2e6808d0af2))) (q (q (w 0xd42cf856d03b2 0x16620085108053 0x9a2031c0350b3d 0x1b3a07cc1a1085e) (w 0x1ec02986d90836 0x4ac1cc8299053a 0x14437a827b054a 0x37402383c307c6)) (q (w 0x99c34088130f36 0x11e1f9811f03ea 0x4ac2b684850bad 0x48e1f983c30eb6) (w 0x48c11a833f0be9 0xe8412480590ea2 0x2340148063076a 0x1d42091c5cd0116)))) (q (q (q (w 0x48c23b81cf0b1e 0xa4124808b00b2 0x197c13d81e68247 0x11dc0e7823301ba) (w 0x68e12485cd0a9e 0xd43ae83c30ee5 0x220ecc3f30116 0x106c0f1812b004e)) (q (w 0x12d413d86cf0926 0x3d407981130cbe 0x17340d181d901ba 0x175419a857900c6) (w 0x22c046843900b2 0x31c09180290492 0x2104039807500da 0x10e402c85d5008e))) (q (q (w 0x18c2bc85a10492 0x1734045808d0052 0x22c12480f9006a 0x182c3ef402984e6) (w 0x37403185cd0e0a 0x74c35383570d02 0xa4135808d0af2 0x22c22440298492)) (q (w 0x22c0d340478052 0x84c13581211082 0x102202cc0290492 0xfb42028511045a) (w 0x210402380590492 0x11e014808b0426 0x16605286210351 0x155405987170799)))))))))) (w 0x51c2cb803500b2 0x598eba 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14966702233),(3,1053964371145973907),(8,3210026235790281293849),(9,1950094376000937998),(13,1058448728514551943),(15,8523413698176957669511),(17,127005874454574),(20,1139528366422450328),(21,1139544312495554748),(23,65289410679054060817121415),(24,31131869222130632009891854),(25,9150666050929243381894),(26,1581239),(28,747734221618217931385371508742),(29,8486502191233452327059),(30,1540278906014588953),(31,12550824050),(32,98416693690502),(33,1035949972367917177),(34,708127998747884161351301611526),(35,1139528366422450331),(37,8929278096048381083819),(42,193530690240599),(43,2064618),(44,5131927531102739001599845515059248),(50,1445703312900284454),(51,122607827943471),(52,138554572750960),(53,3210026233591258021926),(59,594269253716511627467392385160),(60,515044717463179285298995609736),(62,10552798666439797186579),(63,849264348114804446113095409689),(64,1445774783236685846),(65,136905506881689),(66,4206118885623523786758),(67,28110587807869520008265734),(68,16980345017),(69,139101174456495),(73,1058472919313989746),(75,133605830647955),(76,1053964371146162323),(78,1094501167717859475),(80,9335128990815356461243),(88,1139544310817661106),(90,1058442681200550027),(98,1139547611030438081),(100,9335142501614372888763),(101,124259243802738),(104,133602944950422),(105,133605562474679),(106,1080966727188471920),(107,133603280773274),(108,999917328266371207),(109,1523837),(111,4612231005115496538168),(112,1139532765609566362),(116,34457485285851971472023562),(117,16980345011),(118,34759827421229969580310534),(119,4169256927072885096462),(123,102265051635847),(127,1917053),(129,1094506113641406611),(130,56826413068072139926716430),(131,13872496542763753201751),(132,9187577548526832779416),(133,1139543212648317083),(134,12550627462),(141,102816686727334),(142,1116992773347090489),(147,9150404801458388541468),(148,27112341544),(150,136351656190009),(152,129207784300683),(153,999899734335611001),(156,1040432681274515591),(157,12282175635),(159,15237537589268316872726),(161,129205167136943),(162,139102651064474),(166,1139532765072941213),(170,1116998272919207993),(171,139104932790464),(173,8781704123664945242278),(174,292766964886224918),(176,544999332760977464),(177,72544330885508313522684043),(180,75263823593769874975285383),(181,16644243545),(182,9335174026809415426201),(183,544999332760969272),(186,4464503924089631997977),(187,9150553451042148909206),(188,139104530112690),(189,4169256925423617753102),(191,139100771729565),(192,136352328237113),(195,1540297598853333017),(197,133599723462745),(199,292764765259087889),(201,133605428486346),(210,1094503917638443174),(214,17833685210871661313736710),(217,133606837969083),(219,71937986173611153112129687),(222,1917115),(224,1139547611030405303),(226,130873119857255742324539417),(227,134156727574675),(232,1139547611231650008),(235,139103187722425),(238,4827785482278861670450123669446678),(242,292764215570276366),(244,106115490013344),(247,6899883986427813683214),(252,1917106),(257,176479737184343),(258,193522167414871),(259,139104530170049),(262,1860034480363200537),(263,131953274781743),(264,105565599539264),(267,9335174026812435423385),(268,1589801458478759958),(270,2250768520160596934678),(271,130568453148416927244681254),(277,1040432130981970062),(279,1058470170803527855),(280,1080995317913796655),(286,105563585749051),(288,11806479223652350386231),(289,138548934615101),(293,1916987),(296,9150666050924544794671),(298,131954280636463),(299,1917114),(305,133053390700598),(306,138550948839478),(310,12953452704),(311,2039994),(312,220457719136328),(314,1540331134025130066),(318,1094492921246458006),(322,136355146842232),(323,8486502191235264069766),(326,1139544862251368641),(328,1085498367919333575),(329,1094503916496986251),(330,16309174461),(331,1139543212648243401),(338,252231818252861462),(340,4575283480918904635432),(341,126456051392551),(342,114912589840528),(343,122059885224090),(344,1071985919098724522),(345,1080982122230399088),(346,14832836817),(347,9298244511517399384240),(348,138550948626460),(349,10588976095992507539512),(350,13577920657409239253040),(351,29058351118),(353,1085494517279613073),(354,16309305533),(356,1139543212648112304),(358,139104932790425),(359,16913350842),(360,626471413245783519379978403978),(362,128655344189494),(365,3209981193196400885774),(371,8855301932278463569979),(373,391843957598208026),(375,1094503917571219660),(376,11806974655902626881592),(379,1139543212648005808),(380,1080943082922696719),(381,1445717610041507888),(382,1099011914909606109),(384,138555110080629),(385,64683139704580399499280409),(388,1540340479806595097),(391,74962256325246109491781767),(400,103670001262959567227592760),(402,136903762043084),(403,16175161559),(404,1585335796432035869),(405,119311441690777),(407,131957100331120),(411,102816619511958),(414,544965794837250073),(416,11437526291493953937430),(418,139104396075184),(419,34457485285851971472023567),(431,1523827),(433,139104530301141),(434,14832697501),(439,2398346971951317467174),(451,13208413754460270542886),(452,13208332681418425950255),(453,8781686107067412504746),(458,4827785482278861670450123736801302),(462,193530690732124),(467,9335169524304802873450),(468,102264782872600),(470,133605831205051),(473,9150670558927857172656),(482,15906463915),(483,131953878524016),(486,216198623455789070),(489,1090000867967975594),(492,4612194985114302218280),(496,132506923581645),(498,1982650),(510,4169256924873861939225),(516,139104060137642),(522,1121530462198112440),(524,93696068076206599713513494),(534,1288131758479573079),(540,139104529948859),(542,1589872933513396311),(544,9335137998015013798062),(545,139104530219195),(549,8670969634720803414173),(569,9335119975917305544858),(574,1139540462862303411),(580,2139948428184489377798),(582,222652312666118),(583,224851335921670),(585,3449143),(587,3514655),(588,3547439),(589,11179569179659203969038),(590,118209782145162),(592,2064499),(596,3514649),(599,16912711773),(604,216198623187353614),(605,3547423),(608,1058448728514674830),(609,20065910824),(613,2629947),(615,3481903),(618,1585405623943790679),(621,1982698),(623,1400676665629884454),(625,3547447),(626,16107307089),(629,1441187618846343197),(634,3547457),(640,224306009833544),(642,138554572169328),(643,3383639),(644,3449175),(645,3514711),(647,544986136809275417),(652,3023201),(653,15772401710),(657,3449191),(658,139096073543773),(661,11142297321521979711530),(665,1139544862318485724),(666,136351925076083),(669,1801508028521791572),(670,12953297049),(671,1099011913835569335),(672,195164521971718),(674,157236001693710),(675,36574175471422335386845231),(678,596759038729620380977033912376),(686,11142698173774585741350),(702,129205167055002),(710,1080966175620202523),(720,117659959230487),(724,16980074653),(773,3383583),(774,2629919),(778,157784281120816),(780,3449209),(782,1117012018828288152),(784,3383599),(785,544999332492476472),(789,16643727447),(790,1071986469458231435),(792,828762948495417479),(795,1292558934397468686),(797,8191322754810400415879),(798,999917328803635350),(800,292766964349321230),(801,1121530463808848073),(802,3514721),(805,8781690611216795689130),(806,414379548592275504),(808,3383607),(812,1544765462205054998),(816,1292563332980850710),(817,16980353224),(818,1139516821147631770),(823,1139547611231748312),(826,139101174431920),(830,3481969),(832,12550873242),(833,134154512908402),(835,1693488165703065656),(836,2398346971951317467150),(838,13872496542762075086873),(841,13872496541113814548536),(844,1139532765609935048),(845,999917328333758611),(846,2398346976349900914710),(848,1826902),(849,16980476124),(852,133605092581515),(853,999917328870465671),(854,133605092442262),(857,13872496542762007986201),(859,8486326530506415587462),(860,139104530170013),(862,1094477526070509718),(863,1949911),(865,1094496769738989718),(866,1139539913240846490),(867,193520221216793),(868,999917328870744214),(871,396364601467551766),(872,157236001456153),(875,1099011915513651410),(876,252231819058135054),(882,48383880544278),(883,157234122432534),(887,102815746965565),(896,16309305554),(897,133606435250386),(898,157236001693722),(903,1139547611231781064),(904,1058467972988420301),(905,9335110969269350408392),(907,9664061455),(908,16175161566),(910,1058467972317143179),(911,1396163716999209010),(913,4464580488581832212536),(914,98416425255046),(919,1540278906819895321),(922,118207768879242),(926,8892402627248079315142),(929,1139544311555875029),(932,139104396075228),(936,15772475614),(937,1058467972988231819),(938,139104597278907),(939,139104932954299),(940,12618099930801560543254),(942,1139516821147566234),(943,139100771729562),(946,139104597409985),(948,193522435817501),(949,12550750362),(951,50582903799830),(952,193522435751965),(956,136903761952921),(958,1139540462862344349),(960,139104932823227),(964,2064570),(967,1139547611231625431),(970,136905506832571),(975,819738705199775883),(979,106115489857689),(980,1094503914618151051),(983,193522167373904),(986,508963938403483665),(987,139104932790456),(990,139104530301116),(991,116009685147786),(995,562998336295403549),(998,139100771664029),(1011,1040449725516693654),(1013,16309305559),(1015,71939609680754869359984774),(1020,8523395679932774949014),(1022,9335146998065966678170),(1023,1540279456911474743),(1024,12483526683),(1026,134156727894231),(1038,1053964372689502346),(1048,67103352950441142543122578),(1055,13577348635934797389872),(1056,1139516821147680944),(1057,1139547610560651485),(1059,1139544862318485692),(1061,132505379938449),(1066,1121502422637977753),(1068,15772401839),(1069,118761685827734),(1070,6936818041062713122950),(1072,122056126210131),(1074,134705946517679),(1078,8781713157805590397102),(1089,224852074258438),(1096,102816686727318),(1097,842274297670328455),(1098,118211594469526),(1102,1139516821147631786),(1104,963872585039691799),(1106,1441214007528095791),(1115,16175055023),(1120,227053110976534),(1124,767614100285683728870908674075),(1127,222654258888719),(1128,1139543212648169648),(1134,138555110015096),(1135,1441218405574606903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569703,get4 s2569703 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569703 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1642d282f905b5 0x1d740a38597006a 0x211c0254059830a 0x199402c8439039e) (w 0x48400080470eba 0xa4109884104d6 0xa62e682490116 0xa2023c6510949)) (q (w 0xc943db404b8d7e 0x18e04e85d480b3 0x9ba039c0fd01d1 0x11fc3254075837a) (w 0xa41f180588117 0x9bc10a80c50eae 0x68422a85d9011b 0x58204ec7170baa))) (q (q (w 0x87a052c301095e 0x173c0f083a309c6 0xa41b887510556 0x7f405284db07ca) (w 0x175c0b5856d014e 0x167c01a85d50ba6 0x27408f8121006a 0x175204ec7170342)) (q (w 0x6e42ea40a585c6 0x31e0df85d4818b 0x1752074c4330ba9 0x10942ea40f9886e) (w 0x47e1be85d481fb 0x1752091c41f0ba9 0x10c42ea416b883a 0x68e21a85d48343)))) (q (q (q (w 0x17520d3c2df0ba9 0xba42ea41a985c2 0x6fe21085d48373 0xe020e1c1c30ba9) (w 0x1c042ea41d98822 0x84e35e85d483cf 0x175210ac7030ba9 0xd8c2ea421f8e86)) (q (w 0x8ce3c785d4845b 0x1752064c4110191 0x1ff42ea42358fd6 0x96640285d48493) (w 0x1752133c53f0ba9 0x1aa42ea426b8f2a 0x9de38785d484e7 0x175214cc6ad0ba9))) (q (q (w 0x10441e9429d8886 0xb1616285d48597 0x1752015c02b0ba9 0x2c42ea42d78dae) (w 0x25e04b85d48163 0x17520c9c1930ba9 0x19bc2ea40d781ae 0xb6e1d685d485b3)) (q (w 0x17520d2c1a50ba9 0xa542ea41b38366 0x34e06985d4852b 0x136a16fc2fd0ba9) (w 0x40c2ea42e18822 0x5e60bc85d48207 0x1752103c2070ba9 0x104413142e38d72))))) (q (q (q (q (w 0x62e0c585d484c7 0x1752149c2930ba9 0xbbc2ea41c7838e 0x7460e885d485d3) (w 0x1752177c7a90ba9 0x9f42ea42f98d86 0xbf63de85d484fb 0x1752041c0830ba9)) (q (w 0x104404e40d181a2 0xb9e17385b6813b 0x33217fc0a51039 0x198408c4047808e) (w 0xc3615082ca8603 0x1cf206bc24701ad 0x94c42342918522 0x22940c882fa864b))) (q (q (w 0x25c048829885f7 0xa4413c40918196 0x47c1f083df045a 0x68414b8642812f) (w 0x8a0d0c3df04ee 0x80c46f406780ce 0x52e0af814a8407 0x1992148c0ab0681)) (q (w 0x183437342978356 0x46a19ac0b309d6 0xbda08dc20b1126 0x98446f81850472) (w 0x212c206420b83f6 0x15b436885cc8683 0xd5630a811486a7 0x7c412f81b70ddd)))) (q (q (q (w 0x182c0fa84ed03d6 0x14c0c2811506aa 0x8c0a784c102fa 0x8e1fa813502ce) (w 0xec17280bf0fcd 0xdcc20b82188077 0x4d60fe80a702c2 0x12041e583bd0811)) (q (w 0xb841af84a106e2 0x1ec04e8124836f 0x144029871700f2 0x8bc09b81d880f7) (w 0x1e204ec4c10012 0x1e631d861d024a 0x4de13c82dd0d31 0x18f406c802d00f5))) (q (q (w 0x165c06481370e2e 0xb84029869b013a 0x12841af81b7029a 0x6dc34d800906e2) (w 0x4d204ec37106be 0x98c1d483570646 0x23c05f80b7069e 0x9bc29a800905ca)) (q (w 0xf2c11b408f86e2 0x2408687250d36 0xdc4170808f0d7e 0xa5c2ae408f813a) (w 0x1dbc2e982ab1192 0xdd428e849909c6 0xd441ab807b0582 0x1dac0a383cb029a)))))) (q (q (q (q (q (w 0x167c05d80170146 0x23c060801b0b2e 0x3241f983ed013a 0x2fe25082e106e2) (w 0xd0c03d82b51061 0x49403b407b81e2 0x284028871700a6 0x32405f80f100f6)) (q (w 0x14250837107da 0x165c05d80170182 0xb8404e808f0036 0xb841f1830c800b) (w 0xd7c00286be802f 0x6e23982ca800b 0xd7c0a980f50ea6 0xdc417080050546))) (q (q (w 0x1a1c07e40058942 0x4ac0fc811f034a 0x18640ef81e10356 0x1a6416740518926) (w 0xa0c00480f50092 0xa643648315012a 0x1261b881f9014a 0xdc413c82e90ff1)) (q (w 0xa0c052831480ef 0x69c188407b86e2 0x1de1b882e900ee 0x9cc14c80410195) (w 0xfcc03d80770562 0x25c1d94041823e 0x79a03bc47f07be 0xc3c09880090372)))) (q (q (q (w 0x16fa047c47f023e 0x6642cf8095806a 0xe8c37287b50166 0x156c2eb85d3063a) (w 0xdc42e685cf1002 0x95c000808f09ca 0xd7c068409786be 0x173405180b30b3e)) (q (w 0x1d2412b409d86e2 0x135410280a186ae 0x274089860b0a26 0x17342eb8801012e) (w 0xdda04bc26f06e2 0xdc42e6809d863e 0xe7405084d4817f 0x9bc2e680bf09ca))) (q (q (w 0x1732050c371012e 0x2fe1b88097087a 0x25c05f80a10ad9 0x1c1406e857c8143) (w 0xb9c2c6815c817f 0x9bc2fc82930402 0x54c00d40c98b8a 0xf1c07a82a30ea6)) (q (w 0xbbc064401b8a0a 0x28c01a83710036 0x2f605e8575093a 0xb840fc81c3065d) (w 0x1adc05286aa8193 0xdc40e180d50426 0x32e06480bd0082 0xa8413c80c50161))))) (q (q (q (q (w 0x1a415986c90d32 0x32405e83710196 0x1a40da83c680d3 0x5c0b480788163) (w 0x63c0b9855f028e 0x7416e83130936 0x171400c86ab004a 0xdc400d8005006a)) (q (w 0x14140bf80d50b2e 0x7b40fa81f30256 0x2f403483c70162 0x3cc01d40178192) (w 0x6c06a80170012 0xdc40648069078e 0x841418092802f 0xdc417f401980f6))) (q (q (w 0x7609782908037 0x77a012c1030901 0x147434184e30356 0xdc417c403b8856) (w 0x1e61fb830e80d3 0x1da03dc3f502c5 0x6bc0f140778342 0x7ec20c84448127)) (q (w 0xc1443083728163 0x13b427985070c8a 0xc1c0078044817b 0x125c28580cf00fa) (w 0x29c38f84e10952 0x1f40068488801f 0x18b2006c037019e 0x8e4320404582a2)))) (q (q (q (w 0x3261b582e280fb 0x1a0a065c0f101ad 0x12206ac1d30392 0x1b2413c40418082) (w 0x2dc031404986e2 0x4840cd826c80c7 0xb04322809c816f 0xdcc01d816e813b)) (q (w 0x35e1b582068077 0xa3c15382710a75 0x1da434684470136 0x334067837706e6) (w 0x194425486450a86 0xb840d581df09c2 0x26e19181fd03f2 0x3a41a48681089d))) (q (q (w 0xc7c35040cf84d6 0x210c16c40f18ada 0x75c44840f383a2 0x5bc09f851281fb) (w 0x1d6435941038d8e 0x1612086c6190a12 0xd4c2d481030202 0x13bc25a812584ba)) (q (w 0x175c100835f021a 0x17641b880f100ce 0x1d24128413588aa 0x40c17883570b2e) (w 0x175c100810d09de 0xb8422a85d901e2 0xd409a835f0b7e 0x28c07e88a08207))))))) (q (q (q (q (q (q (w 0x115422e85d90206 0x16fa07ec3710d42 0x43427784b5024a 0x175c1af802902aa) (w 0x17342d084550bb2 0x3f61b880f101fa 0x82c2a6809d09e5 0x99a04ec47f07be)) (q (w 0x61c359842b05a6 0x70c0e2850d0a96 0x67c03b41038402 0x884080834680ef) (w 0xbb425d86d1022e 0x111418181610a96 0x5d416982d70856 0x14ca054c0a90402))) (q (q (w 0x284215810186d6 0x1534160884b0c46 0x43623f83df045a 0x174c15d80c90859) (w 0x175c3508201021a 0xd42df80f101fa 0x143c232816e821b 0x84406fc20101be)) (q (w 0xd4078810d0bb2 0x16fa086c6a10bae 0xd407e810d0206 0x7e2081c6a10bae) (w 0x40e07e8103018a 0x1c1401e82250cb1 0x1440ee84b504f6 0x7f4055847f023e)))) (q (q (q (w 0x138c46081de807b 0xe52028c54b0a86 0xb4c10640ab823e 0xee1b9803b0a26) (w 0x32055c47f0155 0x40c2cf400d8652 0x164406485d8821b 0x4962dd833508b2)) (q (w 0x16bc2e780510d25 0x2741b880a90ba6 0x49407880df0bb2 0x16842e680fd023a) (w 0x2a6086810306e2 0xf4055807f0611 0xe8c2e7403d83fa 0x111c21583250ba6))) (q (q (w 0x16fc2d780510d1a 0x1e2423081fd007a 0x173407880a90bae 0x40c07e83710b42) (w 0x117c007403d821a 0x7e404d85d10356 0x43401e828503fa 0xdc42d085cd01e2)) (q (w 0x47c16d403d8206 0x2fc128859680a3 0x176404e85d30576 0x47402885d701be) (w 0xdc42e680fd01e2 0x1fe086803d0206 0x26e01e80fd00a1 0xa4204ec0290b7d))))) (q (q (q (q (w 0x5f425a812b0926 0x11fc0a7819d017e 0x191400685448153 0xa9427084a9092e) (w 0x173c0fe82ab003a 0x174c30c8692801b 0x165c05f80a9096a 0x17642df85cf001a)) (q (w 0x26c2eb81fd013a 0x16842e680f100fe 0xf410d810306e2 0x3ec023400d821a) (w 0x4417581df001e 0xa40d581550b92 0x86c2e688dd03f2 0x1a341798072801f))) (q (q (w 0x142c2a180cd0e5e 0xdc27086510952 0x6ac19e86d903be 0x3c0fe803b03f2) (w 0x16842e680fd01e2 0xf410d810306e2 0xc12006c00d021a 0x186424985090162)) (q (w 0x342b6400f896a 0x422008c26f001b 0x1e0421d833f0d02 0x1284008800d06e2) (w 0x3a40e380088023 0x76137811b05de 0xd2419986810829 0x3a4067826b05ea)))) (q (q (q (w 0x9bc008800d06e2 0xa42ec400d801a 0x6a4341401188aa 0x21740c2807c8077) (w 0x37409c80530146 0x50c11583370116 0x40a780670046 0x1a82011c2e1001a)) (q (w 0x8c1af403d8c56 0xd7c00780be8047 0xb842eb85bf0b3e 0x1dac19f8754801f) (w 0x2cc131814f10ca 0x11542ec82e1001e 0xf400680010046 0x5b42ec400f8d42))) (q (q (w 0x3c03a826f08aa 0x1a8a007c00d0002 0xd2c2be402387c6 0x40ec85af045e) (w 0xb84007845d001a 0xf605b8096801f 0x32023c00f001a 0x14f402340538a7a)) (q (w 0x440068001001e 0x21a007c371001e 0x7841bb828b002a 0x194432283070ffe) (w 0x13cc190835b01ce 0x904101815d09da 0x11e2008c1fb047e 0x3c16280f905be)))))) (q (q (q (q (q (w 0x11e07c8100802b 0x2403c819f003d 0x47c10a81310372 0x7e0068001001e) (w 0x3e442580eb0075 0x11fc15b840f0cc6 0x54167403b801e 0x67c0ad803b071a)) (q (w 0x7c000847f0586 0x7e201dc00d012e 0xac16740678396 0x3c00f803b00ce) (w 0xae137800d012e 0x23c08783e1009d 0xb1409883490676 0x3c08f8215003e))) (q (q (w 0x7e006809f0002 0xac167800f0191 0x7e137802b003e 0x11fc1ef819f0765) (w 0xa7c040825e8057 0x9e4038806f0472 0xf8c0c2804d08f2 0x54416983490676)) (q (w 0xa8c022805f016a 0x28c0bc86830512 0x31407c86310012 0x11fc104813b01a2) (w 0x34000800f06e2 0x25c2df802b075e 0xdc42e6800d0002 0x1e2400780c9003e)))) (q (q (q (w 0x3c06480a08057 0x116059859e8077 0x34000800f00ed 0x6e40638682809b) (w 0x3c07c807b0012 0x13e0a0800d0002 0x145c173867d0579 0xbc18b83730c9a)) (q (w 0xe2c0c181850042 0xbf40e683d70786 0x198c14a80d50d06 0x3e423f83570676) (w 0x40278061002a 0xec02685bf001a 0x8600f800f0056 0xc5c276850704e9))) (q (q (w 0x1efc0c2802f04be 0xe2c0c1827905a6 0x5e4341823903aa 0x22407584790786) (w 0x423f86a30046 0x5400780f9001a 0x17342df80210006 0x134027806106e2)) (q (w 0x34000801f0056 0x5600780c90076 0x16bc2eb831d0021 0x8442ec83710b9a) (w 0xdc42e6804504ca 0x4600a85d90056 0xcc43bc83e304ed 0x95c1378010802b))))) (q (q (q (q (w 0x6f400780508023 0xd24341401f8022 0x3c01f88650ed6 0x860068001029e) (w 0x3c010837f05b5 0x2007c01f0022 0x6007800d007a 0x60008053001d)) (q (w 0xa42ec80ff0042 0x61b8800f0002 0x2162006c54106f5 0x438c400f8002) (w 0x7e00088b68023 0x1202010c00f0b2d 0xb84011c3f30002 0xbe01182568057))) (q (q (w 0xaa201dc2990b99 0x96c41f840302ca 0x7c201ec3a303fe 0x10a01fc0010266) (w 0x21b2026c0010182 0xdac070847502d6 0xa142c883a707da 0xa62027c00107f6)) (q (w 0x44405e4051809a 0x406e825f0d12 0x1b14164824880a7 0x6fc168405f8002) (w 0x162c0fc881d06d6 0x1734029818500be 0x10c001818b00a2 0x884071845f01ba)))) (q (q (q (w 0x400f8597044e 0x14cc0b584408007 0x7c001804e80bf 0x1e24071845f01ba) (w 0xfc05c856c8007 0x14a01fc1f50402 0xfc0948597032a 0xe8c246872303fe)) (q (w 0x2c2e685d30b9e 0x37402180510316 0x175c00080e501ce 0xbc00182270442) (w 0xea001c5af06be 0x1a7401dc0a30166 0x13e093857f007f 0x180413281fb007d))) (q (q (w 0x884001804f0192 0x3742d780e3044a 0x8740ae400386be 0xab402f834c807f) (w 0xb2446883410cc6 0x41ef822d07da 0x19340c58042809f 0x1d240238357047a)) (q (w 0x175c12b804f030a 0xbc1af85af003e 0x1c4c024401f8002 0xcc026827d01b2) (w 0x3c2cb85d704a2 0x146a021c001014a 0x11e00085d301de 0x19f4276803d04bd)))))))) (q (q (q (q (q (q (q (w 0x8a2024c4b70c16 0x8ec0a488a50996 0x233c26b81290362 0x7fc0248113015e) (w 0x644019818b0a8e 0x174c2e7800f0b2e 0x10c2e680470bae 0x42d7845f03b6)) (q (w 0xc017801f04ae 0xcaa00fc78906be 0x1a4364856d0e26 0x16bc01f80a3014e) (w 0x4052859f03f6 0x604022803e8087 0x10c2e6859f0b5e 0xd7c00f80030bae))) (q (q (w 0x7ec17585cc8087 0x7e416a82350356 0x13aa022c37f050a 0xdcc15c851d09ea) (w 0xa840c9835706d2 0x15ec03483170656 0x28c05980a70b9a 0x18042d581fb007e)) (q (w 0x7c02280430b7a 0xe1af802f0006 0xa00fc0b901a1 0x982001c5bf01b6) (w 0x3ca017c1f7032e 0x9bc001403f8466 0x10e00087108007 0x28c05980410b99)))) (q (q (q (w 0xb4c10a404186be 0xc7406b88010d9e 0x95c08f82350b9a 0xd7c02085d70f12) (w 0x10601a859f04de 0xc0408c82230c6d 0x11e1b5877c808b 0x1260c681890359)) (q (w 0x14aa007c00f0495 0x37401d40498092 0xc601885ce809b 0x340f183a309bd) (w 0x174c2e782ab0bae 0x894137803100ba 0x39c0728227009a 0x15ea006c3b708ba))) (q (q (w 0x10c1e0832b008e 0xc605283650326 0x1b2401880f7050d 0xec11a80a500d2) (w 0x173405180a70082 0x116422e80010166 0x1242e740318496 0x17402d85d30446)) (q (w 0x124c155804503c6 0x44c25b84cf096a 0xd400680310b2e 0x10400785970496) (w 0xbf2006c0350b3e 0x11743c483df04a6 0x78a006c00d0496 0xdc097805d010a))))) (q (q (q (q (w 0x3600685ae801f 0x138c089800f022d 0x4355400f8976 0xde00082ae8063) (w 0x20c201dc0010d89 0x438e40418002 0xce0008032808b 0x262003c001000d)) (q (w 0x406940478002 0x136000844a8093 0x92027c0010299 0x59c09e40018002) (w 0x1460b38158804b 0x11a029c1670fdd 0x9ec1c3404782ce 0xe006800280bf))) (q (q (w 0xa006c19107fd 0x12c00140618436 0xdac1e2847c8097 0xc127804f02fe) (w 0x19e0da8002809f 0xa037c1bb0005 0x9340014071848a 0x1d60a9800280e7)) (q (w 0xa03bc0f50005 0x1d740014079848e 0x1f63ab800280f7 0xa03fc7cd0005) (w 0x11400140818d02 0x21642a8002808b 0xa043c26b0005 0xa7400140898ebe)))) (q (q (q (w 0x23e44e80028117 0xa003c0070005 0x6cc0014047808e 0x1260248002812f) (w 0xa04cc2170005 0x6f4001409b83de 0x27e3328002813b 0xa050c2ef0005)) (q (w 0x41400140298052 0x2ae030814a8153 0xa026c04d0005 0x32c00140018002) (w 0x3e030800e8007 0x9a2010c0210139 0x972030c1cb0392 0xaac0bd406580ca))) (q (q (w 0x2aa058c02103f6 0xb82055c15f0986 0xe8404c40b58022 0x24a006c00d0ae2) (w 0x73c0444093815a 0x32044c073108e 0xf5c00981e50a72 0x84046807d0b82)) (q (w 0x1b4013400d8bce 0x83c140802d0146 0x9a413c8009079a 0x1bc0f4814700ea) (w 0x27c03d8081028a 0xec03980210052 0xb60408674804f 0x1b617080890941)))))) (q (q (q (q (q (w 0xb3442d805f0b91 0x17e2e2856b0656 0x9840fa80590259 0x148c27685cd00be) (w 0x188405180a70166 0x5c425c8027099a 0x8409784a10076 0x1de40ab402785c2)) (q (w 0xff42b6806b0302 0x173401485d30b7e 0x128401d8027000a 0x8409782e1004a) (w 0x1282012c5cf00da 0x16fa013c2e1068a 0x174a016c185005a 0x1284010802d0322))) (q (q (w 0x167c0128185004e 0x51c030808e804b 0xaac0b88173030a 0x1408a84b7099e) (w 0x9e06e80210052 0x64401780930071 0x174c2df82ab114a 0x342f5402d80ba)) (q (w 0x179c2e081910162 0x128408580270042 0x5c2006c1d9004a 0x36006812f04aa) (w 0x128408580270042 0x1c1425b84cf03b2 0x13b4016802501ba 0x12dc3058493099e)))) (q (q (q (w 0x3740108705096a 0x94250810b004e 0x133c006402d83b2 0x17340028115096e) (w 0x84013810b005a 0x128401280dd03b2 0x3601582e10b3e 0x1b3a012c04f00fd)) (q (w 0x3b4441848f015e 0xd741ac82c70a02 0x9e18e80550f5e 0x1404a80670135) (w 0x3400b800d0042 0x8c0e0800c800b 0x41a00bc4550bb2 0x152c1b982bd0a4a))) (q (q (w 0xae18e851d0a72 0x16c01e8519004d 0xac27a8013114a 0xcc18e800b0a8e) (w 0x173c2eb85cd0b0a 0x11841db80210322 0x174c01a85bf004a 0x5c0028023001a)) (q (w 0x1605a82e10942 0x2e0c882ab06dd 0xfcc08f827f00a5 0xff2006c0050042) (w 0x1402440138556 0x15b4009859e802f 0x174c01080230b7e 0x4e04e80170022))))) (q (q (q (q (w 0x1e7a00bc005007d 0x1e14c801b000e 0x6e002837f0115 0x12c3b283bb04b1) (w 0x9600280f90052 0x48c04740278026 0x30c01880510736 0x5dc19c830b0536)) (q (w 0x11c05280770082 0x68c0108035000e 0xfbc0148017051a 0x9c00280130096) (w 0x4c04b804a800f 0x840038231000a 0x1e01380130096 0x5e00280a5010d))) (q (q (w 0x14a41c283a30bad 0x4bc00280a7001e 0x8d41bc856d0042 0x442e980230b9e) (w 0xd42cf8017000a 0xc25740178026 0x173c007851d0d8e 0x4c2e680050042)) (q (w 0x1684003859f0ada 0x8c0098035002e 0x4c00380568027 0xe0028002800f) (w 0x5400380050105 0x1cd2009c007000a 0xcb40528069008a 0x1aa00ac005000e)))) (q (q (q (w 0x1f1c2ec40178556 0x9e2df81910b0a 0x176412183d905f5 0x7d40fb84510742) (w 0x64418d8319002e 0x842e985bf004e 0xc5c01385d28057 0x542e680210056)) (q (w 0x9e2cf80230026 0xffc23480ab0015 0x12e4007805b0a72 0xe8415585cf0bb2) (w 0x5c0fa81f708a2 0xedc01085bf0322 0x8c2e68013000a 0x542e680b3002a))) (q (q (w 0x4e1b4804c8017 0x4c3bc800b0ba5 0x2e2cf8007004e 0x2a009c0050039) (w 0x1a2005c0130022 0x29402280070e6a 0x19141b94013800a 0x225413d83890a4e)) (q (w 0x8d400483790176 0xc5c195804306ae 0x18c02285cf0026 0x840038005014a) (w 0x60400b401d8046 0x173401085bf0322 0x2c011801d0ba6 0x11942ec401d8b3e))))))) (q (q (q (q (w 0x8e42a5844505ee 0x194007831d030a 0xaac2e785d7002e 0x1401085bf0302) (w 0x7419385cd0166 0x2e2cf80230016 0x284000801f0011 0x600380050016)) (q (w 0x2413c80750561 0x64048821f001a 0x2e1f98005023e 0x1ea000c0010139) (w 0xa4002807704e6 0xa0c44a400d8002 0x29400680090176 0x2c0038021008e))) (q (q (w 0x40148035000a 0x6c01280008017 0x8c04e400b8016 0x48403887a6801b) (w 0x1612007c0070002 0x151430585130ee2 0x17342cf80178e2e 0x4400a85d909ca)) (q (w 0x401a8007010a 0x46010800f0016 0x9ec15f85290711 0x2ec01b889501ba) (w 0x8d4004832b06f2 0x18c02285cf0026 0x1c002859f014a 0x34010800f0e2e)))) (q (q (w 0x173a002c001006a 0x5c05980790152 0x8400784e50e2e 0x17642cf800d0002) (w 0xd400285cd0016 0x12ec2a240058002 0xc00040078a3a 0x2c00384d48007)) (q (w 0x1734010800f0e2e 0x140018011064e 0x27400080350b3e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h16 h31 h39 h55 h59 h61 h79 h86 h90 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have good : Claims4 f s2569703 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1413,(R (R Z2883 u55 55) u64 64),Z4167⟩,⟨(R u1 Z417 1),Z1781,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u1 Z417 1)⟩,⟨Z681,Z2170,Z3641,Z681⟩,⟨(R Z1180 u95 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3945,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z128 65),(R u61 Z1457 61),Z2948,(R u65 Z128 65)⟩,⟨(R Z507 u66 66),(R u109 Z1886 109),Z3397,(R Z507 u66 66)⟩,⟨Z820,Z2233,Z3784,Z820⟩,⟨Z1228,Z2647,Z4039,Z1228⟩⟩,⟨⟨(R u65 Z231 65),Z1514,(R (R Z3092 u59 59) u64 64),(R u65 Z231 65)⟩,⟨Z558,Z2011,Z3491,Z558⟩,⟨(R (R Z967 u81 81) u84 84),(R u109 Z2307 109),Z3854,(R (R Z967 u81 81) u84 84)⟩,⟨Z1273,Z2732,Z4073,Z1273⟩⟩,⟨⟨Z332,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3177,Z332⟩,⟨(R u15 Z620 15),(R u109 Z2096 109),Z3578,(R u15 Z620 15)⟩,⟨(R u18 Z1088 18),(R Z2354 u45 45),Z3916,(R u18 Z1088 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2782,Z4122,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u90 Z1423 90),(R Z2906 u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z426 1),(R (R Z1798 u97 97) u103 103),Z3321,(R u1 Z426 1)⟩,⟨Z713,Z2203,Z3719,Z713⟩,⟨Z1186,(R (R Z2620 u55 55) u59 59),Z3955,Z1186⟩⟩,⟨⟨Z159,(R Z1468 u31 31),(R (R Z2964 u123 123) u125 125),Z159⟩,⟨(R u15 Z519 15),(R u34 Z1917 34),Z3437,(R u15 Z519 15)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2257,Z3792,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R (R Z1234 u84 84) u86 86),Z2679,Z4048,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z238 65),Z1530,Z3111,(R u65 Z238 65)⟩,⟨(R Z563 u79 79),(R u48 Z2029 48),Z3517,(R Z563 u79 79)⟩,⟨Z1025,(R u109 Z2315 109),Z3862,Z1025⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2739,Z4077,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z1654 u95 95) u128 128),(R u61 Z3186 61),(R Z378 u16 16)⟩,⟨(R Z643 u45 45),(R u109 Z2109 109),Z3589,(R Z643 u45 45)⟩,⟨Z1135,(R u109 Z2364 109),Z3924,Z1135⟩,⟨Z1381,(R (R Z2804 u86 86) u114 114),Z4155,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1430,Z2912,(R u1 Z100 1)⟩,⟨(R u65 Z446 65),(R u98 Z1826 98),Z3328,(R u65 Z446 65)⟩,⟨(R u15 Z735 15),(R Z2219 u123 123),Z3756,(R u15 Z735 15)⟩,⟨Z1191,Z2627,Z3959,Z1191⟩⟩,⟨⟨Z185,(R (R Z1495 u95 95) u125 125),Z2992,Z185⟩,⟨(R u15 Z530 15),(R u98 Z1937 98),Z3458,(R u15 Z530 15)⟩,⟨(R Z938 u17 17),Z2269,Z3828,(R Z938 u17 17)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z2696 u84 84) u114 114),Z4054,(R (R Z1259 u17 17) u26 26)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u90 Z1538 90),(R (R Z3122 u123 123) u128 128),(R (R Z298 u66 66) u86 86)⟩,⟨Z592,(R (R Z2059 u103 103) u112 112),Z3542,Z592⟩,⟨Z1065,(R (R u109 Z2326 109) u125 125),Z3881,Z1065⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z2750 u125 125),(R (R Z4109 u39 39) u103 103),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z395,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3222,Z395⟩,⟨(R u109 Z654 109),(R u34 Z2134 34),Z3617,(R u109 Z654 109)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u127 (R u109 Z2420 109) 127),Z3934,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 Z2841 127),Z4159,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1439,Z2922,(R u65 Z117 65)⟩,⟨(R u65 Z452 65),(R u98 Z1837 98),Z3339,(R u65 Z452 65)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u48 Z2224 48),Z3762,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1202,Z2643,Z4030,Z1202⟩⟩,⟨⟨(R u1 Z206 1),Z1500,Z3003,(R u1 Z206 1)⟩,⟨Z546,(R u98 Z1948 98),Z3465,Z546⟩,⟨Z963,(R Z2275 u112 112),Z3832,Z963⟩,⟨(R u90 Z1265 90),(R u61 Z2705 61),Z4062,(R u90 Z1265 90)⟩⟩,⟨⟨(R u15 Z308 15),Z1606,(R u63 (R u61 Z3128 61) 63),(R u15 Z308 15)⟩,⟨Z615,Z2080,Z3561,Z615⟩,⟨(R (R Z1072 u81 81) u86 86),(R u48 Z2342 48),Z3903,(R (R Z1072 u81 81) u86 86)⟩,⟨(R u90 Z1337 90),Z2767,(R (R Z4113 u39 39) u103 103),(R u90 Z1337 90)⟩⟩,⟨⟨Z401,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3226 u125 125) u128 128),Z401⟩,⟨Z671,(R u98 Z2151 98),Z3632,Z671⟩,⟨Z1159,Z2488,Z3938,Z1159⟩,⟨Z1400,(R Z2855 u103 103),Z4163,Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1418 u26 26),(R (R Z2884 u55 55) u64 64),(R u65 Z24 65)⟩,⟨(R u1 Z421 1),Z1792,Z3317,(R u1 Z421 1)⟩,⟨(R Z695 u16 16),(R (R Z2191 u47 47) u59 59),Z3642,(R Z695 u16 16)⟩,⟨(R Z1181 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3946,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z129 65),(R u61 Z1465 61),(R (R Z2959 u123 123) u125 125),(R u65 Z129 65)⟩,⟨Z512,(R u109 Z1898 109),Z3412,Z512⟩,⟨(R (R Z825 u79 79) u112 112),(R u48 Z2242 48),Z3787,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2652,Z4045,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1516,(R (R Z3093 u59 59) u64 64),(R u65 Z232 65)⟩,⟨(R Z559 u79 79),(R u48 Z2025 48),Z3495,(R Z559 u79 79)⟩,⟨(R u18 Z972 18),(R u109 Z2309 109),Z3858,(R u18 Z972 18)⟩,⟨Z1274,Z2733,Z4074,Z1274⟩⟩,⟨⟨Z353,Z1643,(R u61 Z3183 61),Z353⟩,⟨(R u15 Z621 15),(R u109 Z2102 109),Z3579,(R u15 Z621 15)⟩,⟨(R u18 Z1093 18),(R u109 Z2361 109),Z3917,(R u18 Z1093 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2787,Z4123,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R u90 Z1424 90),(R Z2907 u128 128),Z88⟩,⟨(R u65 Z434 65),(R u34 Z1800 34),Z3323,(R u65 Z434 65)⟩,⟨Z718,Z2205,Z3722,Z718⟩,⟨Z1187,Z2621,Z3956,Z1187⟩⟩,⟨⟨(R Z165 u2 2),Z1481,Z2965,(R Z165 u2 2)⟩,⟨Z522,(R u34 Z1923 34),Z3439,Z522⟩,⟨Z917,Z2258,Z3813,Z917⟩,⟨Z1235,Z2681,Z4049,Z1235⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1532 90),(R (R Z3118 u123 123) u128 128),(R u65 Z239 65)⟩,⟨Z565,(R u48 Z2031 48),Z3536,Z565⟩,⟨(R Z1048 u17 17),(R u109 Z2317 109),Z3864,(R Z1048 u17 17)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2742,Z4078,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z381,(R (R Z1655 u95 95) u128 128),(R u61 Z3187 61),Z381⟩,⟨(R u109 Z651 109),(R Z2114 u97 97),Z3613,(R u109 Z651 109)⟩,⟨(R Z1150 u31 31),(R u109 Z2365 109),Z3925,(R Z1150 u31 31)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2805 u86 86) u114 114),Z4156,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 Z1432 90),(R u61 Z2917 61),(R u1 Z102 1)⟩,⟨(R u65 Z447 65),(R u98 Z1827 98),Z3333,(R u65 Z447 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R Z2221 u123 123),Z3758,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1192,Z2633,Z3960,Z1192⟩⟩,⟨⟨Z194,(R (R Z1496 u95 95) u125 125),(R u90 Z2995 90),Z194⟩,⟨(R u15 Z531 15),(R u98 Z1938 98),Z3460,(R u15 Z531 15)⟩,⟨Z960,(R Z2271 u112 112),Z3829,Z960⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z2697 u84 84) u114 114),Z4059,(R (R Z1260 u17 17) u26 26)⟩⟩,⟨⟨Z300,(R u90 Z1539 90),(R Z3123 u128 128),Z300⟩,⟨Z598,Z2064,Z3543,Z598⟩,⟨Z1069,(R (R u109 Z2327 109) u125 125),Z3900,Z1069⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z2751 u125 125),(R (R Z4110 u39 39) u103 103),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z396,(R u98 Z1735 98),Z3223,Z396⟩,⟨(R u109 Z663 109),(R u34 Z2137 34),Z3618,(R u109 Z663 109)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3935,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 Z2843 127),Z4160,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1447,(R u61 Z2931 61),(R u65 Z125 65)⟩,⟨Z472,(R u98 Z1839 98),Z3341,Z472⟩,⟨Z814,(R u48 Z2228 48),Z3763,Z814⟩,⟨Z1216,(R Z2644 u123 123),Z4034,Z1216⟩⟩,⟨⟨(R u1 Z211 1),Z1502,(R u90 Z3004 90),(R u1 Z211 1)⟩,⟨Z547,(R u98 Z1949 98),Z3467,Z547⟩,⟨(R (R Z964 u81 81) u84 84),(R u109 Z2303 109),Z3847,(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 Z1267 90),Z2727,Z4063,(R u90 Z1267 90)⟩⟩,⟨⟨(R u15 Z314 15),Z1617,(R u63 (R u61 Z3135 61) 63),(R u15 Z314 15)⟩,⟨Z617,(R (R Z2089 u33 33) u45 45),Z3572,Z617⟩,⟨(R (R Z1074 u81 81) u86 86),(R u48 Z2343 48),(R (R Z3906 u39 39) u103 103),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1341,Z2768,Z4119,Z1341⟩⟩,⟨⟨Z402,Z1746,(R (R Z3227 u125 125) u128 128),Z402⟩,⟨Z677,(R u98 Z2154 98),Z3635,Z677⟩,⟨Z1168,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3939,Z1168⟩,⟨Z1401,Z2859,Z4164,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1420 u26 26),Z2889,(R u65 Z25 65)⟩,⟨(R u1 Z423 1),(R (R Z1793 u97 97) u103 103),Z3318,(R u1 Z423 1)⟩,⟨Z701,(R (R Z2193 u47 47) u59 59),Z3706,Z701⟩,⟨Z1182,(R (R Z2616 u55 55) u59 59),(R (R Z3949 u39 39) u103 103),Z1182⟩⟩,⟨⟨(R u65 Z130 65),(R u61 Z1466 61),(R (R Z2960 u123 123) u125 125),(R u65 Z130 65)⟩,⟨(R u15 Z513 15),(R (R Z1901 u97 97) u103 103),Z3432,(R u15 Z513 15)⟩,⟨(R (R Z826 u79 79) u112 112),Z2252,Z3789,(R (R Z826 u79 79) u112 112)⟩,⟨(R (R Z1230 u84 84) u86 86),Z2655,Z4046,(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z233 65),(R u90 Z1527 90),(R (R Z3094 u59 59) u64 64),(R u65 Z233 65)⟩,⟨(R Z560 u79 79),(R u48 Z2026 48),Z3496,(R Z560 u79 79)⟩,⟨(R u18 Z984 18),(R u109 Z2311 109),Z3860,(R u18 Z984 18)⟩,⟨Z1277,Z2736,Z4075,Z1277⟩⟩,⟨⟨(R Z374 u16 16),Z1646,(R u61 Z3184 61),(R Z374 u16 16)⟩,⟨(R u15 Z630 15),(R u109 Z2103 109),Z3581,(R u15 Z630 15)⟩,⟨(R u18 Z1094 18),(R u109 Z2362 109),Z3918,(R u18 Z1094 18)⟩,⟨Z1370,Z2793,Z4153,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1426,(R Z2909 u128 128),(R u1 Z89 1)⟩,⟨(R u65 Z437 65),(R u34 Z1814 34),Z3325,(R u65 Z437 65)⟩,⟨Z720,Z2214,Z3724,Z720⟩,⟨Z1189,Z2624,Z3957,Z1189⟩⟩,⟨⟨Z174,Z1490,Z2966,Z174⟩,⟨(R u15 Z524 15),(R u98 Z1932 98),Z3445,(R u15 Z524 15)⟩,⟨Z934,Z2259,Z3823,Z934⟩,⟨Z1247,Z2690,Z4050,Z1247⟩⟩,⟨⟨Z244,(R u90 Z1533 90),(R (R Z3119 u123 123) u128 128),Z244⟩,⟨(R Z588 u16 16),Z2053,Z3539,(R Z588 u16 16)⟩,⟨Z1063,(R (R u109 Z2323 109) u125 125),Z3866,Z1063⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z2747 u125 125),(R (R Z4103 u39 39) u103 103),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z387,(R (R Z1656 u95 95) u128 128),Z3196,Z387⟩,⟨Z652,(R u34 Z2122 34),Z3614,Z652⟩,⟨(R (R Z1151 u31 31) u55 55),Z2375,(R (R Z3928 u39 39) u103 103),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 Z2834 127),Z4157,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u90 Z1433 90),(R u61 Z2918 61),(R u1 Z104 1)⟩,⟨(R u65 Z449 65),(R u98 Z1828 98),Z3335,(R u65 Z449 65)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R Z2222 u123 123),Z3760,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1197,(R Z2641 u123 123),Z4019,Z1197⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1497 u95 95) u125 125),Z2997,(R u1 Z195 1)⟩,⟨Z541,(R u98 Z1942 98),Z3463,Z541⟩,⟨Z961,(R Z2272 u112 112),Z3830,Z961⟩,⟨(R u90 Z1262 90),(R (R Z2699 u84 84) u114 114),Z4060,(R u90 Z1262 90)⟩⟩,⟨⟨(R u15 Z302 15),Z1542,(R u63 (R u61 Z3125 61) 63),(R u15 Z302 15)⟩,⟨Z600,Z2067,Z3559,Z600⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R u109 Z2328 109) u125 125),Z3901,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z2752 u125 125),(R (R Z4111 u39 39) u103 103),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z399,(R u98 Z1736 98),(R (R Z3224 u125 125) u128 128),Z399⟩,⟨(R u109 Z664 109),(R u98 Z2145 98),Z3619,(R u109 Z664 109)⟩,⟨Z1156,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3936,Z1156⟩,⟨Z1394,(R u127 Z2847 127),Z4161,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u61 Z1454 61),Z2946,(R u65 Z126 65)⟩,⟨(R (R Z484 u2 2) u26 26),(R u98 Z1841 98),Z3352,(R (R Z484 u2 2) u26 26)⟩,⟨Z815,(R u48 Z2229 48),Z3764,Z815⟩,⟨Z1217,(R Z2645 u123 123),Z4035,Z1217⟩⟩,⟨⟨(R u65 Z226 65),Z1503,(R u90 Z3007 90),(R u65 Z226 65)⟩,⟨Z548,(R u98 Z1950 98),Z3488,Z548⟩,⟨(R (R Z965 u81 81) u84 84),(R u109 Z2304 109),Z3848,(R (R Z965 u81 81) u84 84)⟩,⟨(R u90 Z1268 90),Z2729,Z4064,(R u90 Z1268 90)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 (R u61 Z3137 61) 63),(R u15 Z317 15)⟩,⟨Z618,(R u109 Z2091 109),Z3575,Z618⟩,⟨(R u18 Z1081 18),(R u48 Z2344 48),Z3913,(R u18 Z1081 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2778 u50 50),Z4120,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1769 u33 33) u39 39),(R Z3228 u125 125),(R u1 Z411 1)⟩,⟨Z678,(R u98 Z2157 98),Z3637,Z678⟩,⟨(R Z1177 u95 95),Z2525,Z3943,(R Z1177 u95 95)⟩,⟨Z1404,Z2878,Z4165,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u90 Z1421 90),Z2898,(R u65 Z28 65)⟩,⟨(R u1 Z424 1),(R (R Z1795 u97 97) u103 103),Z3319,(R u1 Z424 1)⟩,⟨Z710,(R (R Z2195 u47 47) u59 59),Z3716,Z710⟩,⟨Z1184,(R (R Z2619 u55 55) u59 59),Z3950,Z1184⟩⟩,⟨⟨Z139,(R u61 Z1467 61),(R (R Z2961 u123 123) u125 125),Z139⟩,⟨(R u15 Z518 15),(R u34 Z1916 34),Z3434,(R u15 Z518 15)⟩,⟨(R (R Z827 u79 79) u112 112),Z2253,Z3791,(R (R Z827 u79 79) u112 112)⟩,⟨(R (R Z1231 u84 84) u86 86),Z2678,Z4047,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z1529,(R (R Z3096 u59 59) u64 64),(R u65 Z237 65)⟩,⟨(R Z561 u79 79),(R u48 Z2028 48),Z3500,(R Z561 u79 79)⟩,⟨Z1023,(R u109 Z2313 109),Z3861,Z1023⟩,⟨Z1280,Z2738,Z4076,Z1280⟩⟩,⟨⟨(R Z377 u16 16),Z1649,(R u61 Z3185 61),(R Z377 u16 16)⟩,⟨(R u15 Z632 15),Z2106,Z3582,(R u15 Z632 15)⟩,⟨Z1129,(R u109 Z2363 109),Z3923,Z1129⟩,⟨Z1375,(R (R Z2802 u86 86) u114 114),Z4154,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1427,(R Z2910 u128 128),(R u1 Z92 1)⟩,⟨(R u65 Z443 65),(R u34 Z1815 34),Z3327,(R u65 Z443 65)⟩,⟨Z722,(R Z2217 u123 123),Z3745,Z722⟩,⟨Z1190,Z2626,Z3958,Z1190⟩⟩,⟨⟨Z176,(R Z1494 u95 95),(R (R Z2990 u26 26) u50 50),Z176⟩,⟨(R u15 Z525 15),(R u98 Z1936 98),Z3449,(R u15 Z525 15)⟩,⟨Z935,Z2265,Z3826,Z935⟩,⟨Z1251,(R (R Z2695 u84 84) u114 114),(R (R Z4053 u39 39) u103 103),Z1251⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1536,(R (R Z3120 u123 123) u128 128),(R (R Z296 u66 66) u86 86)⟩,⟨(R Z590 u16 16),Z2056,Z3540,(R Z590 u16 16)⟩,⟨Z1064,(R (R u109 Z2325 109) u125 125),Z3868,Z1064⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z2748 u125 125),(R (R Z4108 u39 39) u103 103),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z391,(R (R Z1657 u95 95) u128 128),Z3220,Z391⟩,⟨(R u109 Z653 109),(R u34 Z2126 34),Z3616,(R u109 Z653 109)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2381 u112 112),Z3929,(R (R Z1153 u31 31) u55 55)⟩,⟨(R Z1391 u123 123),(R u127 Z2837 127),Z4158,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u90 Z1436 90),(R u61 Z2919 61),(R u65 Z116 65)⟩,⟨(R u65 Z450 65),(R u98 Z1836 98),Z3337,(R u65 Z450 65)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z2223,Z3761,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1200,(R Z2642 u123 123),(R (R Z4022 u39 39) u103 103),Z1200⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1499 u95 95) u125 125),(R u90 Z2998 90),(R u1 Z205 1)⟩,⟨Z542,(R u98 Z1943 98),Z3464,Z542⟩,⟨Z962,(R Z2274 u112 112),Z3831,Z962⟩,⟨(R u90 Z1264 90),Z2700,Z4061,(R u90 Z1264 90)⟩⟩,⟨⟨(R u15 Z305 15),(R u90 Z1545 90),(R u63 (R u61 Z3126 61) 63),(R u15 Z305 15)⟩,⟨Z609,Z2068,Z3560,Z609⟩,⟨(R (R Z1071 u81 81) u86 86),Z2329,Z3902,(R (R Z1071 u81 81) u86 86)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2753,(R (R Z4112 u39 39) u103 103),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z400,(R u98 Z1739 98),(R (R Z3225 u125 125) u128 128),Z400⟩,⟨(R Z665 u79 79),(R u98 Z2148 98),Z3620,(R Z665 u79 79)⟩,⟨Z1158,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3937,Z1158⟩,⟨Z1399,(R u127 Z2850 127),Z4162,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u61 Z1456 61),Z2947,(R u65 Z127 65)⟩,⟨(R u90 Z497 90),Z1850,Z3395,(R u90 Z497 90)⟩,⟨Z817,(R u48 Z2230 48),Z3774,Z817⟩,⟨Z1218,(R Z2646 u123 123),(R (R Z4038 u39 39) u103 103),Z1218⟩⟩,⟨⟨(R u65 Z227 65),Z1504,Z3071,(R u65 Z227 65)⟩,⟨Z554,Z1955,Z3489,Z554⟩,⟨(R (R Z966 u81 81) u84 84),(R u109 Z2306 109),Z3849,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 Z1271 90),Z2730,(R (R Z4067 u39 39) u103 103),(R u90 Z1271 90)⟩⟩,⟨⟨Z329,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u63 (R u61 Z3139 61) 63),Z329⟩,⟨(R u15 Z619 15),Z2093,Z3577,(R u15 Z619 15)⟩,⟨(R u18 Z1083 18),(R u48 Z2345 48),Z3914,(R u18 Z1083 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2781,Z4121,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),Z1780,(R u127 Z3260 127),(R u1 Z414 1)⟩,⟨Z679,(R u98 Z2161 98),Z3639,Z679⟩,⟨(R Z1179 u95 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3944,(R Z1179 u95 95)⟩,⟨Z1412,(R (R Z2881 u55 55) u64 64),Z4166,Z1412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
