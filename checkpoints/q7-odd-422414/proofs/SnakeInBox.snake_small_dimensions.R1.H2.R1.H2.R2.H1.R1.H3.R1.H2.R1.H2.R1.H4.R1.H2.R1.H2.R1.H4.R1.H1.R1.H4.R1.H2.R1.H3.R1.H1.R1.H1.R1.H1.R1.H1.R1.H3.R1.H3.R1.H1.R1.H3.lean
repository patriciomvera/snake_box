import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816619585683) (lf 66526963769369) (lf 3490145)) (node (lf 5570256915) (lf 1531963) (lf 128108608643271) (lf 138548666662936)) (node (lf 12550627467) (lf 125358554317000) (lf 1666395641519816786) (lf 12214599734)) (node (lf 12416589993) (lf 53331750412305) (lf 3326211) (lf 15369715802))) (node (node (lf 13355901063) (lf 12416622741) (lf 12765561280206010400794) (lf 3309941)) (node (lf 117108525703317) (lf 35738222026781) (lf 136904835915945) (lf 136349911810076)) (node (lf 1253521) (lf 7047094345) (lf 136905641320629) (lf 126456320278586)) (node (lf 3288702989) (lf 63228026200147) (lf 3227941) (lf 1876074))) (node (node (lf 11476885643) (lf 101167352135846) (lf 68725987057741) (lf 3383707)) (node (lf 12282159251) (lf 139101174472877) (lf 68726792478797) (lf 868387)) (node (lf 1384611) (lf 119860593524939) (lf 136905641238745) (lf 136352327729216)) (node (lf 792729753094504590) (lf 14564368595) (lf 3391803) (lf 133057014022256))) (node (node (lf 11745222795) (lf 136901614297269) (lf 63229100089443) (lf 10939990040)) (node (lf 14563877001) (lf 106115557171377) (lf 7584194641) (lf 14631157850)) (node (lf 127005875314855) (lf 15906611405) (lf 2072701) (lf 13825294414)) (node (lf 132503030849681) (lf 119311441748119) (lf 3162443) (lf 132503030849681)))) (node (node (node (lf 1204363) (lf 8929043885775664726162) (lf 136903762043081) (lf 3228003)) (node (lf 12013723795) (lf 1414163272303001626) (lf 127558852821190) (lf 102265050841116)) (node (lf 8043618171440365453450) (lf 118211393167559) (lf 16443662515) (lf 12214681654)) (node (lf 1400875) (lf 53331750363153) (lf 3547567) (lf 133055537627226))) (node (node (lf 900812294115631238) (lf 9002857885867424759956) (lf 121510733439179) (lf 3424633)) (node (lf 1237015) (lf 68723839311925) (lf 9150634525732254580904) (lf 12215148598)) (node (lf 12953297041) (lf 14564270279) (lf 136905641074869) (lf 136351925076026)) (node (lf 12684992683) (lf 133605092925651) (lf 3162407) (lf 16643981413))) (node (node (lf 42333143965709) (lf 1515577) (lf 139103053766861) (lf 11678122000)) (node (lf 14429642887) (lf 9298023808194401697964) (lf 139104396091565) (lf 16241279011)) (node (lf 1482921) (lf 5167996941) (lf 136905574121688) (lf 14630469699)) (node (lf 96218677297294) (lf 14832836821) (lf 3350935) (lf 138554706460786))) (node (node (lf 13892706439) (lf 136901614297257) (lf 133056209641634) (lf 105563317338136)) (node (lf 50031738724379) (lf 106115490054320) (lf 7583965233) (lf 15436464230)) (node (lf 127005875298439) (lf 5436465227) (lf 1711436585662906428) (lf 138552290541646)) (node (lf 132503030800529) (lf 118761685926038) (lf 3490135) (lf 132503030800529)))) (node (node (node (lf 2617319431) (lf 3825639475) (lf 136903761928345) (lf 3309933)) (node (lf 14161436819) (lf 12685107379) (lf 127008761233574) (lf 117658213859356)) (node (lf 8117414155484147122316) (lf 118211393151111) (lf 1099011914909499570) (lf 138550679928886)) (node (lf 102815948431499) (lf 132505178595529) (lf 3375385) (lf 15435874400))) (node (node (lf 5033271307) (lf 1396146674501828630) (lf 990912328639266970) (lf 3187075)) (node (lf 10268893331) (lf 139101174472891) (lf 7315742763) (lf 13825064995)) (node (lf 417827) (lf 15638143177) (lf 9150688575524852891828) (lf 117660629778496)) (node (lf 15906250925) (lf 133605092909203) (lf 3326251) (lf 131956831289446))) (node (node (lf 918828892453707914) (lf 66524816023607) (lf 1135028616763703452) (lf 119856431841296)) (node (lf 1253401) (lf 9298023808193998979228) (lf 1135037413527748780) (lf 16912449571)) (node (lf 1876149) (lf 7315628109) (lf 1121530463204868280) (lf 16107044931)) (node (lf 62126769446929) (lf 16443416725) (lf 3506497) (lf 62126769446929))) (node (node (lf 44533509398537) (lf 136901614280857) (lf 958565) (lf 119856968712216)) (node (lf 12550643867) (lf 811075) (lf 132506789224625) (lf 16644423800)) (node (lf 7046766631) (lf 114912858267791) (lf 16980549821) (lf 15369683030)) (node (lf 32439284441139) (lf 53332287348821) (lf 3391835) (lf 32439284441139)))) (node (node (node (lf 10134610055) (lf 12416622771) (lf 1117012018828214424) (lf 3391859)) (node (lf 86321931657363) (lf 846779546229620890) (lf 136905372803303) (lf 126454307012636)) (node (lf 10335993998) (lf 1035941177416278150) (lf 112434528969722038816768052) (lf 117660227125306)) (node (lf 837764100167843978) (lf 132505178546321) (lf 3490077) (lf 16643981408))) (node (node (lf 13624254603) (lf 101717107957911) (lf 68725987057755) (lf 3416479)) (node (lf 12282175639) (lf 139100906021021) (lf 7181459499) (lf 14631067738)) (node (lf 1466531) (lf 99740291179273090748661770) (lf 1693419988130267224) (lf 126456722931776)) (node (lf 97318524510375) (lf 1089990970954113170) (lf 3424567) (lf 16107044970))) (node (node (lf 113809185431691) (lf 66524816023593) (lf 193520556802136) (lf 133050571571216)) (node (lf 10330573028832560988168) (lf 175926223011896) (lf 876647) (lf 12886327360)) (node (lf 100617059377319) (lf 13758980237) (lf 1990875) (lf 119860592590926)) (node (lf 97318524493969) (lf 12617969311018801217558) (lf 3195205) (lf 97318524493969))) (node (node (lf 7674638247921714299016) (lf 9150449853405433594008) (lf 2007269) (lf 10201415704)) (node (lf 102814874558603) (lf 1876169) (lf 132506722107568) (lf 12214362166)) (node (lf 7046766601) (lf 114363102445710) (lf 139104127525053) (lf 133055269191766)) (node (lf 102816619602099) (lf 66526426882121) (lf 3318163) (lf 102816619602099))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3514795)) (node (lf 10134659219) (lf 33539064422427) (lf 128108608643239) (lf 10940022812)) (node (lf 14698111115) (lf 1630279) (lf 1666395641519816754) (lf 12214640694)) (node (lf 15637815465) (lf 62127843434513) (lf 3350935) (lf 126458467762266))) (node (node (lf 13356032135) (lf 16443187381) (lf 1558296054712647706) (lf 3252619)) (node (lf 117110136316053) (lf 68723839311931) (lf 136905372803273) (lf 138548935098396)) (node (lf 1581209) (lf 5436416009) (lf 134706483601589) (lf 12483117114)) (node (lf 7315267629) (lf 63228026216531) (lf 3260709) (lf 16107044965))) (node (node (lf 13624369291) (lf 101167352135830) (lf 68725987057693) (lf 83572547584016)) (node (lf 14429642899) (lf 139101174472861) (lf 68726792478765) (lf 1335402)) (node (lf 1417379) (lf 113263389532298) (lf 136905641238713) (lf 138551351017536)) (node (lf 96768768688294) (lf 14832804051) (lf 3440955) (lf 136355548954736))) (node (node (lf 13892706443) (lf 106115288719529) (lf 106993846205060452603936802) (lf 11678187544)) (node (lf 14564139161) (lf 12953559225) (lf 7584194609) (lf 1425504)) (node (lf 100617059360903) (lf 14832738445) (lf 68727329235005) (lf 131955220676686)) (node (lf 132504104607917) (lf 119311441649815) (lf 3359063) (lf 132504104607917)))) (node (node (node (lf 1335435) (lf 8929061900174174208146) (lf 119311441666201) (lf 3211625)) (node (lf 14161207443) (lf 1414163272302936090) (lf 127558852821158) (lf 105563585773596)) (node (lf 1286173) (lf 127007486189767) (lf 134706483716307) (lf 131953610063926)) (node (lf 10994736873683535806474) (lf 62128917192721) (lf 3178773) (lf 136354072559706))) (node (node (lf 900812294652502150) (lf 1499191) (lf 14698569931) (lf 3449251)) (node (lf 47830433718279) (lf 68723839311901) (lf 9150666052578913616040) (lf 12482723875)) (node (lf 105563586494608) (lf 15638012103) (lf 139104664330421) (lf 138550948364346)) (node (lf 15906218155) (lf 118211795902611) (lf 3309863) (lf 16644874360))) (node (node (lf 95117487743115) (lf 35737953558581) (lf 121510733389981) (lf 100065222246416)) (node (lf 14429905047) (lf 9298023808194401697948) (lf 132507057627309) (lf 16241680498)) (node (lf 1876137) (lf 6241787981) (lf 136905574121656) (lf 786499)) (node (lf 1450033) (lf 16443449557) (lf 3375425) (lf 138555109113976))) (node (node (lf 113811198697607) (lf 136901614297241) (lf 827491) (lf 10201096216)) (node (lf 50031738707987) (lf 581699) (lf 132507057856721) (lf 1425514)) (node (lf 6715398561535624495238) (lf 5302214727) (lf 1711436585126035516) (lf 119861129461846)) (node (lf 7084346957107568115856) (lf 118761685827734) (lf 3539287) (lf 7084346957107568115856)))) (node (node (node (lf 2617434119) (lf 4094074931) (lf 1117012018962530504) (lf 3342701)) (node (lf 7748434236364146507923) (lf 12685107371) (lf 1908841) (lf 119857237147676)) (node (lf 1269911) (lf 127007486173319) (lf 2007157) (lf 105565599039546)) (node (lf 102816082649227) (lf 114912858284177) (lf 3490073) (lf 868448))) (node (node (lf 2885902347) (lf 1396146674501730326) (lf 1810525) (lf 3219847)) (node (lf 100615582834835) (lf 103916399665309) (lf 59930565173323) (lf 13825761358)) (node (lf 811043) (lf 15638012041) (lf 9298262528114529304756) (lf 119859653066816)) (node (lf 15906349229) (lf 981902380739747986) (lf 3162419) (lf 133056342933606))) (node (node (lf 918828892453732493) (lf 66524279136281) (lf 1135028616763637916) (lf 9664462864)) (node (lf 48932092846101) (lf 1581121) (lf 925803) (lf 16912769148)) (node (lf 1026919682631073954) (lf 14027432139) (lf 2072819) (lf 16643981379)) (node (lf 106114751783085) (lf 9003002018649834406036) (lf 3522881) (lf 106114751783085))) (node (node (lf 14026940559) (lf 136902151184553) (lf 1876195) (lf 10201333784)) (node (lf 14698127515) (lf 11953940565911115726914) (lf 132506990739664) (lf 16912859260)) (node (lf 3825606697) (lf 113813078204559) (lf 16980484317) (lf 126458199326806)) (node (lf 63225878470707) (lf 53332287348809) (lf 3440987) (lf 63225878470707)))) (node (node (node (lf 11208351879) (lf 12685058227) (lf 1794139) (lf 3424627)) (node (lf 99516339626131) (lf 1548349) (lf 132506789404873) (lf 10469851164)) (node (lf 1286297) (lf 1035945575462789254) (lf 112434676557187076642734132) (lf 119859250413626)) (node (lf 1417261) (lf 941365585509941392) (lf 3522845) (lf 16912449632))) (node (node (lf 10403045515) (lf 101717107859607) (lf 53332555816989) (lf 3441021)) (node (lf 14429659287) (lf 106115557138589) (lf 13355929156955920744490) (lf 1335392)) (node (lf 1859747) (lf 120410416455883) (lf 1693419988130267192) (lf 12885770304)) (node (lf 97318524510351) (lf 6241820755) (lf 3506487) (lf 16241279082))) (node (node (lf 11745239183) (lf 66524816023577) (lf 193520556802128) (lf 136349106503696)) (node (lf 10268893333) (lf 175926223011888) (lf 876623) (lf 1425475)) (node (lf 96218610196615) (lf 14832771277) (lf 1990843) (lf 13825212494)) (node (lf 132503030849705) (lf 1540279456911474710) (lf 3293509) (lf 132503030849705))) (node (node (lf 5570207763) (lf 9150418326558640242840) (lf 1892455) (lf 131951596797976)) (node (lf 120407060603019) (lf 1745101) (lf 1085497268139327664) (lf 113261912113206)) (node (lf 11879653543) (lf 113813011087502) (lf 1139544861982818492) (lf 136353804124246)) (node (lf 100617462112403) (lf 66526426882073) (lf 3375457) (lf 100617462112403))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 136903762043093) (lf 3539297)) (node (lf 14161191059) (lf 32439015923739) (lf 128108608413863) (lf 11678220316)) (node (lf 14698373275) (lf 56630687948871) (lf 1666395641519685682) (lf 15369420854)) (node (lf 15637881001) (lf 53331750395921) (lf 3449251) (lf 14630600794))) (node (node (lf 7305658333200028598407) (lf 16443220149) (lf 1558296054712582170) (lf 3375481)) (node (lf 117110136348821) (lf 68723570860085) (lf 136905372803241) (lf 1425443)) (node (lf 1581201) (lf 7047159881) (lf 139104933028053) (lf 131953878499386)) (node (lf 7315365933) (lf 63227757748243) (lf 3309861) (lf 16108003440))) (node (node (lf 13624500363) (lf 101167352037526) (lf 139103053766869) (lf 85771570872336)) (node (lf 118209782145171) (lf 139100905971869) (lf 110016382146554406048989228) (lf 16107044899)) (node (lf 1482915) (lf 119860459298954) (lf 136905641107641) (lf 13825065027)) (node (lf 96768768688270) (lf 16443416787) (lf 3506491) (lf 138554572243056))) (node (node (lf 113811198697611) (lf 106115288719513) (lf 126459139874978) (lf 100065759117336)) (node (lf 7969822186296669536392) (lf 12953559217) (lf 7584161873) (lf 1425509)) (node (lf 127005875364007) (lf 15906480269) (lf 1711436585663037532) (lf 133054732320846)) (node (lf 132503030833297) (lf 118211661586583) (lf 3408215) (lf 132503030833297)))) (node (node (node (lf 1335443) (lf 8929061901273685835922) (lf 136903762043033) (lf 3359083)) (node (lf 12013756563) (lf 1414162721943142426) (lf 1044962122311188646) (lf 10469531676)) (node (lf 10478164998020038606868) (lf 127008023060679) (lf 16309313747) (lf 133053121708086)) (node (lf 102816082665643) (lf 132505178595533) (lf 3277077) (lf 138553095848026))) (node (node (lf 1138699) (lf 31339772796951) (lf 120410684874907) (lf 3506553)) (node (lf 47832447000599) (lf 106115557187765) (lf 7315742819) (lf 12886237248)) (node (lf 319523) (lf 14564335817) (lf 9298276040563618513108) (lf 12885450816)) (node (lf 12685025453) (lf 133604958691475) (lf 3244331) (lf 16913309820))) (node (node (lf 95118293049483) (lf 35737953558569) (lf 139103053717661) (lf 113259361976336)) (node (lf 118209782145159) (lf 9298023808194401632412) (lf 1135039063399366828) (lf 16643981347)) (node (lf 1482925) (lf 7315529805) (lf 136905573990584) (lf 15435874371)) (node (lf 35737416605713) (lf 14564368533) (lf 3408193) (lf 35737416605713))) (node (node (lf 13892968591) (lf 106115288703129) (lf 860261) (lf 113259898847256)) (node (lf 10537361555) (lf 614467) (lf 132507057856689) (lf 16107552880)) (node (lf 8486285992611741450374) (lf 114912858300615) (lf 16980549869) (lf 14362083414)) (node (lf 8855301943827363070096) (lf 118211594469526) (lf 3211609) (lf 8855301943827363070096)))) (node (node (node (lf 4764917767) (lf 3825639445) (lf 977398781112287384) (lf 3285391)) (node (lf 1220629) (lf 12550824107) (lf 66528037642343) (lf 10469769244)) (node (lf 1269903) (lf 127008023044231) (lf 68727597867123) (lf 12482797626)) (node (lf 837765199746654370) (lf 132505178595473) (lf 3522841) (lf 16107044960))) (node (node (lf 5033385995) (lf 1396146124410372118) (lf 53332555817045) (lf 3375485)) (node (lf 118207768879251) (lf 139100906021045) (lf 59930564976683) (lf 14362001443)) (node (lf 1368227) (lf 1663051) (lf 9298276040562678857908) (lf 12885688384)) (node (lf 15906218125) (lf 1089988771796639890) (lf 3359031) (lf 136354877866086))) (node (node (lf 9731956875) (lf 35737953542169) (lf 53332555800657) (lf 9664544784)) (node (lf 10330573011789929414664) (lf 35738222010417) (lf 925799) (lf 12215238710)) (node (lf 1368103) (lf 14832738507) (lf 2072795) (lf 16912449603)) (node (lf 132503030849709) (lf 1761367) (lf 3547567) (lf 132503030849709))) (node (node (lf 114910844559501) (lf 7084382990303170461848) (lf 1908965) (lf 15369175064)) (node (lf 102814874558611) (lf 1679561) (lf 132506990739632) (lf 102266795671606)) (node (lf 7046832169) (lf 114363102478534) (lf 16980484285) (lf 14362165334)) (node (lf 92484965266054652776169490) (lf 66526963769431) (lf 3490139) (lf 92484965266054652776169490)))) (node (node (node (lf 13355835527) (lf 16443154611) (lf 51133398212635) (lf 3506547)) (node (lf 117108525670547) (lf 35738222026805) (lf 132506789404841) (lf 131951865233436)) (node (lf 1286289) (lf 7047028807) (lf 139104933028083) (lf 12483035194)) (node (lf 3288703019) (lf 1080978823225868432) (lf 3178789) (lf 15436914790))) (node (node (lf 11476787339) (lf 100617327796375) (lf 68725718605853) (lf 3506557)) (node (lf 118207768879239) (lf 139101174472885) (lf 1941613) (lf 1876131)) (node (lf 368681) (lf 113813212455051) (lf 1693419988130136120) (lf 131954281152576)) (node (lf 97318524477583) (lf 7852433491) (lf 3522871) (lf 16643981418))) (node (node (lf 13892722831) (lf 106115288719541) (lf 193520556769360) (lf 138548129792016)) (node (lf 12416393367) (lf 175926222979120) (lf 843855) (lf 13825851470)) (node (lf 127005338443943) (lf 15906513101) (lf 1794235) (lf 15369617486)) (node (lf 106114751783057) (lf 1540279456911376406) (lf 3342661) (lf 106114751783057))) (node (node (lf 1812127763) (lf 9150449853405433495704) (lf 7047274535) (lf 133051108442136)) (node (lf 12550627475) (lf 1876173) (lf 1990771) (lf 117659958689846)) (node (lf 12416524455) (lf 1712209) (lf 3162371) (lf 138552827412566)) (node (lf 133602945179827) (lf 66526963769429) (lf 3408225) (lf 133602945179827))))) (node (node (node (node (lf 1335431) (lf 6863008549520194945170) (lf 119311441764505) (lf 3162467)) (node (lf 10403111059) (lf 1414163272303001642) (lf 127008828350631) (lf 100066027552796)) (node (lf 120409073868939) (lf 98531217785703672605851654) (lf 1666395090623021106) (lf 126456051843126)) (node (lf 15637749897) (lf 62128917192777) (lf 3514795) (lf 131956025983066))) (node (node (lf 13745036271623) (lf 16443154581) (lf 1558295504352788506) (lf 3408249)) (node (lf 954862087250813074) (lf 68723570860061) (lf 8855486620552901755048) (lf 1425571)) (node (lf 12953297049) (lf 14027399367) (lf 139104933028021) (lf 133053390143546)) (node (lf 11879686315) (lf 120410953392339) (lf 3326245) (lf 16242221170))) (node (node (lf 7453250302387237781643) (lf 100617260679318) (lf 121510733455517) (lf 10939924496)) (node (lf 12282159239) (lf 139100905906333) (lf 139104396091597) (lf 16107462768)) (node (lf 1417385) (lf 5436448843) (lf 136904835801273) (lf 14362001475)) (node (lf 96768768655502) (lf 14295916693) (lf 3522875) (lf 136355683172466))) (node (node (lf 11745222791) (lf 136902151184567) (lf 1089997568963535010) (lf 102264782405656)) (node (lf 1269787) (lf 12953526449) (lf 7584161841) (lf 1876142)) (node (lf 127005338427527) (lf 1695823) (lf 1711436585663037500) (lf 136353267253326)) (node (lf 132504104607913) (lf 118761685926086) (lf 3424599) (lf 132504104607913)))) (node (node (node (lf 89070240874630) (lf 1482805) (lf 136903762026649) (lf 3244397)) (node (lf 14161240211) (lf 103916399648939) (lf 127558852591782) (lf 113260167282716)) (node (lf 10478164998020038606860) (lf 127008023109831) (lf 16309313715) (lf 136351656640566)) (node (lf 96218878664843) (lf 114912858316945) (lf 3293461) (lf 1876064))) (node (node (lf 2885787659) (lf 1396146674501828646) (lf 14698504347) (lf 3539321)) (node (lf 47832446984199) (lf 106115557187757) (lf 7315742795) (lf 1335363)) (node (lf 352291) (lf 15638077641) (lf 9298276040563618513076) (lf 113262583201856)) (node (lf 11879686285) (lf 120410953375891) (lf 3309867) (lf 15435907174))) (node (node (lf 918828891648401546) (lf 35737953558553) (lf 139103053652125) (lf 117657408552976)) (node (lf 7896026202252887867526) (lf 9298010295745849426076) (lf 1080994217999302828) (lf 16644333688)) (node (lf 1876141) (lf 5436448781) (lf 136904768684216) (lf 868419)) (node (lf 62126769446957) (lf 16443482325) (lf 3440961) (lf 62126769446957))) (node (node (lf 44533509398541) (lf 136902151184565) (lf 893029) (lf 117657945423896)) (node (lf 10537361547) (lf 680003) (lf 132507057660081) (lf 16241770610)) (node (lf 8486322021408760414342) (lf 114912858300559) (lf 16980549853) (lf 14362124374)) (node (lf 1466419) (lf 1777753) (lf 3359067) (lf 1466419)))) (node (node (node (lf 11208302727) (lf 7852204085) (lf 1117012018962432152) (lf 3359091)) (node (lf 10182981059645284720658) (lf 12550758555) (lf 108807456308923179341512744) (lf 15369207836)) (node (lf 1237135) (lf 963883583378350214) (lf 66528306159701) (lf 113262180548666)) (node (lf 783720904639398026) (lf 132505178579089) (lf 3391773) (lf 16241279072))) (node (node (lf 11476770955) (lf 101717107957927) (lf 53332555817037) (lf 3391869)) (node (lf 10268893319) (lf 103916399599773) (lf 7181459531) (lf 14362632278)) (node (lf 1400995) (lf 58829979639883) (lf 2039929) (lf 15369502784)) (node (lf 8707709976289488486540) (lf 1089990970819895442) (lf 3408183) (lf 138553901154406))) (node (node (lf 96216999387275) (lf 66524816023605) (lf 1585320401323098192) (lf 131951059927056)) (node (lf 10330573028832560988180) (lf 1441187618913452080) (lf 925775) (lf 12483674170)) (node (lf 10847144904496058220550) (lf 15906480331) (lf 2072763) (lf 117661569302606)) (node (lf 106114751783081) (lf 1540279456911474758) (lf 3178821) (lf 106114751783081))) (node (node (lf 14027202705) (lf 9150449853405433594024) (lf 1941733) (lf 126454038577176)) (node (lf 120407060603027) (lf 1745097) (lf 132506990543024) (lf 105565330604086)) (node (lf 7046897705) (lf 114363102478478) (lf 139104664527037) (lf 131955757547606)) (node (lf 92487031301390908245950482) (lf 53332287348761) (lf 3539291) (lf 92487031301390908245950482)))) (node (node (node (lf 11208417415) (lf 12685090997) (lf 1558296054712647754) (lf 3539315)) (node (lf 99516339658901) (lf 35738222026797) (lf 136904835915977) (lf 133051376877596)) (node (lf 1581213) (lf 5973352521) (lf 136905641320661) (lf 15369453626)) (node (lf 3020251149) (lf 1728595) (lf 3195173) (lf 868453))) (node (node (lf 13624270987) (lf 828762948696850582) (lf 68725987057749) (lf 3539325)) (node (lf 118209782161559) (lf 106115557073053) (lf 68727060930667) (lf 15436374118)) (node (lf 10773348927599370633250) (lf 120410416439435) (lf 1693419987324829752) (lf 133053792796736)) (node (lf 96218744414351) (lf 5973385237) (lf 3359035) (lf 16912449642))) (node (node (lf 113811198713999) (lf 101717107974297) (lf 1859683) (lf 85772107743256)) (node (lf 14563877015) (lf 1441187618913452080) (lf 1974385) (lf 14362722390)) (node (lf 100616656707719) (lf 14027432077) (lf 138554707230906) (lf 126457662455886)) (node (lf 132504104607919) (lf 1540278906820018198) (lf 3162439) (lf 132504104607919))) (node (node (lf 3422773267) (lf 9150449853405299277976) (lf 6913024071) (lf 136349643374616)) (node (lf 14698111123) (lf 1876181) (lf 64329148424243) (lf 119858981978166)) (node (lf 15637749927) (lf 62128917192783) (lf 3293443) (lf 14630518874)) (node (lf 102816485367955) (lf 66526963769417) (lf 3440993) (lf 102816485367955))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3632481d10db1 0x1f3e26a84d70ebd 0xdda3e8c32d0601 0x1bb23e9c37b064e) (w 0x19da3eac6e909aa 0x19042e547d78802 0x1e54200867a8fb3 0x16242e947db8f86)) (q (w 0x1ed43eb87908ba7 0x1f7631586288faf 0xb7429d87df8b9e 0x1f8e19684188fc3) (w 0x17fa205c40b0601 0x1f9e31487e58c56 0x18923f4c53d08ba 0x19042fd47eb8c82))) (q (q (w 0x16fe32085be8fdb 0x17e42d247ef8bf6 0x16d23f8c13f0bb6 0x92412147eb8fd6) (w 0x1fd60bf84aa8fe7 0x1f423fbc01906f1 0x1fee1bc87f986a6 0xe3e1c783930601)) (q (w 0x18b21c9c33d0601 0x10ec34e47fd8b0e 0xc0c1bd47ff8f0e 0x200e150869c9003) (w 0x1ec2402c38b08b9 0xdea403c4d309b2 0xc3c3c147fb8ff6 0x18c42d948098ed6)))) (q (q (q (w 0x4fc0fb859d0b67 0x202e065811883ef 0x12a2406c251045d 0xdd2407c32b090a) (w 0xb5a408c38d067a 0x88c29a48138546 0x13e41ae84f4902b 0xc9c19683ea902f)) (q (w 0xc641c683009033 0x16fc2e5481b864e 0x207e24c84f4903b 0x122a3fcc3c10ff1) (w 0x1ce424c882182ca 0x1d0439e86d90dee 0x2096206854e9047 0x209e31b86390bf9))) (q (q (w 0x1bea414c6b7001d 0x1802415c6d500da 0x20be2e8882d8c06 0x16142dc483188b6) (w 0x18dc31c85cc8b73 0x17ba41ac2db1067 0x20e62fd88378c82 0x170241dc5870b89)) (q (w 0x20ec2fa45c18c72 0x1ae635c800e9077 0xb6a41ec8370c69 0x1b4c007483f9062) (w 0x210e356800e9083 0x168a35dc6bb001d 0x25c09f858d0c2a 0x168e18783748b1b))))) (q (q (q (q (w 0x1d6a205c4070815 0x3a30ac6bb00c6 0x3a35ec3010d7a 0x16d2422c0ff0206) (w 0x1ff429e48478c82 0x21263ef853c8ffb 0x8cc425c8470b95 0x213e0f78288909b)) (q (w 0x179a2c3c5870b75 0x19042f148518c56 0x3a42ac62510a7 0x1ff42f446a98d52) (w 0x215e0c781c48ffb 0x1cc437e82510ef5 0x216e0b2824690b3 0x1c3a224c4490601))) (q (q (w 0x217638086fd07ea 0x18da42fc8530bf5 0x10342a648618c72 0x21960bf815290c7) (w 0x178e16d87d90bc5 0x1c0439a82510f31 0x21a6036811890cf 0x54a435c06d0389)) (q (w 0xbca35bc7710d6e 0x1b4c0a9486d8bae 0x21be2ab86d38f5a 0x160e09f85830b4d) (w 0x169e17982150fe1 0x21923f8c51d0a99 0x15342a784790a42 0x20bc16d4865826a)))) (q (q (q (w 0x21ce1d783e890e3 0x91a43ac0631085 0x1ae243bc1350272 0x21e6082810101fa) (w 0x46243dc4c709e5 0x21fe080887d80c2 0xba243ac8750e5d 0x17042db488183be)) (q (w 0x17c631c85f09107 0x14742a448858bca 0x1ddc24c8772910f 0x222e0b2848e9113) (w 0x114446c1650391 0x1941bc83770636 0xa8c15086a2911f 0x1a7c15087269123))) (q (q (w 0x22560c981c89127 0x225e34282ab0de5 0x226634d82ab0f7d 0x3a44dc6a7001d) (w 0x13743b9487790ee 0x1acc007489d8eae 0x206e40d84f88d67 0x12a20b6c13502d9)) (q (w 0x227e27b84f5065e 0x228626c84d50f71 0x228e0ac81d7038d 0x229623a84790a95) (w 0x13e2453c2010485 0xe72454c32d0662 0xde41bd832d06a6 0x1bb426986ea9157)))))) (q (q (q (q (q (w 0x1b7c1fa86f0915b 0x1e6c21e877e915f 0xbec1ce48b18d2a 0x190430648b385ee) (w 0x22d618983788c1b 0x9e613e814904f1 0x9f60a3814d04f5 0xd1230dc62b0c35)) (q (w 0x22de1bd862b86a6 0x190430b48b986f2 0x13d41ae84d08c2f 0x19060a5818509f2) (w 0x22ee2b4883305b1 0x18ea45ec12304f5 0x161631485690b0a 0x18a606480c3001d))) (q (q (w 0x189a45fc47709a1 0x14ec2b288c190c2 0x200619a88009187 0x14f22bec6310af9) (w 0x100429e45178a2e 0x186631c8618918b 0x19ca463c6170c49 0x1e64433812304a6)) (q (w 0x48c33748c98456 0x1ef4128873a9197 0x233e193831a919b 0x1412468c02106f1) (w 0x1fac29f48d38a2a 0xdda46ac2330fd7 0x662467c37b119e 0x7240e388d7834e)))) (q (q (q (w 0x4d409b81c891b3 0x19fa46cc8d911b7 0xa2a46ec24f04a2 0xb3c17448df903a) (w 0x51c0a488e183ce 0x1b5412886d891c7 0x239e12786f491cb 0x171a474c3910601)) (q (w 0x14542b445898b12 0x231612988c48b8f 0x119a475c0a90231 0x18d2233c13b08e6) (w 0x48c39948ed8b7e 0xb7439a48ef8ce2 0x23ce3f3853e91e3 0x23d60aa81890391))) (q (q (w 0x23ba441c883045d 0x1122477c25104a6 0xf2c2984445888a 0xb6442582308893) (w 0x6a40d681c491ef 0x23ee0bd81c491f3 0x23f646c80410391 0x236e00788db0d4d)) (q (w 0x232a47fc1f30511 0x232e115885904a6 0xba2480c3c50769 0x13bc267490384c6) (w 0x241e24d84f2920b 0x1782484c4bd09e5 0x14543b445e18c62 0x1a4036889a9217))))) (q (q (q (q (w 0x243e249848c921b 0x8ca3e6c7cd0dd9 0x12fc2b5491182aa 0x245612987409227) (w 0x245e034801f0231 0xfa448cc3290631 0x10c08c491b87da 0x5b40be8242923b)) (q (w 0x2486187837a923f 0xfb2491c2a70d15 0xdda492c01f0046 0xc241ba492780da) (w 0x1cbc03488749253 0x24ae07f811890eb 0xfaa496c14d03d9 0x60c25447f98ff2))) (q (q (w 0xd12497c4f309ee 0xc441f64931885e 0x24d60a3827e9267 0x15242a782230a65) (w 0x18a63568628926f 0x91a356c06d06f5 0x19840074939923e 0x42be85d68cc3)) (q (w 0x504007457d85e6 0x152423c89368283 0x1dac07486908baf 0x1b5412786629277) (w 0x11962398464927b 0x116249fc329062d 0xbec229487190e2 0x80c123445188a2)))) (q (q (q (w 0x15240c2854c88a7 0x250e0fd82429283 0xb624a2c2ab05b1 0xd8426848499092) (w 0x251e0f384f489a3 0x11724a4c49909f1 0x25361ee894b90be 0x72c4a7c49309f1)) (q (w 0x254612d82dd0a7e 0x13e427981b109a1 0x3c0c7815292a7 0xc024aac16702ba) (w 0x255e45484f50996 0x10924acc30f07d9 0x23ec0e4495b8872 0x10c01d837691f7))) (q (q (w 0x257e41c845892bb 0x161c2f449618846 0x258e21d86848b0f 0x179e2f387e508b1) (w 0x1f960b0849d0915 0x1a124b2c17b02d9 0x10e421d86f30572 0x17762ee82f28573)) (q (w 0x18dc31c85fd08b1 0x16d63f685b48c6f 0x15aa3f6c0630231 0x25a616c89679066) (w 0xdf422d496b8546 0x25be275854892db 0x1a144b8c11f0db1 0x25d6056894c92e7))))))) (q (q (q (q (q (q (w 0x25122f4c6030bd1 0x1b624bbc6050ba6 0x17542de49798246 0x1a9e35388448b7b) (w 0x21161bb801d06e9 0xa224bdc2a30db1 0x47c342497d854e 0x180c31e856a92ff)) (q (w 0x211418d46018c02 0x9a42a7484586ea 0x90c00f816c9303 0x22c12149838482) (w 0x122c0be854e930b 0x58424549878942 0xc5a4c5c4a11313 0x2636244848b0046))) (q (q (w 0x12424c7c3130921 0x15223fac4890fea 0x225c36c49918932 0x264e0bf84a6912f) (w 0x217c22b49958a9e 0x2fc20c499787ba 0xbca4ccc3e707da 0x103c2a645db8bb6)) (q (w 0x17d630185f49337 0x11622f7c7d90bdd 0x17fc22c47d992ee 0x124c27a49778872) (w 0x239416e853f0396 0x48c331499d8db2 0x198a4cfc6d5015a 0xc3c1f349a184a6)))) (q (q (q (w 0x269624c84f29347 0x15324d3c25b1091 0x4ec23249a984ce 0x82e09c820a88cb) (w 0x14b20b5c13502d5 0x11e4298452d88f2 0x14ce23c85328a63 0x822234c13b08d1)) (q (w 0x4dc0ca42098272 0x66609b8198832b 0x5ba0cbc137032d 0x4e4106416f826a) (w 0x203e23a880e841b 0x81a297c4790a5d 0x11e440a42078272 0x14d623c8534902b))) (q (q (w 0x129a267c477099d 0x11d425544a788ea 0x133623b84cc8957 0x1f32254c4750951) (w 0x18c48647cd85a6 0x112623c8448921b 0x62a46bc13711ad 0x11b424b418b825e)) (q (w 0xce61768338892f 0x146228dc4710a35 0x4c40fa451988e2 0x131623784c483eb) (w 0xc1a0abc12d02ad 0x4cc231430785d6 0x118e23b89048267 0x7da465c8cb0ef5))))) (q (q (q (q (w 0x4dc4aa41318262 0x24161fb897483ef 0x22bfc57f0001 0x167409f40018b02) (w 0x16762cf813e8b03 0x4fa2cfc5a1027d 0x1764179413f8b4a 0x165e31c859685e7)) (q (w 0x16622c9c6030b25 0x17542ca45998c06 0x166e2ea859a8b2b 0x177a2d0c6310c0d) (w 0x18c42d445a58c62 0x1676319859c8b53 0x1822179c63305e5 0x188c2cf45d58c46))) (q (q (w 0x163e2fc858e8b3f 0x176a2bfc5f90afd 0x17242d845d98bf2 0x62e480008b63) (w 0x3a09ac135001d 0x4ec0074145828a 0x4de09b800e8277 0x3a09cc139001d)) (q (w 0x1abc00741438286 0x176e35f800e8b93 0x3a2efc6cb001d 0x1a0c00745f98d8e) (w 0x181e367800e8c07 0x3a304c6c3001d 0x1c0a9400f8c8e 0x2e0058152800f)))) (q (q (q (w 0x4ca006c00d02a5 0x11a2099c46b05e2 0x5fc407415388e6 0x118e1ae846288d3) (w 0xdd2311c003111d 0x12a427c46318606 0x18ce45f81b1028e 0x3a44be4639925e)) (q (w 0x2c00381388c8f 0x1abe15082d88d07 0x259235fc36109ed 0x1b0e1218241018e) (w 0x1b1e29e885507b5 0xd12365c33b1089 0x1b3e1bc8375007e 0x13cc27c81b1117d))) (q (q (w 0x15ac41e8424901f 0x2156153843d01d2 0xb6a447c51f1321 0x22c1d9495592ce) (w 0xcdc2d186dc92cb 0x1f7c29f4975866a 0x1c44d47df85ba 0x123a4bec00b001a)) (q (w 0xc0c4d5c49302aa 0x26be0028108935b 0x90a4d8c0e7084d 0x254a4d9c2050182) (w 0x7bc3f949b58932 0x12f40e58954936f 0x255624c84f309f2 0x26e606280cd1135)))))) (q (q (q (q (q (w 0x25f2363c0ad0d8d 0x26ee373826f04e6 0x107c28084b30ac9 0x174c16f44b390c2) (w 0xc6c1bc49bd8c7e 0x21141a2803f0006 0xaac41a8568937f 0xf6a41ac515087a)) (q (w 0x6c09a49c1815a 0x1b1e12986c69387 0x18422c2c5850a79 0x6960d284c50bb2) (w 0x16762ce860b092d 0x18461bc80630689 0x10c24e2c03f1135 0x12644c646a78d4e))) (q (q (w 0x27260e582da938f 0x25f24e5c37d09e5 0x554245497d8dce 0x5dc24b49cd8926) (w 0x273e05d83e8892f 0x1136226844f0601 0xfac1f3808b076d 0x13124e8c30d089f)) (q (w 0x126c24449d38c1e 0x24224ebc30d13ab 0x242629c85650926 0x225a4ecc4db0dd5) (w 0x5aa44bc11b0246 0x46c34249db817e 0x12224efc43b13bb 0xc9c27949e1861a)))) (q (q (q (w 0xcbc27a49e38656 0x155437049e589ee 0x27a61ab834293cf 0x14f24f5c5550de5) (w 0x7d224bc539092e 0x84c116811f12f6 0xbcc305849683eb 0x8b412186d48427)) (q (w 0x924054850503de 0x18dc2b4422d87b6 0xb644178458892f 0x1244195848a8c17) (w 0x25ee15088708c6f 0xfaa4f6c2250a69 0x2d444d49ef862a 0x23412140b5817a))) (q (q (w 0x27c624486e8817b 0x113a182c30507ad 0x27424f9c2f7064e 0x126c40749d185ee) (w 0x1f7448449f585ea 0x111c180490990c2 0x144c2a544478896 0x218416c85690492)) (q (w 0x116c30285fd0ba6 0x62a225c95506fa 0x27ba2d6c59f0b5a 0x126422549558192) (w 0x27de13382e88897 0xa9c4fcc60108b5 0x47434249fb8886 0x1224011816a93fb))))) (q (q (q (q (w 0x86410549ff8916 0x5a4500c247048a 0x128c1804169818e 0x102420283009407) (w 0x281e24f8488940b 0x263224fc49f13c1 0xc024f0c4890652 0x1f42504c411081e)) (q (w 0x24da3e8c3c906b6 0xb62505c2f70946 0x283e36c8a0d8546 0x152a508c2a305b5) (w 0x24da509c52704c2 0x91a49bc2f7065e 0x9842a64a158402 0xb14163897c942f))) (q (q (w 0x286e15188709433 0x15ea50ec26112f9 0xe8c1824a1f9432 0x285e2908a16860b) (w 0x112a510c98713fd 0xcb44fa4a238546 0x289e265897c944b 0xba2514c2a905b1)) (q (w 0x128c4074a2b855e 0x28be02e8376945b 0x27f2318c3350c61 0x18c420f49fd81d2) (w 0x18c6429883707ae 0x18c631885fb08b1 0x1ba2518c183094d 0x1bac26c88ad0932)))) (q (q (q (w 0x28d61f786309467 0xf5a51bc30f0911 0x28ee1d18a398bce 0x254c40783570d4d) (w 0x1a9a4a9c6e709e6 0xe7c4a987d106da 0x11642fd885307ae 0xc4c18183ef0dce)) (q (w 0x28ec37089d90dba 0x122451b83030dbe 0x54c26c88ad0dd2 0x276436e8a330dd6) (w 0x1a9e1f786ef0dc6 0x22b243dc87b1159 0x2814519887b071a 0x1a9c4ec86dd0dce))) (q (q (w 0x54c26c89f090f7 0x214c1eb83030dd6 0x28d41be84570bf6 0x21ec36f83a31466) (w 0x1bbc37189d90dba 0x1364374487b87de 0x1a9c43d89e693e3 0x21ee1d5890c8d4f)) (q (w 0xfaa294c5290a99 0x1ba23fbc3110fee 0x54c51984d9146e 0xf1418049e78dd6) (w 0xcd4486837a946b 0x279c36e4a3b883e 0x12640b649e793b2 0x257c20f4a3d894a)))))))) (q (q (q (q (q (q (q (w 0x198c1fb8a3892bf 0x1224510830304d6 0x28cc26c854f0dd2 0x1b7c1d186eb02a6) (w 0x1a9c37786e313ce 0x27061fb89c093cf 0x153c51081b11439 0x22b451984f309f2)) (q (w 0x288c36b4a1d930e 0x2884133855d0db2 0x1bcc4568a330a9e 0x1a9c37181530aaa) (w 0x1baa353c9e70dc2 0x1a9c4f3c6e909b2 0x1fdc4e283788d4f 0xc1a4e2c30f0b46))) (q (q (w 0x561ed83d7002a 0xc3c4e2808b07d5 0x24242ff43079346 0x271622c89098bfa) (w 0x288617b8309089d 0x198a519c03d06ed 0xfbc20083eb016a 0x14fc27382dc9473)) (q (w 0x1fce3f9853e89cf 0x24420f85f30fba 0xbec4dc8999073e 0x6c1a2889b02d6) (w 0x25d41f78331007e 0x1bc418385a306f2 0x5fc24986eb0d4e 0x54c51b830f0922)))) (q (q (q (w 0x17ce37089d90dba 0x21ec4bac0cb12b1 0x6c0b589d90dba 0xe7c4ba816a90f7) (w 0xcd41a2841f0006 0x17ec41b887b06f6 0x12440bf86e308ae 0xe34180837d0dc2)) (q (w 0xcbc353830f0fea 0x1b740a98a370be6 0x276a2f9c6e713b2 0x28e41f586630006) (w 0x256243dc3ef0802 0x226c0b583a7018a 0xcec19f801b0602 0xc1c2d183790662))) (q (q (w 0x25d60bf830f0dce 0x1f7429c851513d5 0x25d41be84570bfe 0x124c0bf887b0be6) (w 0x1b8c1878a370922 0x54c37786a70de2 0x1b722f9c9d90dba 0x1b841d189d90c62)) (q (w 0x7bc3f9816a90f7 0x141c0bf84930036 0x12dc248848906f6 0x107c18180a9066a) (w 0x185c3ee83d707b6 0x17ec2ff8853106e 0xe8c43d837d08ae 0x276436e86eb0dc2))))) (q (q (q (q (w 0x1bcc28a89c48fe7 0x1b7c3f988ad0aaa 0x265a43dc6ef02a6 0xc0c2d983a503ea) (w 0x160428085030d0a 0x12b415382a50912 0x14f424981770986 0x145429c85650ad2)) (q (w 0x15742aa86d70de6 0x21843ee86a50dca 0x17ec2fe85ff0c2e 0x1fcc43d837d08ae) (w 0x1b8c2f986df115e 0x1bac0a986a70de2 0x1f9c22c41778dde 0x5de0bb89e683eb))) (q (q (w 0x11621d2c12311c9 0xb644bc4581905a 0x4c610881308b67 0x8462ec86210a31) (w 0xfa228cc9ab0a7d 0x13ca2f9c3b1018a 0x12642d186a786ae 0x18c1bb47e7871a)) (q (w 0x37c12147f3867a 0x152c28f8509082a 0x1b8c51186d904ce 0x1f9c4f3487b8932) (w 0x276436e86e7140a 0x924488848e92eb 0x147c1ee854b0606 0x1b7c3318415015a)))) (q (q (q (w 0x1b542de88530246 0x21ec30285fb0db2 0x126437184591446 0x25d4512855b0dae) (w 0x21ee45681770de6 0x279a474c38d11d1 0xe44516487b90f6 0xe4449449758602)) (q (w 0x25e61d883e89253 0x203c2908181144d 0x26442a784f309f2 0x26ae37589f10932) (w 0xe344ba888f13e1 0x1b9c43d86eb1356 0x22b40bb89d90dba 0x1bc41f789aa90f7))) (q (q (w 0xc0444789e692eb 0xfbc4ba838d0722 0x1b740bb86e710f6 0x21ee45686f113b2) (w 0x21ea4bac18109f1 0x124243dc1770aa6 0xec4286889b0036 0x1fec40880b512b2)) (q (w 0x27c417d86e7061e 0x22b417a82fb0832 0x21ec29b89d90dba 0x168a05ac1770dd6) (w 0x279c308c30f0c22 0x1b740bb8559016a 0x146411940b593b2 0x2a406586d504a6)))))) (q (q (q (q (q (w 0x1b744f3830f12b2 0xea42de87dd13b2 0xc0430285ff0cc6 0xe341c884570816) (w 0x1b8c37380b506fa 0x276436e88ad02ee 0x104a05ac3ef10f6 0x277228cc2f505f6)) (q (w 0x18142c488118c8e 0x120428881ef08b2 0x276436e880f0d9e 0x1b842ad86d70de6) (w 0x7bc40849ab8ab2 0x124c29f82490486 0x9241328a0e9023 0x2044244850f0486))) (q (q (w 0x1564370855b0dae 0x13ac091899c9023 0x1a1425789fa9373 0x225c2d949c5884a) (w 0x1bcc06f8811074a 0x1f7430285890ba6 0xfbc1be84570bfe 0x39c4278242874b)) (q (w 0x162408c80e3112e 0x2a41f784570c0a 0x15ac25e899c8b67 0x265c2d988970246) (w 0x1bcc1d2830306e2 0x276436e855b0dae 0x17f443086050ba6 0xdf422b85ff0fba)))) (q (q (q (w 0xf2c1e089ab07de 0x279c5128413082e 0xfbc45681770dc6 0x14dc05a85190dbe) (w 0x12c414340b590f6 0x16ce15183a58ad6 0x268c18383a911d1 0x276436e89e70dce)) (q (w 0x18ce1ab86329023 0x72c3428a1112e1 0xd5c21284f701d2 0x276436e8375066a) (w 0x121c123899e909f 0x198a44bc0a90a22 0x1a1405689718236 0x7bc10286470daa))) (q (q (w 0x1564370855b0dae 0x205c0e58a10933b 0x144444b84810db2 0xc4c1ee889b133a) (w 0x1b743f9884f0606 0x1b842ad86d713b2 0x16cc4b947f38ab2 0x120428881ef0c8e)) (q (w 0x144c3f9880f0d9e 0x1624429883710c2 0x17ec2fe89090ba6 0x276436e84590c0a) (w 0x156c36b86f30dd6 0x81a3f9c5590dc2 0x1f744bb42078436 0x1b7a427c5130a72))))) (q (q (q (q (w 0x1fce29b88af0fe6 0x1b843f9839f0c61 0x1b7c4ec86dd0ab2 0x203a318c537115e) (w 0x18cc49746a78d4e 0x1b743738631108a 0xe92318c53713b2 0x144417481ef0536)) (q (w 0x13c429f884f0492 0x18142c484890926 0x17fc3ee85fd10c2 0xdf422b84d90dd2) (w 0x1564370855b0dae 0x1b544dc89a0874b 0x120c29f82490482 0x18ce29b88af0926))) (q (q (w 0x5ac4be825d1365 0x1fce27a894703c6 0x1bcc25e89fb12fd 0x1fcc486484f86fa) (w 0x3a44bf47f38036 0x1fcc1bd8335084a 0x143c319848f109e 0x17fc3ee85d3074a)) (q (w 0x156437084d90dd2 0x17ec41b855b0dae 0x18c41be84570c0a 0x22bc37589d90dba) (w 0x90a1d2c6f30a6e 0x96c47286630172 0x16cc16c81ef0492 0x28ea319c6d90546)))) (q (q (q (w 0xc041d2839f075a 0x1b8431986e7071a 0x276436e88370ab2 0x17f4430855b0dae) (w 0x18142e985890bf6 0x22bc318837d08ae 0xe9637986eb0a6e 0x46408f80e71389)) (q (w 0xc0c1b883dd0152 0x1b7436f8633074a 0x18142c485d313b2 0x1bac2fd883710a6) (w 0x115c2fe88610de6 0x14dc457863106fa 0x1564370855b0dae 0x1b3c195880e874b))) (q (q (w 0xeb61c882f50ab2 0x1b8c05a8811074a 0x276436e88ad02ee 0x2d60bb855310f6) (w 0x10c20bbc499146d 0x84a1d2c3ed06e6 0x189422e85390642 0xebc1d246318bf6)) (q (w 0x23da1d2c90d0186 0x24f4319c2a303e6 0x2a406586d90daa 0xe9408c811f0236) (w 0xe962ae86d701e6 0xe7c08c837112a5 0x12641ee83d70152 0x7aa3f9c3130606))))))) (q (q (q (q (q (q (w 0x132c0bd84150246 0x203c27984f905f6 0x17fc22e837d143a 0x122c18587f310a2) (w 0x22b40a984990912 0xe9436f80f3023a 0x1b7421984430d0a 0x10e437786e113b2)) (q (w 0x7ae37186f3016a 0x2a421883730231 0x12241ee87f3873e 0x14f4249831d045a) (w 0x1b6c37285390426 0x14bc1e9421388f6 0x24c08d81fb082e 0x5ac18080c1013a))) (q (q (w 0x6c215833b121a 0x12441ba8379093a 0x54c07986e70912 0x1fcc1eb409393ea) (w 0xdf4049830307ba 0x84c316882d08ba 0x145431888530c2e 0x1b9423d81eb0de2)) (q (w 0x22b426f81530db6 0x1a141d286df01e6 0x276436e84330886 0x10fc22086ef0dc2) (w 0x1b8c37980b50872 0x25c2049c6eb13e2 0xe9436f809307ee 0x1bbc4ec86dd0866)))) (q (q (q (w 0x110c34284390dc2 0x156437180b50de6 0x2d437984390dc2 0xc4c24740938dc6) (w 0x84e1e083b683d7 0xfc44d801912b2 0xc3c2d1830706f2 0xfac04589a2845b)) (q (w 0x2144cc4307861e 0x6c17d811102d6 0xde4308822d06b2 0x1224248817f0b46) (w 0x268a1d2c30f02a6 0xc042bd83c50796 0x28641d2838d09d6 0x12240bb89d702fe))) (q (q (w 0x1b9c45681530922 0x10ec34280930866 0xc3c37180b50dc2 0xe9636f89d90dba) (w 0x10fe047808712b1 0x24341bd80430c55 0xc3c1d2843f045a 0x279c4ec86dd0dbe)) (q (w 0x122419887f4845b 0x1106111897c874b 0x5643685a50029 0x5aa297c5e90c39) (w 0x5ec0d8897d1426 0x11741be84f909e6 0xc4c1eb88510bfe 0x1264244848b0606))))) (q (q (q (q (w 0x131c2898a1e8b4b 0x12243678539093a 0xf5c00a8303063a 0x17ec2ff88530fba) (w 0x1b7423d86db0dca 0x20dc4d881108c23 0x144c2988631044e 0xcd41ac8a190af6)) (q (w 0xdd424e82fb098e 0x1b6c37284890d9e 0x137c23d81530dc2 0xcd4517462b8de2) (w 0x2862379c9fd084e 0x1fce279857b093a 0x3b4027809d0221 0x35204ec90d00c6))) (q (q (w 0x28433180ab004e 0x4440758001012a 0x10c01c8427005a 0x2741bb8335068a) (w 0x132426385750602 0x19241c485dd0fe6 0x17c431885130de6 0x17ac2f288530b2a)) (q (w 0x18ac181830b07ae 0x155c36b861108ba 0x1a9436d86e50dce 0x137c21d86850866) (w 0x11ec45685a50de2 0x54c05a8437086a 0x8b437786e10746 0x276436e86e30126)))) (q (q (q (w 0x5842758a1e8003 0x47c47284910912 0xc7429f85390a26 0x1f741eb80150606) (w 0x11742fd85ff10a6 0x11ec36d86e506fa 0x436e85a50de2 0x24c21989d9115a)) (q (w 0x10ec3428435086e 0x8b41d186e3016a 0x27c40a986e10dde 0x277c37140018dd6) (w 0x41fb8663016a 0x155437186e1045a 0xc2c50340018126 0x9e0bd816a802b))) (q (q (w 0x204ec35d0601 0xf6a000c0930aa6 0xe8c1eb40938746 0x2d628a88488157) (w 0x35620f888507bd 0x1532075c83b0515 0x16f4119422d8a4e 0xc041b084f28617)) (q (w 0x184624c84888b4b 0x14ca315c2730a9d 0x19262a586318796 0x82a342c2250a95) (w 0x1a9612082450182 0x13a24bc443092d 0x3a421146d786b2 0x7c04581348dcb)))))) (q (q (q (q (q (w 0x1bce03b812a8dcf 0x1c243f9c4db0df5 0x286a424c33f1023 0x1ec2c6484f8872) (w 0x68406983bf042a 0x43c086842302e6 0x166c41b82d905b6 0xa8430285fb0ba6)) (q (w 0xd3c1df85a681a7 0x43c08681730342 0xd3e07686a88343 0x21c21dfc4430fb1) (w 0x1c3a2c6c2ab0886 0x2ec33245a784b6 0x10e44188a108fb3 0x217420087d890f7))) (q (q (w 0xa9c2b547d98e1e 0xd3e077834e910b 0xb7a44bc9671421 0x96c30542df84b6) (w 0x95c514460b8802 0xb6410b856891cb 0x237c50842178552 0x20e421042a98546)) (q (w 0x10ec4bd442188b6 0xa7412a82d891ef 0x3400586a884ab 0x1454280429d8e0a) (w 0x24be26d87089213 0x9e00d81bd004d 0xbdc382882b0ff5 0x24be49786fb0652)))) (q (q (q (w 0xde249ec1df0385 0x1c2426d86fb1056 0x25c621d896092a7 0x71214ec0070539) (w 0x7840e2497380b6 0x25fe27881c692ef 0x7540e249998906 0x174c14d82de933b)) (q (w 0x1bdc30281110e1e 0x1174332812b140a 0x37c06781cb03be 0x11401c8119038a) (w 0xd1400180090086 0xfbc20d882b0d5a 0xe5436a87d106fa 0xe3418083cd0e02))) (q (q (w 0x136c37d84d30e16 0x1c1449789530e12 0x32406186a885bf 0x2c408c499f87da) (w 0x38401249a181fe 0x26843548167016e 0x12242ac8152804b 0x9420b80e18932)) (q (w 0x20ac356833f133e 0xf0426c87070daa 0x134c385838d0602 0x1bfc382892f12a6) (w 0x1c2426d86fb05be 0xb7e032837a804b 0x77c221897b0ded 0x1a1c37a87110396))))) (q (q (q (q (w 0x3ec0838555038a 0xc041e084310082 0x24bc1f7838d0e02 0x1c1403283770fa2) (w 0x1c2c2698708820f 0x1bd2083c107082f 0x15ec2ad871110f6 0xb6c055829b0e1a)) (q (w 0x18142fd85d310a6 0x77c27786f708ba 0xdf418181c50396 0x10e4475899692a7) (w 0x9418183ef0e22 0x252c055497b8dfe 0x25ec4cbc5530e1a 0xc3c37e89530082))) (q (q (w 0x194012830307de 0x1c043e8837d0dfe 0x24bc1c683010796 0x5bc0e4499f8e0a) (w 0x136438449ab91f6 0x105c4cf89b18e0e 0x41e083806506ee 0x178a25dc45f0975)) (q (w 0x1c3434380ab0542 0x155c2a981110dea 0x1bdc279880f0aea 0x7240e581df090a) (w 0x1c1c18786fd038a 0xf3426984d90e16 0x1bfc18087090792 0xcf402180450072)))) (q (q (q (w 0x194083836d067e 0xc0c49783ef0e0a 0x115a083c6d5004a 0x121446c44578872) (w 0x1c2c36a8555101e 0x1c2426c870709a6 0x941b68373020e 0x122a1b9c55d0676)) (q (w 0xddc40b85e3804e 0xc04209838d0932 0x134c385892f0e0a 0xdcc2ac8153061e) (w 0x9438484d90e0e 0xf0407f8430933f 0xc4c3548373133e 0x9438484d90e0e))) (q (q (w 0x26d42094373820e 0xdcc1e487d1088a 0x134c385892f0e0a 0x1c2426c8707061e) (w 0xd544934373804a 0x1c141e487d10602 0x1462209c6d5125e 0x1c2426c8707061e)) (q (w 0x6640e14445804a 0x1c4426485570a33 0x155c0cc499f8872 0x70c0d588bf136b) (w 0x77c27c84f7090a 0x1c442d986f49373 0x14442a9855b03de 0x214c43080ab0e1a))))))))) (q (q (q (q (q (q (q (q (w 0x18142fd85fd0b12 0x1214240899f08b2 0x41c18183ef09f2 0x1bf4269870b0daa) (w 0x1c2426c8707061e 0xf2c1b986ff004a 0x54c2f144818782 0x13b445f855306ee)) (q (w 0xdcc1a2848103aa 0x1bdc382892f0602 0x1c2c26c87071372 0x41c38486d509a6) (w 0xd144934481804a 0xdcc36a8107088a 0x71c2438510888b 0x254c4bd88d7011a))) (q (q (w 0x214c055870d0ab6 0xfbc38884570bf6 0xc3c37e86d50606 0x136438383130d52) (w 0x104c1b986ff020e 0x1c04012837106fa 0xe3418083c10796 0x24bc38484d30e16)) (q (w 0xdf438089970e0a 0xc3c37e830307de 0x9438484d90e0e 0x1c02012c3730dfe) (w 0x1c1c4d284c70902 0x1c2c012844509b2 0x249a083c70909a6 0x2694083880f06ae)))) (q (q (q (w 0x1c1c01284450932 0x134c26c86d50e16 0x7840e340258e12 0x960128810820f) (w 0xde21b9c15d0915 0x8418d441380da 0x115e1e08964888b 0x2472240c8b70825)) (q (w 0x1c1414e45b380c2 0x178e0bf816e853b 0x82236ac15d0385 0x1b9c1f548b7843a) (w 0x55446a491d87ce 0x24be24484910926 0x254e0a381d5113d 0xe6a4b2c4f10389))) (q (q (w 0xe6a4bdc4f9102e 0x30c495499786a6 0x213642682dc9257 0x1aea4cfc21307d5) (w 0x22409c49b98192 0x5bc0a38198938b 0x1ab24ecc8d91356 0x277601189db885e)) (q (w 0x27664d5804113b1 0x1ab43fcc7f906f1 0x912499c3111266 0xd6c21849df82ca) (w 0x4dc09a81c893cf 0x1b4064893293d7 0x27c60ef812a9267 0x1140b7830f0d59))))) (q (q (q (q (w 0x1b40e381c502fa 0xc3c02289aa93eb 0x21324fec37906ee 0x5fc0b5484d849e) (w 0xb6a0b5c4890922 0x220c1444a078542 0x283e18784909107 0x90a50cc30f02d5)) (q (w 0x5b40a4817d0416 0x267c1f64a1b9402 0x28760f98504933f 0xe7250fc8a50f55) (w 0x7cc1174a2786b6 0x11d451b879c9453 0x1fe44ac4a2d88e6 0x28aa3fcc30f1242))) (q (q (w 0xc3c2474a2f83c6 0xcc419583ea891f 0xfa400e89189473 0x74248491987da) (w 0x145429d4a3b8036 0xc00480ce947f 0x90406389c49483 0x23042b34a43848a)) (q (w 0x203c19583789183 0x12642454a458722 0x29261c8831a948f 0x161628a84010b09) (w 0xa1a4a7c37d129d 0x22d20f8c1f1054a 0xd541a242a580d2 0xcae195831a9497)))) (q (q (q (w 0x722526c3290635 0x128c2794a4f852e 0x294e221845894a3 0x1e9c00580070bbd) (w 0x75c0e9800694ab 0x75c0e9868294af 0x296e0d4819894b3 0x2c00381370385)) (q (w 0x29760058007026a 0x297e0c980610389 0x7140e1803b1385 0x25861d189609387) (w 0x82614c855b0411 0x2972530c193026d 0x230429d4a5d801a 0x298e00688429183))) (q (q (w 0x1cdc0c68193000e 0x1c0058a6294cb 0x7544e14a638e6e 0x29a6033884294cf) (w 0x13d427c835d117d 0x29b614981c294d7 0x2c4537c0fd0231 0x29a60308a6894e3)) (q (w 0x71c0c78067026d 0x1cd2539c1d50386 0x7d429e4a758872 0x6c036816c83eb) (w 0x29e631b831694ef 0x29ee0c0817d0385 0x254a53ec3c30765 0xe2c3b14a7f8992)))))) (q (q (q (q (q (w 0x10ec3514a818702 0x100432f4a838872 0x10043384a858d42 0x28e42544a878f16) (w 0x26f64de85c69473 0x157a544c1530915 0xd0e1a18a8b8862 0x1a22546c37107d9)) (q (w 0x662547c71d0876 0x3a548c1c700c2 0x3e033805b00c2 0x324549c0670231) (w 0x2a5e28a81f4952b 0x91a54cc0cb10ed 0xa541234a9b82c6 0x1a4c221878c953b))) (q (q (w 0x242c3b24a839506 0x267e2ad899e9217 0x2a7e14c80890411 0x27aa2f3c5e70125) (w 0x19c0e4490d921a 0xbe423a898c9543 0x2a0c4584aa388e6 0x2a0e0b381c69163)) (q (w 0x156c5444aa59476 0x6400f81c69513 0x264a554c9c5154f 0x2aae2a5854d0662) (w 0x14cc1e582f71329 0xbec1cd49959556 0x2abe0dc8240955b 0x5f40a38a9114f5)))) (q (q (q (w 0xac41744a7b8302 0x2a4624181c28563 0x152a4bac4a512e9 0x2ac6293857b043e) (w 0x122a1ccc3990601 0xfec3634ab38942 0xb2c0a682cc8d8f 0xb361338a2a8597)) (q (w 0x211418d83550d9d 0x1134163857a86ab 0x2ad613382408d9f 0x1b8a55bc3a301a9) (w 0xfec33248af915e 0x8c48e4ab98e1e 0xcbc2554abb8006 0x2afe133854e957b))) (q (q (w 0x19ca560c1351485 0x1e62561c3f507f6 0x2b16561867f07ee 0x2b1e3b684010cdd) (w 0x25961978965094d 0x2b2607f81030269 0x2b2e5628ac70ef5 0x19e2566c21d0481)) (q (w 0x1e5a567c79307ee 0xba2568c67d07ee 0x70a569c1d30582 0x18409a4ad5807a) (w 0x27f603289fc95af 0x90256acad5038d 0x141a148c6a50522 0x14be1d180930a5e))))) (q (q (q (q (w 0x2b660c1817f038d 0xde256dc0c313d5 0x291256ec32b12ca 0xd143e94a4585ea) (w 0x12945354adf85ea 0x229e06088a695c3 0x29bc09a81010231 0x11d420a854894df)) (q (w 0x2b8e17c847905fe 0x20fa028c03900a1 0x2dc354483f8542 0xbec20a4ae58162) (w 0x6c42314ae785ea 0x115e1f0845688c7 0x134236bc0390dad 0x11d44c944d188ee))) (q (q (w 0x2b0e5618ac69327 0x1a0a563c0b915c9 0xe445284683801a 0x29fe0a78a7e94a3) (w 0x27ca54dc0cd1535 0xbe450549f3865a 0x5a600281689417 0x27d2108c4710421)) (q (w 0xc4fe49f58006 0x2aae4528aaa93fb 0x2b82367c14f0d9d 0x53c4ab4ae1828e) (w 0x1b2e17a86ca92af 0x267a204c4091441 0x53c4a9499f8aba 0x1206036848092a7)))) (q (q (q (w 0x34a510c8fb15b9 0x6ac26740d381d2 0x2ac28a87fc899f 0x70652d81c08ffb) (w 0x296e21d80e912c1 0xba24d7c003135d 0x12142f14add84fa 0x29744be4ae58046)) (q (w 0x97415e82e895d3 0x1da41c0865c95d7 0x19141c0868e95db 0x2bbe0d581988c8b) (w 0x2b545774af1808a 0x9741744af38386 0x297257bca5d15eb 0x22fa57cc26304ba))) (q (q (w 0x3044a14afb85ea 0x2bfe4a6873495fb 0x29264938a490d59 0x5b6105800502d9) (w 0x82e23a847709e9 0xfaa580c1170489 0x2bec25443198632 0x2c0e0b28aaa95f7)) (q (w 0x91a580cb01038d 0x2c1e0608b05840a 0x2b7c18d4a6994d2 0x233a585c4811613) (w 0x2c0c1224b0d808a 0x2c4602089c2961f 0x2c4e24586370955 0xc6a58ac0c1026d))))))) (q (q (q (q (q (q (w 0x2c5e1bd87d31016 0x4d258cc4990a95 0x27aa521ca4302c6 0x1d6a58dc0c1018e) (w 0x23421c1c6530706 0xa9c2e3465380d6 0x14845818240963b 0x344f54b1f83fa)) (q (w 0x75c52b800b1643 0x343034b2383a6 0x2c963d580070016 0x2f253cca790921) (w 0x290c58d88690182 0xd8c02940bd80da 0xd8e19f80470862 0x1df2593c3031299))) (q (q (w 0x1052594c7790a2a 0x3040a24b2b9166 0x29e42788926965b 0xdf431c4b2f8916) (w 0x2bfe1be8afe8c73 0xfa2598c5230a21 0xa6c4404b33878a 0xae199802a966b)) (q (w 0x2cde0e3846906f1 0x2ce615782ad14b9 0x240a166c1e30599 0x2fc121490383ce) (w 0x1e9c28a87ac9677 0x145452a47ab8f56 0x2c00686071082 0x4ea3d5c7ab000e)))) (q (q (q (w 0x11cc003800b001a 0x2cf60b28b128f5b 0x4d259fc1f90d05 0x2d0e0058b41801a) (w 0x14ca515c1d31455 0x10f43c54b45878a 0x56459c4b478d42 0xf1c1e282289693)) (q (w 0x2ae655c86fc9697 0x2d3615981f90531 0x7c0af8b3f0485 0x243e181890e969f) (w 0x2d4600d80190489 0x2d4e197832d0a9d 0x14ce10181f90a65 0x29aa5a6c0f91699))) (q (q (w 0x3141214afb95f6 0x2d5e0b2824096ab 0x90c1228161167d 0x116441385c696b3) (w 0x12943248abe904f 0x152c318854e96b7 0x2d7e13984a116bb 0x94c1fd80ad11a9)) (q (w 0x2d86139854a91ab 0x2cba5b1c0cb13bd 0x22340e388d9008a 0x5a40b28a7900da) (w 0x7cc1184b2f82a6 0x2d8413787ac96cb 0x9a43d64b618a96 0x20cc2e34b6784c2))))) (q (q (q (q (w 0x1b459b4b6985b6 0x2c0038608966f 0x4da5b5c7a1001a 0x1aca5b6c00d000e) (w 0x1d74006800b000e 0x2dbe44080008ebb 0x25f25b8c49913fd 0xb0409a8137127a)) (q (w 0xb941054b73857a 0xb0415e800716eb 0x2dd40054b7796de 0x2dbc16082bd16e6) (w 0x2dd40064b7396ee 0x2dbc15e82c116e6 0x152c2bb894696e7 0x15de5b98b6f094a))) (q (q (w 0x233a28ec51d0a95 0x15d427a4b6f80c6 0x4dc49e89ba96e7 0x2c0068007026a) (w 0x9cc13784770992 0x82c52e493d8aee 0x9cc137897d03be 0x1b41cd497d8aee)) (q (w 0x5bc0e380731377 0x5bc56a4b75800a 0x70a5bcc14316ef 0x2a4a5bdc1550312) (w 0xc55386cf0212 0xd6c5ba89e516f2 0x155c2bd85550002 0x279427b85430932)))) (q (q (q (w 0x15dc139826709ea 0x24f44be82c103c6 0x77c0f184408aef 0x11064a384f50af6) (w 0x180c35d843b0d71 0x3400386ba8c07 0x2ac37e493d8016 0x1c1c2448a370606)) (q (w 0x1bfc26d84d90df6 0x18142de8a290e12 0x25f622e85fb10a6 0x1c5c3908a370e31) (w 0x8cc26d84d9015a 0x1bd422e86050b7a 0x9244be87230cce 0x1ecc51b877892fb))) (q (q (w 0x136c26c80ad0eca 0x1c343dd867d0466 0x117430285bd12fa 0x19da4bec24902a6) (w 0x136c26c866d146e 0x2dd60a984010cf2 0x13643b38a370fad 0x2dd43de8acb09b6)) (q (w 0x5540a9897d1596 0x28dc26d875a92fb 0x2b2c55d816f16eb 0x6640e24b7d87de) (w 0x1db25bfc0030036 0x12245ba83030156 0x17a45be8b7f02de 0x1dfc3808a290b76)))))) (q (q (q (q (q (w 0x25f438e87930f2e 0x2bcc52e815504da 0x54c0008af914f6 0x13e41be84770492) (w 0x15dc22084c905ce 0x11062a985550aae 0x24f2170c2e116e5 0x1c2ed493d8f1e)) (q (w 0x25f63ce800b001a 0x13d457cc1df0001 0xb8617084410ae6 0x11061708b7305d1) (w 0x110252ac00d14a9 0xf2c40a4b7395f2 0xa24019818a96eb 0xe8c50e4b7d850e))) (q (q (w 0x11e423a8548943b 0x1efc409873a9703 0x259e4b388129707 0x229e52f88a71485) (w 0x24d25c2c05b12ed 0x3ac2124935829a 0x1dd4269877681d7 0x71a5c4c4c9170f)) (q (w 0xe1422d415b82b6 0x18f409f882d0bb2 0xff445d856904ae 0x59c4c7413f87fe) (w 0x2df409e815684af 0x2d940f98a290026 0x55a09ec5bf108e 0x2b6458945d98026)))) (q (q (q (w 0x3d4414498f8916 0x2df60c4828c81eb 0x7120abc5a902ad 0x28ec53c4b8b80ca) (w 0x2e3e2218690971b 0x71a5c8c06b11b1 0x1b9a5c9c06b02c6 0xcfc1bb46e7867e)) (q (w 0x20a202cc059172b 0x5745594b9781fa 0x167e2cf89d29567 0x274e40f81ab14d5) (w 0x2e6623d87771112 0x2e6e0ed81d50d6d 0x22245cc81b90915 0x16f45144b9d8ee6))) (q (q (w 0x16ac2d7813c973f 0x21a209ec0330afe 0x2d9414480a901ce 0x15fe0f988470b7e) (w 0x249a2d5c11b1275 0x256c22d833506fa 0xa242e285f5105a 0x16be3b584390b56)) (q (w 0xa1c03e80130279 0x16fc5b28a290512 0x7cc16c85cb108e 0xc01184808027) (w 0x71203ec1c91356 0x1dca09ec1cb1732 0x2e863ba8b9989b2 0x2b2c25885ab0515))))) (q (q (q (q (w 0x10e422c856b0896 0x1ddc3b582a30eda 0x21842e585bf09a6 0x16ae2e8882d0b9a) (w 0xb6416d813d10b1 0x136c3ab806d0b56 0x1cc4151856109a6 0x12d4212413d8eea)) (q (w 0x156409e44b58ad6 0x4a09ec7191742 0x15fc3ab84db09ba 0x1ad43a382d90b96) (w 0x15fe3bc82a30027 0x1d5a2d5c5af1139 0x112c3bb84d70b5e 0xa8c3b584390b56))) (q (q (w 0x75456483628b5f 0x240418981350236 0x184424589a1038a 0x1dcc03689771632) (w 0x2e743ab87771112 0x54c26d84d309b2 0x1db42b085af0eea 0x92442c824f0cde)) (q (w 0x1de40f987310afe 0x4f638c813d0dfa 0x15321b1c4d30ee9 0x2e1a2bfc52104de) (w 0x227609e85af83be 0x13d413d84d91111 0x6a40d588810eea 0x1ab2444c7770d6e)))) (q (q (q (w 0x29ac0cc8485008a 0x71c0ae8889029a 0x1d5c3b9806d038a 0x1ddc3ba84db09b2) (w 0x1dd2444c3630246 0x15844444b9d89b6 0x203209ec89d027a 0x864440488982aa)) (q (w 0x6c2f1489d8436 0x2e960ae8ba09747 0x146a5d3c43b0dc9 0x15b458c43bd877a) (w 0x13643bb8773103e 0x1df228dc77509a6 0x2eae09e8ba98aa6 0x21a40e480e716f9))) (q (q (w 0x5545ce875700da 0x7cc5b28a290152 0x211c2df8ba90ef2 0x93c0e582dd0b96) (w 0xdf44a84b7d8cde 0x1894402845d0eee 0x16ec423882d0b96 0x1b40e381551452)) (q (w 0x1dec5658b9d0eae 0x2ea63b6866f049e 0x6625cecb9d0ead 0x29040b7881f1712) (w 0x74408c89170eee 0x172c14682dd01ce 0x28a42db88470b82 0x71c0c48155174a)))))))) (q (q (q (q (q (q (q (w 0x7cc5ce806d038a 0x1de408e864f1752 0x2df4337824f1756 0x4f43be87310236) (w 0x24ea5bec7190dfa 0x1de40f982890aaa 0xa8437e8b898aa6 0x72c50385cb0b7e)) (q (w 0x4f43be86910e62 0x21625cecb7d0e32 0x1df400982490a36 0x2df434882a1027a) (w 0x1de437e8b9d0e62 0x2362009cbab0e32 0x16fc47f451b808a 0x289c1bb4b7d8b96))) (q (q (w 0x16bc0094a278fa6 0x25b64b684f68b5f 0x55424987eb1451 0x2bcc22087790fd7) (w 0x2b2c2bd87770aa6 0x48c465822306c6 0x1dec38c82bd05d2 0x171421d85808883)) (q (w 0x2b2c2aa8b890ed6 0xa6c16186910246 0x1df4009876d0e32 0x9ea2c0c6fd027a) (w 0x1604174812314f6 0x4f43be86fd0882 0x1d5a220c5af0026 0x5740e3806d09ae)))) (q (q (q (w 0x251c3bb84950ee6 0x17fc3ee853f0926 0x19bc565825308b2 0xb042bc86b70246) (w 0x1dec3b68433057a 0x124c1708b86892b 0x11642ff87dd0a7e 0xba409188cb1596)) (q (w 0x1df437e876d092a 0x16bc3bd8013027a 0x2e1a170c4410866 0x1df400982e10aee) (w 0xd841804013827a 0x4ca09ec4f71152 0x4c36f42e18b42 0x110629288e88027))) (q (q (w 0xef628183bd0a0d 0x1dd209ec3c90279 0x2184145856b0962 0x25142e585cd0b7e) (w 0x19bc08d86911276 0x1db43b584390c16 0x1dec2ac87190546 0xa8c45d44958efa)) (q (w 0x2b2c05a45798e32 0x46c5c745818ef6 0x16043b685790b43 0xa8c24a87791652) (w 0x12563bd87190efa 0x18408c81030b55 0xa8c3b68a4313be 0x2e412181ef0e32))))) (q (q (q (q (w 0x4c4d986df0026 0x96c33782490efa 0x4fa2bcc77b092a 0x2da43278497039a) (w 0x46c34885a10242 0x1db435a876f0e8e 0x1de459487190546 0x96c12c866f0af2)) (q (w 0x4fe3be877b092a 0x125613082690d6d 0xbce17985ed0805 0x13dc27c84cb1405) (w 0xe5e1cb83988807 0x25ac41684bd12d9 0x125416c81d50ba2 0xa8c3b680130492))) (q (q (w 0xe6609f87190efa 0x213c35b83ef142d 0x1c640e581d503b6 0x115c28844958026) (w 0x7f41214497847a 0x1adc4328521092e 0x2c0457081c5031e 0x26cc5218061092a)) (q (w 0x10e451184650732 0x1db400985590ed6 0x1b7c38c813f0efa 0xa1c03f81308733) (w 0x244c3ba407f8516 0x1ada098c5cd10c2 0x3c0ac81c5031e 0x2c7c4d98b011486)))) (q (q (q (w 0x284412481cb03a2 0x1c64151813105b2 0x1dac21c83990eee 0x1db4009813f0ab2) (w 0x2e62007c6df0efa 0x1dd40078013165e 0x2aa2007cb870dbe 0x5944ef824115aa)) (q (w 0x3e00787308263 0x4fe555821d1329 0x5641cccad50a31 0x1dcc2a98b2e892b) (w 0x3c3ba801309b2 0x3e36f83630eee 0x1fc428e83311461 0x129c198854c892f))) (q (q (w 0x262228cca130a4e 0x87c1204579830a 0x1b446c421b8436 0x168626484f48b03) (w 0x1eba2d5c1590d49 0x1d922d7c8071142 0x1a1a2f6c7bb09b6 0x158c29e460b84a2)) (q (w 0x1412327c62505b2 0x13643de45058746 0x1ad603581c68cdf 0x1db617582ef07bd) (w 0x2a0a3b7c4a509f1 0x19447d47f180d6 0x232e01b811090cb 0x1a3a49dc4390ad1)))))) (q (q (q (q (q (w 0x6b440f49478556 0x1ac0e4496b8366 0x2626269878692db 0x26ce26d84d30ec5) (w 0x195a199c3330051 0x1936540864d06fe 0x1d621e7c3cf0a65 0x116422e84390702)) (q (w 0xf2419884149407 0x1992518c54d0a96 0x19a22d3c8dd0b4e 0x19e248ac8dd122a) (w 0x2a063368a4389b6 0x7660ec8159038d 0x1a0a554c00b16d9 0x29520f2c1e503d2))) (q (q (w 0x94432541e98f4e 0x1144f4464b8cb6 0x19be33787b493d3 0x1b7437783050dd1) (w 0xc162fd88530dc2 0x194632e84390ca1 0x197634e82ab0f89 0x29563ac80e90d1d)) (q (w 0x14e2580c1610d49 0x153a58fc47108da 0xd340d24b698932 0x260a0d2c5650ad2) (w 0x3e407a4b6d967e 0x3e614d81b681eb 0x272a0dbc17f0d49 0x7f459d49cb8926)))) (q (q (q (w 0xcdc34d4b3b84be 0xacc35b4b878d1e 0x182e30586a09713 0x2e3e37d82510ecd) (w 0x2e6614e82511649 0x2c003800d0bf1 0x13d40d98a6a973b 0x1efc21c8784974b)) (q (w 0x2eae290854a9753 0x1ef25d6c1a71551 0x2ebe3df87b90aee 0x1ae25d8c1e305d1) (w 0x1ae6006800b000e 0x1d9a5cec7a51739 0x1ae25d9c66d0802 0x100439446b98f02))) (q (q (w 0x196c2008642976b 0x116422d8bb30702 0x1a0420087ca8c87 0x2ed65da8666976f) (w 0x2bb25dcc4430d41 0x2eee22e84590872 0x2ef63e284430d39 0x2efe3218439176d)) (q (w 0x2f0634083f70ef9 0x2eea5dccbb90f95 0x86c3524bbb977e 0x2f0e50f8682977f) (w 0x280a5e2c3cb07d1 0x2eec328878d150e 0xe941f546518c86 0x314066813a8f1b))))) (q (q (q (q (w 0x3ee07d8430819b 0xd0e0a98a0f0685 0x13e42af836d0861 0x78c1a1891b1472) (w 0xf2417f82fb0d06 0xfb41f483290832 0x14004808d0122 0x13e20f1ca01048e)) (q (w 0x28b43c64343890a 0x1b9c2d1478d861e 0x1fd455e89a313a2 0xc3c5168a37074a) (w 0x1e321d2cb1308f6 0x52458046e788f6 0x22941668b6c8f1b 0x58414847f584ce))) (q (q (w 0x98c0f382e90292 0x98c0a48b5a9407 0x2d6e18783ea9603 0x2d02160c2c11761) (w 0x10625a0c00b000e 0x10661f483ed0652 0x14c2547ca8f0e35 0x29aa599c4491666)) (q (w 0x2db60a381e7093a 0x24fe01083e3127d 0x2afa4a1c0b31285 0x26543524bb18932) (w 0x5b43524bc7914a 0x60c245416d9306 0x3920b0c1611307 0x51c4704bc9878e)))) (q (q (q (w 0x2f2e19f8ac091c3 0x2bb657684430c89 0x2f3633d83f70eed 0x2f3e1be83790c99) (w 0x1fe2567cacf0ee9 0x3040a14bd180c6 0xae0c3802a97a7 0x2d7a1d6c5530759)) (q (w 0x15dc5804b5f8292 0x227e105889e9603 0x167a49bc2f9126d 0x31c5e9459f88de) (w 0x206e105881a97a7 0x2652201c14f0805 0x51c5bc4995914a 0x4fe452813e96f3))) (q (q (w 0x259a49bc32d126d 0x82c09e49678546 0x11745768458827b 0x2ab617b8aac95db) (w 0x2aa258ac0c71629 0x25842ef4bd58356 0x39c43c86031052 0x3a44b846038202)) (q (w 0x258626484f690f3 0x28e40a48263036d 0x17dc2c48288836f 0x17c430c84b292e3) (w 0x2f5e0f782988967 0x2c925ecc3c10861 0x1d1a5edc2af055a 0x3a43c14bdd8eda))))))) (q (q (q (q (q (q (w 0x75c0004bdf8d32 0x2f8e0ac829097c3 0x2f8417481490002 0x45c11f4be184c6) (w 0x47c167423f851e 0xb3e1008138851f 0x2f840a98b3d0b5d 0xfd438e4be18002)) (q (w 0x13743b147198e32 0xa423d8c7cf0f62 0xa62148c1650436 0x70c0e28237022a) (w 0x227c1058a5d0356 0x240c44081df04ba 0x2f9e5f0800117cb 0x2bb434a82a70e39))) (q (q (w 0x18b4430882d0ace 0x189e28a853d0c4e 0x1ede3df84d90f6d 0x29dc33785ed0c4e) (w 0x189e565811f024a 0x29de3dd84d90f65 0x6ac0e186270389 0x227c1058a5d097a)) (q (w 0x22040ef824904ba 0x48c4818be70002 0xdc453c462797c2 0x54c51d84f70922) (w 0x71c1058a5d0356 0x5940ef825d0386 0x240c31380011102 0x8fc0e1462797c2)))) (q (q (q (w 0x82c59c81591146 0x2f8400082e505c6 0x2bec44f423f8c4e 0x1e4426e875a9147) (w 0x227c0d988a295db 0x8fc47182e515f7 0x47c5f0862705c6 0x189c17180010522)) (q (w 0x5942878240847f 0x75c2d78b3d0523 0xb8e11f800105ce 0x2cf42878bd3048d) (w 0x2b54098819904c6 0xb8c2d781650386 0xb8e11f855b0002 0x77c44088e315f5))) (q (q (w 0x228c0bf83988c4f 0x13643904afb94d6 0x136434d4be78e46 0x1b45764be98d32) (w 0x221431e882d08b2 0x2fa43db8acb1162 0x1e0c26c87848c7b 0x2f9c08f863c97d7)) (q (w 0x254c25e81ab038a 0x40ef855915f6 0x18f611f82e30ab6 0x2c1658a8b0514e5) (w 0x5940e18ad50332 0x18f42ad800103be 0x2bea31ec23f05c6 0x77c4408627057e))))) (q (q (q (q (w 0x4c2313c55b0002 0x994313800103be 0x8fe11f82e30c7a 0xa2a171c1ef0a21) (w 0x16aa31ec1c50312 0x74c17445ab8292 0x5fc1d242bf857e 0xe9651b8a0f0dce)) (q (w 0x2c4a373c2630f19 0x904098850f03ae 0x3341234bed82ca 0xb9c59e8ad50a1e) (w 0x40b28bed04c6 0x3362d7823f17c2 0x143e13181d70261 0x238258ec43d1639))) (q (q (w 0x2f92470c14904c6 0x82c45382631672 0x136c3af48a783be 0x334453800097c3) (w 0x7140208aee914f 0x20641cd886900da 0x4940db84f9102e 0x238444f81df0196)) (q (w 0x8fc066800103be 0xe9c54648e1914e 0x13e440c83010736 0x2bcc0e2823b036e) (w 0x254c15f81ab0996 0x77c105855f15f6 0x2a3613185aa836f 0x229c4708129036d)))) (q (q (q (w 0x6de0668001047e 0xc041d48bc50a21 0x8dc51c84f91032 0x254c2658af30476) (w 0x189c2328afb04c6 0x82c11f81b70ab6 0x6de066800103be 0x63458280cb03c5)) (q (w 0x4c412e826514ba 0x5940e18ad50a1e 0x40ef820b036e 0x2bda066c23f019a) (w 0x6de48181df14fe 0x1adc59283f51279 0x1ddc1fa879483c7 0x1c6439442378f86))) (q (q (w 0x97621d878a847f 0x2362265c5550f05 0x98c5f1462782aa 0x2bac2a98a5d036e) (w 0x40ef8a7f0416 0x2cf20dbc0cd0b5e 0x154c2ab8153151a 0x98e06681b70002)) (q (w 0x91c0488aad0831 0x1cc1b88317018a 0x258400e814304ca 0x124456a81c70d4a) (w 0x77c0b28aeb14ba 0x54c23a849b0002 0x154c2ab8b731406 0x33606681b704c6)))))) (q (q (q (q (q (w 0x7120dbc20116a9 0x56456a4263808a 0x10661028b5484cb 0x180a38cc0c510e5) (w 0x247c229460381e2 0x2fc43b44538406 0x91c0488a00817f 0x80448f8a149033)) (q (w 0x229e02d812a90e7 0x3a02ec05d0231 0x23861f783f507d2 0x21a205fc0bf0cc1) (w 0x1f7427349038182 0x139e30285ff0ba6 0x117427484e50fbd 0x34413f44e589ce))) (q (q (w 0x2fc5608141028a 0x5062c4863c817f 0x2dd2273c0611015 0x181a31ec5110aa6) (w 0x1b7a3efc0fd0202 0xde4429830307ba 0x4ac22c83950bf6 0x46405480b91596)) (q (w 0x116248fc0cd00c6 0x247c45786df060a 0x22be05c812a860b 0x247e0c9887f170a) (w 0x156c18289630dc1 0x2f5a182c0cd123e 0x11842f3852f0572 0x1ba437786eb0dbe)))) (q (q (q (w 0x11408d80a91596 0xae603188cf0232 0x21ba1e8c3d10221 0x1adc0f485e70872) (w 0x21940ea80a9169a 0xae452f8119008a 0x46c5658063119e 0xae62d7855b060a)) (q (w 0x11d423b839b09e5 0x75400582f905fa 0x18452f8b4d11f6 0x47415c80010326) (w 0x1ae215cc5af060a 0x297c47d8b4d03aa 0xae4370819300c2 0xc6215cc5af060a))) (q (q (w 0xc161db82f70782 0x32c03184531232 0xae4004880b09ce 0x1d8426c875e8573) (w 0xcd41b582df0633 0x20dc055841f0606 0xe8c22c85fb10a6 0x14e1c6805286d7)) (q (w 0x114e39c84d90e75 0x25da230c0451465 0x304439405780ae 0x1eba35cc2b91136) (w 0x12cc055850108fe 0x17ec2fe88530c2e 0x10e428a83a308b2 0x11fe5d087b714ee))))) (q (q (q (q (w 0x11fe23f83f51741 0x1ba62ed84d90c11 0x2a5a375c55708fd 0x21963db8a770872) (w 0x206e16e81cb1035 0x116c3cf874f0349 0x29dc21c85150966 0x1744430882d0f6e)) (q (w 0xeac229881b0b9a 0xffc1f483eb073e 0x137c43283ef07fa 0x155c0db8249018a) (w 0x31450a81591472 0x33435c86eb017e 0x2fac2ad82b90b5e 0x6de182891a834b))) (q (q (w 0x19e215cc0a910f9 0x46c33b43058236 0xdf44a8830509b2 0x174c2fd862508ba) (w 0xfd404985eb10a6 0xdac21d8be90572 0x3c1fa845314ee 0x3342d781a509ce)) (q (w 0x97c00543058002 0x71401481d501ca 0x12c42d6402980ae 0x9640d1807f025e) (w 0xb642b588e5163e 0x174c2c488610fba 0x17f42ff884f0546 0x10e422c84530c0a)))) (q (q (q (w 0x8ac1fa87b704b3 0xdac273800e86d7 0x13f401680cd17ce 0xc140d280010aa6) (w 0x9960ed8264834b 0x1d82182c11b0cf9 0x426c84dd1206 0x1d7a1b5c1a50dd2)) (q (w 0xdac3d784db1206 0x69600081a50dd2 0xdae0ed81590385 0x2c6a0d2c1a517d5) (w 0x209c3db43ab822e 0x139c05f44b394ee 0x15740d246b98e32 0xddc1d388e88dd7))) (q (q (w 0x2444c24719919e 0x1c6603287188123 0x136426e87a10ec2 0x136c38c875e9037) (w 0x2b0440d879d0f5e 0x44238cc4310122 0x6d64a981b50366 0x2f2c04c894316d6)) (w 0x136426e86790ec2 0x1037 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,117660630597718),(9,117660227911766),(10,1121523315976560841),(18,14564114486),(19,100067437764751),(20,180358438840619475994057777655005596357576419143934086),(21,128103306305670),(40,918845935957803149),(41,72845492303143909704466573),(43,1085463728873414795),(44,986402681496150155),(46,113809789468817),(62,69521278340602505079373966),(63,52174511276858908223245567086349860904),(72,116010826260627),(73,12618090910408166268950),(78,1067478470241165512),(85,12618090910408166268998),(90,37783396492985339442855992),(94,932346290217803914),(95,74961333780850447507079302),(102,16644579511),(105,7159938205905548295122350609023005),(106,27808651550416138681237526),(112,1121528813870342342),(117,27808651491857247890653210),(122,7896048723000072126550),(124,8707655931444491026493),(125,8117553796212875042955),(131,1085463728604979342),(152,1040432681274704047),(153,194620672491619),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(158,1085489020795486384),(159,623997044361407791257462661287),(160,130872714015405558066536474),(161,95117554827398),(162,99515601338502),(169,1982691),(171,1751956332824813574),(173,792729753027199111),(176,1040455771018895529),(180,1089998115900416135),(181,8523413684433464967302),(182,599232499111769452597506064552),(183,1035927981128999046),(187,9187564043226314367183),(197,1342130966025822218),(202,102266259734699),(203,95669055742090),(204,102266125508746),(208,25942769225122153660684405521167855167062856146970),(210,614087780763781117068073443425),(218,5030634338325901801890082528116884),(219,599232500292500697545736077446),(224,57128607958316401283940490),(236,824254950418817166),(241,9150548929847785488473),(242,8892357563211104788625),(244,1089970077414260850),(245,1044962121035858055),(248,11585118260682304167978),(250,4464634536726975152184),(251,69823878608786598065922194),(259,851282596369686674),(260,56826413423925238221193362),(261,16175112368),(262,1089973376620322962),(264,297140974714950986839901093940),(265,1089990971155439762),(267,14020966716625669070901),(269,103916131229862),(278,1139547609419415733),(283,1117024663345430617),(287,1117010367815032890),(298,1441187618846318617),(299,1040455772629491847),(300,313091681574763040771185132469785175965706),(302,9150566911255912357917),(305,914327493124669579),(306,1085468127255666827),(316,1116998273120780440),(318,1116994424628682904),(327,9298028311794029068460),(328,8966158076143683952815),(334,819754099772031030),(338,127007553347719),(340,4611978784841981575194),(344,1139516821147680944),(348,96217603334167),(351,869295894897729693),(352,1139543209829400749),(357,1135012671898730652),(358,9187564022332975931565),(359,842273747645841542),(367,932356186829086859),(368,213862125977699),(369,1099011914909499443),(377,2434136767347830231678982132613144),(386,133051443986456),(387,1040450275608486035),(389,1950089428668301334),(396,15436726350),(405,1049465171377447046),(409,1049431081818857606),(412,12175328513094859710474),(417,8892371089404491858087),(423,819741454247182390),(426,569519219266552935536223912070),(433,14362222678),(437,1085468127255675049),(441,1044962122311000233),(449,927820695659610193),(455,1026937277300465809),(457,8412670174545636294795),(459,1085492868750647441),(460,837766299459616934),(466,74962330121229603585056975),(469,100617059229834),(470,133606837706953),(478,921139219441970303187357696050),(479,4612122915974116999197),(487,9298262516566905512115),(488,74054823978158554413744268),(513,9187564032779745624237),(516,9187568539678377894089),(517,1026940026482163865),(521,114363102445743),(523,16107618358),(524,1094492919300546707),(528,29319845736436971480891418),(543,1040449725315375251),(544,76473745672688417816322255),(546,1035945575462789271),(547,1026942225773822109),(548,1117027414004408500),(549,616566985867709923647262564412),(550,1139536064882999453),(551,8929206035155875692742),(552,138553297944732),(553,15436611648),(555,119861331779735),(560,114363102224523),(561,15906513073),(562,1884387),(563,16242229475),(564,136355079839911),(575,76171255895798883589824603),(576,981898531509231754),(583,1044962121573064870),(586,6863013050920530706601),(587,76473745663680668939780273),(591,1121523315976626377),(595,1080992019110232232),(596,1117020816129196200),(597,1117024664621220008),(601,623994928297965606408022589500),(602,7708172341677700124820318760296474),(605,13356465085861937627178),(610,13429734148749316948012),(613,139103656788058),(614,138554573168812),(615,131957301805227),(616,138554371711148),(626,4464621025927824416824),(627,968374536943911051),(642,13651113095329869389874),(647,1040437629077020841),(651,13872496542212319518776),(652,626472924366146514227314466984),(653,7490215859675513274510),(654,1139547611231748280),(660,1121515068766748853),(662,1135043461982863572),(663,34760233285634986286137366),(664,1117027414004367540),(665,9298262511619103187123),(666,1135043461982617780),(699,139104932995265),(700,1040455771153162409),(702,2028448957264014187361744988487686),(703,1121529912375124149),(704,932347389192487050),(705,15089887040847405711394),(706,309521584070576447955929595929),(707,2810167),(708,3547451),(710,4612122915974116933661),(711,3318037),(713,3514649),(714,3547417),(715,3416349),(716,3514653),(717,3547421),(718,2271889873848535090615370251567138),(719,277331515939561726010775109666),(720,1139543212446580909),(721,1040449725382910154),(722,72846340947973834312122568),(723,1116992773347090489),(724,3186983),(725,8929061902373466005673),(726,262473513392650549699564290058),(727,1966310),(728,3350827),(729,111612175499403),(730,2892087),(732,3449143),(734,3547447),(735,3383611),(736,3416379),(739,14020088512500852293692),(740,80273610948675),(745,3547457),(746,3252579),(747,9298280542513307254996),(748,1324114368224616471),(749,1035908187906162790),(750,15052993570294320398402),(751,1089951383434608754),(752,3187019),(753,1049465169229701254),(755,34760196396652087829258262),(756,3514711),(758,16242032754),(759,2842945),(760,3416411),(761,1094493471136735379),(762,3514715),(764,1080944184179867760),(768,1589839395187032124),(769,4908882930625263798199534633099352),(771,1116972981198831736),(772,80273610948714),(773,9150404801458388541468),(774,3383659),(776,1121528813870399686),(778,657604169670852686),(779,3383667),(780,3416435),(781,3449203),(785,64685206127272410331078795),(787,837765747488931879),(788,968379483135492160),(789,1121523865061171369),(792,1135041812513890484),(793,37783174906860530037088278),(795,127008761258150),(796,623996742093014362358306898001),(798,74962366951659658565591218),(800,9298244482376448442537),(801,106394622638973023098249308),(802,7600761199081552486428),(803,11585118278274758623261),(804,76171514204269013099806900),(805,9150404794861318774800),(806,1080977169931051089),(807,1020159311048953521966351392824),(808,871585959134110393705593700449),(809,936862533691826311),(814,9298239962829606625341),(816,684627416971264024),(823,16644882552),(833,1026919683100868776),(834,1121523863249158325),(850,8929061902373466046630),(851,1135039612819472587),(852,819735405792378934),(854,113813011087535),(855,1441187618846343197),(857,927821796849270862),(858,932341891634348167),(859,963869287847886934),(860,5030579864732748485632740191060102),(861,80273610948704),(862,7822338331537795268742),(863,1085489020191482032),(865,8486331036855090684078),(867,4464634531228745654297),(869,8486488679886492393677),(871,9335151509361906786461),(873,1135006073687965820),(874,1040428282691272873),(875,111611974123661),(882,12765561280206010277917),(883,8929264569304701395113),(884,126453636219014),(885,614087779620082984498081243233),(889,941357887116247192),(908,40047658871989243982929286188825264262),(942,927840490828922958),(950,188022327369750),(951,1121528812326486185),(966,8929264565456276480169),(981,76171477310752275358351477),(982,124806650757288),(984,16108011726),(987,16913318012),(998,1080959577744744497),(999,15436726385),(1000,125359158403281),(1001,113813011112078),(1002,16108011694),(1003,1117019161626460249),(1004,9150404798711757217846),(1005,1117024659184681049),(1006,3449209),(1007,1116995522328051832),(1008,4464634540573453647920),(1009,1117012018828288152),(1010,1085494518957400233),(1011,9187564043225576104141),(1012,4464634536726706651192),(1013,576930535424586147048366473271),(1014,113809789468811),(1015,2892091),(1016,1040445325188653191),(1017,113261912350774),(1018,616566985831122729758635704488),(1019,972895730972352647),(1020,8523422700980246069390),(1021,8412692695292820635790),(1022,309521584070549424160954171448),(1023,8855419025868775497821),(1024,113808983547975),(1025,8855139778499468304443),(1026,1585329197751664657),(1027,16108011627),(1028,8043712770668483002454),(1029,118209782169742),(1030,11437526296992653131814),(1031,1135039612819472588),(1032,13825916982),(1033,11806479192865622130736),(1034,1135043461982617785),(1035,132506722082992),(1036,8929174493463661822102),(1037,1520415935160534698989017373287165894231029021250736152600),(1038,2629947),(1039,1121528814205984944),(1040,1044962122311065775),(1041,68311392898444387619962934),(1042,1121523864993988761),(1043,37783396492990289057349692),(1044,963850593868234838),(1045,100065155334198),(1046,3514721),(1047,2892097),(1048,176478126571600),(1049,3121473),(1050,37783396492986988710199325),(1051,3383643),(1052,2892123),(1053,2842939),(1054,3121499),(1055,29319845686888028321480733),(1056,1134987379708313724),(1057,864771402066083904),(1058,8486466158589753508040),(1059,3383607),(1060,986399931039309878),(1061,2629943),(1062,2398324453952576495638),(1063,37782510941183410327478320),(1064,3449175),(1065,3383639),(1066,4612172457219889520669),(1067,792729753295634571),(1068,9150548936445525671993),(1069,1040432131183337622),(1070,1117010367546597430),(1071,2892119),(1072,3416445),(1073,1121530462063755417),(1075,1116998272918749241),(1076,113811198787734),(1077,113811266068650),(1078,14315123807345938333762),(1080,3579082729848245289008),(1082,864771402401169472),(1083,824241204979908742),(1084,3579078226249758760989),(1085,37782510941179012280967216),(1086,96217603424395),(1087,102816082477195),(1088,1085473625686343855),(1089,18136064262251954405949466),(1090,14020088505352482938909),(1091,1139547611231748312),(1092,11437733493362508881970),(1093,1044962120432017583),(1094,1040432130981970062),(1095,9187573055923462799573),(1096,1134992872366907451),(1097,8929061886975671803965),(1098,842269348726947979),(1099,37782916774043986845720624),(1100,1134992875118403645),(1102,1085473625216540847),(1103,9150670557827942449320),(1104,1966183),(1105,76171477306276163790143656),(1106,16711983288),(1107,864787346192793743),(1108,132505715417264),(1109,8855414550312466382990),(1110,1966254),(1111,864791744239296656),(1112,138553096110173),(1113,131955691233424),(1114,1040445877024571527),(1115,1103514961828012178),(1116,981898531508961418),(1117,4612208486566060326968),(1118,9150454357005060964520),(1119,138554371571884),(1120,37783396497499936803749944),(1121,37783396497499936804012088),(1122,13872496542762679066649),(1123,3088755),(1124,136345884762167),(1125,66497856824778177679360139),(1126,1116998267818156087),(1127,8486466158039661658246),(1128,936862532081139847),(1129,13651153631026661179442),(1130,4464580488031405129753),(1131,102266461053066),(1132,837765749099577482),(1133,80273879416966),(1134,1116976274834137143),(1135,1445688469694529562),(1136,63475689917244338323857497),(1137,76171218835662161023672476),(1138,1441220608355999797),(1139,6863008486290155315225),(1140,1085492868750647503),(1141,10335928343),(1142,3121467),(1143,981851245260513335),(1144,1441257440317734960),(1145,1589837195895308344),(1146,96216797241383),(1147,29319808829428677921341469),(1148,103915594293390),(1149,96218677321870),(1150,837765749099683982),(1151,11585073225236054728730),(1152,1103514963975757970),(1153,932345739924947091),(1154,3579060207452397428761),(1155,1085497268072218825),(1156,13651153631026661310546),(1157,9298248997517256466510),(1158,932341339932147846),(1159,1040455769877454919),(1160,1396207697464320022),(1161,14020088508102268911676),(1162,1116998270905163831),(1163,113810661916807),(1165,8486470663288824971398),(1166,972895730300936330),(1168,1040449725315760270),(1169,7084252354570109820987),(1170,118211594215559),(1171,114363102478511),(1172,1085485721589465289),(1173,120410952851598),(1174,8855301946026721869968),(1175,571996609764109550677930729494),(1176,112163810402442),(1177,1026938926433427591),(1178,1116998273120706712),(1179,1135044011537080521),(1180,8486326530506415587462),(1181,14020088509750865256508),(1183,119310837670039),(1184,136905573990569),(1185,828762948898070675),(1186,1441220604597829661),(1187,7600761188634916823101),(1188,1121528813870252208),(1189,188572754444368),(1190,3579064714900986707990),(1191,132502963167313),(1192,931027632500442595834974445593),(1193,9150670557827942441133),(1194,127008090284167),(1195,8892375597952793968813),(1196,1040449725517127830),(1197,12765709902292852490266),(1198,114363102093451),(1199,3579082731499056414794),(1202,70428415436174596618125454),(1203,37782916774043986778587184),(1204,4612172457769041363000),(1205,1121528813870096557),(1206,932341341542989959),(1207,9187577559523492823249),(1208,1562782060006227994),(1209,96768768688273),(1210,1121528812326559913),(1211,1085463728873414798),(1212,1094493471136465043),(1213,8892375591904674709648),(1214,1035926881885814886),(1215,8892380097151891718286),(1216,1121523865061089449),(1217,1040455770616176806),(1219,1121523315976634537),(1220,131956025942106),(1221,1121523315976364201),(1222,8560329705974331457736),(1223,74962256293718159898493070),(1224,1121530463808970968),(1225,1080992019110232231),(1226,623997044361407791257462669479),(1227,941365585442832528),(1228,72846377854976078946623630),(1229,1121530461929537689),(1230,1085463729074946190),(1231,968382784086392978),(1232,120406792102030),(1233,1040450275608510671),(1234,1121528814205984976),(1235,4464634531777360658457),(1236,1121530462130938039),(1237,8486322025257252274310),(1238,127000640020519),(1239,981886983818403975),(1240,15436529718),(1241,16107815019),(1242,139099765039242),(1243,100615380738099),(1244,968356942811578464),(1245,7711657867097484165263),(1246,309521584070553915114385768496),(1247,69521278372141998269890760),(1248,12618009843415447429145),(1249,792729753094414482),(1250,98416425255046),(1251,75264524642109967228846280),(1252,175933739245628),(1253,132506989699153),(1254,127008760471591),(1255,118761685926041),(1256,8929264583050610270409),(1257,76171514199765414411894955),(1258,1085494518957547718),(1259,1085494518957662409),(1260,69520097636387947350704262),(1261,986402131136602267),(1262,8080606245626125181063),(1263,1040432681274695830),(1264,8560329705974532849870),(1265,132506990485703),(1266,132506990485680),(1267,8080619775119255486618),(1268,130305953980587),(1269,788210208669253766),(1270,1135043461982617789),(1271,1040450275608019079),(1272,8892127876879786115216),(1273,1089990971021205705),(1274,64987400589598832329089163),(1275,1121502422705299632),(1276,4612172460519632535612),(1277,4612172460518827057181),(1278,7933036814229268979851),(1279,8560329705972183711912),(1280,8929061901822569136274),(1282,1121521666105204940),(1283,1441187618846277661),(1284,1121521666105114777),(1285,9298280542513911234761),(1286,1441220604597854264),(1287,1040455773166624934),(1288,1441220604597854256),(1289,1139547610493149365),(1290,842273746773524627),(1291,1121529912375042229),(1292,69823804979453883109982342),(1293,599232499111764944048062873734),(1294,111829918476942290041921591),(1295,15369437304),(1296,576949579437753854169768378502),(1297,616566985867709923647262564411),(1298,1135039612752437449),(1299,8855432564711244300430),(1300,11437499272096421175334),(1301,869297544769167533),(1302,125908511481958),(1303,1085473625619234989),(1304,9187577548526832779416),(1306,1103507267192979656),(1307,1044962122311327951),(1309,127008760782983),(1310,9187564044322335940742),(1311,13872514559911175979064),(1312,963870386017198219),(1313,10201194520),(1314,1135039611141693582),(1315,1121528813870399654),(1316,72846267097939447437975686),(1317,121510666264714),(1318,1035947225669755014),(1319,842269348727054478),(1320,1121528814205788361),(1321,1585335794821431325),(1322,8043708243427744768027),(1323,8412584591307564245127),(1324,68915892971992665942253714),(1325,34760196392146838867107869),(1326,8412526042313250930856),(1327,102816149790859),(1328,842269349062525062),(1329,864790096045736000),(1330,58035339234529919429312576),(1331,8892118868581959295122),(1332,73449327915567977048694848),(1333,1135039612819210412),(1334,851283145722814630),(1335,842264949606695046),(1336,102814606057614),(1337,1085463729074913426),(1338,864759854173741120),(1339,16242229362),(1340,8523413693231168536710),(1341,102266997956777),(1342,995415378779332754),(1343,9335169526511208620205),(1344,13825671192),(1345,1040428282691043463),(1346,9150287705671201398812),(1347,9150566928848098377817),(1348,127558852501670),(1349,76171255850760693729411226),(1350,8929093428670369226921),(1351,981886983817895994),(1352,8597223194668955984042),(1353,96217603424391),(1354,118209245298823),(1356,968374534997622918),(1357,968374537145409671),(1358,842273747109200022),(1359,56826413423925238221193367),(1360,96218677297287),(1361,127008962691278),(1362,1040455770549117063),(1363,96768768532615),(1364,1026919682631098536),(1365,9187577558973266985127),(1366,117112015798416),(1367,6789226075725338370219),(1368,9335174027362191507637),(1369,1121523315976298665),(1370,1121502422369714342),(1371,34760011924705551143452694),(1372,9150548930945954291766),(1373,118761685573767),(1374,1117024664621293736),(1375,1121523865061171383),(1376,828762946549137542),(1377,117657945710681),(1378,136349643120727),(1379,84122774093878),(1380,120407731691654),(1381,136353804386393),(1382,1103483076057931942),(1383,117657945587801),(1384,1089954680358510679),(1385,1139516820946280621),(1386,96768768655499),(1387,788221753809821830),(1388,128104850071694),(1389,7932888164652555518086),(1390,74960522106096258035064984),(1391,981898531710288010),(1392,1135044011469701289),(1393,136904567341208),(1394,128106460790951),(1395,119311374590104),(1396,1026919682899542184),(1397,1139516820879220912),(1398,15436726368),(1400,130305752514731),(1401,1067455378080784550),(1402,869298094457921712),(1404,16174817457),(1406,101167352160403),(1407,63173458020953279508774934),(1408,9187568552321285021865),(1409,75264635363083714307678375),(1411,133602945056915),(1412,569518312424582741825109966982),(1413,569518312424582728630970433670),(1414,69521130766643865874161798),(1415,75264635363083714307678358),(1416,792729752087707787),(1417,9150666051479267508390),(1418,100616790794378),(1419,69520872489715433678684294),(1420,1121530463808970936),(1421,824254949210833034),(1422,114852565094406981922807837),(1424,564555066033151200969620537478),(1425,8412584591307564245134),(1426,1116991675178483832),(1427,7342241038884607229974),(1428,9298249001915302977622),(1429,72543556027690973073178768),(1430,824258247745683590),(1431,73148904457777767224107183),(1432,8966135550450710519986),(1433,9150688575523980214422),(1434,1085473625417834557),(1435,9150634513636217192623),(1436,68915893012529460567990440),(1437,1094492919233421465),(1438,74962256293718160435437736),(1439,8412557571359201657000),(1440,1026919682631073959),(1441,8412526040113757872262),(1442,1135041812513841332),(1443,9150566931049000927325),(1444,564558995558641344821335548071),(1445,7859263338288086687922),(1447,68915671629080378624761991),(1448,101167351849095),(1449,136903225057464),(1450,968375087236792467),(1451,1040432681274720431),(1452,69823878640316744065187990),(1453,1040450275608486038),(1454,9298280542513306992820),(1455,9298280542513239957673),(1456,9187577554575019221164),(1457,1040449723772100783),(1458,11437499272096421175318),(1459,1121521114201645228),(1460,1121528813870317752),(1461,98967590600810),(1462,1135039612752240809),(1463,8486466158039661633670),(1464,75264524642109965081100456),(1465,139104396050625),(1467,69519950035413760782459014),(1468,69519950035413761118060678),(1469,96768767647783),(1470,11843327642267988451354),(1471,6862981525173181931655),(1472,16711983320),(1473,96723363592932890121797680),(1474,132502896590993),(1475,927827291252809756),(1476,64684505060910222651138134),(1477,932341891634380939),(1478,8523413693231168536719),(1479,9150512902143969075257),(1480,7637789812264853913735),(1481,932345739992227975),(1482,986402681496125579),(1483,7896048721899419648086),(1484,74960116241692341310070841),(1485,8892294512816187367510),(1486,1080962878159519856),(1487,15975398314228970872870),(1488,15436791894),(1489,1049465169229701263),(1490,1135039612819316912),(1491,12765583798204147130397),(1492,1135026959979126877),(1493,1121529913448792245),(1494,1026919682966642856),(1495,869262905857409130),(1496,9187564043225643098295),(1497,9150512885652569923662),(1498,9150422813660022513722),(1499,9298275989428407902297),(1500,9298275991627162722397),(1501,871585959134056320822714048603),(1502,9298239962829606887517),(1503,8929075414271926919334),(1504,9298122867041077305433),(1505,6789212565475876470904),(1507,5111783787408652625982233968566452),(1508,65289853522526062416937096),(1509,66196326490279354777616518),(1510,8855401009271242760281),(1511,8855328947281171587153),(1512,8523422700980246069387),(1513,100616925012106),(1514,1067478468093370536),(1516,8117553800061904306330),(1517,9150454359204419666040),(1518,188030850195478),(1519,8486484144393913065499),(1520,126457662496870),(1523,15436562490),(1524,15436316700),(1525,15436824666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2644a181b50019 0x19dc26d875f1796 0x1c6440d879d0f5e 0x92412d8be90b56) (w 0x12cc05a84330886 0x114c5f38a770546 0x16bc0d286eb0002 0x3a04cc7b7019a)) (q (w 0xfbc37583f50d72 0x69400080cd0132 0x1eba04cc1a50aaa 0x156404c41b597c2) (w 0x23a41ba4099834a 0xdd60808098834b 0x2fa23fc47f17d5 0x3341ba847f01fa))) (q (q (w 0x25721bac55f0132 0x3fc374447f86fa 0xdd604c83750206 0x33408080bf0c05) (w 0x12ce04c80fd0132 0x404301c0bf1051 0x12cc1fa8099019a 0x264082809901fa)) (q (w 0x23dc0e589c28967 0x2fac5f38be90002 0x334084804108a6 0x1ba2084c4b30132) (w 0x42604c810901de 0x6d426c84dd0ec1 0xf1c014812a836b 0x5643e9805705fe)))) (q (q (q (w 0xec02080ef076e 0x28040db8a1b0086 0xfbc065860311c2 0x33408483f5001e) (w 0xa625980990b5e 0x38c0cc89770255 0x24e41f48a7f00da 0x2340048b551236)) (q (w 0x426076808f010e 0x29dc5f38a5b17d1 0x3b4084800f17d6 0x23c47083750b5e) (w 0x12cc04c8029010e 0xec4674029819a 0x155401441098086 0x6de2ad802986ea))) (q (q (w 0xdd637481090369 0x1fa417b82fb0c71 0x144c23c8249102a 0x21c04785110486) (w 0xfd42a98375011a 0x2642d780cd001e 0xdd60db84650052 0x2fac3db825917cd)) (q (w 0x2cec5db402d805a 0x11fc43d42598da6 0x2fac5f38453036a 0x299c0e5802d04b2) (w 0xec0208265038a 0x13f404c822b017e 0xa4000855306ea 0xb606681b70b5e))))) (q (q (q (q (w 0x17cc01dc63d16a9 0xdd4016808d011e 0xb623280290132 0xa601685590051) (w 0x13743da402d8cde 0xe5402c40998ece 0xb644db828880b3 0x281a05fc5d10b8a)) (q (w 0x58c5c841b791be 0xdd60a9849084b3 0xde223fc1030fd9 0x215c00544b3807e) (w 0x7f459846039646 0x11d423b84f28c73 0xd842b9880e8c7b 0x247409d8a0e86c3))) (q (q (w 0x1e32183c30f060e 0x39c47f46b98af2 0x1c6606189788dd7 0x7223afc5570025) (w 0x224434478d80c2 0x52c13a88a49037 0x12644f0482982a2 0x21960bd8ae090af)) (q (w 0x21be5b884990916 0x17e2439c153130d 0x26aa43dc0fd0202 0x1a408c489b8326) (w 0x245648a86f691bf 0x26cc48cc4d70f71 0x247657984f69237 0x247e00e801907d5)))) (q (q (q (w 0xcdc07482a701d5 0x24f6129892e9273 0x1cea4a1c5211321 0x258e397896189b6) (w 0x1d663c284db0eb1 0x26021adc35b0d7d 0x246c3b046bf894a 0xa8c39e491b9366)) (q (w 0x1d6c26d879292f3 0x200e401873c8eb7 0x1da24c0c5a705b9 0x12943fa4947928e) (w 0x76c0ad4985957e 0xc540b3849082b7 0x49e093827a862b 0x46213dc5d50c1d))) (q (q (w 0x60424b45d5914e 0x229e22b82428c1f 0x1ef2485c90b0ecd 0x1efa4d9c76709b6) (w 0x191a4dbc76909b6 0x4da476cb1d11da 0x280e1238a9b018a 0x18aa503c1c50001)) (q (w 0x9bc294462b894a 0x9cc324862a8a53 0x18ae2bb8149094a 0x2f0a324c5e907b9) (w 0x229c2884a1b83fa 0x28ce0368000914f 0x7540004a3986f2 0x21140018a4a94cf)))))) (q (q (q (q (q (w 0x3a4075435586aa 0x71400d816e81d7 0x9cc1378a5c9497 0x70c5d181c484e7) (w 0x2a6e19d85a2952f 0x1bba294c5290c05 0x88c5a2460380da 0x9d2577c99116d2)) (q (w 0x21945444af78446 0x2b342a648658932 0x7ec5aa4afb84c2 0x22d419f85de83f7) (w 0x128c51a48b586ee 0x20fa51ac54f0a9a 0x1d40f64b058876 0x2c760c085aa80eb))) (q (q (w 0x2b361308acd1631 0x15f258fc0451241 0x2562040c3bb0102 0x14944c843bb875e) (w 0x26940d889488afb 0x25662ab87c88363 0x2cc605b80b10bbd 0x267255fcabf0199)) (q (w 0x9443864b4d80c2 0x2c460048b1096ab 0x4e25bac439083d 0x2e8e4b6813980ca) (w 0x14e1bb8053008d 0x2bfa5dbc85307b9 0x217c1ee4aff8606 0x2f2e0b28490978b)))) (q (q (q (w 0x462537c16714dd 0xc4c2404bd7949e 0x2f8e01188b897c3 0x2aa1cec0770739) (w 0x1c5904be58bd2 0x27f42c04b218016 0x26d623089b48b03 0x66400180651619)) (q (w 0x6a42bd4b0d832a 0x21ac0004bed8992 0x292e52581c297df 0x13e426384a3137d) (w 0x15ea4dfc4f71292 0x1264276854306aa 0x21aac9bf0946 0x21ac3e64543924e))) (q (q (w 0x21a400047cd8396 0x25d64ba854e937f 0x25742308065008d 0x7240004bf1867e) (w 0x2fd6032800097e7 0x205a5fbc1e10001 0x1bda5fcc57b0a82 0x24525fdc669015a)) (q (w 0x7cc44149158b4e 0x1294443887297fb 0x207c0ea86dc90e7 0x149c439875d0992) (w 0x5435e4bff9322 0x340058007098e 0x23a40d889a50f5a 0x21cc23c852717fe))))) (q (q (q (q (w 0x15222bec9910afa 0x2ba235ec4f30ada 0x129431e84c909da 0x1c37449a58d7a) (w 0x129431e800d0016 0x269427b8a670d7a 0x361d18422800f 0x1fdc0b785810001)) (q (w 0x155413084a506aa 0x1c293854d043e 0x2003c5570d7a 0x18c5ca43559356) (w 0x1e2be80068b03 0x1cd438e86af0d29 0x110623c84408c7b 0x22e223cc4d90f25))) (q (q (w 0x71c2f18ae50006 0x1b4220854909e2 0x4aa35ec5550002 0xe540008a5d0d9e) (w 0x25bc35f8b810722 0x9ac130854909e2 0x1c22086bd0a9a 0x15f40da80078afa)) (q (w 0x263419384888883 0x1af65c7872e8afb 0x2a4235fc39509ed 0x10e422c496f89e2) (w 0x2a4615b8b88934b 0x1a12574c49d09f1 0x9bc5d54685843e 0xc5e00e831684df)))) (q (q (q (w 0xabe15682af0d6d 0x2bde2a48af70a9d 0x260e0ae89830da9 0x25b25c4c43b0849) (w 0xdc42464b9582ce 0x5745d5c1c709f2 0x2ffe35b8b9b093a 0xc5a0bac1750b39)) (q (w 0x2ba40e3848d064e 0x2e5a18bc49d02ba 0x29ac0dc82990202 0x16760a686850432) (w 0x25240c683710389 0x12642448b9b17fe 0x27842ce8b978ef6 0x1224011854b1322))) (q (q (w 0x16763bd84990916 0x88c5058b97138d 0xdda5cbc77b0a8a 0x29ac5cdc6a7004e) (w 0x18c41e5814d11d2 0x16745cb8b6913c2 0x122c3af87710026 0xd8c3bb877b0932)) (q (w 0x7bc07a82988b3b 0xb6411786910536 0x18bc2e985bd128a 0x4c39888590a76) (w 0x270a3b8c5370dfa 0x8bc0f7829901fa 0x18bc2de81c302aa 0xabc44082490a76))))))) (q (q (q (q (q (q (w 0x6c3be86fd0ee2 0x4c0e18155038a 0x15f200dc3630eee 0x124c27c848906e2) (w 0x1ddc0e286d50036 0x7bc444401b86c6 0x3d424982991512 0x211c3ee8b950a76)) (q (w 0x172c2e78a910eae 0x20d416e869109b6 0x76c0ef873110b2 0x15743b5801b0396) (w 0x4c1b187770dfa 0x6e3be87750a6e 0x1f7429d84931511 0x1cc442c82dd0b9e))) (q (q (w 0x4c0e581df0372 0x3d629b83630eee 0x1b42408469038d 0x64c29b855d055f) (w 0x6341b1877714d6 0x136c3ab43638026 0x1dd400d80f506c6 0x1d7c3bc859d1652)) (q (w 0x1f8200dc1531742 0x13dc27981cb0926 0x2c643188b6881eb 0x6e00d86de86c7) (w 0xde2228c45107a5 0x12bc2124469804e 0x23cc529459d8ad6 0x4c2ad801a8c63)))) (q (q (q (w 0x6e13688808027 0x9b615b82b314b9 0x17761f883f30bb9 0x1a462e5862512a1) (w 0xfdc22e885f0125 0x6de15081b68dfb 0x22323abc0e91711 0x10f434d475f9476)) (q (w 0x944389476b8f7e 0x2adc39947718e52 0x248427882628efb 0x18406589fd146e) (w 0x51c264889e84c7 0x92417488668fc3 0x1b560ed86d4906b 0xf7442cc58716c9))) (q (q (w 0x259244fc0ad1113 0x2516036895d0082 0x202c51081931619 0x98405e8003128a) (w 0x25160a6814900da 0xc23085e312fd 0x30c5eb495180da 0x13c4209832b0332)) (q (w 0x1b42f18137038e 0x2f5c0cc432b92a2 0x1b4209865315ca 0x245c498837a8ca7) (w 0xe3427881c715ca 0x1b44a8832b0ca6 0x259457284128657 0x12644a2832b0392))))) (q (q (q (q (w 0xcae0a6814900da 0x199c39380ad0df9 0x23c2329c71b0e3a 0x211c41685cb08ba) (w 0x290443448f18b76 0xcc425349318082 0x2f1c2a5814912a3 0x25fe3fc877892cb)) (q (w 0x19f43e38a0916d1 0x1e9c124824f04a2 0x28ee26987ba93c3 0x4f2548c251158d) (w 0x754341413d8fa2 0x7e41b581c3156f 0x2b1e14a81c886d7 0x28c23facb010fe9))) (q (q (w 0x20cc49d4a31879e 0xd64028483385b6 0xb3e06382ce80a3 0x14ca1acc19306d5) (w 0x4421b5c3cf07a2 0x13420a8a31079a 0x40405c80cb056e 0x129434184a3059e)) (q (w 0x8e4452820316ba 0xe541a043cf83f2 0x4ac02381e500f2 0x2e40fc855d022e) (w 0x2e401582fb0202 0xc11e83590fea 0x129434182cf0322 0x7e41b188a516ba)))) (q (q (q (w 0xf461e782030472 0x10541e8804b0255 0x1fd425180b9079e 0xb3c065823d06b2) (w 0x22945ae84a50d06 0x80c11c81f906c6 0xd643fa88ae879f 0xd8c45282cf047a)) (q (w 0xd6611c820303f2 0x13615b804d06d5 0x11c1ca855d0681 0x79402a804b00f2) (w 0xc05c802b0202 0xd640fc86830322 0x153429982fb009a 0x2d742528683079e))) (q (q (w 0x8e445281f90406 0xae2ab82cf0202 0x1e52025c0631129 0x12c000404d979a) (w 0x1e6167823d00ab 0x1b84371837f0df9 0x198c37786df0dda 0x2e406580a90dba)) (q (w 0xae101802b00f2 0x8f401581930f19 0x1e52015c55d059e 0xc6a03cc64d0706) (w 0x12945ae419187c6 0x2d6409f41e584d2 0x1a0c13481e5048a 0x79601581f90406)))))) (q (q (q (q (q (w 0x1e1a0fcc1df0415 0x183c35242038bce 0x216c000417b82f6 0x9842908b188473) (w 0x14844538a16847b 0xf7215bc26103fa 0xd061fb82cf815a 0x2ce40c6827305d1)) (q (w 0x15743bf4359838a 0xdae2ae88b886c7 0x26ba1bfc2930389 0x2b9427c4383823e) (w 0x29341e587fa879f 0xc08443d18a96 0x25141e88abe8213 0x2f400188a500da))) (q (q (w 0x25721e8c0cd04ce 0x2932299cb1100ee 0x56459f460f87c6 0x193612282431456) (w 0x2f0c5698509027d 0x2c3c4ef8159043a 0x99c29b82450486 0x4c43e7413f819a)) (q (w 0x1d8c066826703a6 0x1d8c0b287ce8cc7 0xcc41ba84a68d07 0x2bec10e893f0a96) (w 0x14dc0eb8a591436 0x2ad40448267114a 0x154c14746dd819a 0x1b74174821b177e)))) (q (q (q (w 0x33413386630d06 0x125452e421b827e 0x12560d4886a851f 0x156423282b7051e) (w 0x99c1748131114a 0x8945e34663819a 0x198c5df8b030ae2 0x334133813105d2)) (q (w 0x2f1c06583d08ae3 0xf46066826702ca 0xc3c09b8b2b08c1 0x37c0e488ab0042) (w 0x198c00c81388cc7 0x8742a589650662 0x2ad4352808915f6 0x774066826707a2))) (q (q (w 0x129c03686628273 0x22457d8a130662 0x3341338ab50d4a 0x6f42938b2287a3) (w 0x229409c83d11606 0x75c0ee80cd04ce 0x6f42908b228273 0x4e450d8ab51606)) (q (w 0x86c2b881d703a6 0x99c4528537027e 0xd4c1bc4139819a 0x4e4000413f86f6) (w 0x2ad419889928273 0x75e0fe857f04de 0xc6210dc1170485 0x40ef82670262))))) (q (q (q (q (w 0x33218cc139019a 0x2514342435384ce 0x77c1a981311102 0x125452e43d1819a) (w 0xd4c440820b07a2 0x51c147435383be 0x77c10583530292 0x4e609c80010632)) (q (w 0x44c14c43198aae 0x2d0c1568af50372 0x794120815902c6 0x22940008a2b0c9a) (w 0x4e418c80cd04ce 0x4e601582448227 0x692156c267156a 0x268c1d488e90966))) (q (q (w 0x3141f64319861e 0x2062c30f0762 0xfd422c43538326 0x4e609c824087a3) (w 0x1a0afc15f04d2 0x2f52003c367140a 0x15dc22043ed88ee 0x12560c78b4c8883)) (q (w 0x2192253c43d1271 0x82c09e45718aae 0x19365d88984827b 0x5d2097c12f0b59) (w 0x1b4585417588da 0x16b62638bf888db 0xc5a040c2ef0101 0x84307431783b6)))) (q (q (q (w 0xa629b80288c1f 0x2a4a28cc2610a31 0x72c5f74663816e 0x2741bb468385ba) (w 0x142c1f3409d8fa6 0x1a9607486948a17 0x524066826702f5 0x128428e86e682f7)) (q (w 0x90228ec0cd04ce 0x14dc50f8bc31682 0xdd2120c0cd04ce 0x5ea36ec93f03fa) (w 0x154c546417b8a3a 0x3341338ad30482 0x1b7e49f83748a3b 0x52411686dd0a31))) (q (q (w 0x91455a811306ce 0x5b2116c0cd04ce 0x5ec28c824115a6 0x5b60668267092e) (w 0x2bac158851d0001 0x902158c0cd04ce 0x99c5698165045a 0xac40b6817b019a)) (q (w 0x23620b6c5570002 0x277c15689c516a2 0x334133816516ae 0x2bec4a8854a82f7) (w 0x99c5e38a8d043a 0x2ad4000817b02da 0x27da116c0cd055a 0x287c5a88a570382)))))))) (q (q (q (q (q (q (q (w 0x75c15682670a6e 0x334000817b045a 0x2ad412280891582 0x86a0e0c0cd04ce) (w 0x27dc11289950a12 0x704555816d037a 0x334000817b04ce 0x8b625f89fa8437)) (q (w 0x9040e988f913ed 0x7040ac80cd03ae 0x56610d800102f6 0x5644ca8afd0269) (w 0x3340bd826702da 0x56600081c102c6 0x5b608983670f61 0x296450d86df15f5))) (q (q (w 0x4098850f03a6 0x44c1b38ab5048a 0x3341338537143e 0x5660b681590012) (w 0x5640bdc1650001 0x1b0c27d415982da 0xbd45a98a25117e 0x3340ac857704ce)) (q (w 0x77c5a4888082db 0x4e40ac8537143e 0x10520e0c0cd04ce 0x152c0b683cb0196) (w 0x7043268a3d01be 0xb345a781e50486 0x99c29b8a1f0272 0x5b60ac80cd0aee)))) (q (q (q (w 0x4d404882051515 0x2ab445f84f68123 0x26a4065841505f6 0x1a1411282430946) (w 0x71447c8aa9113a 0x14dc50f811306ce 0x238c09181251102 0x5b400081df023e)) (q (w 0x56406682670aee 0xe6c1ad80908383 0x6cc27b89e5132e 0x90c122889d0482) (w 0x2d4408b811500c2 0x49408f88e30382 0x5b400081df1102 0x15dc133811306ce))) (q (q (w 0x19c2048c0cd02b2 0x116c1fb8bc10872 0x2692066c3d508ba 0x1dc437a411391e6) (w 0x1cf412887c2822b 0xc9c1cd41598e16 0x13d427c84c7072e 0x7061288a0c82db)) (q (w 0x224434482ab0e55 0x75e0ed8ab683a7 0x225a0f2cba30391 0x3fc421421b8546) (w 0x245418542418206 0xc6422d8a050c0a 0x1ccc0a981550872 0x11419f82630392))))) (q (q (q (q (w 0x30c49086f71086 0x1cdc05d80c91016 0x443480a900da 0x46c06f845084cf) (w 0x2c8452085230146 0xe8c47d888d0e7e 0x107c24a8045073e 0x1b439b8335068a)) (q (w 0xab620d87310002 0xfd439f888f0e81 0xf7c1ee83a307de 0x20dc156837b0606) (w 0x10e422d85fb10a6 0x2a42b0800100da 0x3745b442ad8e62 0xfdc1fa86690e82))) (q (q (w 0x189c11942b187de 0x210a166c9150aba 0xb32185c6631342 0xeac37b830b01c2) (w 0xc0c2de86ad067e 0xac422e894d0c0a 0x99c39882ad0e66 0x134c39e88e9071a)) (q (w 0x1cdc43480a908a6 0x386000806d06fa 0x245c133c55d11b1 0x277446c42ad80da) (w 0xab6156810500da 0x1922133c06d04cd 0x8d420985bb0606 0x1cfc3a181f301c2)))) (q (q (q (w 0x21a405485590aaa 0x1574389873507ee 0x1bdc398826702aa 0x240c49586690e76) (w 0xab412088430616 0x99e081824180da 0x1d0c156c0e10e69 0x9042c085550e76)) (q (w 0x7bc42d424184ce 0x13f422f84670a0e 0xac606f886884cf 0x1692166c15517e5) (w 0x4a185c3c90fa2 0x1dba007c00f0122 0x674097431983b6 0x4be14482870066))) (q (q (w 0x24a20cec31f0341 0x68618488e90966 0x1442184c36109e5 0x17cc10284190a8a) (w 0xec406284650076 0x23fa01dc5f3040a 0x7cc47642059076 0x124c25e88c2863f)) (q (w 0x1b1a1adc4f909ee 0x134c39143618746 0x94407a43978e4a 0xf2612887088763) (w 0x1a3c1e5c4db0d35 0x1a3c150872e8833 0x79e0f38ae888a3 0x195222fc4db16d5)))))) (q (q (q (q (q (w 0xfc183446789b6 0xfe3fb85a306f2 0x96c34380910d15 0x494322449784a6) (w 0x125c32f44b3823e 0x13ee57c8948892f 0x2672284c4fd1415 0xd744a4450f831a)) (q (w 0x1b403e4519903e 0x4434896280fb 0x61e0c383328a3b 0x2199c0671505) (w 0x31c46f45238482 0x19e426c86768a8b 0x151608285448b47 0x91a2d2c3f507ad))) (q (q (w 0x58c45c8021158e 0x1514001800100d6 0x17ce35a80008a8b 0x58c001854511b1) (w 0x2342313c00100d6 0x72c07c40198032 0x96207cc2dd05b2 0x2b0c4d342598006)) (q (w 0xc032889a8c8b 0xf1419e81a48c93 0x193645283e7146a 0x29ac00185e315a9) (w 0x2b8452581a90332 0xa1a32fc88103be 0x52449646638b7e 0x1b0e32480008d6b)))) (q (q (q (w 0x2c4a36ec4db0d1d 0x55a0c2c48b030a 0x174c327415788fa 0x1a6a23ec5eb10a6) (w 0x12cc3f4464f89a6 0x138c27489f88967 0x1b7e4178a0c89c7 0x27f456c82631579)) (q (w 0x1b860648a371432 0x74632a81d10e75 0xc04193850b13ad 0x223c4c88887101e) (w 0x12641058519140a 0x2d043d68a46864f 0x283c27884688a17 0xc02234c30f146e))) (q (q (w 0x12944ba46e7827e 0xc3c51686e6894b 0x1bb641c841e8dcf 0x28023b1cba70d35) (w 0x29e40028021153a 0x5a23b7c15306ea 0x29e400e802117ae 0x26f200ec1651796)) (q (w 0x22320b4c70f0b4e 0xeae1d581170326 0x4623b8c2e51671 0x2a5a1c1c0c90706) (w 0x29b23c6c1a912d6 0xdc41cd47ad82fe 0x156c0a989370c22 0x51c0c68a4b133a))))) (q (q (q (q (w 0x1f3c091827c8f9f 0x634515899d00e6 0x13d427c8a6b06ba 0x100408947cf8122) (w 0x26cc51f85ec8227 0x15845dd85ff0fba 0x1dc444082490ab6 0x1d6c0da856116da)) (q (w 0x124c1058a5f055e 0x48c2b0841b0f9e 0x22040c682728feb 0x2b8424c87711496) (w 0x1f3c10580910fea 0x2b523b8c1250ac2 0x6a40cc88a302fe 0xe7c171417f952e))) (q (q (w 0x14fc24b88790c8e 0x18142ff85890fba 0x1e62171c45b1366 0x125e380867311aa) (w 0x26cc37a88d50ccd 0x4c565849705c6 0x1f8c29a855f07d6 0x48c1578117155a)) (q (w 0x12540aa896f0926 0x2b9420d88b100e6 0x6cc27b837d0386 0x53415f88f90352) (w 0x22045d2809102fe 0x2cda0d9c7710ac2 0x116c32882bf86fa 0x24c437087ec85c7)))) (q (q (q (w 0x21ac15789991622 0xf2c52a449780da 0x1eea29ac41b01d2 0xe7c27f896f0a22) (w 0xa2c2118189096a 0x13dc24b85350512 0x21842b4856b097a 0x17ec2fe8589106e)) (q (w 0x158445882e30c0a 0x125c59b42e38836 0x14d61298630892f 0x1ca43448bb50cce) (w 0x125c3ad82e30dea 0xaec11281250246 0x2db40d98a5d113a 0x82c048841b02fe))) (q (q (w 0x2e94249829b0ee2 0x2dda0bfc5611102 0x1e3452581990006 0x2e940bf8ae10932) (w 0x1dc404885611102 0x106c24081b482ff 0x126454b818f15ca 0x5fc10582730122)) (q (w 0x236403681b48367 0x9cc54b818f0366 0x1dc410580910932 0x134c3de417f82fe) (w 0xb8e43589b28367 0x1f2a20dc6f10312 0x1f0c1c5822d0aaa 0x3a43c5841b03be))))))) (q (q (q (q (q (q (w 0x1ca408f87990d42 0x25ca20dc6f10f7a 0x62420d865b03ba 0x134c3e1441b8de2) (w 0xb6c42582348c8f 0x72443481550152 0x1b44d947cf9366 0x1c3c44687b48fc7)) (q (w 0x1ef43f187cf09b2 0x106c3a082e30396 0xa1407386f10312 0x181a141c7290506) (w 0x59c550428580ca 0x106e07e85de85c7 0x1f1a378c3130bbd 0x1c406c47b584a6))) (q (q (w 0x26941818bc480e3 0x256437787890902 0x2a42f687cf8aba 0x2cc4064877915a2) (w 0x71c08389f08fdb 0x2b4405487ce820f 0x177c59880c30ef2 0x1f1a3e7c5ed0fda)) (q (w 0x94406f87ed96d2 0x8cc520873f0492 0x16f4386826303be 0x134c30283ab0f82) (w 0x1f243c489a514ee 0x155c2ae81530f76 0x17b45c5804b02aa 0x37e37781930152)))) (q (q (q (w 0x29041fa80dd0fd9 0xeac3e082630ef2 0x54c1f78a7709a6 0x1f3c06f86ef0f76) (w 0xb6c39f40df8bda 0x5740ed8baa8757 0x77c3b847cf893a 0x1fb60dc8a6a8ee3)) (q (w 0x6424684f10f81 0x54c2f68a7709a6 0x2a9c00f80210f76 0x37c3cb448d8dde) (w 0x1fd6129823281bf 0x1f043e781d503d1 0x54c3dd85ed09a6 0x16c430947f78dde))) (q (q (w 0x124258818b098a 0x43c2b5819f005e 0x1f242218796805f 0x218401740498d3e) (w 0x72c16d85cd0b2e 0x1e5a017c189038a 0x20b4087806f08b6 0xa2c0db85c50b32)) (q (w 0xbe37782a7005e 0xe541bb8af10d7d 0x1bbc036897703c2 0x9441fa83be80df) (w 0x288c05d87c70ef2 0xb4c34f87970256 0x21a453b81650e1a 0x1bc32c802f01ce))))) (q (q (q (q (w 0x1f24393869f0092 0xbe3e086ef00da 0x1e5c1be8443107d 0x7240e588d908c2) (w 0x1f24393802f038e 0xbe377806d0d3e 0x16f440f87b50465 0x116c4fd8605097a)) (q (w 0xd0c1bc406f8f92 0x2a4056897e8317 0x1e9c0c5837d00de 0x71c0aa80910e1a) (w 0x245a037c6ef03be 0x13d414585e301ce 0x27ec30284bd0b12 0xde20cfc2a708b6))) (q (q (w 0x1bc0cf837d079e 0x1e5c33e81890092 0x77c09181c5038e 0x1c9c017873f0122) (w 0x1bbc036869f0f92 0x77c1d5402f8f82 0x28ec017406f8396 0x67e1fd82ce805f)) (q (w 0x8a20dbc02f0bd9 0x14643e342cf84e2 0x4c438689e104a2 0x1ecc16c82490687) (w 0x135c26e85cb0f82 0xa8c0e5828b0b7e 0x6da1d5c6ef0552 0x6de2b08281023e)))) (q (q (q (w 0xeae3b283ab0e7e 0x1f1a1e7ca3b0f81 0x29dc40f816516aa 0x27822b0c6ef0356) (w 0xdc5f8870d071a 0x1bbc53b819902ca 0x68c257859e8b2f 0x85c22d856b068e)) (q (w 0xb640b9895b0872 0x85c2cb8788842f 0x7141e784df0ac2 0x18d430182d9038e) (w 0x16fc2fa882d0b96 0xa8c0e5828b0b8a 0xeac0db873f0552 0xa0437786c90f2e))) (q (q (w 0x9241a18a76836f 0x1fe210bc6ef05b2 0x10043bc867d0176 0x62c1be845d07ea) (w 0x17b453b8603038e 0x62e41686ef0f4e 0x85c39f85770f8e 0x1be03786ee842f)) (q (w 0x172c03782170f2d 0x1f2414585c50b7e 0x1214209406f836e 0x13e448e85ed14ee) (w 0x2c7c18342178dde 0x29dc1fa87f10ef2 0x180c22081c50f8e 0xaa61f786ef06ce)))))) (q (q (q (q (q (w 0x85c1be845d0bda 0x1de2183c82d0f2e 0x1fe433e8343815a 0x278411980a90236) (w 0x71c0aa81650e1a 0x17b453b8603071a 0x85e37787a7042e 0x11043e384010609)) (q (w 0x136c3cb845d07de 0x85a182c37d0f76 0x85e44983070b76 0x19f41198a370685) (w 0x14fc09181550926 0x1c3430182a9038e 0x54c44082490122 0x62c2dd862d14ee))) (q (q (w 0x15dc3e385ed0f2e 0xa6c10b873f0dde 0x1134295857a8317 0x13bc2f6839111d2) (w 0x76c0ea81e90f4e 0xec438642178dde 0x149c10e8b570f8e 0x15ec53b85130446)) (q (w 0x241c53b421d8dde 0x1cfc3d3821d089a 0x76c0ea81e903be 0xd0433e41e98dde) (w 0x104c08d87970606 0x278416e85cb10a6 0x208451b870d0ef2 0x13b4263815314ee)))) (q (q (q (w 0x224c10b85ed03d2 0x62c0e581df0e7e 0xa04377806f0536 0x15ea037c1b70f92) (w 0x1bc1e7418b889a 0x7a62aa8788836f 0x2da210bc26b0485 0x2b441fa87c704e2)) (q (w 0x86442d421d87de 0xaa605c89de8487 0xc1e1bd80451171 0xc6c467804515bd) (w 0xe4624c89d2868f 0xa21d5c1651429 0xde20b1c16302ca 0x1221d8c1c715ca))) (q (q (w 0x87443888f703d2 0x11a439f87791126 0x1fdc3e0888d03be 0x17b453b84d300da) (w 0x1bbc08581530f76 0x2132024c2810396 0x1c34234873f0686 0x72444681df02aa)) (q (w 0x29dc269806d0f82 0x1bbc0a987bb0bda 0x17bc4ad410b8396 0x42c33e41e99422) (w 0x12434f811b0217 0x22e2024c1b70312 0x21a408280fd0de2 0x21fc2f68a7700da))))) (q (q (q (q (w 0x29020dbc6ef01be 0x3a434f811b165e 0x124073886904c6 0x54c37781b70e4e) (w 0x1eec26987c10bda 0x2c9c356434394ee 0x1e2445a833f06fa 0x98c3bc821d0686)) (q (w 0x1fdc03681530bbe 0x1eec26987c114ee 0x17b4434848d0152 0x6dc393804901ce) (w 0x235c085421d8dde 0x21a410e80090162 0x12407386ef0bda 0xba024c1b70e4e))) (q (q (w 0xbe07487890aaa 0x21ac0c4828100de 0x21a2085c69f0dde 0x1bbc06f8a5f0836) (w 0x8761d884f881bf 0x172c50687c9060a 0x8cc2dd8847105a 0x23ac08f873f049e)) (q (w 0x1c9c037810b01ce 0x5943e0870d01be 0x1eec53b84d30fe2 0x1b40c481c702aa) (w 0x19f402486ef10d6 0x62403740df8bda 0x17b4269886b0f82 0x1c9c02486ef0f76)))) (q (q (q (w 0x1c9c2f6802f036e 0x37c08d869f036e 0x12641b88488805f 0xbc3cb40499292) (w 0x1be036872e805f 0x13da06fc7fd0e65 0x5940c28bcb06e2 0x1b640a989630262)) (q (w 0x134c411410b8122 0x8ac08581b78a6e 0x2440a9873b08f6 0x1b640b281bb15e6) (w 0x8ac0db410b8122 0x2440a9873b08f6 0x249c4058a78836f 0x6dc58984f10377))) (q (q (w 0x23640018041008a 0x59435c810b038e 0x24436c81531042 0x37c3a1410b852a) (w 0x19a42ab855d07f6 0x98412f87310e82 0x2440c98a651406 0x2cc49a40df8492)) (q (w 0x2ce04881990286 0x114278803d0375 0x20840c280b315aa 0x2d5c010857901be) (w 0x2f2c181810b10b6 0x1b640b2802f02a6 0x2b545e941858122 0x1cdc1308bad14c6))))))))) (q (q (q (q (q (q (q (q (w 0x2d5c2bc885b02ca 0x24436c81530216 0x2cc0208184836f 0x842bc80df036e) (w 0x594085885b16ae 0x54c5e58303005e 0x2232059c0910db2 0x24436c80b300c2)) (q (w 0x2c4c0ea8a63165a 0x1d7c4c181650386 0x24436c80b302a6 0x19426b872e81bf) (w 0x14dc41180c11086 0x1d7c23d822b01be 0x1b64059888d02a6 0x135c03740df8122))) (q (q (w 0x216c10c81d70e7a 0x22340e180df13be 0x1b640b287370166 0x244534406f8122) (w 0x1b640b280b380de 0x7f40eb40df8122 0xa42085cb570262 0x1bc0f681610302)) (q (w 0x37c0e3888d034e 0x4c604886d902ca 0xfec4938aff0d59 0x2a433489210e62) (w 0x8f43a08963008a 0x216c39b810b04be 0x4c40ed8a6303fa 0x37c0e3888d034e)))) (q (q (q (w 0x24436c806f02ca 0x298c0fe885b162a 0x71c0d3813103b6 0x1b640b280df111a) (w 0x1cf206fc09100de 0x1b640f0813189a6 0x37e06f80910e76 0x37c0b280b3038d)) (q (w 0xba059c0910db2 0x174c4e440df8ab2 0x109425e85f709ee 0xa8c21e885501d2) (w 0x6162ad802e82c3 0x77c5d28add14d5 0xbdc0d041a78122 0xfe187803e8343))) (q (q (w 0x8ec4ff84950a15 0x264452389870446 0x6de1f4849916d2 0xa1a0ddc4d30cf1) (w 0x16f42c48a2916f6 0x10dc43641d783e6 0x2b4385425f886a 0xfec3c542818cf6)) (q (w 0xf741ef83a30ce2 0xa043ff82028523 0x211c2c842038f2a 0xd0e263857a860b) (w 0x5340a381270581 0xba093c5770122 0x2f6c44043cf8aa6 0x41445c43fb8daa))))) (q (q (q (q (w 0x10d65ca87de8837 0x15ac27f84af083d 0x2d1c41b88610ad2 0xb6c15985cb0b9a) (w 0x71447c81cb1732 0x1e2c5ed87410536 0x1ef42ae855b005e 0x1f2c42382350466)) (q (w 0x2c9416d82b50b96 0x72447c81cb02aa 0x2f6c3a0829b038a 0x19ba15ac06d0e1e) (w 0xad40368437911a 0x3f41008298856b 0x10dc032806b0c0e 0x206c14c4437856a))) (q (q (w 0x12dc20f448d856a 0xe8c28285070ac6 0x11a43a0877b05b6 0x172c26987c307f6) (w 0x16dc42385f50c32 0x5540e582350b76 0x7945c586490432 0x1c3c24686070412)) (q (w 0xbc0a987bd086e 0x1f2c14c81ef0ab6 0xad42ae878b0aae 0x1ac5f1896c83cb) (w 0x15740f2800300d7 0x270c0de841a83cb 0x794011800301fa 0x10dc0de84351356)))) (q (q (q (w 0xad60f280fd1386 0xad44b682850391 0x23ea0f2c1e501fa 0x2a40f2428580da) (w 0x3f4142806d0232 0x1ae0358606856b 0x12241bc84f11579 0x794054887e87f7)) (q (w 0x157415a806b050a 0x6c44a1850a80d7 0x17c4430859c83cb 0x7cc125812e850b) (w 0x111c07d412f82e6 0x7f401740fb867e 0xad6290802e83fb 0x14b220dc511005d))) (q (q (w 0x13f4298443589fa 0x54e27e8152886f 0xeda223c50d005d 0xea401743b789fa) (w 0xed627e83b48753 0x157a1dcc4fd0771 0x13f4106446989fa 0x123628f802e841b)) (q (w 0x1122277c4fd1201 0x13f42eb444989fa 0x113e27e844e8a0b 0x2742286c88f005d) (w 0x13f449b451189fa 0x148627e89f28a3f 0xba204c4fd0811 0x13f450043ad875a)))))) (q (q (q (q (q (w 0x14b627e87aa8a57 0xba298c4fd16bd 0x13f41d245539676 0x156627e8b32874b) (w 0x20622adc4fd0b55 0x13f435c455f89fa 0x158e31c802e8ac3 0x242a2b4c719005d)) (q (w 0x13f4315457989fa 0x165e27e8aee8b23 0xba2cec4fd1639 0x13f445b457f8afe) (w 0x16ae27e8b448b3f 0xba2d8c4fd0ca5 0x8f4017426f84de 0x175e27e8b5c847b))) (q (q (w 0xba109c4fd0425 0x31401742b7856e 0xee01d802e818b 0xba00ec4fd0039) (w 0x13f43b74327864e 0x17b6583802e8bbf 0xba037c4fd00dd 0x13f41ba410b8216)) (q (w 0xbe0f2802e86eb 0x1e420f2c8030e49 0x1b43fc447988f2 0xe0e033838289fb) (w 0x145eb8023133d 0x1e622f7c0670192 0x2d2c5a0425d84ba 0x2e9217fc3b705fe)))) (q (q (q (w 0x77c1058b390f5a 0x180e0a386408bef 0xd741ac851f1375 0x82c27c84f5034e) (w 0x22043018123024a 0x2a5a1acc1df0bee 0x24424c8273031a 0x26da303c1df0416)) (q (w 0xabc309c7590ee2 0x6141ac86070aba 0x77c52f85f71102 0x192456d43598aae) (w 0x17de2f7806d10d2 0x246a303c3590b5d 0x6140a98607074a 0xd6448d460786b2))) (q (q (w 0x1b9c45585288c57 0x14c418789eb145a 0x54c092847b093e 0x21a40c285f70186) (w 0x155c303862b00da 0xd6604885ef06b2 0x127e35984db0c11 0x17bc0808529921a)) (q (w 0xd661ac853181fa 0x17bc48684db0d65 0x6d22fbc5ef0c12 0x181e29880c310d2) (w 0x21a4544802712f5 0x14c4061811900b6 0x9e0c2815313ae 0x226408d86510f25))))) (q (q (q (q (w 0x18b42e9882d05b2 0x94428a853b0c5e 0xd6439d805b0fc6 0x9c24984990f7e) (w 0x6142ab86071236 0x21a408c822b0aba 0x181e29885f70186 0x18ae48d84990369)) (q (w 0x1cbc5c785790a75 0x46c328875a8af3 0x174c41682d9128e 0x136c2bc862f0c5a) (w 0x124c31587e304a2 0x157408c805b10d2 0x30c28e8557030a 0x16e1ac85310456))) (q (q (w 0x21a448d80270369 0x16c298822b0186 0x1aa2013c5f70c0e 0x136c415405b9532) (w 0x30c38485310232 0x14741d581b48a3b 0x9c02d80c310d2 0x1aa013c5310bde)) (q (w 0x19b433d851502ee 0x1a0426d84d31066 0x213433c86730ce2 0x24542c2405b82a6) (w 0x1cf228ec6690e82 0x2184489896302ee 0x4c22c2c73b0b6e 0x23e45a082251632)))) (q (q (q (w 0x8cc0f782490532 0x29d428e8585046a 0x1cec39987430e6a 0x2ec054805b0e6e) (w 0x23ec2f789ab10fe 0xd642ab818502a6 0x72c2ae853109ce 0x64c0e4815514be)) (q (w 0x1c2a02dc02700c2 0x5a4430844b1226 0x1c0416d84390b9a 0x1bdc38486ff0e22) (w 0x61443f80bb00b6 0x17bc0c980611356 0x14c427383590aae 0x9c52f81cb0aba))) (q (q (w 0x1ad413187f280b7 0x1c441558687023a 0x21fc1ac86f70e12 0x1844d58a5f0aae) (w 0x8240c281530bde 0x14c4273805b0536 0x5a601381930012 0x19e458c84d30cf5)) (q (w 0x27f2155c84d1302 0x1d0c39a896301c2 0x211c2e582ab0e76 0x167c10c8169046a) (w 0xa6c14c820903de 0x7240e5815500b6 0x6142ab8a5f1356 0x21fc27380a90176))))))) (q (q (q (q (q (q (w 0x9c004819300c2 0x16e2f783590a62 0xa2a070c1310e75 0x3a421e82a7096a) (w 0x248402182ac8263 0x1cec3a1896313fa 0x136c397416980c2 0x18a427e89628413)) (q (w 0x21f20b4c73702d2 0x50430242ab81de 0x50643884590396 0xa84156c3cb08a1) (w 0x1a821acc1f31106 0x54c088893d0c22 0x246c4db83cf027a 0x35c04a89eb006e))) (q (q (w 0x46454a83ef07c6 0x9e417f43cb838a 0xab217fc3e70c22 0x15b41808229014a) (w 0x6dc27a881704f2 0x7dc17f83e515ca 0x83428881530416 0x63c48d89b7079e)) (q (w 0x1abc14d83cb13d6 0x172c0e282d9141a 0x16ec42381cb0b26 0x4644758233109a) (w 0x2a5412780d100b6 0x2a5456b815d02aa 0x2a5443e8134836f 0x2434022886a855b)))) (q (q (q (w 0x6dc17fc06d1242 0xab4054884d0396 0x3d20dbca9502aa 0x13b431987290a2a) (w 0x246c4db862b09e2 0x23121e5cad50916 0x283439486670a2a 0x1d6c48d89b70722)) (q (w 0x189416e81cb038a 0x55411988470b96 0xe721e5c0610796 0xbfc131833f0a42) (w 0x2484131c413027e 0x2a405d83cb061e 0x24001805b10fa 0x136c39143cb80c2))) (q (q (w 0x211c514844b8e2e 0xb640aa84b58b96 0x1040e989210392 0x16c1e580ef0086) (w 0x12d416e43cb80c2 0x112c0db8a80896b 0x2c4443e80bb0aaa 0x2402d84b50396)) (q (w 0x6de0aa83cb0456 0xc3c490826317a1 0x24001847b145a 0x211c5b2426380c2) (w 0xb7422583cb8b96 0x72c020887d0152 0x98c0db8ad50392 0x19ea0dbc06100b6))))) (q (q (q (q (w 0x24545b481bb8376 0x92411580bb07c6 0x4ac41289b2896b 0xaac020891b00ae) (w 0x94412784b50232 0x6dc2448a370492 0x19b202bc2d300c2 0xc54330826309ae)) (q (w 0x126433d80bb0186 0x93c48a866100ae 0xb4c05d80c3062a 0x6dc29440578196) (w 0xb4c061831500ae 0x89c1a1830080af 0x232a0dbc44d014a 0x24843f942278082))) (q (q (w 0x1bec23189fc84c7 0x98c0b784db038e 0x98e38480030292 0x98c1dc802507a5) (w 0x5942ef42638012 0x2b542f18a6a8687 0xf4e001809103be 0xed225ac4390f25)) (q (w 0x134445f843105f6 0x10400481ab0aaa 0x139c02b87088a23 0x2cf2273c15310fa) (w 0xf8c1f684ed15f6 0x2f2c2b081c70a56 0x240a981651042 0x14760d58195007a)))) (q (q (q (w 0x65402084e70369 0x8a2290c5570356 0x21f452080db01ba 0xd0c53c820d03ee) (w 0x6d40a984770a42 0x15d402080090006 0x6ac2ab81950ada 0x14863f7845a81b7)) (q (w 0x3a421d8381051a 0x49434d879308ce 0x1c240f98785023e 0x1c8c06d80b30e76) (w 0x1d840da81890aae 0x36c1a9846881b7 0x594501834281b7 0x26e04d81108687))) (q (q (w 0x13b4552802714f1 0x155c26681530916 0x36c0d581970332 0x220439d4027836a) (w 0x1f7429d824904a2 0x26c3b585650c76 0xfb43de84930a2a 0x59c09a839114d6)) (q (w 0x1c2401381b902ba 0x13343df83650686 0xa4c14a84d1117e 0x6640cb8557052e) (w 0x6ac25e878501b6 0x92459a4027836a 0x16f42c48a29050e 0x1ef406dc8d30c3e)))))) (q (q (q (q (q (w 0x77c56a839102aa 0xe060f987bf0312 0x1c241c084e70e75 0x1444218851d073e) (w 0x1c8c26884cd0082 0x15742aa8199032a 0x6d44f481ab004e 0x291c0dc8390804f)) (q (w 0x2304151844a8703 0xb4c26d86bc88cf 0x14a63f6848a89cf 0x26cc28a84e708cd) (w 0x7cc06d4467936e 0x136c4d989630df6 0x55423389b70896 0x14a424984ed15aa))) (q (q (w 0x10c428e839f0702 0x11a426884cd0a22 0x54c4f48189097a 0x6540208027036a) (w 0x136c38b40db8356 0xa3426d8a5488cf 0x7cc51485b70b82 0x884180822704c6)) (q (w 0x2dcc440849b0492 0x6d44f4818908ee 0x6ac0ca803d004e 0x15b42b985750aaa) (w 0x119c10480db098e 0x9c23b815503ee 0x6540da80b30012 0x13b424542098356)))) (q (q (q (w 0x294088449b95e6 0x2e3c52a835889cf 0xb4e16984db0df6 0x19b44eb88d5001d) (w 0x1d9c088809f036e 0x119c26d82d30df6 0xdc02080270412 0x36c2b985750aaa)) (q (w 0x126c0fb816502aa 0x6ac0ca847702a6 0x15f204fc009036a 0x12644a48991140a) (w 0x131c24d81b9013e 0x6540da815308ee 0x246c06d856d0356 0x6de5b9891a813f))) (q (q (w 0x82623382d312c5 0x8242a4893f10f9 0x15540138221044e 0x554244856d0ae6) (w 0x6dc004847703ee 0x54c0da88210916 0x1040d581950aea 0xb4e06d809f0926)) (q (w 0x824052816d1235 0x6dc169854b0452 0x8340aa81b903ee 0x124c41084890916) (w 0x15542ba856d013e 0x6ac23b819501b6 0x2401381b502a6 0x251c460409f86a6))))) (q (q (q (q (w 0x26cc4b185150d7a 0x9c25e89b709b6 0x124c14a83430702 0x13b455281370136) (w 0x65c294849d07da 0xd9426681b502a6 0xa4c2ab84d1117e 0x6ac04f8199052e)) (q (w 0x1a3c21e835a814b 0x136c3ac89b30a2a 0x2941748249136e 0xe041ae855d004e) (w 0x13b455281370136 0x65c294849d07da 0xd9426681b502a6 0xa4c2ab84d1117e))) (q (q (w 0x6ac04f8199052e 0x1cbc253868a804f 0x1b743b5409f8e76 0x74c4b480a5887a) (w 0x884113844b013e 0x29ec1f6821f09a2 0x6ac0cc8195079e 0x12f40c48027030a)) (q (w 0x1b945c3841e813f 0x18d4442841881b7 0x106c1cf80db106e 0x69c0528ad50906) (w 0x27c1e981df0036 0x205426684bd0896 0x89c10c88bf05f6 0x6641e784d10442)))) (q (q (q (w 0x65453d83ed043e 0x26dc01381850356 0x37c3ac8027079e 0x7f4557401b804e) (w 0x99408583ed1146 0x6140ca819908ee 0x27e0d583cf099a 0x9c0b6c0df0eb1)) (q (w 0xa8c4408962836f 0x1d6c21c856b0536 0x65425e844b136e 0x6ac1e78185099a) (w 0x18d40db80270036 0x1da4409872e8413 0x8862258b8309b6 0xa8c4b3841d0515))) (q (q (w 0x89e0e581df12c6 0xa560aa82b90465 0x89c25d42978082 0x12f414b8af30936) (w 0x13340ca81990312 0x26dc0c2844b0356 0x259a113c027079e 0x72c0ef8963096a)) (q (w 0x6ac2668195097a 0xf3c4db81850896 0xa5456a4297804e 0x18344088227052e) (w 0x65410488470b7e 0x6140d581990082 0x6dc013801b013e 0x258435e401b836a)))))))) (q (q (q (q (q (q (w 0x15ac41e80da836f 0xaec20d80a5073e 0xfb4241844b136e 0x13e410389ed15aa) (w 0xa6c1e981df03ce 0x204412881b71102 0x242668195097a 0x22fc1ae82fb0332)) (q (w 0x27c0c283cf0356 0x36e013801b0492 0x27c06d88ef0dfd 0x9c06f801b0492) (w 0x119415b401b9366 0x89c14b409f847a 0x172c42385bf0c1a 0x2d840e582490442))) (q (q (w 0xe0424c83911632 0xfb404f8811056a 0x22fc1ae81950632 0xf3c0d584cd0036) (w 0x6d4013818501be 0x6e01380df0eb2 0x11841bb806d032d 0x6ac45f838d06ae)) (q (w 0x20343c540278036 0x170c05185b9059e 0x7cc48282870ce2 0x1dfc39986ff0542) (w 0x116a051c71b0d26 0x1a8421d887901a6 0x1ea436687990e82 0x217c05540db8e52)))) (q (q (q (w 0x65e21d83f507a2 0x1c0407482a117f9 0x65c38e88350e6a 0x20342c380aa836f) (w 0x1a5434581f307ea 0x36c0db86890d0e 0x2e7c2d841b78746 0x92405582630bd6)) (q (w 0x2c641f783cd1412 0x139c05181b70882 0x5940fb800f041a 0xf3c1b381891242) (w 0x15b42b985750aaa 0xdc0208009098e 0xc0c1be8477013a 0x2dcc578803d06f6))) (q (q (w 0x118c56a815509d6 0x6540cc801b08c2 0x28e0d580270aae 0xa8421d85210515) (w 0x11e45f48be701d2 0xc1406b40ab88a6 0x19e4119840101af 0x6de3de87090f26)) (q (w 0x19dc3eb80d70465 0x2a40db84d90e0e 0xf1c05083e9122a 0x4441478095079a) (w 0x136440440a189ce 0x1c05080ab0f0a 0x55405188cf07aa 0x13ac2318b7315aa))))) (q (q (q (q (w 0x11841bd809d06fa 0xc0208037007a 0x131c0cc819515e2 0x155c2aa85750ae6) (w 0x6ac0c48477004e 0xd744da40278036 0x6c01384cf099a 0x26243c2401b8356)) (q (w 0x1e645d386a0804f 0x2862aa8026813b 0x2051c7d10af5 0x77c43740ab80b6) (w 0xb2206bc5770a32 0x21842b34195835a 0x10ec20c41ad8b9a 0x29fc00041b78eb2))) (q (q (w 0x7de289853a83cf 0xcc419683090af5 0x112426486cf058e 0x299c4ab4207829a) (w 0x13242bd85250a82 0x8861b381b48413 0x51c40f81d516e1 0x8242208221044f)) (q (w 0x13241e7822b02a6 0x8842204209858e 0x8842b789908443 0x29440da42218412) (w 0x8843e881b1089a 0x826264814f0412 0x278c4ea4207840e 0x8840a7844c8443)))) (q (q (q (w 0x2110c4c902a6 0x54c4b1823d80ae 0x1fa2131c3e91346 0x3d41be871d047e) (w 0x14e214ac713022a 0x20b41fa845d1396 0xa5e30b86250c3a 0x287414b811b0ce5)) (q (w 0x155c1158361052a 0x15ec1048513024e 0xf5426482c70442 0x1dfc1fa87e8852b) (w 0x1ccc12880f506fa 0x144c0938555052a 0x132416382210af6 0x3d4131801281eb))) (q (q (w 0xf1410381270456 0x15ec104814d086e 0x3d626482c70442 0x13d4093c495055d) (w 0x3d44d9800103aa 0x79c10484c90aaa 0xb0207ac3cf0412 0x5341158577117a)) (q (w 0x2f241f441e7828e 0x392103c9ef030e 0x81c1db8085030e 0x21605d89cf12aa) (w 0x61e317853f1365 0x174c0eb80f90db1 0xe3414d844b030e 0x102c2bd8bed06be)))))) (q (q (q (q (q (w 0x124c04283ef027a 0x53c3f084f709ea 0x9dc2ab85550992 0x15640f381470456) (w 0x299c05d83cf029a 0x2743c540858242 0x28a42de8186813b 0x112c3ad815507ea)) (q (w 0x12541578a791366 0x254c55284f50926 0x155c2aa84c903aa 0x21400983cf02a6) (w 0x1af2042c0010456 0x75427a84db024e 0x8ac04288cd0002 0x2160f385550992))) (q (q (w 0x114452a8b7d0d5d 0x125c22589630d1e 0x40ea895309ea 0x3d42aa84c909b6) (w 0x21448a83cf0aae 0x2df207cc1e70456 0x1c8c07486af0542 0x49e3c2869b0e76)) (q (w 0x8ac042891501f2 0x155c0f380f50aaa 0x63c5c54085879e 0x4f40d485ac81f3) (w 0x11040ea8a4b1412 0x93c33c84dd0002 0x51c39d81270f5e 0x79c07a8555029e)))) (q (q (q (w 0x54c04282270aae 0x3d611584c9079e 0x136c22085410145 0x8ac042814f0f1a) (w 0x132427a84f701ea 0x1dfa042ca670002 0x3a43c540a38d4a 0x12dc1de40f58d42)) (q (w 0x163c2f086210672 0x94412780970b16 0xc410a807b0742 0x1b9421286af0692) (w 0x186c2e5810f021a 0x170c2df85990bea 0x3a415082890b8a 0x1764117403183e6))) (q (q (w 0x64443e407b8462 0x2f42aa83071622 0x22a45c9806d10d6 0x131c1c684f6812f) (w 0x151c2d0897c817b 0x25e04b826904c2 0x25f2087c6fd0995 0xdf418c84f90656)) (q (w 0x1c1c04280ad021e 0x1dcc3c883cf012e 0x2f45048a050cee 0x11040da80010f3a) (w 0x23aa04bc7af09b6 0x4c499806d13b2 0x43e115879d015a 0x6d40878b65079d))))) (q (w 0x284a087c7210002 0x43c09ec7070656 0xb742e588470aae 0x76c4be81cb036a) (w 0x15dc39c809703aa 0x10f8002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(3,626472924403031012219519860928),(5,1026919682631073931),(6,12765664863547799822362),(7,14362820694),(9,14362787926),(10,1121523315976560841),(12,114363102060679),(13,1941675),(14,69823804974949733793914995),(18,14564114486),(19,16107913306),(20,1035928528602734689),(21,1121499123834839191),(22,1117019163707097185),(23,616566985868173859837609050226),(24,2515303544870494279907081137348637),(29,968387731620257906),(31,1040450275608494287),(36,75264524642109966758838415),(37,932347938948300939),(38,1080981568514555993),(40,111611974221965),(41,40047192331988312521137636160897663115),(42,113812004192395),(43,571996610391542078202509271095),(44,1085487920612253835),(45,14429937839),(46,113809789468817),(53,9150517408498885935224),(55,127005874872384),(56,693273021356469244245145993233),(58,72543260780689007853240461),(60,131955220938833),(61,93702598165047054264844328),(62,8486484172436829233322),(63,52174511276858908223245567086349860904),(64,2028471242300489109506482273075206),(66,139104395567159),(72,1581239),(73,12618090910408166268950),(75,9335174030110835998822),(76,136354878570616),(77,66497856869814173953056908),(78,104581233963596472277155899),(79,9187564036076602826866),(80,16980508762),(81,981870487116668955),(82,9298086840443148673115),(85,1761467),(89,15503646784),(90,37783396492985339442855992),(94,1139543210769096880),(95,129361814882671981649944602),(98,8523364149785433104498),(102,106394770266968805148909648),(105,7159938205905548295122350609023005),(106,27808651550416138681237526),(107,75264524642109966624759990),(109,614076294787781541488979755088),(111,1794162),(112,16107700288),(117,27808651491857247890653213),(122,9150566931048664883227),(124,932341891634405515),(125,68916852337807882366197899),(131,8892118864732729049230),(132,1035945575932190859),(133,72846304054465343981478002),(135,76473745654667963535917081),(137,37783396443450693088903193),(138,9150449853955188408377),(147,539799892430658722247259652151),(151,52174531574135881825911143057186021425),(152,940939013525403961419945697309),(153,194620672491619),(154,91819019944070),(155,94018043199622),(156,1121499123901980838),(157,124804368777350),(158,5132066196709703803035508921909302),(159,113813212414094),(160,3549773284930045095105665733976090),(161,95117554827398),(162,99515601338502),(169,1859699),(171,1751957982092255238),(172,9150666030035837517881),(173,1085463728806281351),(175,1121499123834757255),(176,596749967690269139898234003485),(177,824254950284402785),(180,76170849999863177035505728),(181,8523413684433464967302),(182,13825359962),(183,1035927981128999046),(186,277330306866150144393750085666),(187,9187564043226314367183),(189,15503646887),(191,616566985941803188153041789019),(194,1532018),(195,15939103885649318182968),(197,76473561164708135369670813),(202,9298023808194401697969),(203,36574249231378683204780061),(204,102266125508746),(206,3166841946426044148030950735741819418986127386),(207,12618117929805699014681),(208,8892357582454437519499),(210,8892357580805170086086),(211,76171477306277264442646680),(214,1445724207648178236),(216,1121528813870252205),(217,16643981425),(218,1884366),(219,981897978934206557),(221,16107372568),(224,11806479223652350386231),(232,864770300876505137),(233,1135009371148263485),(236,824254950418817166),(241,9150548929847785488473),(242,8855301948774091194429),(243,1139543209829310519),(244,309514329630111447007919210522),(245,1044962121035858055),(248,11585118260682304167978),(250,4464634536726975152184),(251,1693488158186733624),(252,132506520658095),(253,968375087236817043),(254,100617462112370),(257,4868318101745410188774193951866967),(258,12802558334100885135386),(261,16175112368),(262,837769598262722675),(264,297140974714950986839901093940),(265,981904029939548275),(267,1121496924475826326),(269,4612172457769041354800),(270,72845455409661261185933454),(278,37783101309056311880015901),(283,1117024663345430617),(284,127005875388566),(286,69823804979423092287217719),(287,1117010367815032890),(288,986402130733948992),(289,8523229028602338467990),(298,1441187618846318617),(299,1040455772629491847),(300,932347389729431687),(302,1117012562409136157),(303,117269494288334069109948482),(306,1085468127255666827),(307,111834013960417611940257874),(310,68915745429563624255717533),(311,1121523863517569138),(313,75264044855604722401665196),(316,1116998273120780440),(317,2990435),(318,1116994424628682904),(320,8855256894083166822423),(321,1116994970222682139),(322,126035128862779262621941786),(327,68915634731086982579347628),(328,846825948315481241548315213846),(334,819754099772031030),(338,127007553347719),(340,1040432681274695833),(341,96217804750987),(342,7932888173449453944978),(343,74961997980743887515672714),(344,977394930338185369),(346,136905640812658),(347,9187496482082192269426),(351,9150634513084380995665),(357,1135012671898730652),(358,11409670183),(367,932356186829086859),(368,213862125977699),(369,127005338452103),(377,2434136767347830231678982132613144),(383,69823399115038421580660870),(387,981898531509198990),(389,8892375604000712237256),(394,1040455773166362759),(395,72846304045474638944657577),(396,1121528812326477993),(399,37783396492986988307603485),(403,9187564043225575850098),(405,9187564044324550647983),(409,127005405601927),(412,12175328513094859710474),(416,12618009843414642122777),(419,569518312424582741827056156806),(423,819741454247182390),(426,1035927981263011974),(432,36574286205931623916429337),(433,12550144090),(437,932353987067363466),(441,1044962122311000233),(442,127006881923187),(447,851283145722814606),(448,76171514199764864320528555),(449,8043748796172604924039),(455,1026937277300465809),(456,9298280541963484004523),(457,8412670174545636294795),(459,16107651130),(460,837766299459616934),(462,1080978823225868465),(466,74962256293718162583183475),(468,118211795902578),(469,8523238035801190350995),(470,132505044328562),(472,70427603770432002836521102),(474,963886882650996851),(476,981902380672106611),(477,8523382168583599734931),(479,4612122915974116999197),(484,819721659748982841),(485,11843327641718031310870),(487,2072690),(488,1585333595798208599),(489,76171219002299194923122827),(502,130304208887976),(509,614088083290492036487918715022),(513,9187564032779745624237),(516,9187460451637516640371),(521,114363102445743),(523,16107618358),(525,1099002567986659442),(528,29319845736436971480891418),(538,1135043461982617715),(543,1040449725315375251),(544,1139547611097399374),(546,1035945575462789271),(547,15235440754),(549,13825949754),(550,1139536064882999453),(551,8043753311868605218931),(552,7600923335263932358715),(553,15436611648),(555,119861331779735),(559,98967590600783),(560,114363102224523),(562,1884387),(564,138553096355955),(566,69521278372141446366052486),(572,1884256),(574,103670001262959567227592760),(575,120410416005259),(576,981898531509231754),(582,136905641074802),(583,1044962121573064870),(586,132502896615563),(589,72846525428928117323718822),(591,113259496685702),(594,1121528812863619241),(596,1117020816129196200),(597,1117024664621220008),(601,510089631321007615842825207836),(610,13429734148749316948012),(625,4612194978517769224241),(626,4464621025927824416824),(631,1103499570611110003),(637,1121528813870252225),(638,8523422700980246274198),(642,9298280537014675341427),(644,9298280541962477576307),(645,75264524642111064458494120),(646,9187564043225643262066),(647,1085470326278955150),(651,13872496542212319518776),(652,1121528813870227632),(653,7490215859675513274510),(655,1135044009322422387),(657,120410416349248),(660,623994626140793145928648589483),(661,6863013045421294633075),(662,76171477031524700146016371),(663,34760233285634986286137366),(665,932341340536184971),(666,309521583664748076134960439321),(673,13960339658),(674,113812004331655),(681,968374537346556018),(685,6863017558368448749683),(687,7785363769252576936051),(688,8523413677836462268531),(689,8338887703498350567538),(692,118761685409906),(696,1121528813870080169),(699,139104932995265),(700,62478827583191692497053982257784356942),(702,8560329705974331482318),(703,1121515067424546930),(704,120410483581067),(705,15089887040847405711394),(707,2810167),(708,3547451),(710,4612122915974116933661),(712,1121528811319795827),(713,3514649),(714,3547417),(715,76171514199764863649734771),(716,3514653),(717,3547421),(718,6863013051470286495859),(721,15436283928),(722,12618117935304398225478),(723,1116992773347090489),(724,3186983),(725,1135041810433212531),(727,1966310),(729,111612175499403),(730,2892087),(732,3449143),(734,3547447),(735,3383611),(736,3416379),(739,14020088512500852293692),(740,80273610948675),(745,3547457),(746,7084337940011500634262),(747,9298280537012527595635),(749,1035908187906162790),(750,123314123386405015691821122),(752,3187019),(753,1049465169229701254),(755,34760196396652087829258262),(756,3514711),(758,100616455217266),(760,3416411),(761,113811265994887),(762,3514715),(764,1080944184179867760),(768,1589839395187032124),(769,1135039609665093801),(772,80273610948714),(773,9150404801458388541468),(775,126458401448087),(777,76171218948263147428339887),(778,657604169670852686),(779,3383667),(780,3416435),(785,64685206127272410331078795),(787,13893034119),(788,968379483135492160),(792,37783396443450692887576605),(793,37783174906860530037088278),(795,127008761258150),(798,11806781000567619321912),(801,106394622638973023098249308),(802,64683139704580399499280409),(803,136355548954731),(804,8486434621845811880075),(805,9150404794861318774800),(806,5050926654774266365506549070626955),(807,10469908508),(814,9298239962829606625341),(815,5111783787106052069563916271141039),(816,684627416971264024),(817,1860019635412680746),(823,16644882552),(833,1441265691621072952),(834,136904768463029),(840,124528251687765581851271193),(851,1135039612819472587),(852,819735405792378934),(854,113813011087535),(855,1441187618846343197),(858,1080969475833340048),(859,963869287847886934),(861,80273610948704),(862,9150512907648506642489),(865,1035941726299537547),(867,4464634531228745654297),(869,8486488679886492393677),(873,1135006073687965820),(875,111611974123661),(879,1589839392301080632),(880,5030609578316005951349353750839435),(883,69823399137573463825432678),(884,126453636219014),(885,11585253399457786454071),(886,1589821252104241226),(889,941357887116247192),(894,34760196392146288641253398),(939,12765583798203610259485),(940,14631419994),(941,1687648),(942,927840490828922958),(945,104577839258251313914986555),(950,188022327369750),(952,8892199941072168656987),(958,4422040697331161645130067583959062),(984,16108011726),(987,16913318012),(998,8855369493971603038257),(999,8892371099300633370793),(1000,125359158403281),(1001,113813011112078),(1002,16108011694),(1003,1117019161626460249),(1004,9150404798711757217846),(1005,1117024659184681049),(1006,3449209),(1007,1116995522328051832),(1009,136351187067000),(1010,1085494518957400233),(1011,9187564043225576104141),(1012,4464634536726706651192),(1013,576930535424586147048366473271),(1015,2892091),(1016,1040445325188653191),(1018,11437526291493953937430),(1020,8523422700980246069390),(1021,8412692695292820635790),(1022,309521584070549424160954171448),(1023,8855419025868775497821),(1024,113808983547975),(1026,1585329197751664657),(1027,16108011627),(1029,118209782169742),(1030,11437526296992653131814),(1031,1135039612819472588),(1032,13825916982),(1038,2629947),(1039,1121528814205984944),(1040,1044962122311065775),(1043,37783396492990289057349692),(1044,1121522214183026840),(1045,100065155334198),(1046,3514721),(1047,2892097),(1048,176478126571600),(1051,3383643),(1055,29319845686888028321480733),(1056,1134987379708313724),(1058,8486466158589753508040),(1059,3383607),(1060,986399931039309878),(1062,2398324453952576495638),(1063,37782510941183410327478320),(1064,3449175),(1065,3383639),(1067,75264524642109967430238414),(1068,12654984380961251581974),(1069,1040432131183337622),(1070,1117010367546597430),(1071,2892119),(1072,3416445),(1073,1121530462063755417),(1075,1116998272918749241),(1076,113811198787734),(1077,113811266068650),(1078,14315123807345938333762),(1080,3579082729848245289008),(1081,9335174030110903435433),(1082,864771402401169472),(1083,824241204979908742),(1084,3579078226249758760989),(1085,1080966725309087856),(1086,96217603424395),(1087,102816082477195),(1088,1085473625686343855),(1092,284752808613717738307371589654),(1093,1044962120432017583),(1094,1040432130981970062),(1096,1134992872366907451),(1100,1134992875118403645),(1103,284752808613717738307371589657),(1104,1966183),(1109,8855414550312466382990),(1110,1966254),(1112,138553096110173),(1113,131955691233424),(1116,981898531508961418),(1117,4612208486566060326968),(1118,9150454357005060964520),(1120,37783396497499936803749944),(1123,3088755),(1124,136345884762167),(1126,1116998267818156087),(1127,8486466158039661658246),(1129,13651153631026661179442),(1130,4464580488031405129753),(1132,837765749099577482),(1133,80273879416966),(1134,1116976274834137143),(1136,63475689917244338323857497),(1137,76171218835662161023672476),(1138,1441220608355999797),(1139,6863008486290155315225),(1140,1085492868750647503),(1141,10335928343),(1144,11474739553359677030448),(1145,1589837195895308344),(1146,96216797241383),(1147,29319808829428677921341469),(1148,103915594293390),(1149,96218677321870),(1150,837765749099683982),(1151,11585073225236054728730),(1153,932345739924947091),(1154,3579060207452397428761),(1156,13651153631026661310546),(1158,932341339932147846),(1159,1040455769877454919),(1160,1396207697464320022),(1161,14020088508102268911676),(1162,1116998272919207993),(1163,113810661916807),(1164,16106995791),(1165,1966286),(1166,8892267494516890919078),(1167,118761685377159),(1168,1040449725315760270),(1169,7084252354570109820987),(1170,118211594215559),(1171,114363102478511),(1172,1085485721589465289),(1175,571996609764109550677930729494),(1177,1026938926433427591),(1182,571996609764109550677863374870),(1184,136905573990569),(1187,9298086840439994327101),(1188,1121528813870252208),(1189,188572754444368),(1190,3579064714900986707990),(1191,132502963167313),(1199,3579082731499056414794),(1201,13825998912),(1205,1121528813870096557),(1208,1562782060006227994),(1212,8855301915236033339451),(1214,1035926881885814886),(1216,11807033199947460124720),(1221,1121523315976364201),(1222,8560329705974331457736),(1223,74962256293718159898493070),(1224,1121530463808970968),(1227,941365585442832528),(1229,1121530461929537689),(1230,1085463729074946190),(1232,120406792102030),(1233,1040450275608510671),(1234,1585335794821455960),(1237,8486322025257252274310),(1238,127000640020519),(1239,981886983818403975),(1240,15436529718),(1241,16644685944),(1243,16913121404),(1244,968356942811578464),(1247,13892796566),(1248,12618009843415447429145),(1249,792729753094414482),(1250,98416425255046),(1251,75264524642109967228846280),(1254,127008760471591),(1255,118761685926041),(1259,1085494518957662409),(1260,69520097636387947350704262),(1261,986402131136602267),(1263,1040432681274695830),(1267,8080619775119255486618),(1269,788210208669253766),(1274,64987400589598832329089163),(1277,4612172460518827057181),(1278,7933036814229268979851),(1282,1121521666105204940),(1283,11812552846),(1284,1121521666105114777),(1286,1441220604597854264),(1287,1040455773166624934),(1288,1441220604597854256),(1289,1139547610493149365),(1292,69823804979453883109982342),(1296,576949579437753854169768378502),(1297,616566985867709923647262564411),(1299,8855432564711244300430),(1300,11437499272096421175334),(1302,125908511481958),(1303,1085473625619234989),(1305,1695887),(1306,75264524628593670587252920),(1307,1044962122311327951),(1308,13960339654),(1312,963870386017198219),(1313,10201194520),(1314,1135039611141693582),(1315,1121528813870399654),(1316,72846267097939447437975686),(1317,8486322025807343861928),(1318,1035947225669755014),(1319,842269348727054478),(1321,1585335794821431325),(1322,8043708243427744768027),(1325,34760196392146838867107869),(1326,8412526042313250930856),(1327,102816149790859),(1328,842269349062525062),(1329,864790096045736000),(1331,16174686381),(1333,1135039612819210412),(1335,8523238031402606968974),(1336,102814606057614),(1337,1085463729074913426),(1340,8523413693231168536710),(1342,995415378779332754),(1344,13825671192),(1346,9150287705671201398812),(1347,9150566928848098377817),(1351,981886983817895994),(1352,5645383805973278761017),(1357,8523382168583667310797),(1359,56826413423925238221193367),(1361,127008962691278),(1364,1026919682631098536),(1366,117112015798416),(1368,9335174027362191507637),(1369,1121523315976298665),(1372,9150548930945954291766),(1373,118761685573767),(1378,136349643120727),(1380,120407731691654),(1381,136353804386393),(1382,9187564043223428407462),(1383,117657945587801),(1386,96768768655499),(1388,128104850071694),(1392,1135044011469701289),(1393,136904567341208),(1394,128106460790951),(1395,119311374590104),(1398,15436726368),(1403,75264192533143952200892568),(1404,16174817457),(1405,1121515066753458342),(1410,29319808793399880902377501),(1412,569518312424582741825109966982),(1414,8486466158038588162219),(1416,96768768565387),(1418,100616790794378),(1419,69520872489715433678684294),(1420,1121530463808970936),(1421,824254949210833034),(1424,8412526041763293757582),(1425,8412584591307564245134),(1426,1116991675178483832),(1438,74962256293718160435437736),(1440,1026919682631073959),(1445,7859263338288086687922),(1447,68915671629080378624761991),(1451,1040432681274720431),(1453,1040450275608486038),(1457,1040449723772100783),(1458,11437499272096421175318),(1459,1121521114201645228),(1460,1121528813870317752),(1461,98967590600810),(1463,8486466158039661633670),(1466,12765709902292852555850),(1468,69519950035413761118060678),(1470,11843327642267988451354),(1471,6862981525173181931655),(1472,16711983320),(1474,132502896590993),(1478,8523413693231168536719),(1480,7637789812264853913735),(1484,74960116241692341310070841),(1485,623994626140689552692328407207),(1486,1080962878159519856),(1490,1135039612819316912),(1491,12765583798204147130397),(1492,1135026959979126877),(1494,1026919682966642856),(1495,869262905857409130),(1497,9150512885652569923662),(1499,1860035030454681622),(1500,9298275991627162722397),(1502,9298239962829606887517),(1509,1040455772025577647),(1510,8855401009271242760281),(1511,8855328947281171587153),(1516,8117553800061904306330),(1518,188030850195478),(1519,8486484144393913065499),(1520,8523377660583778271367),(1522,15827824379233628250182),(1523,15436562490),(1524,15436316700),(1525,15436824666),(1527,13892976810),(1529,11409866894),(1530,13892706443),(1531,16174686353),(1533,7084369463005371957271),(1534,34758831188952601950732314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25f40da824f0279 0x1ce404b81d503b6 0x43c00085af0aee 0xb140c5410f8b5e) (w 0x1c843c188f70d32 0x23a43c884c70d96 0x1044504840d0aae 0x149c0878677081e)) (q (w 0x72c0ed81d512fa 0x110439c83ef012e 0x16bc0da879d0aee 0x25e3d7800109b6) (w 0x2c82087c0c31371 0x2f34101413d95b2 0x64628a86c68317 0x1a720ebc1530af9))) (q (q (w 0x26ca103c72510f2 0x2e9a104c75b07ea 0x1a7438581e5040a 0x252403c42158e4a) (w 0x88c285422186fa 0x76c0ea8b691322 0x89e22f875c8447 0x127a131c91b03b6)) (q (w 0x94416c427781fa 0x4145f087de852b 0x17ac2e98980820b 0xe8c53083df14e2) (w 0x12043c583030626 0x41608281190152 0x19a43a183a30321 0x17ac2e982950e66)))) (q (q (q (w 0x64624083030522 0xa5e56784d30099 0xb6c2e5885307ba 0x2264269865c8573) (w 0x22c43be42bb8572 0x249c19a82bb0482 0x72c0f6811d00ee 0x1d042ae81048577)) (q (w 0x46405482bb0932 0x60c18180fd14e2 0x122c24889eb0396 0x1b402581c9038e) (w 0xa42082c15304ae 0x8cc2dd85e90aba 0x46453880a9122a 0x1c3c03587df14c2))) (q (q (w 0x93c0dd406b80da 0xf742f585bd0466 0xe4457b83ef004a 0x60e0ae81550372) (w 0xa6434288291681 0x60c1c880e08377 0x2a44e281bb0372 0x2407e8a710232)) (q (w 0x5740a9825700da 0x153a0c1c4850606 0x40452082b101ba 0x1ac0c1890d10fe) (w 0x54c12b8303090a 0x1ad2035c10502aa 0x104c52f84f100ee 0x122423a813d06d6))))) (q (q (q (q (w 0x1ae036815300d6 0x12c58a83ab14c1 0x1b40b28545111a 0x8a417d8434820b) (w 0x249c2ae8293068a 0x122c2788475027a 0x54c03681c7131e 0x16f41198416827b)) (q (w 0x13d418182910bd6 0x157400d8481055e 0x4f40aa81b90307 0x14dc538891504f2) (w 0x2400289c50152 0x1b407e81190106 0x1c4455c87fc827b 0xa6c18181910dfe))) (q (q (w 0x71414c855d07f6 0x27140a9813d11f6 0x29c408c89150152 0x1b4002800901fa) (w 0x414009806b0a6e 0x6460a98256827b 0xcf41b68485101d 0x54c0f6805307f6)) (q (w 0x23ec52081210236 0x12c52f887f0202 0x4f40c8890d14c2 0x4c036806b0a6e) (w 0x48c520404b820a 0x2b8c139406b90fe 0xba40aa82490306 0x1ac009806d038e)))) (q (q (q (w 0x134c2f38792827b 0x77c14b8203004e 0x29c40098293027a 0x22c407e81190152) (w 0x644486811f0aba 0x1b4025810500d6 0x7141728298827b 0x3f408c89c5027a)) (q (w 0x12c0358191121a 0x246c025c06d020a 0x1ac2ae861280d7 0x29e2035c5570096) (w 0x19c2ab804b02a6 0x1454249853a820b 0xa640ff8134827b 0x6fc030806704ee))) (q (q (w 0x89458c891a8307 0x2944db4191843e 0x14ec19b83c8814b 0x20dc3ee841f0af2) (w 0x2942e386350c76 0x2e9428a83a30926 0x258c48d89b70eb2 0x15740c887e30536)) (q (w 0x2a8c5a0818304da 0x5740b281bd0026 0x1ac2ab804b020a 0x24545388144820b) (w 0x6462ae87588307 0x173443085c7014a 0x258c4d989b705b6 0xa6c159837f0396)))))) (q (q (q (q (q (w 0x191433a40a58096 0x298c2968b251642 0x57413181c68377 0xb4408d81bb037b) (w 0x296025829b014a 0x12c113804b0379 0x6461d181908377 0xc940ba41bd8a02)) (q (w 0x189416b85790a7a 0x6f430f86170ba6 0x137c4b184c3095a 0x26cc4db85151236) (w 0x87e26d86bd0d62 0x174c16b81cb14d5 0x159c460863f0926 0x136c35e821f044b))) (q (q (w 0x26dc28a89631236 0x8944d9421f9366 0x14f2112c9b71236 0x9b64d985150412) (w 0x68c099827b0989 0x174c30b82d7037a 0xd44136862f0c4a 0x26cc28a891b09be)) (q (w 0x68c1fc81748267 0x1f7416b853d0a76 0x171c31f863b0ba6 0x1b0446682250266) (w 0x137c28a821f0e12 0x26cc48d89b712c6 0x12c0dd820f08f6 0x8cc38741338026)))) (q (q (q (w 0x6ee3ee85b90a76 0x6ec2ff80cd0eb5 0x124c25584f706fa 0x144c21a82f7131a) (w 0xa6411481b90036 0x7fc2ae808304f2 0x9dc054813514e2 0x54c0098a6f0306)) (q (w 0x3360b381550292 0x1d643ad82090bcd 0x1574054811b1162 0x4c066887f1482) (w 0xf7c487853a819b 0x172c2e788530fba 0x2a4448a414985ba 0x54c0c881488307))) (q (q (w 0x226426d89468293 0x60c05481488323 0x14540c880f10232 0x72c4d989b712c6) (w 0x3340e481c70326 0xc5c11340cd8026 0x54c09980cd1236 0x1ac082804b014a)) (q (w 0x215c284406b8aae 0x54c48d80a5938e 0x1ae2ab804b00d6 0x12c03581530039) (w 0x1d0a035c0010aae 0x2522066c1d31246 0x13ec48d410583be 0x7e43d241199366))))) (q (q (q (q (w 0xa5441783d08267 0x60e26c87a08293 0x6463d284d30f41 0x98c3ce8a370095) (w 0x53c0a884750306 0x25f2025c20b08e6 0x20c9c8210306 0x28b2025c1850096)) (q (w 0xfbc5c081e30306 0x28442e8882d08ba 0xdf40e581e10736 0xbf417c84f30416) (w 0x1e3c531847708ea 0x5440a7814b0da6 0x12e000804b0e3e 0x11cc0a881930001))) (q (q (w 0x60e23a814f0296 0x1e0408d8b050d2d 0xc0c48285550cea 0x1e7451684890d6e) (w 0x7841cd87a109b2 0xbe4239871f0002 0x5440a58a6305fa 0x13cc1be878f029e)) (q (w 0x82c0e5847708ea 0x52e0c187050096 0x12e0a585570095 0x52e12883f509c9) (w 0x2025c04b0321 0x12c3d084d30266 0x6142ae83b88097 0x53e376845a8267)))) (q (q (q (w 0x12c0d083930349 0x154427885f282a3 0x3340e987128307 0x64618381c8819b) (w 0x64e02588e90031 0x22c0d0c90d0001 0x6ee1da80de834b 0x32c0458133001d)) (q (w 0x3e40b28b0c837b 0x74e036886b038e 0x188a0f0c1bb0765 0x78417b82fb073a) (w 0x1b44f5813303a6 0x78e06580c70116 0x1cf4389822d0e85 0x7e634587350e76))) (q (q (w 0x7fe22e885f07b1 0x1b5a0f1c1e30001 0x692028c051023a 0xee415b420b818e) (w 0x222c19f8465005a 0x2644565420f86f6 0x83c181831b03fe 0xf14311837d09e2)) (q (w 0x2c840f082f70782 0x4132849503a6 0x31c05c839f0152 0x4cc03181e3037a) (w 0x12c04580cb0416 0x40e581d283ff 0x96c2f585d305ba 0x2644562879907b2))))))) (q (q (q (q (q (q (w 0x233c47483c1078a 0x6f41cf80a906ee 0x1cd41b3861503c6 0x4cc05c86730122) (w 0x32c06381ff0d76 0x1b8a0e9c04b0116 0xcfc1d982f70c46 0x7fc35d80cb06da)) (q (w 0xc0c0e980c70116 0x82e510800083a7 0x2832107c9910a92 0xf6c12d85eb0ba6) (w 0x1e6c1078ac50f32 0xf041e283b9079e 0xdec474833f008a 0x4cc38e81d306f2))) (q (q (w 0x185439a86730d76 0x32c0de81e303fe 0xd9c04880b9018e 0x12c045839f0152) (w 0x6f62148a7c8267 0x10ac1d982fb0689 0x4cc04583d51482 0x11e402b816a83a7)) (q (w 0x1e540a883a902a6 0xf94087879309a6 0x1cd40e980130192 0x252a02bc1330e02) (w 0x641ed810f86fa 0x4c0678acb02d7 0x4cc045839f0152 0x10ec0888a8483a7)))) (q (q (q (w 0x117422d829b150e 0x78e2e585fb05b2 0x78c42382cd0465 0xd140218039008a) (w 0xdbc1e383c3074e 0x12c1be88e9071a 0x74c1f280a91472 0x10e19580008073)) (q (w 0x28d42a4894104ea 0x28e4474838d078a 0xe409983e107ca 0x44201cc04b00ae) (w 0x2aa402881070566 0x2e440e48a7302b6 0xf1c1a2842d0002 0x1a40108193027e))) (q (q (w 0x33c52081bd003e 0x12c099808b0072 0x1f6422087108073 0x20b420f845d0872) (w 0x174434140518bea 0xde437f837d00a2 0x1aa4031833f008a 0xd9c06483e107ca)) (q (w 0xcd4099808b073e 0x33c1fb816a80a3 0xe433280510026 0x4cc045839f0152) (w 0xf140c1403980ae 0x7c0c980190782 0x146099808b019e 0x1934354824f0cc1))))) (q (q (q (q (w 0x3241f083e50a9a 0xe4124891500a2 0x245201cc1330116 0x1460258249146a) (w 0x114a0adc99108a5 0x56c3a08401125e 0xf141d4815300a2 0xf94314813f02a2)) (q (w 0x21d402b80a907c2 0x1bdc334808b06ce 0x62028c1330072 0x33c1fb89c1021e) (w 0x19a437b80510026 0x4cc045839f0072 0x3240d2401980ae 0x32409983548073))) (q (q (w 0xbfa028c03900c6 0x28dc50c832f073a 0x15c0a9844680af 0x4cc0458051007e) (w 0xcf402283e10192 0xd1200cc0190072 0x4cc00c8a410856 0xbec19d83b28073)) (q (w 0x22c00c803900a3 0x7c08380008033 0x22c09980cf00d2 0x7c4598378803f) (w 0x4cc067802100d2 0x47c09281bb0116 0x22c5208051068a 0x1ca200cc0190266)))) (q (q (q (w 0x15c2d7401f813a 0x45c09f837911d2 0xf9406481330116 0xf9422784470096) (w 0xe600c842b07c2 0x28dc370849900ad 0x324099808b007e 0x1141aa806307c2)) (q (w 0xea41a2815300c6 0x4cc215803905f6 0xd5200cc0190192 0xe61a2804500c6) (w 0x2b9406a880f004d 0x111c1fd830306da 0xe7c1e7854d1162 0x18c47d81c9066a))) (q (q (w 0xf141a2804510d6 0x46c06e80390002 0x4cc00980b70152 0x1441d983b908ae) (w 0xe604580190176 0x2dc01c833f0341 0x2e6200cc08b0032 0xb645a584950f9e)) (q (w 0x904459854d0ba6 0x3742f580cd0596 0xf7c08d81230242 0x249c18180cf13d6) (w 0x4036837b04ae 0x4c1da84ef0782 0x155400c839f0152 0x157406f820d02a6)))))) (q (q (q (q (q (w 0x286201cc08b0266 0xe406483e50d5a 0x37c0a980190266 0x1f4c1f284448073) (w 0x4a01fc06d06f6 0x2a418183e507be 0xfc0004051873e 0x201cc0190072)) (q (w 0xf3c5d4403f8d5a 0x116a02bc79308b6 0x1f1401387950872 0x22c2034c3cf1322) (w 0x1c740518423079e 0xfd44a6409d8efe 0x46c0c2801f013a 0xdf402b84d300d2))) (q (q (w 0xe7c0548001124e 0x4c18184570032 0xc6c1e283b9019e 0x22c01c83b305ee) (w 0x17942f8802107ca 0x4cc02888530bf6 0x1fea00cc019007e 0x7e02583e3080e)) (q (w 0xc0201cc4650835 0x12c00540518096 0x15e0258a048017 0x2822034c04b0fa1) (w 0x12c499408b8096 0x356025844c813b 0x23a2087c04b0ff1 0x12c52e41178096)))) (q (q (q (w 0x5460258b228267 0x2aa20adc04b169d 0x12c590416b8096 0x64e0258bac8307) (w 0xa3a0d2c04b071d 0x12c5a041bb8096 0x1e0258006837b 0x142a0e9c04b0615)) (q (w 0x12c08541e38096 0xbe025802e8217 0x13f207dc04b01f5 0x12c11141ff8096) (w 0x83605687f48097 0x1d6c3c8839110d5 0x1e4c0f3827d09b2 0x79e00080910e02))) (q (q (w 0x2c4443e89f5019d 0x71c0cc8b7f0012 0x1d6c067c06d10d6 0x4048812303ce) (w 0x21ac3ad41e795f2 0x87e57c8001041f 0x15dc570839102dd 0x37c05142238122)) (q (w 0x1704143828b03e6 0x88c46482330b6e 0x2b5401e88eb02aa 0x6240cc80031622) (w 0x47c0488701043e 0xba414d871d0002 0x83a01ecaf903ce 0x79c174803d0352))))) (q (q (q (q (w 0x1e5201ecaf90002 0x83e3c981e789a6 0x1e4c2ab803d03cd 0xf43b8836283cf) (w 0x79e0f3879b041e 0x4e210fc1df0b5d 0x4e60a6826102b6 0x56e17782f11211)) (q (w 0x1d2c1fa894b07ad 0x874111837d0ea6 0xbac036886b038e 0x89611581df05de) (w 0x89e4d1801916b5 0x8b60ff80c305fd 0x1d1a120c4930c61 0x77c3f88225045a))) (q (q (w 0x96e26d8744844b 0x89a112c001044a 0x9ce3f3826d80ae 0xf54036850f00d5) (w 0x14fa13bc18504b6 0x1d4c128815b118e 0x28dc0bb83ef0926 0x1d5413b8747044e)) (q (w 0x96c112872d0aae 0x56e000818502a6 0x46c47f82a10d19 0x2b4335886901ce) (w 0x16242f4876d0152 0x7cc283861f0c3a 0xba13bc2ef05e2 0x10841f7875306fa)))) (q (q (q (w 0x1d2443c843b07ea 0x574564868d0e96 0x39c47e811b02ce 0x2a405688690cd6) (w 0x1c5413b82ef05da 0x403682250e5a 0x1d2213bc25b02b6 0x23f421381671592)) (q (w 0x9e617782ed01ce 0x46c12886af0d19 0xac406e8b690ea6 0x21a438a82250e5a) (w 0x244206ec25b0002 0x290433588d9049e 0x17c413c886901ba 0x17ac2f285d30b7a))) (q (q (w 0x8ac03682770eda 0x56c00082250e5a 0x213206ec3d504b6 0x123c335815b82aa) (w 0x72c27880a90176 0x27411681ff0826 0x406e8747061e 0x1d3c12d82250e5a)) (q (w 0xbbc1768b7481bb 0x7de24981f6844b 0x1d3412dc4d90e9d 0x169206ec0dd04ef) (w 0x1d3a13cc2ef05d6 0x37413dc75109a6 0x9f61e7875481bb 0x53e17782ed029d)))))))) (q (q (q (q (q (q (q (w 0x1d240a7843904f9 0x76c0e3414f81be 0x20dc112874a84fb 0x9240e582d70b96) (w 0x1b6c0b2810b123a 0x1cb40c287150546 0x1d5406e86f90122 0x1d2a112c0df0e92)) (q (w 0xf3c112837d029e 0xfaa0a7c27b04ee 0x172449280230426 0x3c407780ed0a56) (w 0x1be4065814f01e6 0x1b436d40ef81ba 0x3ce26d874e81e3 0x202c07882138e8a))) (q (q (w 0x3be06e86f901de 0x3b406088690db5 0x1d32060c0dd0df2 0x1d3c26c8001111a) (w 0x3042e4806308c2 0x17ec22e837d0c4e 0x19ac1fb83d710a6 0xbac07987450236)) (q (w 0x1d1c06e86f905de 0x43a031c74b01de 0x1bcc23040c181e2 0x223458d80b915aa) (w 0x1b6c036885b02ca 0x24403180f30e8a 0x96c3a680dd0df2 0x9ac4ef86da80c7)))) (q (q (q (w 0x2a41fb87530cd6 0x1d1c5ee83d704f2 0x37437c82ef05d6 0x1be406580c081df) (w 0x9dc077821301ba 0x7bc283861d0bd2 0x53c17782f100c6 0x57c0b540638e96)) (q (w 0x57413e40c18272 0x324061884081bb 0xb7447386668193 0x269430285d3109e) (w 0x3c61fa845c81df 0x3ce4a48aad0a09 0x209a09cc3f708b9 0x1fa0a7c443054e))) (q (q (w 0x162416d82d902e6 0x240c000407f8ba6 0x8a20b9c0ff02bf 0x1cf4172815105ce) (w 0x140c0e5851305b6 0xa1c0c484b9038a 0x4e41818bce82a3 0x79409287950682)) (q (w 0x25e43e242138eee 0x5441098555023e 0x20b42e086190b96 0x16ec2db88470bd2) (w 0x236433d8155046a 0x30c04180b10112 0x24434806d0152 0x7cc00080ff0f72))))) (q (q (q (q (w 0x1c2a041c0df0e4a 0x20e2ae808302e6 0x246a044c2390f61 0xf2c35740838106) (w 0x22b4434891a82a3 0x20b405f41738162 0x1c943ff88e108b2 0x1f0c04881e50e7a)) (q (w 0x39c05882170f2a 0x1443d808f011a 0x2360b980ed0106 0x3b404187ff0f29) (w 0xc7c179408f82e6 0xe841c483850062 0x34c2b4845b042a 0x1e1c3d186c507de))) (q (q (w 0x1c2c34e80830e4a 0xc6031873d0eee 0x2fe3ea806d0281 0x2fc01881210cad) (w 0x344091873d03ca 0x1443d872501ce 0x3b41b38795011e 0x2343bb8173087e)) (q (w 0x2fe1d182148063 0x3ac0f481890f99 0x116c1be8927066a 0x1b4090814101a6) (w 0x2fc1e787c50002 0x1e8c362873d03ca 0x21ec39280e70f0e 0xc434e8083000a)))) (q (q (q (w 0x234047879501da 0x1648d812302e6 0x2532018c1650bd9 0xa043ca8777179a) (w 0x1204181830f0eee 0x1404180091236 0xf3c3e2408d8062 0xd0442985fb134a)) (q (w 0xc0c1878777179a 0x20c3c3891b0826 0xc438580050cf6 0x16bc3ca808d06fa) (w 0x23e3ff8458811b 0x72046c08d0001 0x2a4140861704ce 0x1e409c86fd0bf6))) (q (q (w 0x19ec3d88001023a 0xb7203cc7770746 0x93c2e9859500e2 0x24c37e873d0bd6) (w 0x240c054870b023e 0x19ec041878710d2 0x195c00080ed000a 0x23403c8777179a)) (q (w 0x4740418787000a 0x17404440718f2a 0x80c05480fd0402 0x1343ff85e7040e) (w 0x1ddc1d180050f2a 0x1c40418787011a 0x80c048812a80bb 0x140418777009a)))))) (q (q (q (q (q (w 0x16046807100ba 0x22b202ec10f0b5d 0x14061805d00da 0x20c450640059236) (w 0x93c357405d8872 0x1e54026808e80e3 0x226031886c80f3 0x1772046c0630421)) (q (w 0x18c0ce408f80c6 0x18e031825e817f 0xe0a068ca610001 0x15dc00340eb80b6) (w 0x5ce5bf8398800f 0x197a0b4c22b02d1 0x2234000419d8122 0x2b54278837683d3))) (q (q (w 0x40b280651042 0x80619f80df02a6 0xcfc00183d516dd 0x72c588880a8423) (w 0x423c8443107e 0x2f9c22987b717d2 0xdf408b83a701f6 0x3c494809106ee)) (q (w 0x2fd419f82010422 0x7b456a42018aba 0x5944c7898b031e 0x7b2108c091111a) (w 0x2c5a109c0910b3a 0x54c19f80030422 0x2fd4100800101be 0xc46742118206)))) (q (q (q (w 0xae210ac80b067e 0x2bec05481cb0562 0x5ac007852b15aa 0x1bc0b28b3d031e) (w 0xc0c10a888d1242 0x84400082df03b2 0x3340818bf502a6 0x37c048833f0012)) (q (w 0x6423f406f8402 0xcfc03287d301f6 0x15542ae800100de 0x5ae0a3816e80df) (w 0x248400180411355 0x1060378065067e 0x114c5f4883f08f1 0x3ec218843317ce))) (q (q (w 0x1f4c08b83d3074e 0x1554324837706fa 0x1bc02089ab031e 0x194001833f1242) (w 0x1dc51341d98396 0x806032833f06ee 0x10c4108c01910d1 0xcfc02081d90402)) (q (w 0x2b9453585ae8083 0x63c2aa82df15aa 0x248402080031356 0x1060378065067e) (w 0x22cc51381e10861 0xcfc03283770012 0x4940ecc1030082 0x8065728a6a83c3))))) (q (q (q (q (w 0x7840ef8ad501f2 0xcfc2aa82df00de 0x8061008ad483c3 0x14a4029821101f5) (w 0x1bc16f820109e2 0xddc06f81530aaa 0xc3e98041119e 0x19419f810300b2)) (q (w 0x14c0ea80f880a7 0x63c0d7804680a7 0x11c47d807480b3 0x2f62023c06500b2) (w 0x1dc0f6406980d2 0x6e4245898f0942 0x233c1bb8059008e 0x37c0a980410006))) (q (q (w 0x7840328103067e 0x7cc331404180a6 0xb641cb84170b96 0x153c09085a6808f) (w 0x3340fc80470492 0xdf40d28069023a 0x37c2ae855506ee 0x1bc572805303c2)) (q (w 0x7140c48ad505be 0x19419f81030082 0x238a020c05303b2 0x10400040478c06) (w 0x16647c800080a7 0x2b32037c8d90001 0x19c000407582ca 0x14f427f823080cf)))) (q (q (q (w 0x12c07940fb84a2 0xcc14440f38932 0x2df416d4033850e 0x1d9c129866c8207) (w 0x136c435868e834b 0x2a411a41af8002 0x6640b588d88373 0x68e0d1807e82d7)) (q (w 0x189410689cd0a7d 0xf742f588530b7a 0x2b40a9893d0606 0x157422541d584a6) (w 0x14544db41d996ca 0x76442386250a7a 0x1554129893d061e 0x54c04881d50026))) (q (q (w 0x79c0a784b283b3 0x26dc02d85150896 0x283c1dd8134829f 0x764054814f0082) (w 0x15541298153062a 0x10604881d50026 0x4d628c80571321 0xa320a7c24313bd)) (q (w 0xa520eac80d11ea 0x8ba0ecc8ff103a 0xba40e1824902aa 0x23fc146829b0312) (w 0x70e0f985bb0b8a 0x123a0f0c88b0001 0x20f6c23302aa 0x79c00041338266))))))) (q (q (q (q (q (q (w 0x7e60aa823483cf 0x7e087801f044d 0x71c0e481810325 0x10c20c0c001021f) (w 0x89a07bc3af01ee 0x2e14000419387de 0xea424680388393 0x1efc3b887848073)) (q (w 0x2222100c5570aba 0xdf422a83790606 0x8560b38b908423 0x30e1d780c307d1) (w 0xc55d891f11b1 0x3cc0b78106842f 0x135c3dc81df008e 0x47c0308761024a))) (q (q (w 0x85c061860900a6 0x1ef406f85550aba 0x2441f78acf0802 0x37a061c1230cf2) (w 0x1ee40da857701e6 0x14c3b0812509ae 0x4140eb80de81e7 0x13743dc87af0932)) (q (w 0x178a082c76109ae 0x37c56a81a70082 0xc04881df0aaa 0x48c33c87091232) (w 0x1ef402987610186 0x3ce07981d78122 0x77c06b8b7907a5 0x54c26b87b90aee)))) (q (q (q (w 0xc048805701be 0x3cc02987610012 0x14c082400383ae 0x4e2001c00303ae) (w 0x13dc2dd837d105a 0x292c124801b0462 0x16bc0ef8591033a 0x712004c0ad0122)) (q (w 0x3ce0ef83810092 0x4e40df837d0761 0xc0c41683750912 0x92411888890b76) (w 0x21ac0cc81a905d2 0x1dd405680030186 0x7cc0a981230cf2 0x244384855d0e46))) (q (q (w 0x16f40fc83748273 0x20144a686050606 0x4e40ee86550716 0x7cc00480f30f72) (w 0x4142aa855d0e46 0x19e43ba80ad0186 0x54c04887090246 0x10fc4f3400981be)) (q (w 0x182454d833b075e 0x1d842d7825704da 0x54c00187b909ae 0xf9a079c00901be) (w 0x85c1d3816b06e2 0x13d427b8547022e 0x5dc0ce8a4b0036 0x54c2ae85550122))))) (q (q (q (q (w 0x41606f859103be 0xe041cd80730389 0x6d408c89d701ae 0x4140ef85370122) (w 0x37c2aa815301e6 0x69a001c0090006 0x1ebc26a87b90aaa 0x1172004c0030246)) (q (w 0x14fc316882d057e 0x87c0da80090926 0x48c33c87bd04a6 0x30c00180910e12) (w 0x1ef406180df0082 0x1c2409186790006 0x16d410640038122 0xe640db815508b2))) (q (q (w 0x77c2ab8085023e 0x69c24981128013 0x14dc12980090f7e 0x135c3dc83670f0a) (w 0x48c33c87750006 0x1a6a004c0910e12 0x12f4391811f13f6 0x46440f877106fa)) (q (w 0x77c00487bd175e 0x137426b87af0f72 0x26001878506ce 0x9bc27a83ed10d5) (w 0x2ebc5d4817f0bce 0x137c0ef857715c2 0x19e405680030f0a 0x1ef404887090246)))) (q (q (q (w 0x1ab452085b28083 0xd04039c3030902 0x1c244d285fb10a6 0x1e1409186790122) (w 0x30e3ba87610006 0xe1c29782e100c5 0xf3c37e81f30bce 0x30c3df85570e46)) (q (w 0x1e7c02087b91142 0x1dd405680030f0a 0x24438481230cf2 0x55c03140418ec2) (w 0x14fc191801102f2 0x189406c820d07a2 0x214c2ca85bd0bf6 0x2b40cf894d0bd6))) (q (q (w 0x1e7c020807304a6 0x19e43ba80030f0a 0x1d8404887090246 0xb0c44040098012) (w 0x88c0b781a702fa 0xc1c188830f15ca 0x2440ef81c7038a 0xc3c09488aa8023)) (q (w 0x1b400885af044e 0x1d8400480030246 0x70c1e781a68023 0x26ac0e382230bc6) (w 0xcd4490821f0b5e 0x16c39180e90eae 0x20b441b806d01d6 0x1a6c21d84590bf6)))))) (q (q (q (q (q (w 0x24438487610022 0x2400187850246 0x1ef424985348023 0xf3c19387bf034e) (w 0x3a422c882d0386 0x244384869b036e 0x77c3c281230cf2 0xd9c0da82010e46)) (q (w 0x4426b87b90012 0x292a004c11f0006 0xc9c2bf84f507da 0x8045d7846902fe) (w 0x137c0ef857715c2 0x463de87850122 0x2b3c33c84011236 0xc00483ef0246))) (q (q (w 0x10411385ae8083 0xfbc56784010022 0xc09186790012 0x76c00040038002) (w 0x4653384028013 0x2d2020c18d0001 0x2164049405b8546 0x1ce36f89a480c7)) (q (w 0x2534429837d0d21 0x214407d83da8127 0x205ac7dd0b72 0x57400040c396ae) (w 0x3ae18c800081af 0x1e4a079c14f0001 0x267400040038006 0x78c26b8b9c81f7)))) (q (q (q (w 0xb5409741058eba 0x46605986f68227 0x1e1a094c5611679 0x193c34e412f8296) (w 0x55e08789de8273 0x5be3e284d30f7d 0xaa20bbc4d30f25 0x18041e8417984d6)) (q (w 0x5940a7815682fb 0x55e15081d8829f 0x22320a7c14f0001 0x2f2c09d8065060e) (w 0xc3c062800104b2 0x28dc1f787ea80cb 0x8fa062c227141e 0x3a09dc3ef044e))) (q (q (w 0x5961f783f5044e 0x160c047417f89ca 0x4a60948000831b 0x157a0cec8210001) (w 0x146c44641bf87ca 0x9412880c48387 0x130c0c641d7844e 0x181422d856b069a)) (q (w 0x191c3de418d8c7e 0x42e085800083b7 0x21c430284b10345 0x5f615183d102fa) (w 0x5660ac82510365 0x68e3c287630f25 0x2220eec2590001 0x16fc0ea41f98b52))))) (q (q (q (q (w 0x64400041d5908e 0x6b60d682d88323 0x71c0004201897a 0x85e0b18244838f) (w 0x43e10b8163021d 0x58c08781fd048d 0x11c42378566821f 0xbe252802e82c7)) (q (w 0x7f615a82710a95 0x85e00081531041 0xfa20fdc26103f5 0x146409a80570b56) (w 0x87e134855a826b 0x9c440f84c90539 0x21cc5b4804b15ee 0x207a112c499004a))) (q (q (w 0xa8c12485130402 0x1c445b489910096 0x144c431404b804a 0x89c20286e68403) (w 0x12344cd422988f6 0x124c12488f2845f 0xdf427a888101e2 0x8740cc81ab0352)) (q (w 0x105c00081df038a 0x17c10e41a98122 0x94c29f405f872a 0x7160aa820c8357) (w 0x1f5a118c1df0665 0x8a211ac3ef044e 0x8542fc42398812 0xe94101800e847f)))) (q (q (q (w 0x62c00742038fb6 0x8fc02982030472 0x201c269806d000a 0xc0488153115a) (w 0x246c0f3811f0246 0x80e06f86928317 0x1e211cc0df1161 0xa142fe8a530326)) (q (w 0x4e4074816f054e 0x47c01387ff079e 0x246c1cb80df0246 0xc0c5880709a6) (w 0x6ac394407983ce 0x1b4083418b8cce 0x21aa0c9c001020f 0x79e00081ab83be))) (q (q (w 0x2440ef806d0439 0xa6c5ef8bfc8487 0x5ac0aa888100a6 0x33c0b981ab04a6) (w 0x19dc0ef806d020e 0x1364000866f17ce 0x47c09180030122 0xf3c03c8577010a)) (q (w 0x11c52284a8848b 0x11e0ef806d034e 0x245c01189db135d 0x41c0d580470446) (w 0x47c122800103be 0x11e0da80790246 0x117211ac2351595 0x16f44168187129e))))))))) (q (q (q (q (q (q (q (q (w 0x112c5d98a290b76 0xaf44408249019e 0xe640aa815d037a 0xf3c26d800103be) (w 0x11c00180910246 0x33e03c8577010a 0x62c43481f30371 0x16f43ee842f01be)) (q (w 0x18142ff86ad060e 0x69c22e8493090a 0xe441be81551596 0x6ac1218107045a) (w 0x47c09180cf00da 0x1e4000823103be 0x694120406d808e 0x26dc5d981a71366))) (q (q (w 0x88425e89fa820f 0x26dc3478107103e 0x40ef806d0896 0x48c092811f09b6) (w 0x1e40018047019e 0x2001c079007a 0x184000403d82ce 0x1860c78000808f)) (q (w 0x2036c6230001 0x27f4000407991fa 0x27604e8000819f 0x2083c4810001) (w 0x293c000412593b2 0x59e4e1800082bb 0x20c5ca730001 0x2c6c000418f95aa)))) (q (q (q (w 0x69e5248000834b 0x20d5c46d0001 0x5cc00041b996c6 0x77e132800082e7) (w 0x2110c5d50001 0xc5400042419566 0x60e0c180008487 0x2122c4950001)) (q (w 0xdcc00042478fe2 0x966299800084a7 0x20ddc1bb0001 0x74000407d80fa) (w 0x96e3f18000803b 0x210ec21d0001 0x504000425f855a 0x7fe0ff80008283))) (q (q (w 0x212bc2570001 0x3e4000426184c6 0x98e24d800081f3 0x2132c3810001) (w 0xb8c000416982d2 0x9ae155800084cf 0x2137c3990001 0x374000422d845a)) (q (w 0xc6018800081bb 0x2109c2130001 0x5e4000407580ea 0x5ae0b5800082f3) (w 0x202fc05f0001 0x70c000421f843e 0x43e08780008387 0x211fc23f0001))))) (q (q (q (q (w 0x8940004215842a 0x12e0258000844b 0x2118c2310001 0x128c028400183aa) (w 0xfdc113801283ab 0x21240d4427787de 0x1214387837b060e 0x4c00d84f50446)) (q (w 0x64c0f38af90462 0x26c411382771056 0x1c041b38025082e 0xc0918665023e) (w 0x24400188110122 0x67c4d6820c8007 0x2a407389be8123 0x65b28001023f))) (q (q (w 0x22440a8811f03b1 0x50208fc2510d46 0x15a444888b107de 0x68407380ed01fe) (w 0x28cc064809d137e 0x11c423585028193 0x16fc37589be8247 0x283431985cb0152)) (q (w 0x93c03941938546 0x153a026c04d0cf6 0x6a6045822f03aa 0x1e2a02fcbf700bd) (w 0x2904135412f825e 0x4be097877e83ab 0x36c15084e90205 0x59411b86a101ea)))) (q (q (q (w 0x4c09783a30006 0x52c35040db8456 0xe8c06d820710f2 0x36e1158013025e) (w 0x1e6434a80a302ad 0x1fbc08940a381b6 0x8ca06dc83f08b6 0x3fc4df41038b0e)) (q (w 0x44e21c8a2281ff 0x103405d859707d1 0x19e4038869a825f 0x55e00180e080e3) (w 0x52e269814b0f25 0x28c0f3c11b03a9 0x52c002823f00a6 0xe9400981db072e))) (q (q (w 0x8ac2d7891b02a6 0x28cc11440a382ae 0x560a9891b002a 0xa840a5c0e90409) (w 0x18a0d1c1390346 0x19e4567824f015a 0x4c1d181a30236 0x52c5d341a38456)) (q (w 0xe5c001813903ca 0x1411f81e70297 0xe8c0d184d30f2a 0x4c48d80a10aaa) (w 0x55c1cb80a3002a 0x8fa002c22b0b5e 0x86a041c0530106 0x110c27180db09c2)))))) (q (q (q (q (q (w 0x1e4c33c811b0272 0x93c15184d30f3e 0x52a050c91b0326 0x20c08d80270746) (w 0x93c05087950cf6 0x64c0ac80150026 0x384002891b02de 0x8ac2d783970006)) (q (w 0x9b200ac3cf000b 0x286519830f027e 0x5da051c0ef0e35 0x9a070c1b302fe) (w 0x1f0c0b280df00e6 0x56407087c50f2a 0xe5c002822b02ae 0x246c2d78003002a))) (q (q (w 0x38600a816e800b 0x20fa077c0a11235 0x110c271821b09c2 0x744426414b8546) (w 0x1bc0568155023a 0x4e408d81e70cf2 0x3bc0098a330296 0xe5c115800309a6)) (q (w 0x3842d78157000a 0x166c0c640ef9236 0x2844125824d017e 0x34c2e6845b141a) (w 0x2ef40748141050a 0x1e8c36282a30d3a 0x2fc08d804c817f 0x2840098083004e)))) (q (q (q (w 0x246c07787b91466 0x541cb822b01c2 0x83c2d78157000a 0x28cc03c89be800b) (w 0x1a2c52d8012802b 0x9e519811b003e 0x3140098bfb00c5 0x148c3998027122a)) (q (w 0x8ac229896302ca 0x54c00187410e26 0xf3c013c0030e6a 0x268410a81a0809b) (w 0x257a031ca3300a6 0x2a3c1d181971002 0x1a2400980630e36 0x1c74115811b003e))) (q (q (w 0x8f40ff40839466 0x281c0e5884c8143 0x2fe037819902aa 0x11640f38053151d) (w 0x2b405a85ff017e 0x20c33380a10026 0x2f9c225813b1466 0x14042822b0e3a)) (q (w 0x2d63948153009a 0x13d2062c29f02e9 0x9bc0b985e30036 0x14042822b17de) (w 0x7cc42380008037 0x6a000ca3304a2 0x42e582dd0396 0x13433781b504a2))))) (q (q (q (q (w 0x3c431e401b816a 0x8740cc837d03ce 0x17ec16e81cb17de 0x28cc00080130b96) (w 0x214115800303ae 0x34e1288153000a 0x136c2288a5503b1 0xc2aa811b024e)) (q (w 0x253c07840e184a2 0x16ec2de882d030e 0x21413781551452 0x13412880b5000a) (w 0xd2c0fc807a81d3 0x116407881710642 0x61c40681230a2e 0x211c30b87dd105a))) (q (q (w 0x172c2e785d10ba6 0x82407481cb05ba 0x1d6c128847b03e6 0x13405a801b01a6) (w 0x131c1af84f680f7 0x514076809b009e 0x13e135811d01aa 0x13c03884db08a1)) (q (w 0x211c2e582d90536 0x55406b8a290266 0x90c042800304de 0x54c11e800513ae) (w 0xb140fb857a809f 0x10cc0db82630916 0x20b4406864302aa 0x173c2e888470fba)))) (q (q (q (w 0x2fdc13089810b96 0x3842aa804f0396 0x34c3ad807b0026 0x14042822b04a2) (w 0x2d40f98153009a 0x25c4006404f8036 0x9743c580f50542 0x3608d80630d42)) (q (w 0x54405f81e70d41 0x3448a867f015a 0x26cc51980a10026 0x8ac001801b009e) (w 0x54c0268005010a 0x6e1e780b503e6 0x149c51482491631 0x90424581e302aa))) (q (q (w 0x13624c808502a6 0x2d940aa80a90029 0x72c10e404f9452 0x172c22e82dd06fa) (w 0x13c2dd8847105a 0x2f9c00184531466 0x137422083ef036a 0x1400d8097079e)) (q (w 0x10c5b5404f8456 0x2f41c6800909e6 0x93c33c808b098e 0x137426c8441009e) (w 0x114c04b8479036a 0x6c00280850006 0x2b408183408013 0x19c2021c71d0cce))))))) (q (q (q (q (q (q (w 0x13444f85bb17ca 0x131c02b80130086 0x9c42aa81d31562 0x2c641f783290492) (w 0xc0c0f185271322 0x122c244825302aa 0x1264042822b02a6 0x241e780050036)) (q (w 0x1edc0c981b48013 0x2f9c00184530012 0x1bc2c08bea8037 0xcd43538ae502c2) (w 0x36c1be85431472 0x19e408d8be90886 0x6c519824f0f3e 0x114c5f380050456))) (q (q (w 0x6d400487b70006 0x2ec1228b0c809b 0x1400a806f17e6 0x254086404f9466) (w 0xfbc2e280e50b32 0x4940a088ff002e 0x28cc11589bf01ce 0x1142ed4017809e)) (q (w 0x2dc05881a706aa 0x2fa422180170176 0x13426c86770236 0x6c124824f1466) (w 0x114c5f381b50546 0x8ac00187b708f2 0x211200bc009000a 0x12f41ab85670402)))) (q (q (q (w 0x6a417a838d09ee 0x13600b80de8037 0x15a4067809d0dd1 0xf441f7837d0026) (w 0x2fac5d489a500ba 0x11e41288017009a 0x6d40e085d1105a 0x114c00487b70456)) (q (w 0x13e3378be70006 0x2fa202bc3031471 0x269409882350236 0x13c26c804d17d6) (w 0x16fc41b8861105a 0x7042e585cd0ba2 0x243db866f08f2 0x6d45f3800308a6))) (q (q (w 0xe408b80ce809b 0x26fc010834702d6 0xa2c14380e703de 0x2f9c00487b70546) (w 0xc1c0c4800308a6 0x6d4519822b00fa 0x5c026800501be 0x72c00d85a28073)) (q (w 0x28345088249049e 0xe42df85cb0c6a 0xa8c0da8017000a 0x114c5f380090f6e) (w 0x67a00bc04d0006 0x199c23e837d00ae 0x14540fa87e90026 0x1c7409d80a10106))))) (q (q (q (q (w 0x112c3958729022a 0xc00b80090456 0x84200dc02702a6 0x3c41e88681015a) (w 0x4009811b0bf6 0x28408f8a3304a2 0x8ac3cd89b70f96 0x4f4245400182a6)) (q (w 0x23fc14381550506 0x211c2df87dd1452 0x5c50685cb0b9e 0xe615181f302a6) (w 0xe412880a11365 0x20201cc153002e 0x234c0d6835107f2 0xa0c28a85c700b6))) (q (q (w 0xa1c0198123025a 0x185c4308a2911fe 0x173405788470b7e 0x7cc50686330b96) (w 0x344d940338546 0x4c019825111ba 0x2411580010072 0x6c0f98027002e)) (q (w 0x19a40e2806e8003 0x4c4345811b03ce 0x16f42c4883710c2 0x269430285fb0bfa) (w 0x28cc0b487330026 0x1d0439a81650a46 0x1c4c39d89630e86 0xc00b80090456)))) (q (q (q (w 0x72c06f80a2801b 0x5c115809d045a 0x112c08d80090e56 0x172c47281748037) (w 0x23544268847063a 0x5540cd820d0086 0x79c056806f017e 0x46c333801b0026)) (q (w 0x4ec51983bf0d12 0x1cac39481150e3a 0x137c11586ab0896 0x1400b847b0012) (w 0x6e00680010006 0x72c340815b17e5 0x248400f80450152 0x3240ff809d045a))) (q (q (w 0x522013ca330f36 0xc08d80cd0472 0x312019c0090f36 0x3c414a82550646) (w 0x164c41685cb01b2 0x235442685bb108e 0xe60568251041a 0x55400a8a4100dd)) (q (w 0x4c01986810072 0x1f2c0b28a33004e 0x8ac368879b136e 0x5c23d800909be) (w 0x6c0068001000a 0x13c447881ec804f 0xfbc0e5891506fa 0x8b400f80a91472)))))) (q (q (q (q (q (w 0x7fc1878227013a 0xce2019c22b1466 0x107c01a84af06d2 0x2241cf85e10846) (w 0xff41ff834d139e 0x269402e856b07de 0x58c06f87590872 0x290c5d940358546)) (q (w 0x5b201cc9b30802 0xd401c804380e6 0x174441b8861105a 0x9440e085cb0b9a) (w 0xce019875b1366 0xe1404684b103e1 0x2ee422d88bb0ad6 0xfc41f987bd0cb6))) (q (q (w 0x172c2df82a307ea 0x174441685cd10c2 0xefc1014035941a 0x27ea01ac03500e6) (w 0x2842026c4c1070a 0x23c2e98583039a 0x4da027c2a3031a 0x2fbc12380531342)) (q (w 0x16340a081cb01ea 0x1b345dc804d009e 0x2334305864b0f52 0xd4128824b049a) (w 0xa8c115811b0242 0x2b244df40359466 0xd040548671002a 0x28e4152830307ba)))) (q (q (q (w 0x214c416845d06fa 0x283403985cb0ba2 0x4c01a89151596 0x3400d80270066) (w 0x1400480170002 0x1dfa01ac22b0006 0x46c34a813101be 0x24429f404d8f26)) (q (w 0x1f740268acb0ce6 0x16fc429883710c2 0x172c2e685cf108e 0xd44338799141a) (w 0x6c01380330026 0x1400b8001001a 0x10a01ac22b0006 0x1d6c4d9820904a2))) (q (q (w 0x9c0198013006a 0x8ac001800d0036 0x600b8001000a 0x2522006c03d03d5) (w 0x2b9a00dc4991736 0x3ac40781e303fa 0x9e24c81b1005e 0x2bdc20a836d00d1)) (q (w 0x12240318ac90036 0xc0a98469148e 0x126400682730456 0x28cc522801701ba) (w 0x3600480050002 0x5c083848700dd 0x754095401b9466 0x9d410c841b0036))))) (q (q (q (q (w 0x123420783c11632 0x37c01381170a1a 0x28cc02f80dd001a 0x24115800304e6) (w 0x3600b8001000a 0x97c07b89970d4d 0x8f409781c90442 0x99401e8ac9061a)) (q (w 0x54c5238489014a 0x288c3ac843301be 0x258c3ad844b0226 0x24001800d136e) (w 0x1400b80010932 0xfc19f81908003 0x4a420b400580de 0x262d7800102a6))) (q (q (w 0x1c72006c001082d 0x16fc416828708ba 0xa6c16d85cb0ba2 0x29c061811103de) (w 0x289c35a88b30302 0x2b2c1be80770256 0x62401b84610396 0x70c0e380cb0172)) (q (w 0x53c0f4806f00f2 0x340bd80b30062 0xc2d780091466 0x69407f88da8013) (w 0x6ea00bca3300a6 0x1dc109401b81f2 0x71c037806108c2 0x28cc006817b03d2)))) (q (q (q (w 0x62403f400d8b5e 0x18fc0e581cf17de 0x12fc21c89130436 0x37c38886ff0546) (w 0x1c2c3808709079e 0xc37b86f50e06 0x442013c00d0002 0x289c09580a7032a)) (q (w 0xdc03b88b30d6a 0x71c03781c308c2 0x5e4018807917e6 0x9c0bd83cf1466) (w 0xc00485af001a 0x3658488b88013 0x12a013c0011361 0xf7a017c0250882))) (q (q (w 0x26fc18180a90126 0x79c1a78665020e 0xe8c43c86870236 0x245402d40338dfe) (w 0xcc2aa80630e22 0x89c007870110ba 0xbc12b870f004a 0xd9c00486f70dea)) (q (w 0x54c01380010006 0x5f400f8012804b 0x59421c8073122a 0x1bd400186f70e02) (w 0x438787110e06 0x1bfc38887010226 0x9451980df079e 0x1bdc37a8709004e)))))))) (q (q (q (q (q (w 0x7e00480010006 0x3ec1058a130379 0x345268045000a 0x242aa81dd119e) (w 0xcf40fd8876804b 0x441bb860f0306 0x1c202838d027e 0x1e0ee8009004a)) (q (w 0x7c0ee802d08f1 0x11a400384408023 0x44313821f002e 0x7c00483671466) (w 0x2c533801a800f 0x236a005c00903be 0x4aa008c00d0076 0x202c2a9826b04b2))) (q (q (w 0x14200dca330196 0xcf41d680190ac6 0x6c08488cf137e 0x119400b80110016) (w 0x28cc004800303ba 0x1b2003c01f000e 0x1ba005c18f09e2 0x283c31b800b1466)) (q (w 0x5ec0048153033a 0x172a005c01f000e 0xc0c56582dd176e 0x1405480b90396) (w 0x3c5198015038e 0x5ec05980df00ca 0x1c005810b0492 0x6c2002c01f0012)))) (q (q (q (w 0x2d9c0f0818106e2 0x1424c8075148e 0x1c0bd800b0216 0x246c002c009003e) (w 0x19c0238876800f 0x19c0874009829e 0xc08c400b818e 0x85c112400f8002)) (q (w 0x1c24c80010006 0x402586f48023 0x85c008800f000e 0x6d2007c0070932) (w 0x44084011800a 0x38c13f4001800a 0x6e40df83e901e6 0x1f94248801d0196))) (q (q (w 0xc000817b02a6 0xe0038011000a 0xc002800f0369 0x2bb400580288007) (w 0xc06f400b8132 0xc0058026801f 0xe4039400b800a 0x1d6c4db844b0172)) (q (w 0x2cc00482490eb2 0xf3c002810b0062 0x4003800b0006 0x62c0824009801e) (w 0x42c018817b04d2 0x3c04f80050022 0x400380090006 0x2001c55d0003))))) (q (q (q (q (w 0x3f400040058202 0x262ab8000800f 0x2005c2990001 0x104000400f830a) (w 0x560ae80008023 0x200bca9f0001 0x15c40004019945e 0x7602a80008037)) (q (w 0x200fc02b0001 0x34400040258d86 0xa60558000804f 0x2015c06b0001) (w 0x189c01640018182 0x440008026805b 0x8400a89be8003 0x94083800d0046))) (q (q (w 0x6d401480031466 0x6d40168478801b 0x1a142eb4015801a 0x74105800b0476) (w 0x240d28001003e 0x28cc313815f137e 0xa40068015001e 0x189c0d54001836a)) (q (w 0x400281b50052 0xefa000c00d0006 0x26dc3ad820904a2 0x2e40889b312c6) (w 0x4d400b808702cd 0x3ec28f8049138e 0x78c0d8896b14ce 0x3c0a982650036)))) (q (q (w 0x5a006c0010012 0x5651989bf00b2 0x400882670285 0x246a002c007000a) (w 0x5340088005002a 0x3c00080290056 0x51c45e8018800f 0x5e003814d001a)) (q (w 0x2c08d81af0d35 0x1d6428a83611502 0x4c0018811136e 0x96c0a680150012) (w 0xac0088a6701f6 0x1400680170052 0xa4000802b029a 0x1c00f000e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,230),(1,182),(7,114),(8,1417387),(20,215),(21,127007955714163),(169,1859699),(189,15503646887),(244,127005875323022),(1305,1695887),(1478,8523413693231168536719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (w 0x7a451981531719 0x5ec014802b0022 0x780010006 0x0) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h55 h59 h61 h79 h80 h95 h97 h111 h112 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1273,Z2242,Z3762⟩,⟨(R u1 Z424 1),Z1447,Z2623,Z3939⟩,⟨(R u79 Z658 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2933 u59 59) u61 61),(R Z4041 u112 112)⟩,⟨(R u82 Z1007 82),Z2020,Z3327,Z4126⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1328 82),(R Z2298 u47 47),Z3848⟩,⟨Z498,Z1503,Z2682,Z3959⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 Z1811 34),Z2995,Z4059⟩,⟨(R u18 Z1088 18),Z2070,Z3491,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1389 u95 95) u123 123),Z2343,Z3881⟩,⟨(R u79 Z550 79),Z1541,Z2761,(R Z4007 u117 117)⟩,⟨(R u82 Z901 82),(R (R Z1899 u97 97) u117 117),Z3111,Z4077⟩,⟨(R Z1176 u95 95),(R u98 Z2145 98),Z3591,Z4162⟩⟩,⟨⟨(R u79 Z340 79),Z1424,Z2499,Z3921⟩,⟨(R u80 Z609 80),Z1643,(R u55 Z2862 55),(R Z4024 u23 23)⟩,⟨Z952,(R u98 Z1948 98),Z3177,(R Z4109 u117 117)⟩,⟨Z1218,Z2200,Z3661,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1285,Z2257,Z3769⟩,⟨(R u65 Z446 65),(R (R Z1470 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3945⟩,⟨Z669,Z1777,(R u125 Z2945 125),(R Z4045 u117 117)⟩,⟨Z1023,Z2029,Z3339,Z4130⟩⟩,⟨⟨(R Z190 u66 66),Z1337,Z2307,Z3860⟩,⟨Z512,Z1513,Z2697,Z3984⟩,⟨(R u80 Z817 80),(R u98 Z1827 98),Z3007,Z4063⟩,⟨(R u82 Z1107 82),Z2093,Z3498,Z4149⟩⟩,⟨⟨Z262,Z1394,Z2363,(R Z3900 u23 23)⟩,⟨(R u79 Z556 79),Z1548,Z2794,Z4011⟩,⟨(R u82 Z907 82),(R u34 Z1912 34),(R (R Z3118 u123 123) u128 128),Z4083⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3613,Z4166⟩⟩,⟨⟨(R u79 Z344 79),Z1429,(R (R Z2539 u97 97) u117 117),Z3925⟩,⟨Z628,(R (R Z1654 u95 95) u128 128),(R u55 Z2869 55),(R Z4028 u23 23)⟩,⟨Z963,(R u55 Z1961 55),(R (R Z3200 u61 61) u64 64),Z4113⟩,⟨Z1227,(R (R Z2219 u111 111) u123 123),Z3722,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1290 18),Z2269,Z3816⟩,⟨(R u65 Z452 65),(R u125 Z1480 125),(R (R Z2646 u119 119) u123 123),Z3950⟩,⟨Z722,Z1790,(R Z2962 u123 123),Z4049⟩,⟨Z1057,Z2043,Z3432,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1364 u31 31) u59 59),(R Z2324 u111 111),Z3866⟩,⟨(R u79 Z539 79),Z1530,(R u55 Z2704 55),Z3993⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),Z3015,Z4068⟩,⟨(R u82 Z1115 82),Z2106,Z3525,Z4154⟩⟩,⟨⟨(R Z298 u66 66),Z1401,(R Z2378 u112 112),Z3908⟩,⟨Z565,Z1552,(R Z2804 u117 117),Z4015⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R Z3123 u128 128),Z4095⟩,⟨Z1202,(R u98 Z2163 98),Z3618,Z1202⟩⟩,⟨⟨Z372,Z1436,(R u34 (R u18 Z2561 18) 34),Z3930⟩,⟨(R u79 Z647 79),(R u34 (R u1 Z1669 1) 34),Z2904,(R Z4032 u23 23)⟩,⟨(R u18 Z974 18),Z1991,(R u125 Z3210 125),Z4117⟩,⟨Z1236,Z2224,Z3735,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1316 82),(R Z2275 u112 112),Z3835⟩,⟨Z486,(R Z1494 u95 95),Z2678,Z3955⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1795 u97 97),Z2989,Z4054⟩,⟨(R Z1074 u117 117),Z2056,Z3456,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z1370,Z2332,Z3875⟩,⟨(R u79 Z544 79),Z1536,(R u55 Z2713 55),Z3998⟩,⟨(R u82 (R u65 Z864 65) 82),Z1875,(R (R Z3092 u59 59) u64 64),Z4073⟩,⟨Z1156,(R Z2116 u97 97),Z3575,(R Z4158 u117 117)⟩⟩,⟨⟨Z330,Z1412,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3915⟩,⟨(R Z590 u16 16),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 (R u55 Z2817 55) 63),(R Z4019 u23 23)⟩,⟨Z948,(R u98 Z1938 98),(R u127 (R u125 Z3162 125) 127),Z4104⟩,⟨Z1214,(R Z2192 u47 47),Z3633,Z1214⟩⟩,⟨⟨Z402,Z1443,(R u98 (R u82 Z2587 82) 98),(R Z3935 u117 117)⟩,⟨Z652,(R u98 Z1737 98),(R (R Z2910 u119 119) u128 128),Z4036⟩,⟨(R u18 Z986 18),(R (R Z2009 u111 111) u119 119),Z3223,Z4121⟩,⟨Z1262,Z2231,Z3756,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,Z2247,Z3763⟩,⟨(R u65 Z434 65),Z1455,Z2624,Z3942⟩,⟨(R u79 Z659 79),Z1746,(R (R Z2934 u59 59) u61 61),Z4042⟩,⟨(R u82 Z1009 82),Z2021,Z3328,Z4127⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3854⟩,⟨Z501,Z1504,Z2690,Z3960⟩,⟨(R u80 (R u79 Z809 79) 80),(R u34 Z1812 34),Z3001,(R Z4060 u117 117)⟩,⟨(R u18 Z1089 18),Z2076,Z3493,Z4145⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1390 u95 95) u123 123),Z2345,Z3895⟩,⟨(R u79 Z551 79),Z1542,Z2762,(R Z4008 u117 117)⟩,⟨(R u82 Z902 82),(R (R Z1901 u97 97) u117 117),Z3112,Z4078⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3593,Z4163⟩⟩,⟨⟨(R u79 Z341 79),Z1425,Z2511,(R Z3922 u23 23)⟩,⟨(R u80 Z610 80),(R u80 Z1644 80),(R u55 Z2863 55),(R (R Z4025 u23 23) u112 112)⟩,⟨Z960,(R u98 Z1949 98),Z3196,Z4110⟩,⟨Z1223,Z2205,Z3716,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1286,Z2258,Z3794⟩,⟨(R u65 Z447 65),(R (R Z1471 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3946⟩,⟨Z671,Z1778,Z2946,Z4046⟩,⟨(R Z1046 u23 23),Z2031,Z3412,Z4131⟩⟩,⟨⟨(R Z191 u66 66),Z1341,(R u125 Z2319 125),Z3861⟩,⟨Z521,Z1516,Z2699,Z3985⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1828 98),Z3010,Z4064⟩,⟨(R u82 Z1109 82),Z2094,Z3505,Z4150⟩⟩,⟨⟨Z276,Z1395,Z2364,Z3901⟩,⟨(R u79 Z557 79),Z1549,Z2795,Z4012⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),(R (R Z3119 u123 123) u128 128),(R Z4085 u112 112)⟩,⟨Z1182,(R u98 Z2157 98),Z3614,Z4167⟩⟩,⟨⟨Z345,Z1430,(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),Z2897,(R (R Z4029 u23 23) u117 117)⟩,⟨Z964,(R u55 Z1970 55),(R (R Z3201 u61 61) u64 64),Z4114⟩,⟨Z1229,(R (R Z2221 u111 111) u123 123),Z3724,Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1293 18),(R Z2270 u112 112),Z3817⟩,⟨Z455,(R u125 Z1482 125),Z2647,Z3951⟩,⟨(R u80 (R u79 Z751 79) 80),Z1791,Z2965,Z4050⟩,⟨Z1063,Z2044,Z3437,(R (R Z4136 u112 112) u117 117)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1366 u31 31) u59 59),Z2329,Z3868⟩,⟨Z541,Z1532,Z2706,Z3994⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z3016,Z4069⟩,⟨(R u82 Z1120 82),(R Z2112 u97 97),Z3553,Z4155⟩⟩,⟨⟨(R Z299 u66 66),Z1404,(R Z2379 u112 112),(R Z3909 u112 112)⟩,⟨Z581,Z1606,(R u63 (R u55 Z2808 55) 63),Z4016⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),(R u127 (R u125 Z3151 125) 127),Z4099⟩,⟨Z1210,Z2166,Z3619,Z1210⟩⟩,⟨⟨(R u80 Z388 80),Z1438,(R u98 (R u82 Z2577 82) 98),(R Z3931 u112 112)⟩,⟨(R u79 Z648 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2906 u119 119) u128 128),(R Z4033 u23 23)⟩,⟨(R u18 Z981 18),Z1997,(R u125 Z3211 125),Z4118⟩,⟨Z1248,Z2228,Z3737,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1319 82),Z2276,Z3837⟩,⟨Z491,Z1500,Z2679,(R Z3956 u117 117)⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1796 u97 97),Z2991,Z4055⟩,⟨Z1076,(R Z2059 u112 112),Z3458,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),Z1375,Z2333,Z3876⟩,⟨(R u79 Z545 79),Z1538,(R Z2725 u61 61),(R Z4000 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,(R (R Z3093 u59 59) u64 64),(R Z4074 u117 117)⟩,⟨Z1158,(R u34 Z2122 34),Z3578,(R Z4159 u117 117)⟩⟩,⟨⟨(R u79 Z334 79),Z1413,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3916⟩,⟨(R u80 Z592 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u63 (R u55 Z2820 55) 63),(R Z4020 u23 23)⟩,⟨Z949,(R u98 Z1942 98),(R u127 (R u125 Z3163 125) 127),(R Z4105 u112 112)⟩,⟨Z1215,(R (R Z2193 u47 47) u59 59),Z3639,Z1215⟩⟩,⟨⟨(R u1 Z415 1),Z1444,Z2594,Z3936⟩,⟨Z653,(R u98 Z1739 98),(R Z2911 u128 128),Z4038⟩,⟨(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),(R Z3229 u128 128),Z4122⟩,⟨Z1264,Z2233,Z3758,Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,Z2252,Z3764⟩,⟨(R u65 Z441 65),Z1464,Z2630,(R Z3943 u23 23)⟩,⟨(R u79 Z660 79),Z1763,(R (R Z2935 u59 59) u61 61),Z4043⟩,⟨(R u82 Z1011 82),Z2026,Z3333,(R Z4128 u117 117)⟩⟩,⟨⟨Z139,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3858⟩,⟨Z504,Z1507,Z2691,(R Z3981 u23 23)⟩,⟨(R u80 (R u79 Z811 79) 80),(R u34 Z1813 34),Z3003,Z4061⟩,⟨(R u18 Z1094 18),Z2080,Z3495,Z4146⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1392 u95 95) u123 123),Z2361,Z3896⟩,⟨Z554,Z1545,Z2776,Z4009⟩,⟨(R u82 Z903 82),(R (R Z1903 u97 97) u117 117),Z3113,Z4079⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3595,Z4164⟩⟩,⟨⟨Z342,Z1426,(R (R Z2537 u97 97) u117 117),Z3923⟩,⟨Z615,(R u80 Z1646 80),(R u55 Z2865 55),(R Z4026 u23 23)⟩,⟨Z961,(R u98 Z1950 98),(R (R Z3198 u61 61) u64 64),Z4111⟩,⟨Z1224,Z2211,Z3718,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1287,Z2259,Z3801⟩,⟨(R u65 Z449 65),(R (R Z1473 u31 31) u61 61),(R Z2643 u119 119),Z3947⟩,⟨(R Z694 u16 16),Z1780,(R u125 Z2955 125),Z4047⟩,⟨Z1051,Z2040,Z3417,Z4132⟩⟩,⟨⟨Z194,Z1344,Z2320,Z3863⟩,⟨Z522,Z1527,(R u55 Z2701 55),Z3988⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),Z3012,Z4065⟩,⟨(R u82 Z1113 82),Z2100,Z3521,Z4152⟩⟩,⟨⟨Z281,Z1399,Z2374,Z3906⟩,⟨Z558,Z1550,(R Z2801 u117 117),Z4013⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R (R Z3120 u123 123) u128 128),Z4091⟩,⟨Z1196,(R u98 Z2158 98),Z3615,Z1196⟩⟩,⟨⟨(R u79 Z346 79),Z1432,(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨(R u79 Z645 79),(R u34 (R u1 Z1666 1) 34),Z2898,(R Z4030 u23 23)⟩,⟨Z966,Z1985,(R u125 Z3208 125),(R Z4115 u112 112)⟩,⟨Z1234,(R (R Z2222 u111 111) u123 123),Z3726,Z1234⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1302 18),(R Z2271 u112 112),Z3823⟩,⟨Z459,(R u125 Z1491 125),Z2652,(R Z3952 u112 112)⟩,⟨(R u80 (R u79 Z752 79) 80),Z1792,Z2966,Z4051⟩,⟨(R Z1071 u117 117),Z2047,Z3439,(R Z4137 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1367 u31 31) u59 59),Z2330,Z3873⟩,⟨Z542,Z1533,Z2710,Z3995⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z3017,(R Z4070 u112 112)⟩,⟨(R u82 Z1121 82),(R Z2114 u97 97),Z3572,Z4156⟩⟩,⟨⟨(R u79 Z328 79),Z1406,Z2446,(R Z3913 u117 117)⟩,⟨(R Z587 u16 16),Z1617,(R u63 (R u55 Z2811 55) 63),(R Z4017 u23 23)⟩,⟨Z917,(R u98 Z1936 98),(R u127 (R u125 Z3153 125) 127),Z4101⟩,⟨Z1212,Z2170,Z3620,Z1212⟩⟩,⟨⟨Z395,Z1441,(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨Z650,(R u98 Z1735 98),(R (R Z2907 u119 119) u128 128),Z4034⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),(R u125 Z3212 125),(R Z4119 u117 117)⟩,⟨Z1256,Z2229,Z3739,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1323 82),Z2285,Z3840⟩,⟨Z492,Z1501,Z2680,Z3957⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 Z1802 34),Z2992,(R Z4056 u112 112)⟩,⟨(R u18 Z1077 18),(R Z2063 u112 112),Z3488,Z4142⟩⟩,⟨⟨(R u65 Z232 65),Z1381,Z2339,Z3878⟩,⟨Z547,Z1539,Z2753,Z4004⟩,⟨(R u18 Z890 18),Z1882,(R (R Z3094 u59 59) u64 64),Z4075⟩,⟨Z1161,(R u34 Z2125 34),Z3579,(R Z4160 u117 117)⟩⟩,⟨⟨(R u79 Z335 79),Z1421,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3917⟩,⟨(R u80 Z597 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u63 (R u55 Z2823 55) 63),(R Z4022 u23 23)⟩,⟨Z950,(R u98 Z1943 98),(R u127 (R u125 Z3166 125) 127),Z4107⟩,⟨Z1216,(R (R Z2195 u47 47) u59 59),Z3641,Z1216⟩⟩,⟨⟨(R u1 Z417 1),Z1445,(R u55 Z2601 55),Z3937⟩,⟨(R u79 Z656 79),(R u98 Z1740 98),Z2912,Z4039⟩,⟨(R u82 Z998 82),Z2011,Z3317,Z4123⟩,⟨Z1265,Z2235,Z3759,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1282,Z2253,Z3765⟩,⟨(R u65 Z443 65),(R (R Z1469 u31 31) u61 61),Z2636,Z3944⟩,⟨Z664,Z1769,(R (R Z2938 u59 59) u61 61),Z4044⟩,⟨(R u82 Z1012 82),Z2028,Z3337,Z4129⟩⟩,⟨⟨Z146,(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3859⟩,⟨(R Z509 u66 66),Z1510,Z2696,(R Z3982 u23 23)⟩,⟨(R u80 Z815 80),(R u98 Z1826 98),Z3004,Z4062⟩,⟨(R u82 Z1103 82),Z2091,Z3496,Z4148⟩⟩,⟨⟨Z244,(R (R Z1393 u95 95) u123 123),Z2362,Z3899⟩,⟨(R u79 Z555 79),Z1546,Z2793,Z4010⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),Z3117,Z4081⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3596,Z4165⟩⟩,⟨⟨(R u79 Z343 79),Z1427,(R Z2538 u97 97),Z3924⟩,⟨Z618,(R u80 Z1649 80),(R u55 Z2866 55),(R Z4027 u23 23)⟩,⟨Z962,Z1958,(R (R Z3199 u61 61) u64 64),Z4112⟩,⟨Z1226,(R (R Z2217 u111 111) u123 123),Z3719,Z1226⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1288,Z2265,Z3813⟩,⟨(R u65 Z450 65),Z1478,(R (R Z2645 u119 119) u123 123),Z3949⟩,⟨(R Z695 u16 16),Z1789,(R u125 Z2956 125),Z4048⟩,⟨Z1052,Z2041,Z3418,(R Z4134 u112 112)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1363 u31 31) u59 59),(R u125 Z2322 125),Z3864⟩,⟨Z532,Z1528,(R u55 Z2703 55),Z3991⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),Z3013,Z4067⟩,⟨(R u82 Z1114 82),Z2103,Z3524,(R Z4153 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1400,Z2375,Z3907⟩,⟨Z562,Z1551,(R Z2802 u117 117),Z4014⟩,⟨(R u82 Z912 82),(R u34 Z1918 34),(R (R Z3122 u123 123) u128 128),(R Z4093 u117 117)⟩,⟨Z1197,(R u98 Z2160 98),Z3616,Z1197⟩⟩,⟨⟨Z369,Z1433,(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨(R u79 Z646 79),(R u34 (R u1 Z1668 1) 34),Z2901,(R Z4031 u23 23)⟩,⟨Z967,Z1988,(R u125 Z3209 125),Z4116⟩,⟨Z1235,Z2223,Z3733,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1303 18),(R Z2274 u112 112),Z3833⟩,⟨(R Z483 u2 2),(R u125 Z1493 125),Z2670,Z3954⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z1794 u97 97),Z2968,Z4053⟩,⟨(R Z1072 u117 117),Z2053,Z3452,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z1369,Z2331,Z3874⟩,⟨(R u79 Z543 79),Z1534,(R u55 Z2712 55),Z3996⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,Z3071,Z4072⟩,⟨Z1126,(R Z2115 u97 97),Z3574,Z4157⟩⟩,⟨⟨Z329,Z1407,(R (R Z2456 u47 47) u64 64),Z3914⟩,⟨(R Z588 u16 16),(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2814 55) 63),(R Z4018 u23 23)⟩,⟨(R Z940 u23 23),(R u98 Z1937 98),(R u127 (R u125 Z3154 125) 127),Z4103⟩,⟨Z1213,(R (R Z2191 u47 47) u59 59),Z3632,Z1213⟩⟩,⟨⟨(R u80 Z399 80),Z1442,(R u98 (R u82 Z2586 82) 98),Z3934⟩,⟨Z651,(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128),Z4035⟩,⟨(R u18 Z985 18),(R (R Z2008 u111 111) u119 119),Z3221,Z4120⟩,⟨Z1259,Z2230,Z3741,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1325 82),(R (R Z2297 u47 47) u61 61),Z3841⟩,⟨Z497,Z1502,Z2681,Z3958⟩,⟨(R u80 (R u79 Z806 79) 80),(R u34 Z1810 34),Z2994,Z4058⟩,⟨(R u18 Z1082 18),Z2064,Z3489,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1388 u95 95),Z2341,Z3879⟩,⟨Z548,Z1540,Z2755,Z4006⟩,⟨(R u18 (R Z900 u2 2) 18),Z1893,(R (R Z3096 u59 59) u64 64),Z4076⟩,⟨Z1167,(R u34 Z2132 34),Z3589,(R Z4161 u117 117)⟩⟩,⟨⟨Z336,Z1423,Z2488,Z3918⟩,⟨(R u80 Z598 80),(R (R Z1632 u16 16) u64 64),Z2859,(R Z4023 u23 23)⟩,⟨Z951,(R u98 Z1944 98),(R u125 (R Z3175 u117 117) 125),Z4108⟩,⟨Z1217,(R (R Z2196 u47 47) u59 59),Z3642,Z1217⟩⟩,⟨⟨(R u1 Z423 1),Z1446,(R u55 Z2606 55),Z3938⟩,⟨(R u79 Z657 79),(R u98 Z1742 98),Z2922,Z4040⟩,⟨(R u82 Z1000 82),Z2019,Z3325,(R Z4124 u112 112)⟩,⟨Z1267,Z2240,Z3760,Z1267⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
