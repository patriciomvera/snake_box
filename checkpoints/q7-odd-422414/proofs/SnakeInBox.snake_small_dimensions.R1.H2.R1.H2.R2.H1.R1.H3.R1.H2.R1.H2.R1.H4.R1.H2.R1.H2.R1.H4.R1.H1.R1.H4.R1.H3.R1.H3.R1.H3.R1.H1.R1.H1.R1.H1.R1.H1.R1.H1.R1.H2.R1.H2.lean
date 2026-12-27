import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2501440 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906250925) (lf 696403) (lf 16712114393)) (node (lf 96216999387275) (lf 1482901) (lf 123709622509781) (lf 3309867)) (node (lf 963853893275631750) (lf 178126521466952) (lf 1013431976714764448) (lf 3309923)) (node (lf 56628540137479) (lf 14832738507) (lf 1941613) (lf 123155503644696))) (node (node (lf 13355835527) (lf 96218744414351) (lf 14832804051) (lf 137455329968316)) (node (lf 97317584773263) (lf 16711606425) (lf 9150562459341049888920) (lf 3391803)) (node (lf 3959644179) (lf 113812943986823) (lf 135805324288167) (lf 3244397)) (node (lf 3288670247) (lf 122609573945547) (lf 62129722695729) (lf 1523770))) (node (node (lf 2885787659) (lf 91882494582086001678942224) (lf 12617996333166656798742) (lf 1056865)) (node (lf 10403111059) (lf 103916399583387) (lf 14832803997) (lf 3342661)) (node (lf 8117288054694580748428) (lf 7047159881) (lf 136905372803303) (lf 3342709)) (node (lf 32438747488267) (lf 62128917192783) (lf 7852548147) (lf 113262180548666))) (node (node (lf 13624500363) (lf 3557187603) (lf 1777753) (lf 3457297)) (node (lf 1237015) (lf 103916399665309) (lf 53332555800609) (lf 3211609)) (node (lf 123705863905425) (lf 7181262859) (lf 58830516477995) (lf 3539327)) (node (lf 837765199746654346) (lf 132506252353741) (lf 16712130743) (lf 131955757547606)))) (node (node (node (lf 9799024774) (lf 1433647) (lf 679955) (lf 2056379)) (node (lf 113811198713999) (lf 30239992635415) (lf 136904298930391) (lf 3457327)) (node (lf 10330573015638421454868) (lf 14228750536) (lf 1859683) (lf 3457383)) (node (lf 96218610196615) (lf 15906513101) (lf 1639371844329504812) (lf 136349643374616))) (node (node (lf 7305658333200028598407) (lf 96768768655502) (lf 16443449557) (lf 134156258083004)) (node (lf 7674566190327676371080) (lf 136351657132200) (lf 1558297154291318810) (lf 3350935)) (node (lf 102814874558603) (lf 127008023109831) (lf 1108013067185963174) (lf 3441009)) (node (lf 1384615) (lf 113813078204559) (lf 13577380161132188991536) (lf 1884262))) (node (node (lf 2885902347) (lf 132503030849705) (lf 135804250415303) (lf 3227907)) (node (lf 14161240211) (lf 1126003273486450858) (lf 794719) (lf 3359055)) (node (lf 8117414157133615890572) (lf 13490512009) (lf 136904835915945) (lf 3449251)) (node (lf 10994520702001000833034) (lf 62128917192777) (lf 203417436438578) (lf 128655343566906))) (node (node (lf 112709673787531) (lf 102816485367955) (lf 53332287348809) (lf 3244315)) (node (lf 47832446984211) (lf 12685107357) (lf 106390194929471084095537184) (lf 3391835)) (node (lf 123156108083344) (lf 129206375243915) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 3288703019) (lf 123709085524113) (lf 1117028512710705334) (lf 131956428636256)))) (node (node (node (lf 4764852231) (lf 25841409253391) (lf 14228807826) (lf 16846332093)) (node (lf 927820697673220230) (lf 1396146124410372118) (lf 136903762043033) (lf 3244337)) (node (lf 119307280507017) (lf 56630687899719) (lf 1917155) (lf 3342697)) (node (lf 100617059360903) (lf 8707854109071898132620) (lf 15906726093) (lf 117658213859356))) (node (node (lf 92919001391241) (lf 3288719401) (lf 16443416725) (lf 2056415)) (node (lf 7674638256168252833928) (lf 33539064487963) (lf 6510321741) (lf 3506497)) (node (lf 102264984453258) (lf 963883583378350214) (lf 1908841) (lf 3359091)) (node (lf 15637815465) (lf 999913480378728590) (lf 132507057856689) (lf 131953073193006))) (node (node (lf 10403029131) (lf 797232803100295312) (lf 135804116164759) (lf 3350935)) (node (lf 86321931657363) (lf 1126002723126591642) (lf 778319) (lf 3490127)) (node (lf 6509830173) (lf 15638143177) (lf 132506789159081) (lf 3219847)) (node (lf 96218878664843) (lf 132505178595533) (lf 8121131061) (lf 123159127523406))) (node (node (lf 112711552966797) (lf 1482805) (lf 48934106505241) (lf 3260709)) (node (lf 100615582834835) (lf 4094042145) (lf 123710025212113) (lf 3178845)) (node (lf 1482921) (lf 128656686538890) (lf 138004481728715) (lf 126453501706256)) (node (lf 7315267629) (lf 8265082710607389065360) (lf 1693423836756607064) (lf 136354877866086)))) (node (node (node (lf 11208302727) (lf 1360112928808026126) (lf 6241853525) (lf 16443613373)) (node (lf 1187857) (lf 12282405017) (lf 136904298930377) (lf 3473719)) (node (lf 1269787) (lf 56630687883271) (lf 1612345848116297766) (lf 3457387)) (node (lf 819750800968704134) (lf 12322848423588720623630) (lf 132507057627309) (lf 131951865233436))) (node (node (lf 756688309946753158) (lf 3288702993) (lf 48934106587159) (lf 8658034785)) (node (lf 5570224147) (lf 1414163272302936090) (lf 123709890928797) (lf 3195205)) (node (lf 121506572230805) (lf 5436416071) (lf 66527500754985) (lf 3506547)) (node (lf 1400875) (lf 53331750412365) (lf 132506990739632) (lf 126456051843126))) (node (node (lf 11476787339) (lf 1080961228892078224) (lf 9076798002144061571222) (lf 3514795)) (node (lf 117110136348821) (lf 4094124061) (lf 14967038159) (lf 3424599)) (node (lf 6509830161) (lf 7181279307) (lf 1117020816129196200) (lf 3408255)) (node (lf 102816082649227) (lf 114912858284177) (lf 16443416757) (lf 136353267253326))) (node (node (lf 43433863553039) (lf 12685058227) (lf 66526963769417) (lf 3211559)) (node (lf 118209782161559) (lf 1441222253529661472) (lf 123709890961617) (lf 3440993)) (node (lf 30239724216359) (lf 6241787981) (lf 1126029664987136170) (lf 1245208)) (node (lf 11611234445) (lf 8855446076609772716176) (lf 136905775456473) (lf 11611234445))))) (node (node (node (node (lf 1138823) (lf 15906349229) (lf 5704933395) (lf 16712016089)) (node (lf 113809185431691) (lf 2007221) (lf 136903762043093) (lf 3326251)) (node (lf 963870385950048390) (lf 1679561) (lf 1013431976714698912) (lf 3342691)) (node (lf 10847144907794660253702) (lf 15906480331) (lf 62129722712141) (lf 126454038577176))) (node (node (lf 11208417415) (lf 792729753094504590) (lf 16443416787) (lf 137455329837244)) (node (lf 114910844559501) (lf 16711590041) (lf 6241804315) (lf 3506491)) (node (lf 3959644171) (lf 127008023060679) (lf 128108608413863) (lf 3342701)) (node (lf 7046766631) (lf 114912858300559) (lf 62129722499121) (lf 1687630))) (node (node (lf 1812062219) (lf 97318524526737) (lf 12617996332616565440534) (lf 3162371)) (node (lf 12013723795) (lf 138001260109995) (lf 14832738461) (lf 3162439)) (node (lf 8117414157133615939732) (lf 14027399367) (lf 132506789404873) (lf 3252619)) (node (lf 58827831894059) (lf 53331750412305) (lf 7852417075) (lf 117660227125306))) (node (node (lf 7453250302387237781643) (lf 3959873587) (lf 53332287348821) (lf 3162391)) (node (lf 47830433718291) (lf 12685107381) (lf 53332555735073) (lf 3277145)) (node (lf 88521156264080) (lf 12175328513094859710474) (lf 1630362445917470794) (lf 85771570872336)) (node (lf 1053944579064430763) (lf 123709085556881) (lf 16577781975) (lf 136353804124246)))) (node (node (node (lf 1105927) (lf 26941189349415) (lf 118211795902611) (lf 16846250171)) (node (lf 113811198697611) (lf 170427993702438) (lf 123709622509721) (lf 3506479)) (node (lf 119307280507029) (lf 1630279) (lf 7181492323) (lf 3506535)) (node (lf 127005338443943) (lf 14027432077) (lf 16175177963) (lf 1277980))) (node (node (lf 1122313) (lf 96218677297294) (lf 14564368533) (lf 1056863)) (node (lf 7674638247921714299016) (lf 136351522816152) (lf 1558297153620230170) (lf 3375425)) (node (lf 85772310036618) (lf 118211393151111) (lf 1044962122311188646) (lf 3457393)) (node (lf 15637749927) (lf 122609439694991) (lf 13577380161132188794928) (lf 1917034))) (node (node (lf 5033385995) (lf 132503030849681) (lf 119311441649815) (lf 3260675)) (node (lf 14161436819) (lf 1126003273486450842) (lf 6510338135) (lf 3408207)) (node (lf 1318945) (lf 14564335817) (lf 128108608430249) (lf 3473785)) (node (lf 10994736874783114616842) (lf 62128917192721) (lf 203416228479026) (lf 131953878499386))) (node (node (lf 95118293082253) (lf 102816619585683) (lf 66526963769431) (lf 3391773)) (node (lf 47832446984199) (lf 12685058205) (lf 106390194929471084095471648) (lf 3473755)) (node (lf 368681) (lf 129206509461643) (lf 130307900334251) (lf 113259361976336)) (node (lf 4094009387) (lf 132505178546321) (lf 2039929) (lf 136354475212896)))) (node (node (node (lf 2617434119) (lf 1360113478899417126) (lf 14363025554) (lf 16846266589)) (node (lf 927837190414786698) (lf 12282388631) (lf 136904298930389) (lf 3359031)) (node (lf 10805780617) (lf 56630687948871) (lf 1892455) (lf 3359083)) (node (lf 127005875364007) (lf 1695823) (lf 15906726061) (lf 123155772080156))) (node (node (lf 110511187435657) (lf 62125695688745) (lf 9003002018649834406036) (lf 2023647)) (node (lf 1204243) (lf 32439015923739) (lf 6510321693) (lf 3522881)) (node (lf 1286173) (lf 1035941177416278150) (lf 66528037642343) (lf 3391859)) (node (lf 1384585) (lf 999913480378695822) (lf 132507057660081) (lf 102266795671606))) (node (node (lf 11476770955) (lf 1080961229026328744) (lf 135804116066455) (lf 3416479)) (node (lf 117108257235091) (lf 1548349) (lf 6376054863) (lf 3244369)) (node (lf 2214797329) (lf 8560262142083443769480) (lf 1117024664621465800) (lf 3416479)) (node (lf 129204361732267) (lf 114912858316945) (lf 1675405039931916340) (lf 126457662455886))) (node (node (lf 918828891648401546) (lf 7852171315) (lf 66526426882073) (lf 3309861)) (node (lf 118207768879251) (lf 175925887369248) (lf 123710025212065) (lf 3318163)) (node (lf 1482925) (lf 5436448843) (lf 129207851638955) (lf 131951059927056)) (node (lf 7315365933) (lf 8855378520966094717072) (lf 1693423836756508760) (lf 131957099724906)))) (node (node (node (lf 13355786375) (lf 97318524510375) (lf 7852466261) (lf 16443482301)) (node (lf 82209907429036952849072136) (lf 16711606453) (lf 123709622395033) (lf 3506487)) (node (lf 32437539397651) (lf 12027736546106405347334) (lf 1612345848116068390) (lf 3506539)) (node (lf 1035923583082487942) (lf 12322848423588720590862) (lf 15906480301) (lf 136349911810076))) (node (node (lf 900812294115631238) (lf 7583703085) (lf 48934106488855) (lf 1056889)) (node (lf 5570256915) (lf 1414162721943142426) (lf 15101305037) (lf 3227973)) (node (lf 121508719763613) (lf 5973286983) (lf 66528037642313) (lf 3539315)) (node (lf 32438747504683) (lf 62127843434573) (lf 132506990543024) (lf 128655075131446))) (node (node (lf 13624270987) (lf 1466419) (lf 9076770979996205891734) (lf 3547567)) (node (lf 810733705035423890) (lf 4094074909) (lf 123160269340878) (lf 3473751)) (node (lf 88521223381137) (lf 7181295691) (lf 1117024664621220008) (lf 3441023)) (node (lf 129205167055019) (lf 132506252353743) (lf 136355885252788) (lf 123159664394326))) (node (node (lf 43433863536651) (lf 12148170901) (lf 53332287234073) (lf 3309863)) (node (lf 118209782145171) (lf 175930450772000) (lf 123709890896033) (lf 3490145)) (node (lf 56628540153895) (lf 7315529805) (lf 1062978719843958954) (lf 102264782405656)) (node (lf 15906218155) (lf 1728595) (lf 16712130793) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 15906218125) (lf 712787) (lf 1121531563521933528)) (node (lf 96216999387271) (lf 16443220149) (lf 119311441764505) (lf 3359023)) (node (lf 1253401) (lf 1745097) (lf 1013431976446263456) (lf 3359079)) (node (lf 10847144912192706764806) (lf 13758980237) (lf 62129722712109) (lf 128653061865496))) (node (node (lf 13355901063) (lf 96768768688294) (lf 14295916693) (lf 137454792966332)) (node (lf 114910844690577) (lf 16711491737) (lf 1558297154291384394) (lf 3522875)) (node (lf 10404224881745549475850) (lf 118210990497927) (lf 135805189808295) (lf 3285391)) (node (lf 7046832169) (lf 122609573945543) (lf 62129454063665) (lf 1753174))) (node (node (lf 2885804043) (lf 132503030849709) (lf 119311441748119) (lf 3187075)) (node (lf 14161207443) (lf 138001260044443) (lf 1008927826794610844) (lf 3211591)) (node (lf 8117414157133615939724) (lf 14564270279) (lf 132506789404841) (lf 3375481)) (node (lf 58827026554891) (lf 62127843434513) (lf 203417436569682) (lf 123157785346106))) (node (node (lf 42333143965709) (lf 3691405331) (lf 66526426882133) (lf 3277079)) (node (lf 47830433718279) (lf 103916399599773) (lf 53332287299617) (lf 3342681)) (node (lf 123156108116120) (lf 129206509478091) (lf 1630362445917470762) (lf 1179664)) (node (lf 1053937981860438154) (lf 132505178579089) (lf 16577781943) (lf 126458870415456)))) (node (node (node (lf 1543626759) (lf 26941189349391) (lf 14363033811) (lf 16846332141)) (node (lf 113811198697607) (lf 170427993702422) (lf 136903762043081) (lf 3522863)) (node (lf 10805780631) (lf 47834058006599) (lf 194620672491619) (lf 3539303)) (node (lf 100616656707719) (lf 15906611405) (lf 132507057873101) (lf 100066027552796))) (node (node (lf 84122371432583) (lf 1450033) (lf 16443482325) (lf 25636634718)) (node (lf 7674638256168252850316) (lf 1531963) (lf 1810525) (lf 3440961)) (node (lf 102265051635858) (lf 127007486173319) (lf 1108013067185733798) (lf 3482023)) (node (lf 1450153) (lf 999913480378728646) (lf 13577380161131920359472) (lf 1966192))) (node (node (lf 5033517067) (lf 132503030833297) (lf 135804116164807) (lf 3293443)) (node (lf 7748434236364146507923) (lf 1126003273486385306) (lf 6510338127) (lf 3440975)) (node (lf 2214830105) (lf 15638077641) (lf 136905372803273) (lf 3539321)) (node (lf 10994736881380184383498) (lf 101553310987325458780586000) (lf 2007157) (lf 136351925076026))) (node (node (lf 112710479126669) (lf 100067639189650) (lf 53332287348761) (lf 3178789)) (node (lf 10256632912558071889926) (lf 12684992669) (lf 106390194929471083827036192) (lf 3490139)) (node (lf 160532187676712) (lf 113263389532298) (lf 138004616011947) (lf 117657408552976)) (node (lf 3020251149) (lf 132506252353681) (lf 13872528070710125199448) (lf 128658296356966)))) (node (node (node (lf 4764917767) (lf 1360113478899417102) (lf 1744981) (lf 16846266557)) (node (lf 927837190414786694) (lf 12282290327) (lf 123709622493337) (lf 3408183)) (node (lf 14563877001) (lf 47834057990151) (lf 57731273482279) (lf 3391851)) (node (lf 127005338427527) (lf 43435743043599) (lf 16175177933) (lf 126454307012636))) (node (node (lf 110512261177481) (lf 3288719377) (lf 1761367) (lf 16779231454)) (node (lf 1812127763) (lf 1414163272303001642) (lf 12839366271999003951132) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 1035945575462789254) (lf 62129454243881) (lf 3424627)) (node (lf 1908905) (lf 999912930287337614) (lf 132506789224625) (lf 113261912113206))) (node (node (lf 13624254603) (lf 1080961229026328720) (lf 9076798002144061571270) (lf 3449251)) (node (lf 99516339658901) (lf 4094124085) (lf 15101321431) (lf 3359063)) (node (lf 53328528744465) (lf 1663051) (lf 1117024664621465768) (lf 3359103)) (node (lf 102815948431499) (lf 123709085573321) (lf 16712114389) (lf 128656685744206))) (node (node (lf 918828892453707914) (lf 7852236853) (lf 66526963769429) (lf 3326245)) (node (lf 100615582834823) (lf 175930450870320) (lf 123710025179345) (lf 3375457)) (node (lf 12081004712) (lf 6241755211) (lf 138004481532075) (lf 136349106503696)) (node (lf 11879686315) (lf 8855446076609906966672) (lf 136905775554793) (lf 136355146301546)))) (node (node (node (lf 10134610055) (lf 97318524510351) (lf 7852499029) (lf 15906611389)) (node (lf 97316511015053) (lf 12282306713) (lf 136904298930329) (lf 3522871)) (node (lf 32437539397643) (lf 118211393167559) (lf 1612345298024710182) (lf 3539307)) (node (lf 1035927981128999046) (lf 12322848423038629232654) (lf 1080994218401956012) (lf 1425454))) (node (node (lf 900812294652502150) (lf 7583703081) (lf 12617996333166656897094) (lf 8657969249)) (node (lf 10403094675) (lf 103916399648939) (lf 123709890863261) (lf 3260741)) (node (lf 121506572181645) (lf 7047028807) (lf 66528037642281) (lf 3277173)) (node (lf 58827026571307) (lf 53331750412361) (lf 132506722107568) (lf 131953610063926))) (node (node (lf 11476885643) (lf 3691421747) (lf 9076798002144061472918) (lf 3383707)) (node (lf 954862087250813074) (lf 4094009373) (lf 1843297) (lf 3490135)) (node (lf 123705863938201) (lf 5302214667) (lf 1925227) (lf 3473791)) (node (lf 129204361715851) (lf 123709085573265) (lf 16712130791) (lf 126458199326806))) (node (node (lf 43433863536647) (lf 16443154611) (lf 66526963769369) (lf 3162411)) (node (lf 118209782145159) (lf 630857) (lf 123709622460577) (lf 3514795)) (node (lf 30239724199943) (lf 7315628109) (lf 1126029664986939562) (lf 113259898847256)) (node (lf 12685025453) (lf 5839167571) (lf 136905641238745) (lf 12685025453))))) (node (node (node (node (lf 1204363) (lf 8707709976289488486540) (lf 5839151123) (lf 2056427)) (node (lf 113809185431687) (lf 1499191) (lf 123709622509769) (lf 3440943)) (node (lf 48930482233367) (lf 1745101) (lf 1013430876934635680) (lf 3424615)) (node (lf 100617059377319) (lf 14832771277) (lf 1639370194860736556) (lf 131951596797976))) (node (node (lf 13356032135) (lf 96768768688270) (lf 14832836821) (lf 1126034063100707004)) (node (lf 6493974569610265067656) (lf 100067639099544) (lf 1558297154291384346) (lf 3277117)) (node (lf 102814874558611) (lf 127007083520135) (lf 1108013067185963206) (lf 3375473)) (node (lf 11879653543) (lf 114912858267791) (lf 13577380161132188991568) (lf 1835104))) (node (node (lf 5033287691) (lf 97318524493969) (lf 122610110881991) (lf 3195139)) (node (lf 12013756563) (lf 846779546229620890) (lf 1826911) (lf 3342667)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 136904835915977) (lf 3424633)) (node (lf 58827831861259) (lf 62128917192781) (lf 203417436569650) (lf 126456320278586))) (node (node (lf 86321394720907) (lf 102816619602099) (lf 48934106603545) (lf 3375385)) (node (lf 47832447000599) (lf 12685107373) (lf 106390194929471084095537232) (lf 3359067)) (node (lf 123156108116112) (lf 113813212455051) (lf 1630362445917274154) (lf 95667175669776)) (node (lf 1053944578930204810) (lf 132506252353737) (lf 16577650871) (lf 128657893703776)))) (node (node (node (lf 2617368583) (lf 26941189316623) (lf 117661972979858) (lf 16846332125)) (node (lf 783705509597364358) (lf 170427993604118) (lf 119311441666201) (lf 3211569)) (node (lf 10268893321) (lf 56630151028807) (lf 1884387) (lf 3309929)) (node (lf 127005875314855) (lf 15906480269) (lf 132507057873069) (lf 102265050841116))) (node (node (lf 110511187370119) (lf 3288719405) (lf 14832803989) (lf 2056439)) (node (lf 7674638256168252850312) (lf 33539064487979) (lf 6510321749) (lf 3473729)) (node (lf 102265051635850) (lf 127008023044231) (lf 1108012517094375590) (lf 3539313)) (node (lf 11879653513) (lf 936862535504150670) (lf 132507057856721) (lf 2031736))) (node (node (lf 9597722763) (lf 132503030800529) (lf 118211661586583) (lf 3326211)) (node (lf 1220629) (lf 9224218816401005428890) (lf 778327) (lf 3457359)) (node (lf 2214830097) (lf 14027399305) (lf 136905372803241) (lf 3187075)) (node (lf 102816082665643) (lf 123709085573325) (lf 8121131093) (lf 117661569302606))) (node (node (lf 112711552868493) (lf 102266662445202) (lf 66526426882121) (lf 3195173)) (node (lf 10256777027746147745798) (lf 851282596235411612) (lf 123710025212121) (lf 3539291)) (node (lf 1417385) (lf 128656552321162) (lf 130307900137643) (lf 123154966773776)) (node (lf 4094042157) (lf 8855446076609906966728) (lf 1693423836756607080) (lf 131956831289446)))) (node (node (node (lf 9597689991) (lf 1360113478899384334) (lf 7852433491) (lf 16443613405)) (node (lf 927837190347636870) (lf 1107986125593821334) (lf 136903762026649) (lf 3424567)) (node (lf 7969714099905612644488) (lf 56630151012359) (lf 1612345848116297798) (lf 3441003)) (node (lf 127005875298439) (lf 12322848423588720623686) (lf 16175177901) (lf 128653330300956))) (node (node (lf 110512261243017) (lf 7583703087) (lf 48934106587207) (lf 8658034801)) (node (lf 3422740499) (lf 1414163272303001626) (lf 15101305045) (lf 3178821)) (node (lf 121506840682651) (lf 1646665) (lf 66527500755017) (lf 3473779)) (node (lf 15637749897) (lf 1712209) (lf 132506990739664) (lf 123157516910646))) (node (node (lf 10403045515) (lf 1080961229026295952) (lf 8191327264458147414166) (lf 3482023)) (node (lf 117108525703317) (lf 4094124077) (lf 15101321423) (lf 3408215)) (node (lf 6509830169) (lf 5302231115) (lf 1080992019110232232) (lf 3383707)) (node (lf 129205167038635) (lf 132505178595529) (lf 16712114357) (lf 131955220676686))) (node (node (lf 1171471) (lf 1482931) (lf 53332287332377) (lf 3162407)) (node (lf 118207768879239) (lf 175930450870304) (lf 123710025179297) (lf 3408225)) (node (lf 1368103) (lf 7315497035) (lf 1126029664987136202) (lf 85772107743256)) (node (lf 12684992683) (lf 8855446076609906933904) (lf 136905775554777) (lf 136355548954736)))) (node (node (node (lf 11208351879) (lf 97318524477583) (lf 14564368595) (lf 137455329968348)) (node (lf 88520417992841) (lf 16711606441) (lf 136903761928345) (lf 3359035)) (node (lf 3959660571) (lf 127007486189767) (lf 128108608643239) (lf 3178861)) (node (lf 1384489) (lf 114912858300615) (lf 1974385) (lf 1490998))) (node (node (lf 1138699) (lf 7583703057) (lf 12617996333166656897046) (lf 1056881)) (node (lf 12013707411) (lf 103916399648923) (lf 15101304989) (lf 3293509)) (node (lf 6936696433977169445004) (lf 7047094345) (lf 13282196226605859799080) (lf 3309941)) (node (lf 58827831877675) (lf 62127843434569) (lf 1085497268139327664) (lf 136351656640566))) (node (node (lf 13624369291) (lf 3959857203) (lf 9076798001593970114710) (lf 3211535)) (node (lf 954862087519248530) (lf 11658617006051033448476) (lf 53332555800657) (lf 3539287)) (node (lf 123705863938193) (lf 58829174300683) (lf 59930565173323) (lf 3506559)) (node (lf 129205167022219) (lf 132505178595473) (lf 16712130775) (lf 128657222615126))) (node (node (lf 9961593089371192508422) (lf 1548469) (lf 103971162662587912732344344) (lf 3244331)) (node (lf 819738705199775878) (lf 696397) (lf 1013431976714764496) (lf 3539297)) (node (lf 56628540203047) (lf 14027432139) (lf 1126029114627145898) (lf 117657945423896)) (node (lf 11879686285) (lf 5839167571) (lf 16712114409) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d9e11f82370ecd 0x1fe61e084cd072d 0xec23fdc34b0611 0x1c123fec3b50686) (w 0x1d2434347ff8eae 0x200623e87828d0f 0xec2401c7570d55 0x201e044880587a6)) (q (w 0xbec359c65b0d65 0x1fc440087e49013 0x202e3a487469003 0xbec2f7880d8d5a) (w 0x204611f82fa901f 0x1be2409c48f0611 0x1d1e27687470e92 0x14cc2f648158be2))) (q (q (w 0x19743aa862c902f 0x20663ab86f48cbb 0x1bd440dc7570ea9 0x207e276881d8c5a) (w 0x1a7a410c7ff0e89 0xf2c3b2469f8eae 0x195c38448238f5a 0xa5a413c51d104b)) (q (w 0x206c3a248298352 0x1a1640186849037 0xeca415c1ab0ab5 0xdfc3fd482d803a) (w 0x1d5c393482f8766 0x18b42d687551063 0xf4c1ec83089067 0x1aec3a18720906b)))) (q (q (q (w 0x8aa2c3c3010b0e 0x5fc109483783b6 0x20ee11b82fa9073 0xeca41ec75f0c59) (w 0x76c3d0483f8616 0x20bc1da48418f3a 0x210e26487a6905f 0x1e84422c1c30429)) (q (w 0x1aac17d48478f3a 0xd1c29185589093 0x21361b383ac9097 0x213e2de83890b71) (w 0x8ce119853d0b51 0x21461a1834b08b9 0x2132382c8310e09 0xf4418448318c62))) (q (q (w 0x1882426c3430666 0x1aaa429c1f703f6 0x162c2db48558d3e 0x21663a186ba90af) (w 0x18d242dc1930a51 0x162c2bb485d8bce 0x21861ed850490bf 0x218e17486090595)) (q (w 0x1bea432c5e30c69 0x219e35886fb8dfa 0x1412367c72d0d9d 0x19043d3486987ce) (w 0x21b637e86d090d7 0x195434b486f8d16 0x1b9e3ab86e68cab 0x196435148718dea))))) (q (q (q (q (w 0x1a863a986a08d47 0x1f12351c6a30dd9 0x194436048738c82 0xc2243ac6750602) (w 0x12ec25b887787aa 0x21ee280850510f3 0x18b243ec3290759 0xf3c281475b8eb6)) (q (w 0x126c24a83090976 0xc2243fc4d710f6 0x204a440c4bb096e 0x64c1124813890a) (w 0x221632b86889107 0x4b609780070259 0x1e8a097c3cf0611 0x1d5c349488789a2))) (q (q (w 0x222614786ab0d27 0x1b6234dc6590d35 0x1d5c36a46d98e92 0x40a445c7450dab) (w 0x1cb43ae488d8182 0x85c344c62d0d12 0x1a3632d868c911f 0xa5a448c6d90d99)) (q (w 0x11ac3d748938326 0xc0244bc7a7112b 0x194433a48998d6e 0x1ccc2e4465182da) (w 0x182431a46538ca6 0xb2c02e82c88ceb 0x22760ec80089137 0x227e30581db0af9)))) (q (q (q (w 0xada450c6a10d29 0x135c31a48a384c6 0x1b263ab86c8914b 0x1ba2453c3e71101) (w 0x1b5e36b86e98ea6 0x1eba454c8a70f59 0x18ec3f148ab8c76 0x22be1cd87a2915b)) (q (w 0x22c63d386390f5d 0xbca459c5950b75 0x22c1d948899112 0x1a1e3438696916b) (w 0x1a2c32c86d1115d 0xeb402d808e8cb3 0x1d24366468b8766 0x1b3626787a48d2f))) (q (q (w 0x184368c1930455 0x22c1d983b1066a 0xbe44018754915f 0x14cc28d48038c5a) (w 0x10bc09c80de916f 0x142c3d54139817a 0x22ee28587e69173 0x89a45ec27b01bd)) (q (w 0x230604588bf83b2 0x1162461c84d0b79 0x231e24288c58816 0x16ec2dc834d0ab1) (w 0x1d7e37e875e9193 0x232e1a583510b79 0x16b4466c6570e55 0x17c2be8510919f)))))) (q (q (q (q (q (w 0xf5c2a1835291a3 0x7dc101857c91a7 0xc1418383f891ab 0x1c4e3ab871287f3) (w 0xbea46bc32d0765 0xfec22b48d9846a 0x1cd63a4873491b7 0xecc1da837f06dd)) (q (w 0x14c02c80a691bb 0x1cc63ab873091bf 0x94239dc65b0e75 0x96c1644757835a) (w 0x6d41a948e18372 0x23963a285f291c7 0x9dc473c27f0595 0xada475c62f11d3))) (q (q (w 0x23b613182f710aa 0x19b4477c74f0c85 0x714478c16d0002 0x173c2f848f3837a) (w 0x1cce3a9873291eb 0x1f8a47bc1c30431 0x1f7247cc7f10bc6 0x1f7647c85dd0bbe)) (q (w 0x1a1610a868505f1 0x190e32286430001 0xeca322c3430669 0x19141d848f9804a) (w 0x142c2b44645876a 0x23f60fa81e691f7 0xc2247fc2630519 0x196c352490187ae)))) (q (q (q (w 0x1f3c2ef87d88cb7 0x240e0bf851c8d4b 0x15fa482c6570d31 0x15fa483c05d00be) (w 0x17ca484c05900b6 0x162c2bc490b8a66 0x195e32b86ae921b 0x1caa487c1db044d)) (q (w 0xb4c31146578cae 0x2284145472b8b9a 0x24462c5861e9143 0x143a489c5dd0a1d) (w 0x10a42ed49158bca 0x204c0798456922f 0x246e2e686229233 0x1cb438c491d895a))) (q (q (w 0x1894142861e923f 0x7dc0fe82269243 0x24960d382269247 0x147414589050e11) (w 0x187c14285da8e13 0x70c2b349058c4a 0x1c563a98714924f 0xf5c1d949298d2a)) (q (w 0x24b62d9859c9257 0x16da497c65b0569 0x8b42de49318a86 0x24d621686249267) (w 0x13fa49bc5310a2d 0x8b4114493987b6 0x204631588109277 0x1dce3d882350ee5))))) (q (q (q (q (w 0x1dca3d8c209046e 0x18ac48547738ece 0x11641a283329217 0xa0c314493d88be) (w 0x25060028410927f 0xed23a4c7490e0d 0x9c22f49438652 0x109c18449458046)) (q (w 0x1a7439d85ca928f 0x25260b982588e77 0x16dc2dd81b10ab1 0x253621483089297) (w 0x253e24084870611 0xc224a8c32b08bd 0x96c14b49538932 0x242c410851892ab))) (q (q (w 0x24ee49d85ac9043 0x95612b816f04a9 0x155a12bc4210821 0x4ba4abc605036a) (w 0x6a40cd495987aa 0x1ada4adc2970337 0x1ade180800111de 0x23be22c84210a01)) (q (w 0xc224aec0c90821 0x107c208495f87ce 0x8422f845d12c3 0x14141c3850092c7) (w 0x21d643a816c92cb 0x259e281834b0a01 0xcc24b4c4290c3d 0x6d4302496b868a)))) (q (q (q (w 0x18b440d85f092db 0x25be40e84e89037 0x12944b8c6e90eb1 0x178c28749738c5a) (w 0xd5c1ae86b692eb 0xd341a1852c92ef 0x25ee244845892f3 0x13fc280815f07e5)) (q (w 0x172a4bec307060a 0x16f2159c5690566 0x2164369497f8a82 0x1ada1e6c3cd0602) (w 0xc22203c40707fa 0x16f2369c49b092a 0x17cc11688598a62 0x124c4a9498185f6))) (q (q (w 0x257e1f0895e92a7 0x129438c872d0dd5 0x7440ba46eb8ad2 0x1c660ca818b0012) (w 0x232c2dc85990611 0x9f414282c89307 0x11f43a385f2930b 0xca422f47478a66)) (q (w 0x2494115498789b2 0xecc00f868a924b 0x17c02b83b09313 0x129c43884e89317) (w 0xd942c88576931b 0x1a6e34d86dc931f 0xf042d34991851a 0x2656259896e9327))))))) (q (q (q (q (q (q (w 0x265e0c785450a51 0x1b724ccc3bd09d9 0x18b23afc62d0ebe 0x1b0418047598eb2) (w 0x266e2d786048d83 0x1d563aa881909cd 0x1c162d387050a2d 0x1d8236ec6fd0db9)) (q (w 0x18b415d88198cb6 0x1a7635a869c933b 0x1ad6316828d0ec2 0xedc2d3499f81ce) (w 0x115401284589343 0x26960ab896e9347 0x269e1d880210759 0x269a4d4c0250769))) (q (q (w 0xccc22a49ab87b6 0x269c19a49ad9346 0xf042d549af875a 0x26ce24484fe9363) (w 0x26d61c6838909fd 0x145a4dbc99b09fd 0x6a429449b98a66 0x14a24dec5491377)) (q (w 0x27062a489bf831e 0xcc235dc6bb0601 0x270e2938529004e 0x14ba4e2c32d0a5d) (w 0x1812415c5271056 0xd542be49c78a82 0xd944d749c98372 0x1afe35f83009397)))) (q (q (q (w 0x14fa4e6c1f10b0d 0x68e28b851d0346 0x1bb23aac7550c59 0x206431646ed8dfa) (w 0x206606b84328dfb 0x15e42bb806106d9 0x1bf637e82b6939f 0x129a34bc6970e0d)) (q (w 0x1412383c62d12e2 0xe5a4b8c503084e 0x135c49c49d18626 0x274e19484549273) (w 0x22f24eac5410b6d 0x136443e48bd817e 0x271e2ee89c690fb 0x26ca4c3c5e3130d))) (q (q (w 0x18dc40b49b389aa 0x231e07988c6902f 0x2542469c31f11a5 0x135c4d5495189b2) (w 0x27062f089c09357 0x21ea119c6370465 0x17744de487b89ae 0x25f625c897c937b)) (q (w 0x1d1a264c4c91319 0x18ec42447478c72 0x19363268000931b 0x2327c64f0001) (w 0x192400046478c8e 0x632580008c93 0x5b2325c66d02d9 0x19c40b6466d8cde))))) (q (q (q (q (w 0x5b6339816c8cdf 0xc02338c6b90601 0x1d8431643018d7a 0x18b63ae862c8ce7) (w 0x1982335c7530cd5 0x1d3c36146618e5a 0x198e3a786628d73 0x19f233bc74f0ced)) (q (w 0x1d44323467d8e9e 0x19b63a8866c8c8f 0x1922338c7510ce1 0x1d0c35d46498e86) (w 0x639280008d77 0xc02337c7250cdd 0x1bcc32643018e4a 0x1af637986be8c9b))) (q (q (w 0x193a341c6a90d05 0x6ac425464f8d52 0x1afe1c4892c8d53 0x2342361c003115d) (w 0xd6c4e846f380ba 0x1cb616c82f68e4b 0x21d23a1c38d0b75 0x79229bc5370a72)) (q (w 0x3144ad474f80ba 0x19743554751800a 0x17c4445843e8ea7 0x1d862ca894a8ebb) (w 0xeb4425c05b06dd 0x80c2ce488b8766 0xc3435b48af8c46 0x14ec43a48d1862a)))) (q (q (q (w 0x27463a982fa925b 0x1c0a207c0c5081d 0x57c28147038c9e 0x276625e83e313af) (w 0xbe24edc05903c9 0x20342f949dd8d56 0x8b429889df85f6 0x25da4f0c5bb0b6e)) (q (w 0x39c3ae49e38812 0x1294376870a8ebb 0x1c2e1ad83130a2e 0xeca4f2c75305ed) (w 0x279e02d8003066a 0x27ae4d789e986de 0x188a4f6c4050e0d 0x7c00449ef85d2))) (q (q (w 0xc54186897693e3 0x27ce2e685c4862b 0x1c424fac6bd0e1d 0x162c4e749f78c9e) (w 0x27ee2f2863493f3 0x1b6a381c7030a19 0x142c21e8563123e 0x27f6202835b0626)) (q (w 0x187a4ffc27f02e9 0x28062ea88af915e 0x16b2501c5d50c3d 0x1d4232bc2fb0cae) (w 0xa1431247518196 0x51405e80dc850b 0x104422f4a058292 0x25ce1ad8972940f)))))) (q (q (q (q (q (w 0x1d52504c3810aed 0x130c18447558782 0x28363128a0b8982 0x25a2507c6510e45) (w 0x28464828969884e 0xbda509c2b30955 0xedc4a54a1582ae 0x11540628410942f)) (q (w 0x150c2934a1988ba 0x287630586349437 0x149a50fc5110a4d 0xd0c2db4a218646) (w 0xd342dc4a23868e 0x8b417d4a258b76 0x28a607c845c944f 0x28ae1bc8375072d))) (q (q (w 0xe5c023800d0c9d 0xbac0ba4a2d8736 0x28c6380850c945f 0x2732519c3850151) (w 0x14cc2d385ad06fa 0x28d6185845c939b 0x28de1be83750ac5 0xe62388c6510e21)) (q (w 0xd1c2944a3986aa 0xcbc22e4a3b8a5e 0x9e41364a3d8bc6 0x290616882cd147f) (w 0x290e1a5835110ad 0x77c522c1290599 0x29260798008948f 0x257c2814a4b81ee)))) (q (q (q (w 0x293e189843c949b 0x1402528c1d70599 0x294e26a8a4d0902 0x295618283431431) (w 0xc142f183231431 0x2966521886894af 0x143a52dc5cd1035 0x162c42b89cf0a86)) (q (w 0x1cac17b4a5d8c0e 0x1d0252fc81b0e57 0x177431a4a618ca2 0x1bfc35982f694c7) (w 0x207640e84ea94cb 0x187a533c0270331 0x299c2934a698b2a 0x9dc1374a678a52))) (q (q (w 0x29b60cb8a6b852e 0xc22537c58d0aed 0x120c1844a718a9a 0x151c2934a73891a) (w 0x17742a38a2094eb 0x149c1a289c29443 0x127c24b830894ef 0x109c1c387fa893f)) (q (w 0x29e62c685b68ff7 0x189253dc1ad02e9 0x5d253ec59311aa 0xb9c3124a7f854a) (w 0xb8c3114a818b26 0x31c1364a838bae 0xb24543c2cd150b 0x1d6c39a85c49513))))) (q (q (q (q (w 0x2a3629885269517 0x181c2c982ed0c49 0x2a4628489bc951f 0x5d2549c60714c5) (w 0x6b42dc4a95853e 0x2a662c58a978a9e 0x94254dc5d702e9 0xe044d94a9d83ea)) (q (w 0x14244e74a9f86fe 0x2a8e4af88569543 0x2a9617582ed02e9 0x2a9e2ef84d51431) (w 0x18d24f1c40113c5 0x10145274aa98c0e 0x29e64af8a78949f 0x1d6a3afc75f149d))) (q (q (w 0x9342df4aab8e6a 0x2abe1018622955b 0x1882558c06b014d 0xca42934ab38b2e) (w 0xeb41a289ae956b 0x2ae60d08874956f 0x1a3e120866d0d1d 0x20b6195882d08b9)) (q (w 0xc2455dc5d512ad 0x2aee1828aba957b 0x21c55fc0830011 0x172c13985d29583) (w 0x9342dd42738b8a 0x28041844ac38b1e 0x280e50183089403 0xc6a562c0c30595)))) (q (q (q (w 0xc6e21f843d002a 0xc24563c5911209 0x181c4884ac98c0e 0xc1418e8a189597) (w 0x2b3e02c83b0959b 0x29ba568c36b0afe 0x34c0664a6f86ca 0x8ec11e865081a7)) (q (w 0x14e40bd851895a7 0x2b561c089468a73 0x16da402c3651009 0xf442a0887d0706) (w 0x2b661b283ac95af 0x272a480c3d11201 0x25a418449cb8606 0x1bfa56dc58b1486))) (q (q (w 0x6b42de4add9012 0x21f442583b295bf 0xc74445484b8652 0xcfe19f851695c3) (w 0x15a2571c32d0769 0x65c4e241c7838e 0x65c196852c95cb 0x117406289d295cf)) (q (w 0x2ba619485e309b2 0x261e06480c1130d 0x2bae29383511055 0x2bb618385951209) (w 0x29d2577c59702e9 0x69c0cc4af1863e 0x2bd61c4830895e7 0xbea57bc3070b39)))))))) (q (q (q (q (q (q (q (w 0x1aac27685f30b4a 0x1d6c32e86fb1016 0x101421f45a5907a 0x2bee202843c95f3) (w 0x1400e841108ad 0x1a8c15c4afd8d16 0x2b264408ac895ff 0x222a580c3451115)) (q (w 0x2c0e18183451486 0x2c02582c5df1599 0x12a2583c30315b6 0x1fec3024b098dce) (w 0x12644404b0b8c3e 0xae2586c5050a06 0xe342db4b0f8cb6 0x177c31a4b118612))) (q (q (w 0x2c561e789529627 0x187c58bc5fd0b6d 0x8043104b198b2a 0x2c762f086349637) (w 0x129a58fc38500e5 0x3140044b21823e 0xcac22e4b238046 0x2c9e0ec82cc964b)) (q (w 0x852532c2d914c9 0x122c22e4b298372 0x2cb60ed82d09657 0x20ba467c533119d) (w 0x2544195845d083e 0x12f425c8308965f 0xbda599c4ff1663 0xf944594b3585aa)))) (q (q (q (w 0x8bc118816c9167 0x201e1b28806966f 0x2ce6166827905a1 0x277632e82d913b9) (w 0x2bca59dc4b70c49 0x1892579c01f043e 0x2141144b3d85d2 0x2d061258226967f)) (q (w 0x2d0e30581db0599 0x89a5a2c5b50451 0x177450f4b47848a 0x14845a24a1f8a82) (w 0x2d1604583b48a43 0x2d26492819d0455 0x8aa13cc2790c45 0x18925a5c22911fa))) (q (q (w 0x92c1144b4d8c12 0x103e20f840e969f 0x1b5e25586d70879 0x15fc2bc838306d9) (w 0x140a5a9c62f16a3 0x49c0a14b5587ba 0x18bc59e4b5785d2 0x2d660448228967b)) (q (w 0x277e11b853313bd 0x522292c5250339 0x6725adc145017a 0x62c1124b5d8356) (w 0xb3406382c896bf 0x2d8e0fe85ba96c3 0x8aa5b2c6f509d1 0x14442974b6782ee))))) (q (q (q (q (w 0x2dae263863496d3 0x9b25b6c3d70759 0x16042d54b6f84fa 0x1154591845c96e3) (w 0x5bc12288c89647 0x2dd61bf83f096e7 0x29025bbc0c30011 0x1845a44b7983b2)) (q (w 0x2dee1d983b10652 0x149c29781ab0331 0x2dfe131828a96fb 0x2e0616c814f05f1) (w 0xcac4a8841f08b9 0x2e0e2848568883f 0x14ba450c8a1056d 0xd2408b4b858652))) (q (q (w 0x2df61948b7c970f 0x29aa5c4c3fb0b95 0x98c2e4419b8336 0x2e36287857a9717) (w 0x14425c7c68d0425 0x82c15a4b9186d6 0x9fc1534b938516 0x7c5354b9592da)) (q (w 0x118451a4b978336 0x7c010852e946b 0xc0c4288ae09733 0x24ae190892a90a3) (w 0x21625cdc5410a51 0x182430f4859876e 0x2e7e2cd8624973b 0x70c5d0c50b0ac9)))) (q (q (q (w 0x2e9618f88809747 0x299a5d3c32d16d1 0x5dc4aa4ba98a22 0x2eae1c0836e92ab) (w 0xcd249bc9370c09 0xd1419a4bad868e 0x2ec630388a4975f 0x16da5d9c50b0b8d)) (q (w 0xe0c2bf4bb58a9a 0x1e43b24bb78af2 0xc4c1cd4bb98f46 0x2ef61e285ac9777) (w 0x264a5dfc58f0af1 0x24bc33949938c7a 0x2f063268680925f 0x15c4f84bc38392))) (q (q (w 0xb1a4f8c227044a 0x2d844f84bc584da 0x2f260e78bc7859a 0x2f2e310842d0bb5) (w 0xcb40144bcd8c4a 0x2f4651d8330979f 0xb225a9c91516a5 0x6a41124bd384fe)) (q (w 0x2f2c5404bd5835a 0x2f2e17385930c0e 0x2a225ebc30b0a5d 0x24d42ed4bd985ce) (w 0x2f6e0178116926b 0x2f7611581d31695 0x15e25efc59716e5 0x2f8630381d30b26)))))) (q (q (q (q (q (w 0x2f8e0e789230599 0x117419983050821 0x2f4e13b8bd297cb 0x16f25f2c96117c9) (w 0xf2c3a34be792be 0x644535415582aa 0x1d1e2c585b88797 0xa5a5f4c35b072d)) (q (w 0x2d425f5c5e70322 0x1cd42e44bed8c16 0x2bc1c5807497df 0xe342ce4bf1814e) (w 0x2fb60ed8bec97e7 0x5d25fac1db0afd 0x2fcc3114bf797aa 0xa0c5fcc62117e7))) (q (q (w 0x6260c48b3e97f7 0x73c0ec800902ea 0x214040800897fb 0x2ff65fe822717ff) (w 0x6e41ad857d0f55 0x1e7403c82150732 0xf8c1f483089803 0x7401182289807)) (q (w 0x9241228174980b 0x1e9c59d895e980f 0x22042624b3b8c82 0x30262168a0b070e) (w 0x7ec318862510a6 0x74c5df4c0b83ee 0xfd418183f6981b 0x136c208845a87eb)))) (q (q (q (w 0x1400e83050c66 0x6a411480590122 0x8d43ce822d17aa 0xd0c57786010eca) (w 0x17fc2dc838907e2 0xfde141822d07ea 0x17ac14183050bb5 0x304632089d0981f)) (q (w 0x892609c8430f4e 0x15640ba81931816 0x16542dc81b50552 0x1e7460783f507e2) (w 0x1d94609822d046a 0x304a1fac5eb0506 0xfd61fa87af07ee 0x79a1fbc3c109d5))) (q (q (w 0x2f54607c22900b2 0x304e0d681a902de 0x305611b85330b51 0x305e126824f02e9) (w 0xe5a60cc033022d 0x2caa448c43d1122 0xa144884b2b89aa 0x302431242858b16)) (q (w 0x15042dc49118c42 0x1b2451c8c009813 0x13ac37f86f50d1a 0x1e745dc81590c82) (w 0x210c1db822d048a 0xf5c3d183e70f4e 0x12b451283eb0eca 0x2892364c5970c4a))))) (q (q (q (q (w 0x1b262cb86c903fa 0x1a140e18a7d0f55 0xfc45ba8641070e 0xb9c3d082d30f4e) (w 0x2ee4176878b029e 0x1b244888765046a 0x221c32e43f18b2e 0x17544558b810d56)) (q (w 0xfc4440895f0c3e 0x1d9417387a1046a 0x1b2448882ed0f16 0x147c11243f18b2e) (w 0x7f42dc81f7177e 0x257c2ea8b731222 0x1e7436488810c3e 0xe62342c59707e2))) (q (q (w 0x13441ad883d10da 0x28e403b82269473 0x175445586850f56 0xedc440895f0c3e) (w 0xfc43ce87a303ee 0x165c364891103fa 0x1bec25984ea87e3 0x1e9c3208685907a)) (q (w 0x53c1db83f11086 0x2444176878b0eca 0x13aa1f8c5970d92 0x190451cc4b314ca) (w 0xfc41ed88430f4e 0x1e2c1db8765029e 0x244417387a105da 0x28e21f8c5970d92)))) (q (q (q (w 0x210c3d3864102a2 0x1e843c583f107da 0x1b2448882e705da 0x18821f8c597076e) (w 0x1b2630485d705c6 0x158c0f783731571 0xbec17b84eb0a32 0x1acc37a8825123e)) (q (w 0x19cc32e862d08f6 0x1de40a8864112de 0x210c13888b90546 0x16f429887ab09ba) (w 0x105421389c70f52 0x4cc26e84ad098a 0x2f4c3a788e89473 0x28e444087a694fb))) (q (q (w 0x16f42a68a0b0f16 0x1824541838d0bae 0x28e6364858b0b02 0x19040ab846d103d) (w 0x177c15187a50ef2 0x22a430288430f4e 0x167c1db85af0ff6 0x55c2368b649573)) (q (w 0xa8c3bc86410cba 0x26925b2c4dd1086 0x269626e88430c82 0x12b42ef8b650f49) (w 0x55c56e84e896cb 0x118424f87790c82 0x13744218b650c0a 0x79256ec4ad0bae))))))) (q (q (q (q (q (q (w 0x2f4c0b1805d0496 0x18cc15188eb10d2 0x220424c84bf0c0a 0x8b42d88add0f4e) (w 0xe342c58ab91472 0x18242eb8a830d92 0x28e62a78ade91d7 0x207255cc59f1152)) (q (w 0x16fc59d8157076e 0x186c15281ad0ef2 0x12b42a7896d0c2e 0x16fe55c87a71086) (w 0x16fc30dc7fb1471 0x1de423689a48b7f 0x16fc2ef87a5054a 0x16fe2568ab90f4e))) (q (q (w 0x2b760ab82a50ef1 0x1c3c13984370345 0x11a418086bd0e7a 0x13ac40f83750832) (w 0x1ccc37a856315ba 0x1d6432e8825123e 0x17ac2cf86410c5a 0x16f42dc8581076e)) (q (w 0x153c3a387ab1172 0x1e9426585dd0f52 0xba40b143758bbe 0x14042ea8623054a) (w 0xdd43d3895f07da 0x18cc2a786090b7a 0x10de4af84fe86eb 0x18242df81ad06e9)))) (q (q (q (w 0x54432089e486eb 0x1e2c42187a70997 0xb4c17489530e1f 0x17dc30f86230b2a) (w 0xdd630485bf06ea 0x1ac437d84b309d1 0x1e2c320815705ee 0xa9416982e90ef2)) (q (w 0x210c23086090c46 0x8d43b245f789ba 0x22e455585c68e7b 0x16fc30085f69557) (w 0xf8458c45f78c12 0x16fc2fb87a712a6 0x11543d245bf8c12 0x11b454583f507f6))) (q (q (w 0x207c45c834307d6 0xedc48087a90612 0x16e42de85290b2a 0x210c3d3864102ae) (w 0x6b4288877917ce 0x17342ea81a9054a 0xdd42df8a9912da 0xdd647581750a9e)) (q (w 0x1e7c3d482631555 0x14440d4829f0a52 0xfd62e6854f1532 0x1d1c0308c0703c1) (w 0x2aac2c585790aee 0x17743cf87a904c6 0xfd431785e11226 0x1e842e6854f02e2))))) (q (q (q (q (w 0x1374421864106ea 0x98c320899e87eb 0xa943d287790b7f 0x1e841fa896d0bbe) (w 0x210c1ba829f0f3e 0x196410b43f589ba 0x2ee4189817f046a 0x1e94443879d0eca)) (q (w 0x1ea460983b707da 0x271c56585bd0bbe 0x6b45f385d512da 0x1e8c2a7829f0f3e) (w 0x10da2fbcab91272 0x17dc3d346598baa 0x172a1fac37507ea 0x1a5439985f7880a))) (q (q (w 0x98c2c5828d1172 0x1e94310877901ce 0x177c13f82a30f3e 0x1e84302862f0bc2) (w 0x23ae2eb89c70f52 0x188c3148631136d 0x2e24219499f9102 0x22e4184873504c6)) (q (w 0x2b2c31485950eb6 0xb6408f88ec936f 0x55c4db8a0b0f16 0x267c42187a70c82) (w 0xa8c14d87790f3e 0x1ea413f82810bf6 0x23ac2a685d7138e 0xdd43d083f502ea)))) (q (q (q (w 0x1e9a2fdc60307eb 0x11842ca8953134a 0x16dc1518779095a 0x186c0ba48eb8ff6) (w 0x186e2fd83f511d6 0x1e9c3208157103d 0x127c4a987791086 0x11840d685b90b2a)) (q (w 0xfd40ba8adf076e 0x9fc31445fb8bf6 0x16fc3cf48eb8bae 0x188a2dfc7a10536) (w 0x210c2df48ed84fe 0x254c3d287790f4e 0x23ac2ca8a73093e 0xdd41fa861b0bf6))) (q (q (w 0xfd645c87a886eb 0xc222dfc35b0951 0x1419945fb87d6 0x156a30dc4111432) (w 0x267e30181b506a2 0x85a4d2c1c30ac9 0x11cc3ae49b790de 0x2aae25686248ebb)) (q (w 0xc2255cc3f10b75 0x17c0984add8a8e 0xf7404483b095bf 0xe044454b3b89ae) (w 0x2d9631889af066a 0x2dd650582ed0c51 0x18b25c4c1571821 0x1e02413c50b104e)))))) (q (q (q (q (q (w 0x1faa600c46b08e6 0x3006600878908da 0x30463ed847d0efd 0x89a60dc47d0ef1) (w 0x30761a685570b6a 0x307e182830707e5 0x1f8e6008c110fc5 0x26b2600c0fb0011)) (q (w 0x892608c455068e 0x108c2084c2180b2 0x12dc2ce86289847 0xd3c01d4c25860e) (w 0x30a623587a4984f 0x17842f38c2b8f5e 0x30be07c87a4985b 0x8a25bdc08b16f5))) (q (q (w 0xe3c0394c219842 0x50c0a4862500a2 0xc0c36988689863 0xe644e487aa9867) (w 0x2ee41e18847042a 0x210c3ce87650f46 0xfb45dc49c989ba 0x6ac1144c3587b6)) (q (w 0xdbc3fe4c378362 0x1a0c3634c398606 0xee1a4803a8d07 0x1b1e3b281590f4d) (w 0x141261dc05500e9 0x17641844c3d929e 0x310621a86cc987f 0x103a35fc2010d7d)))) (q (q (q (w 0x32412b440f888a 0x2c7e02a8b1e9887 0x2a0a55ac5e31569 0x17745784a838c12) (w 0x250e26c894295e3 0x274a292c0270a49 0x182c52349d389b2 0x2a063038a80948f)) (q (w 0x107a622c3d71769 0x133c57c441f89b2 0xa16303828495f3 0x1c925f5c0fd17d5) (w 0xd2c52a472589a2 0x293e2688a4e94ab 0x2b32416c4d91059 0xd2c5814acd89b2))) (q (q (w 0x2c1626c8b049607 0x2f2a1fbc63d07ed 0x18dc60a4bcb82e6 0x28563208a14982b) (w 0x2b6a425c4d91095 0x13443af4adb8c0e 0x256e2f3895a8ebf 0x21425bdc00316f5)) (q (w 0x18f43aa485189b2 0x1b5e26786d68eab 0x1c2a448c4d31121 0x18ec4f0470b89a6) (w 0x260631d898093c3 0x24e04980030129 0x2e1204ac5e313a5 0x133c57d49d38bc6))))) (q (q (q (q (w 0x2bee2468b04899f 0x2dea1fbc4cd07ed 0x1c5bc4b0589b2 0x2dee31f883a96f3) (w 0x1d525bec5e316f9 0x13444b94755899a 0x29761818a5c92e7 0x27f2597c4d9165d)) (q (w 0x18fc4ef49fd89a6 0x273631b89cc93bf 0x133a5c2c1fb0b39 0x142c28c4c478daa) (w 0x312e0fd81e69893 0x312a626c56f00c2 0x8a2625c2251842 0xdb2627c07702ee))) (q (q (w 0x74c2884c5186fe 0x64c0c388c898a7 0x315e030864498ab 0x156a62cc05d13e1) (w 0x2b262dc5291476 0x12cc3c541f983f2 0x15dc03081e098bb 0x22c0044c5f8af2)) (q (w 0x23e2631c08d18c3 0x1b5457c48f9811a 0x2f4429746d58dea 0xc1b5864497a3) (w 0x311e62386f498cb 0x15a2633caf90fb5 0xc141994c6986b6 0x182c0ed8bc698d7)))) (q (q (q (w 0x2ae62cb8ab898db 0x4aa637c42308b1 0x3040954c71800a 0x308400e809098e7) (w 0x74c1124c758452 0x31e61c7807498ef 0x15da63dc0890155 0x1de263ec5bb0746)) (q (w 0x18245e64c2f985e 0x31fe2cb8624979b 0x32062cb89351565 0x5d2641c1fb0591) (w 0x19bc3534c8584ce 0xb3402f812a8cdf 0x142c4dc46a796c2 0x135c27e8ab6990f))) (q (q (w 0x322e29985ee9913 0x2b8e319808d15c5 0x1b02646c0850455 0xd6c3d54c8f95a6) (w 0x324e30486209923 0x171a64ac60b0af1 0x5cc5fd4c979172 0x24d46494c998c5e)) (q (w 0x117c1a289469937 0x13fc3d3494788b2 0x49c0948008993b 0x32862398af8993f) (w 0x9fc651c2e702e9 0x329e25084fe994b 0x324a654cbeb1801 0x2f4c5444bf397e6))))))))) (q (q (q (q (q (q (q (q (w 0x2fce3048bf29957 0x182464d8af70bb5 0x2fcc1418af797e6 0x32be1fa85c6995b) (w 0x1de2658c321075d 0x10143854cb381f2 0x32d606080088e17 0x1e8a65bc6dd15f1)) (q (w 0x2f4c5fb4cb98626 0x32ee14d8a9497ef 0xe72473c60911cd 0x2d8265ec83d10da) (w 0x5fc3da4cbf839e 0x142c3854cc18fa6 0x2436303890c8e17 0xa2a661c54114cd))) (q (q (w 0x142c0bf89a51252 0x105c4fa492984c6 0xcf40d2853f06ee 0x14742b485cb0b8e) (w 0x70c49482130a32 0x247c41288850a16 0xa2c34a87330d32 0x89234ac17f04c6)) (q (w 0x5d234cc1770372 0x18e440e49f58506 0x331e31c881e998b 0xc00f81e7044d) (w 0x332e08f878a9993 0x2dfa666c17f16fd 0x70c0bf82130d0e 0x1edc3e287e70fca)))) (q (q (q (w 0x85443783988d0f 0x2e3e5c7867290df 0xbe2667c3df0b79 0x1240e54cd1846e) (w 0x22c2669c2b5056e 0x1b746334cd58bae 0x2e2e2028b8a98cf 0x1fda66bc1ad04a5)) (q (w 0x94a66cc63f0c76 0x6be05680a9035e 0x128266dc2a314fd 0x2bfc2544cdd8852) (w 0x81410080ac95ff 0x90c123817499bf 0x266623c899899c3 0x6124e2c1951389))) (q (q (w 0x6161098215001e 0x22671c0130305 0x49c1654ce5824e 0x192c33b818499cf) (w 0x33a604388d6830b 0x89a2c3c37d0b0d 0x20445f4ceb83ba 0x33b648f8564917f)) (q (w 0x2f42677c08b044d 0x6441144b999732 0x1a741454cf1811a 0x2c3e587867299e7) (w 0x141267ac69d16fd 0x2ef267bc4d707ba 0x5dc1114cf9847e 0x33f61e786d299f7))))) (q (q (q (q (w 0x282a67fc5450e8d 0x34062cb8625144a 0x16ac27585811555 0x1abc35888cd0df6) (w 0x323e1e38c8e9a07 0x13fa5aec01f16b9 0x105c2e94d0592b2 0x341e33b864a8ba7)) (q (w 0x342652684930a01 0x522685c5cd1595 0x12546014d0d8856 0x1bf2687c5010a06) (w 0x1d1c60946fd84c6 0x18dc6454d11836a 0x34562988cce9a27 0x16ec465838d0611))) (q (q (w 0x345e0bc828a871b 0x139a430c4d710c1 0x70c4974d1988f2 0x346e4a98504925f) (w 0x347625c84bd12b2 0x140c28284bd12a5 0x34862ea89009a3f 0x174e2e385d30b95)) (q (w 0x348e09181210c99 0x275a692c58b0b75 0x109c1c649d787da 0x349e1ed85bc871b) (w 0x5d2694c8810a01 0x16645384d2b8a9e 0x17ea538c5bb0b7a 0x29c653885fb87ca)))) (q (q (q (w 0x1882696c06b0159 0x9246884d2f84fe 0x34be1418d2e9a23 0x2442698c50b0b95) (w 0x22699c5bb144a 0x282c2624d3581e2 0x17940da89be9a6f 0x34e63a9883a937f)) (q (w 0x162269dc3eb1261 0xddc2c44a0f941e 0x150c1f585bc9a7b 0x265e2f289969a7f) (w 0x174a6a0c2371005 0xfac52e4d438e82 0x14cc4194d459416 0x1d6438a85689067))) (q (q (w 0x15441844d478a16 0x249e1ad89269a93 0x352e44084f114b9 0x343a6a6c9530a01) (w 0x257c68f4d0f82c2 0xb940ba4d4f8972 0x7645224d5185c2 0x333a6a9c631148b)) (q (w 0x22426d4d558a8a 0x35660fd82cc9aaf 0x1e726adc08d0451 0xc2c1d74d5d8452) (w 0xb7e33782de9abf 0x2dba337c08b1249 0x76c6464d61818e 0x80c0fe8c08991b)))))) (q (q (q (q (q (w 0x27b608c89ec9ac7 0x226a6b2c08d0455 0x4dc165489b8c62 0x236209dc6310276) (w 0x35a632e8d678d56 0x16f26b5c0bf04d9 0x35b61ef854f049e 0x73c6b7c243044d)) (q (w 0x35ce07387789ae3 0x2fbe3ad843917dd 0x35d612381870451 0x1ca6bbc2a31509) (w 0x3440f281470b22 0x189413681fb000e 0x2fbc35a4d798c62 0x5d442985cd0f3e))) (q (q (w 0x2a1412d8631059a 0xa8c152817505ce 0x1bfc35988d8950b 0xa8c6bc84ad09d2) (w 0x18c417482cd0f3a 0x2fbe0a5815b0eca 0x2fbc4cac9950f15 0x1e9c542814b1aee)) (q (w 0x18940fd8a7e950b 0xba409d82c91506 0x27b4165413b8c62 0x35043d649ed8c62) (w 0x27b416982e706ea 0x1e9c3ce878b0966 0x4ee0a58a850276 0x4ea4f6cca31135)))) (q (q (q (w 0x223a09dc86b0542 0x4ec3d2488f82fe 0x2474274413b89b2 0x1ac440586fb0be2) (w 0x11ac46c86ad8d5a 0x56c17487af0eca 0x4ec458814b0c62 0x34543d646b18f3a)) (q (w 0xbec41d85f3045a 0x1bfc37c86b31016 0x1e2c23584b309d2 0x52c35881670f5e) (w 0x4ee09d88b10f3a 0x59e256891b0b91 0xa74358c29902e9 0x18c41738c828df3))) (q (q (w 0xb8c1418c928dff 0x1e9409d87a69237 0x7ec543413b89b2 0x209a542c63102e6) (w 0x792543c17f0626 0x2fbe31882c91136 0x294631882e714a1 0x3562641c3c1103d)) (q (w 0x31fa68ac63105ce 0x35663188d4185ce 0x20ea68acd151935 0x18c411b83c11a06) (w 0x206c48e896e9077 0x15442de4d038c62 0x26c611b89b09aef 0xb9c3188d1502e9))))) (q (q (q (q (w 0x345614e829902ea 0x4aa6bcc6311511 0xccc22d4d7b80ae 0x52c6b487649afb) (w 0x35fe3d386410f3a 0xf962dd83e50989 0x2acc2cb824d0baa 0x1eb2262c6311ab2)) (q (w 0x131666d84c51076 0x1e8c26282e714fd 0x19040ad814b0546 0x10b41f244c58f4e) (w 0x18c455985971ab2 0xb6c32843e5849a 0x11e41dc82f70d82 0x8bc11886b308ea))) (q (q (w 0x27443398d03198a 0x1e743d7878b0966 0xb4c4f2483b9162 0x1e9c458883b1ab3) (w 0x35fc0ad84c50f46 0x4ee09d814b0f3a 0x326a262c6410fb5 0x1bfc37c47db9236)) (q (w 0x1eb455c83749077 0x246e318822d046e 0x279263fc2ed18fd 0x56c3c58c9b85b2) (w 0x1e9c3d086411afe 0xb3209dc13b0296 0x1bfc0ba4b299652 0x35fc54281749aff)))) (q (q (q (w 0x5d40eb8a88950b 0x2a143124d7f8c62 0x34b61268d2c950b 0x35fe15282a31afd) (w 0x207437483730951 0x2f3a6c0c4b10eb2 0xb407a8087032e 0x360e0358144979f)) (q (w 0x15e2638c00318e1 0x32144734d8583ae 0x18c45424d8782ea 0xe4c26d4a859506) (w 0x34b61ef8d2c9b13 0x130c505849f1831 0x1ac17680d116b6 0x363603681409b17))) (q (q (w 0x2b7a6c1c2ed1b05 0x2e7a6c7c39116b6 0x364617686310986 0x190431886ad05f5) (w 0xa2c47082188d5b 0x18c468083e491c3 0x1a26344821887cb 0x34e26c9c2d90ec5)) (q (w 0x93c6aa4d398c76 0x339e1358ce69aab 0x36561278551199d 0x18c416982f11651) (w 0x172448e84a69653 0x24426cbc631080a 0x18c41db83d916e2 0x366603380a896e3))))))) (q (q (q (q (q (q (w 0x2f5a470c63111c1 0x163c1034bd78a12 0x26ea103c06b03ae 0x5124ddc633036a) (w 0x96c1454d8f9b1e 0x18c45c781b90592 0x197a6cdc6730d3a 0x3a46cec07f0c8e)) (q (w 0xb2412d829101d6 0x18c45c781b9008a 0x4926cfc6730d3a 0x129a092c6490cd2) (w 0x2e62324c4a913c6 0x18c45a846698c66 0x172c2af84a493c7 0x1eb414484ad0b52))) (q (q (w 0x15242a08443150a 0x14bc294830b0a62 0x1eac3198511080a 0x1cd40bf87a902ee) (w 0x366c36e86ed0e4e 0x35fc41e865d0eb6 0x14b43d445498f4a 0x2a16319817702fe)) (q (w 0x14c45428d9f11c1 0x1d1426785f30616 0x1974346869d0dba 0x1ab40ac8673107a) (w 0xe4c2a487af08d6 0x152632087a509b6 0x1d8e0a881590ec5 0x1e843cf85490f39)))) (q (q (q (w 0x12b441d86248a93 0x18c46cb84a704b6 0x46468a48e1880a 0x1cd441e86ed11c2) (w 0x1e9432082a10eb6 0x1f6e31887da91c3 0x15262a488e10f41 0x5d460581f503f1)) (q (w 0x2ee43d482a51442 0x2e3c10a817f00ee 0xa8c2888d790372 0x1364339868d0f3e) (w 0x238652d862283f3 0x288631884ad09c2 0x2ca403d807d0249 0x25cc25481190176))) (q (q (w 0x274417a81511442 0x1acc34681f90f5e 0x190441e86730dda 0x1e8c3d5835b0f42) (w 0x5fc3d440bb89b2 0x296e1de8d1883f3 0x1ec35a80b50249 0x4641658b2904b6)) (q (w 0x5f417a8a5b0c92 0x1acc34681511442 0x27446cd86ed0df6 0x1904318883d0ce6) (w 0x2ec6bf87af0f42 0x13643d187a10f3e 0x1ea44cb81748177 0x99c3d688b91902))))) (q (q (q (q (w 0x160441d89b10ac6 0x1c9c48f85110fb6 0x1904318865d0c5a 0x1eac1ad82a10f56) (w 0x49626c87a30f42 0x19743d687271361 0xa843ed85810b16 0x1e843d180bb024a)) (q (w 0x1e74320854909b2 0x216427340bb8276 0x1bec3a28a210be6 0x49641e865d1a06) (w 0x246c3d7854988d6 0x8dc3d6822d0c82 0x19263ce80bb0f4a 0x1f6e320846b0be5))) (q (q (w 0x24422a4c6410a91 0x1d1c692858b069a 0xe745eb87a89077 0x82c107817f0ad2) (w 0x1a7448f828b02ee 0x20f4339862d10da 0x1eac5f7835b04b6 0x1e7c1f2883b0c66)) (q (w 0x1eb411686410c62 0x1e8c11a8765046e 0x2ae437c43e589b2 0x19243d087ad07ca) (w 0x18c405d822d046e 0x1acc17a40bb8f3a 0xb4c320867307cb 0x1e2c0a889e48c93)))) (q (q (q (w 0x1e8416982e90c82 0x98c2fb40bb8176 0x337c0198a0c9077 0x283603586310152) (w 0x3446c5888d027d 0x2dc450680871582 0x1c9c17d86c700d6 0x1e8c339865d0d66)) (q (w 0x223648d86411b12 0x2acc2cb85ff0b6d 0x18c444687ad07e2 0x5444ee488d99b6) (w 0x246c446878b13bb 0xff418d488d8c82 0x192c32886b90d82 0xb541fec5330a7a))) (q (q (w 0x1f6c1e483c705ae 0x1acc3a284e705ea 0x197451086dd0df6 0x1ab4320883d0ce6) (w 0x1ea2506cd8908d6 0x2e3c284851514ce 0x162c3d581c3134a 0x1f6c31085310b02)) (q (w 0x1d1448f85cd049e 0x1974316881b024a 0x11ac32086330c62 0x1ab43638a0d0f5a) (w 0x15243d646ad88d6 0x1e94356822d046e 0x4ec3ce888d0f5e 0x142441d413b8176)))))) (q (q (q (q (q (w 0x1ab632089dc8a93 0x223611680770159 0xf241e383fd0be5 0x1bec36e846b09ce) (w 0x190432e8745107a 0x17b4119892c87fb 0x188c31285cd0b02 0xff425684b1095e)) (q (w 0x1d14393846b0c62 0x305a119c6410cba 0x25bc36381250532 0x12b447043fd8c82) (w 0xe4c11987ad07fa 0xb5c320846b0c62 0xa843d784db05aa 0x190433986b305ea))) (q (q (w 0x8dc09287ac8467 0x11ac3208233045a 0x1e943ce82a10f5e 0x24ba092c13b0176) (w 0x246c324413b84c6 0x1eaa119c79d024a 0x14c43d687470276 0xbd43ed822d046e)) (q (w 0x19cc32e86b30e8a 0x4ee3d7879f0c82 0x221fec3df0b75 0xa740ba45ed80ce) (w 0x132c3c582eb11c3 0x8b411b87ad1572 0xb4c09d86310c92 0x2ec3d2879d0466)))) (q (q (q (w 0x98c5c94125824a 0x1e7c14e89fe8277 0x8dc3d68ab90276 0x196c34e8631045a) (w 0xb4c17a82d30ce6 0x4ee32086730d66 0x1894512842d1a6d 0x1eaa119c6310c42)) (q (w 0x16042c5842d924e 0x1eb43b288b30466 0x8ce1168237046a 0x14245058a3b07e9) (w 0x16042b481770c4a 0x70c493835b171e 0x247c31986310f56 0x9344e444cb8c5a))) (q (q (w 0x18c41ba858b1a02 0x130c55085c68c93 0x160431086250b9a 0x98c32487ad1362) (w 0x190431882a10f3e 0x192626c87a3055a 0x162c3128d451391 0xa0c49a491b8c62)) (q (w 0x1eb44d885810c42 0x1e2c26586491236 0x18c409d82330d5a 0x1a3441e886d055a) (w 0x247c32e87270ce6 0x19043ad87350c5a 0x1e7409284d90f46 0x98c45040bb8176))))) (q (q (q (q (w 0x2ee05d87a6824b 0x4ee1858a8d1325 0x2422119c1f502e9 0x16544ea44cb8a1e) (w 0x1ab60d882328c93 0x1fb248dc17f1891 0x31a2496c7d5149e 0x35c2ed49358a16)) (q (w 0x277601181169393 0x14b2506c52d0a1d 0x226c0954a2182ee 0x55c3bc489b8596) (w 0x2a16185852c94b7 0x1de206ec0bf01b9 0x32c2546c7a508da 0x162c62f4aa186de))) (q (q (w 0x2ca64848c649567 0x2d4614a844f0a5d 0x20aa291c5230b79 0x2bae1948aeb14ae) (w 0x1d4453580270335 0x2dc6194845c8ea3 0x2fe2472c65d11c9 0x14cc4724b1b9636)) (q (w 0x2f5e194882e9727 0x2fbe48b8c6f0bb5 0x21f42dd83831115 0x26244e94c0b8652) (w 0x317e317861e9313 0x23ea637c60913f5 0x6c429448fb8386 0x15fa658c5e5031e)))) (q (q (q (w 0x1e43ec4cdf8d4e 0x81463c4d018eea 0x2ee26380ba98f3 0x32625ddc4d31775) (w 0x13445f44c9984fe 0x33e631f8cf897d3 0x81a266c4cd1331 0x181c5594207849a)) (q (w 0x2ace26c8bd69333 0x330a5ebc1731901 0xd2c5834c818bba 0x205631c8814960f) (w 0x2a1a661c4d71a39 0x134465e44d389a6 0x2bae26c8aea950f 0x133242dc5e510b5))) (q (q (w 0xb9410344cd8c72 0x134626885be840f 0x23622dfc63f1361 0x18ec4e848d98c76) (w 0x27461268a709363 0xe62538c5e315d5 0x17945544aeb8786 0x340e2cb85ba997b)) (q (w 0x1de268ac30b06a5 0x32e43d44d1988e6 0x347665b883c9973 0x128269bc25b0bed) (w 0x14024b8c50512e2 0x2932686c4b91a1a 0x2c026a2c501092a 0x12dc440887b12b2)))))))) (q (q (q (q (q (q (q (w 0x35fe1db89709603 0x316a6c4c26b0011 0x1f126c5c5e50326 0xec23e1c7c308d6) (w 0x253c4774d97843a 0x2622477c3e31806 0x1eaa4c4c32907b6 0x366e5dc8847908e)) (q (w 0x8926cfc8810c49 0x36860c38c0f981e 0x1fa26d1cb930f51 0x36963fb87e108d6) (w 0x21d23e1c7c30f99 0x14da43ac5d10b9e 0x5dc45b4da78ba2 0x255428e4da98616))) (q (q (w 0x11741fd830b0b96 0x33aa4aac5e708b2 0xf045dd4ceb8102 0x84e11b82129777) (w 0x256a6d5c3b71abd 0x26326d6c26b01f6 0x36be32e879d046e 0x29aa6d8c6ab16f5)) (q (w 0x31926d9c2970196 0xb9c6c34c658106 0x226dac609059a 0x18241748a4519ce) (w 0x36d40ea8d8699cf 0x347668e87a49b0f 0x34726dacd890595 0x18bc0cd4d1d88d6)))) (q (q (q (w 0x20c1b583b09b6f 0x36ee5058d829b73 0x282c6c18a2f0285 0x3446c1c0310066) (w 0x20cc2728b929b7b 0x1e7411b8daf0f52 0x169c2af89cc9b5f 0x14cc25584a709be)) (q (w 0x11622afc47908ea 0x118423587a50bce 0x36be6d787ac9b7f 0x1f3c3c884b307ed) (w 0x7646ac82cc8f23 0x5dc5354d598c12 0x117418587a9116e 0x11f43d285e71966))) (q (q (w 0x1c6d1846108d6 0x5d26e0c75b0e92 0x35646e04dc38062 0x19143c84d599b5e) (w 0xc2c2af89b88f23 0x179c22c845d07f6 0x11ac23e8c2f0f22 0x1bb43a48b9308c2)) (q (w 0x20f43ad86f50e4e 0x262c3e9455f8cba 0x12cc66283b70782 0x464094855f0f2a) (w 0x35646e0805700be 0x36d416982f68abf 0x1e4632e86ab0c12 0x36fc22e8da91b65))))) (q (q (q (q (w 0x1e942f3800901f6 0x1d245c9846108d6 0x157c3c887a90eb6 0x3246df85a49ab3) (w 0x35642af80090182 0x35660a8878a8abf 0x11ac5c94ce799ce 0x28d45c94da98f4a)) (q (w 0x14cc53581770a36 0x37062f3875b0e92 0x36ee2478dbb02e9 0x61c28d830b08ba) (w 0x1374363814b02ee 0x296c07c85e71ab2 0x36a407c8dc09b8b 0x339e3d48a5b19ce))) (q (q (w 0x370630482e91b69 0x2e4c6e28db31b7d 0x1d246d485e70532 0x296c07885330eb6) (w 0x1c6ac8dc10f52 0x339e2af8daf19ce 0xc2c1168cfb0a35 0x1184272845d0b5a)) (q (w 0x36a42f380f91726 0x19743ad87270e92 0x1743d48a5b0a66 0x33946ac44e580ae) (w 0x3246df8da299cb 0x339c27280090182 0x14da272c55f1b5e 0x285459a88e505ae)))) (q (q (q (w 0x1eb22afc65d0d56 0x1cb2272c7af09ca 0x10c40a34ce78d56 0x222a67dc5db00a6) (w 0x18241858b2915da 0x1b741db84ad099e 0x1e8c41e8cc712de 0x1ea43d2846b0ebe)) (q (w 0x2552594c4e50a1e 0x1cd4230847d1966 0x22e43ad896f0e92 0x25563d485e7143a) (w 0xb34311817119f5 0x1e2c30482e91b0e 0x2ca44aa84ad0966 0x2b3e0308ace92ab))) (q (q (w 0x34c2594c0811681 0x25543c84cfb880a 0xbec11688c28f23 0x293c3d147538ea6) (w 0x222c4aac7a91187 0x3841858db715da 0x1b740038af9099e 0x20f466383b7095a)) (q (w 0x1e443d2846b12de 0x157c3d04a4f89ca 0x12bc07c855f8ef2 0x1c0cd896f0962) (w 0x66a698c7a90bce 0x179c698847d1966 0x293e3c88007149e 0x66c3178ad112a9)))))) (q (q (q (q (q (w 0x384235850f000e 0x331c36e83b715f2 0x25563d2846b107a 0x24f2568c5e71551) (w 0x2b444aa4be597ca 0x22d24aac791149e 0x1eac41388c30616 0x22c567822a916b)) (q (w 0x1b7445a88c302ee 0x331c3d483b7107a 0x1ea245ac7a508d6 0x12c425780f90abe) (w 0x289c113455f92de 0x157c5f2808b159e 0x179c0038cc7076e 0x293e32e86ab116a))) (q (q (w 0x1d6c3a488b90a39 0x29ac18581770f52 0x118423e8cb308ba 0x22d42f38007149e) (w 0x243245ac9550f22 0x143c4aa88b503ba 0x1d8418448b589ca 0x2602428c8510ec3)) (q (w 0x13944aac7450d56 0x197437a84ed076e 0x24340fb8bd69303 0x252a527c6071332) (w 0x222c1d683030706 0x1e94235898095a3 0x61c63e82289a63 0x2bb40ba836d0492)))) (q (q (q (w 0x181c2c58577050a 0x24ce49982fa98fb 0x361e18383d10ec1 0x102c6d986a90ea5) (w 0x26042308dbf08ba 0x34c42f3800901f6 0x1d4e27288b50f22 0x1e4612481870449)) (q (w 0x22d632e86ab14bd 0x260648681f71331 0xaaa52fcb271b69 0x9f413c4b278352) (w 0x9f642e87a484f3 0x1d4c00481291329 0x368c09389949b47 0x182413e49958ea6))) (q (q (w 0x1f4a13ec99508d6 0x24b446184ab06b6 0x4643d28645080a 0x1d4c098805715be) (w 0x9f441e86ed0dba 0xec42af8be49187 0x1d4c098805715be 0x179c13e881f076e)) (q (w 0xbac314455f9186 0x27c40ba86bf1187 0x29ac0cd818717be 0x10444c5842300ba) (w 0x30bc6df8be51886 0x11ac3d285e708fa 0x1d4c2af8131025a 0x24ca0cdc27d09ca))))) (q (q (q (q (w 0xedc2f382970d52 0x139432e881f0d56 0x30422f8dbf018e 0x66c0648d310bce) (w 0x2c2437a419b8ea6 0x31f423584ad09d2 0x2aa41aa85e70f4a 0x293c483857716e6)) (q (w 0x4640cd86070b16 0x9f4272850f0ea6 0x17c02b86448337 0x157e1d1836c84fb) (w 0x1d4e3d584d10f45 0x2b4405483490669 0x1e8a496c3df0106 0x24b4499c7a90ebe))) (q (q (w 0x13743638d5900ce 0x11ac0cd84e50296 0x2e1a496c0090f4a 0xf7c5688335068a) (w 0x3c4068846b1266 0x296c3638d590f4a 0x52c27284dd125a 0xb84470492d8336)) (q (w 0x293c30582071b6a 0x1e94235893318ca 0x296c28784e5125a 0x66c6ac84dd0d8e) (w 0x137460b86c6840f 0xf7c04180ad0532 0x52c0048be500ce 0x3e46ac84dd0d8e)))) (q (q (q (w 0x36ea496c5e714b6 0x360c08b8299053a 0x81c49680d101f2 0x137452d86c71ab2) (w 0x81e0cd814b09ca 0x3392496c0c712b5 0x45a4cacd590252 0xcd41a28349017a)) (q (w 0x293c13e8ad10012 0x11ac49980e107be 0x143c0a587a51a3a 0x265426e86c714b6) (w 0x2f941ef898a8693 0x179c26e86c70012 0x3e44968a5b01f2 0x13941038a5b0692))) (q (q (w 0xf7c42842078336 0x22e463487a28693 0xf7c3ac87150f56 0x20467581b9015a) (w 0x35640a58b2900ce 0x1374363824b0f52 0x24b66e08d5890a3 0x133c04483df107d)) (q (w 0x1b1c3d28c291266 0xfec509483f89ba 0x22e43d1893d06b6 0x2aa446383490f56) (w 0x1ba438a883f0bce 0x1d6c3ac86d90e6a 0x2407884dd0d8e 0x214449687a114b6))))))) (q (q (q (q (q (q (w 0x13940cd82070f52 0xd2662c800881e3 0x213408a8089015d 0x117c22c893d118e) (w 0xcd236cc24b0bce 0xf7c1d980af0066 0x52c3d289330112 0x1374363824b14b6)) (q (w 0x3040648dbf0db2 0x296c363824b0692 0x66c0a584dd01e2 0x1ebc078c4e5040e) (w 0x81e0d682588337 0x2d2a1a4c197174d 0x254236cc191011a 0x221c20f80050822))) (q (q (w 0x107e36685e701fa 0x13fa41fc00512c5 0x213642184c71102 0xbdc4088d930ed1) (w 0x1b342f38b6a8ed3 0x21462438acc9023 0x210c55d89591099 0x36cc0bb8820925b)) (q (w 0x103e2308533081e 0x131c4188c0108bd 0x221c366862f083e 0x1ffc3a2890a9043) (w 0x2564410830b1372 0x12042308887129e 0x1eac285840f1086 0x1b343d486090c0e)))) (q (q (q (w 0x89c3b9440f8c5e 0x16c0308657045a 0xf741db85330c56 0x13fc3d485010296) (w 0x3ec0048843110e 0x1eb4207845d083e 0x1b34408862f098e 0x2d143b386568ee7)) (q (w 0x117407d80090ee6 0x14cc366862f0c56 0x221c27f83dd076e 0x103c280814b083e) (w 0x204426388430f5a 0x248c4ff46578f52 0x1d446d98629030e 0x1d46366844f0846))) (q (q (w 0x5d42ec88c302c5 0x3084113818703a2 0x3e400487b10f3a 0x8b43a8845901f6) (w 0x1ffc2c087270b5a 0xc2c1d389b90e0a 0x181c3d5850b0cae 0x1b34317862b0c12)) (q (w 0xf741db87a90a66 0x107c44384ff12b2 0x20443d6840f0a02 0x214444084c71086) (w 0x1b34408862f110e 0x1224496440f9086 0x221c428840f0f5e 0x210c408862f0d9a))))) (q (q (q (q (w 0x195e3158768881f 0x122424084870ec1 0x2b34426470587b6 0x103c42183db0e0a) (w 0x58a207c6cd0bce 0x76c12847518542 0x103e20788868ecf 0x26223b4cae90011)) (q (w 0x274c0c98c0b0142 0x2b64288882b14a6 0x1224243894f15aa 0xca41d9805b0ed2) (w 0x107c42184c710fa 0x221c366840f0bca 0x253c1c48a10883f 0x17945a847738912))) (q (q (w 0x2aa42884811812a 0xca44a7845d1022 0xf3c20785e5098e 0x1b34421841f110e) (w 0x202c39585ee881f 0x18ac39787290d66 0xe0c57985ba883f 0x21f44e98ab31096)) (q (w 0x1cae207879e8e53 0x253a405c365129d 0x202c43e894b0b1a 0x892410c939090e) (w 0x2dfc3d04831845a 0x3fa426c1771097 0x274c22e8023021a 0x103c263832915d2)))) (q (q (q (w 0x177c4218489110e 0x15c445248c38d9a 0x43407f801d1286 0xca457488c308ba) (w 0x210c244840f098e 0x15c644386cd0bbe 0x1ca6288872914e1 0x892491c7051085)) (q (w 0xd542b481b9144e 0x5fc185879d075a 0x1c4c28c89b902ee 0x1d343a286b30ffe) (w 0x248c3d6890b0a66 0x52c39487a90a16 0x13fc28184610902 0x1b34207862b098e))) (q (q (w 0x1eac421872b110e 0x1b3442189b30f5e 0x1c9c49d879c881f 0x1c243ff817702fe) (w 0x18ac18583a71372 0x1eb429983b70e56 0x1c26443884307b6 0x3841fd873b0519)) (q (w 0x98c384845d08aa 0x131c31786090f42 0x1b341e7894f0e56 0x58a384c8871086) (w 0x1e844608b3d1496 0x8b43ce845508ae 0x5fc18582630b02 0x26e45d985a70b5a)))))) (q (q (q (q (q (w 0x1ffc39888cd0a32 0x108c2f787450e96 0x131c38488af0b9a 0xf741db872b0c56) (w 0xf3c4a7887b12b2 0x1ea429987ab0a16 0x1ebc28886cd14e2 0x210c20783db0f5a)) (q (w 0x230c4964709910e 0x253c43d87090bbe 0x103c1ed83d5079e 0x210c44386cd0a22) (w 0x12042438ac8881f 0x210c26389b309fe 0x1c4e2f18aa88e13 0x1ca6366840f098e))) (q (q (w 0x107e2c0841f0b4d 0x52c1db862b0aee 0x143c303877310f6 0x1ebc39487a90a66) (w 0x103c38483db0f5a 0x1cee44388430d9a 0x52c315841f0c3d 0x1ebc39487a90a66)) (q (w 0x1dcc1ed87ad10f6 0x1c241db88430c0e 0x107e3668887081e 0x8b43ffc90f0f39) (w 0xa3c2d687a102fe 0x38434e88cd11fe 0x17bc22b874d0e96 0xe7c20f85cd0846)))) (q (q (q (w 0x1ea4299873b0746 0x18ac26387af0e52 0x1eb44ac83b70e56 0x181c384877307b6) (w 0x221c42186cd081e 0x177c2b8892c883f 0xf543b9887b083e 0x103c303870907b6)) (q (w 0x103e42186cd110e 0x220220fcd730f49 0x103c421857190a2 0x2202384c8870d9a) (w 0x12ec5704729863a 0x103c42184c71102 0x2c0239dc8870d9a 0x131c39d83cf09f6))) (q (q (w 0x1cee443840f1086 0x1d2e4218881081d 0x243410e80a115f9 0xc1418e83b31a4a) (w 0x29bc4a788610e96 0x221c42184c707b6 0x1dce36689750c5e 0x236a428c6b316f5)) (q (w 0x98c47f85c901c2 0x172639586cd098e 0x76c2bc861d0d4d 0x1e742e487a11183) (w 0x1d1434e873110a2 0x14cc31585ef0e9a 0x17262078843097e 0x2dfc398c6931b61))))) (q (q (q (q (w 0x52c3d6872b02fe 0x16a41bd85ac9187 0x1b8c372830115a6 0x242c0b1810508fe) (w 0x1374315872f0e9a 0x103c25f83371882 0x14cc2e485d10b9e 0x2243d683ad0296)) (q (w 0x121c28288c30f3a 0x1d2c18e83b31086 0x178c3d4873b0ee6 0x1b343d7862f12ea) (w 0xc0638484c7110e 0x22418086b30cad 0x52c3d088c30f3a 0xc741d984870a0a))) (q (q (w 0x1d2c25f84c7110e 0x1dcc2f187a90f5a 0x210c38486cd0e76 0x1cc41454301881e) (w 0x214438685190b82 0x52c3d6872b02fe 0x18ac460879c8c57 0x52c25f85c90602)) (q (w 0x121c18e8505075a 0x103c42184c70e96 0x14cc4ba862f110e 0x1ea439d87730f5a) (w 0x1ebc36687090bc6 0xeb60ed879c8603 0x103c42188790601 0xa8c0b14301910e)))) (q (q (q (w 0x221c566874a881f 0x210c18084890bbe 0xc1b743018d9a 0x17261928456898f) (w 0x2a405781ff00e9 0x6c40fa87668c57 0x195e2dd85790b6e 0x2d22366cb310a01)) (q (w 0xd0c22a46e383b2 0x45c14080de8dcb 0x1976180865c8e13 0x1172386cc4b0b75) (w 0x1e72395c021003a 0x25cc3d5472f9772 0x54c3bc47318f46 0xc040bf868882a7))) (q (q (w 0x1cee1c387428d13 0x1d0e00280c31af9 0x1d2e1f481610a09 0x1e9a3a6c63b0fb1) (w 0x92c69f47679ab2 0x34407981168ee7 0x21462c58a249087 0x21e63d183c10f59)) (q (w 0xada443c23705e9 0x5343c548c19996 0x65459f48c38ef2 0x242e245850491b7) (w 0x243e19781950a5d 0xbdc11682d3178d 0x108421389ac9247 0x24ce5dc8214925b)))))))))) (q (q (q (q (q (w 0x24ee3c5814f0ec9 0x1c1a491c92305f5 0x24444a547078602 0x24b430d49638b16) (w 0x32a414b492d935a 0xc0421e49898bce 0x13b618084ec887b 0x12a2274c30109d1)) (q (w 0xc0425344a98602 0x129618084a4894f 0x139a275c30109d5 0xc0422044e78602) (w 0x110e18084428883 0x12aa21fc301087d 0xc041cc44ab8602 0xe6e180839a8733))) (q (q (w 0xe721cbc301072d 0xc044b7439d8602 0x1ad618086b492df 0x19ca40dc3011035) (w 0xc043ad46738602 0x1d6618087588eb7 0x18b241ec3011079 0xc043ae462d8602)) (q (w 0x284e1808a2c8ebb 0x28aa4cec3011339 0xc043754a2b8602 0xc6e180831a8dd7) (w 0x2c8240fc301103d 0xc044134a2d8602 0x294e1808a8a904f 0x55240ac3011029)))) (q (q (q (w 0xc045c441558602 0x2076180881c94df 0x2bfa437c30110dd 0xc044d84a8b8602) (w 0x2b7e1808cc69363 0x24ba570c3011989 0xc04401492f8602 0x1a1618086849007)) (q (w 0x2e3a574c3011a8d 0xc044f24afd8602 0x223e180888e93cb 0x2c3a57fc3011b01) (w 0xc0469c4b018602 0x1bf618086fc9613 0x2baa587c3011725 0xc044724aeb8602))) (q (q (w 0x3c618080f091cb 0x1392590c3011ad1 0xc0464144e58602 0x169618085a49653) (w 0x326a419c3011065 0xc0445a4b3f8602 0x66e180819a916b 0x27a2180cbd302e9)) (q (w 0xf6c2dd89af0706 0x2c6658c895296a3 0x11025b5c9d5135d 0x107c3cf44418dba) (w 0x26464c8843e883f 0x2d944d780031755 0x2a2e08f8a8a96cb 0x2dce302854d1101))))) (q (q (q (q (w 0x6724c8c0e71321 0x1a8c516401f803e 0x101422146a38572 0x8945ae8226970f) (w 0x2e261898b8696bb 0x20fa5c7c1db19bd 0x18245ec483f803a 0x2e9e03381409727)) (q (w 0x1b025d5c60910c9 0x21ba23bc47708f6 0x2f9a23dc35b0386 0xa0c2ea82a7035a) (w 0x19261f0864890df 0x236c1128c5317a1 0x941984bb38486 0x300604183b297b3))) (q (q (w 0x2312605c38d0a09 0x1ac0b248c581f6 0x3f459241658156 0x12c42754b2589b2) (w 0x136422c4c2f8772 0x1c08047438e86 0x165c5b141018006 0x5960b280ae96c7)) (q (w 0x25fa620c5d5138d 0x3022629c9d50402 0x13645b84c658b1e 0x5b416a82f496e3) (w 0x5f40dd81c10c9a 0x1a3410b821502f2 0x1bec2734c7d8d66 0x139e31c846b107a)))) (q (q (q (w 0x320e08b87fb0161 0x3662051c0a30291 0x1c62c4c9b8106 0x33160e1899c98b3) (w 0x331e0b086d30a0d 0x2b6a2afc37f0abd 0x337e2c589d507a2 0x14ba630cd6518c1)) (q (w 0xd6c1cc4ce58bca 0x2cb63058b2c99d7 0x339268ecc8505a1 0xf6c6294d318326) (w 0x351e20287069a73 0x35a62c588511b3d 0x153c14f886f0c09 0x13bc27a8b1890df))) (w 0x21be319863110de 0x551cd491545 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(15,1035927981128999055),(29,896308694488260742),(73,113261375783055),(74,1040450275608510671),(81,544756790596415182150296567953),(93,123160269013145),(105,64383048328715367900954771),(110,954862089062776981),(120,614087780911355058662230925409),(128,117657945956491),(146,270248416926547994),(150,12483526811),(151,1013426478418354376),(156,121508115734677),(157,7464535870466947643140128429957191),(169,10200817681),(170,4464621029226962952209),(178,554660008236503444125805297800),(179,13651716617812245626930),(182,222104838832168),(194,6125540256393235927987932551790632),(196,792729753027223687),(205,74961887318280646809354337),(209,891425031574052344718489616454),(215,594274089419844137426158207116),(227,13355924648406880313355),(252,126447528566823),(259,131953275011216),(265,1360149213027319846),(281,98967926169768),(298,131953275027600),(299,14832787602),(313,13726043988679308509266),(316,137453718905011),(318,69521425946094034700296326),(322,132506923532469),(345,916185040805901156987932467227),(367,2250764014361208225820),(384,1126002722723938472),(394,3210111814629904146450),(397,846849518089030855946956030024),(415,13208332681419164295238),(420,9076852053585390133383),(442,16712081580),(454,1085489020795486384),(459,1504246261309063238),(460,1504246261309063182),(461,1504246261309030414),(462,1504245711217672206),(470,129205167022126),(485,74355800919350063341387911),(486,29017319088589939268976656),(498,238052857839664),(504,137455128420525),(506,15705358435),(507,12987016787981905813536),(508,1080987070167130256),(510,1085497266461343889),(515,3210107309380807507974),(519,1121495823823372432),(527,117659959230487),(534,13356496611057450049583),(539,8892344075504718643412),(542,1540279456911474758),(543,1540279456911474710),(544,1932092624492609558),(545,1540278906820018198),(571,1837521980254421017),(573,32341717509559933328547854),(591,136903761952921),(594,190221686292554),(595,190221686292506),(596,190221686226970),(597,190221015138330),(610,123159664664662),(611,128656552321159),(612,38689205310397982976507930),(613,1126029114895097995),(614,12987052816778052313120),(615,188022394642502),(616,1558304301116940314),(617,38689574294818503111663663),(626,614090803521227667738425557089),(627,544988887400505424),(628,12987084341976316444704),(629,12987084341976316379168),(630,12987084341976047943712),(656,74660061741312600339505294),(657,8892371089404491858087),(658,1112498521582665895),(667,36573880323514957748928556),(668,13208413748962376736809),(676,1666456662535790647),(687,114912589373578),(696,1108009218224087247),(707,4021867640762111950892),(722,4722911480553474293792),(735,13577312604388260962351),(740,67103352950441143818174599),(745,13726043988679308247090),(758,707145415577936006),(763,203416228519986),(765,132505379938449),(781,4990042282019735149659721414852808),(789,515044717463179285298995609736),(790,3473536),(801,213856219643910),(802,69521425946094037854437510),(803,216055242899462),(804,1121528813870391501),(805,213308745809960),(806,222652312666118),(807,224851335921670),(808,224853617901608),(809,229255959691314),(810,3449143),(811,619042866131243591819452702864),(812,75264672261098003960135896),(813,3547451),(814,3383424),(816,3481873),(817,3186967),(820,69823805015486530030190735),(821,3416349),(822,216057524879400),(823,932341341543014539),(824,216059672625224),(825,3539072),(826,16510599355),(827,3186983),(830,3186987),(833,2711851),(834,576514083986341917),(835,579425459885164924444906749999),(836,4722830383870988599310),(837,67103057766500568564629638),(838,3547439),(839,33851841631294956146851856),(841,3383607),(842,36271907141053175118094383),(843,2941263),(844,96768767647783),(845,2810167),(846,3547447),(847,3383611),(848,3416379),(849,27808319387412975438766106),(850,1112502365711941710),(851,9224286370945775779996),(852,136355079839911),(854,128105185681579),(856,100616858042521),(857,3547457),(858,70372435574806),(859,3099395317538511470598),(860,3187015),(861,218258695880776),(862,222656742391880),(863,130307833077937),(864,224306009833544),(865,549710062648836114465542234251),(867,15033565217),(868,136905036882101),(870,8302034751047253360797),(871,3481935),(872,1040432130981970062),(873,123709622419609),(874,194069708595222),(875,3247018815225405685786),(876,70729798237272470224715911),(878,3514711),(881,69520134529876093897367686),(882,74357129233564152391934153),(883,3383643),(884,3416411),(885,3948044635120364765226),(886,3514715),(889,1126029664449683595),(892,12282331289),(893,3514721),(894,576493741612130330),(895,1067475719784120493),(897,3911169165215450349574),(898,8892366595151921602767),(899,70374918864922),(900,534854175943384603354314457224),(901,3948071662766114136143),(902,72846414644858892733243558),(903,15033663548),(904,198465338834984),(905,129208120230103),(906,3416427),(908,8523206506205483950226),(914,12322906983028797079631),(916,1013431426623332551),(917,9076798002144061022343),(918,1441222253462421533),(919,113261375782927),(920,1053955571093045330),(921,3416435),(922,3449203),(925,132505983885488),(926,9664077871),(929,4990042280206309504225032879128723),(931,132506923630768),(932,3449191),(933,8302034751047320412305),(934,136353267327054),(935,1053937981860438171),(936,1121496923335000208),(937,1558374127755821082),(938,508960090381549647),(939,97318457409680),(940,3408000),(941,3440768),(942,38690090862199362336251929),(943,576517383058546767),(944,9150670554528199868616),(945,85771571437601),(947,15033663521),(948,8523368657784717525126),(953,1085494517279613073),(968,1085468127255675049),(984,131951059410991),(993,9150593984536695742522),(1005,1693419987324903511),(1006,135797739929686),(1009,1117015867252736089),(1020,12322934001327489499206),(1021,14832836817),(1022,999912930287362190),(1023,1058448728581586990),(1024,9150621011629736509529),(1025,70372771102752),(1026,8670969627573977489550),(1027,8670969627573977735313),(1028,238052857741344),(1029,8670983143871089336523),(1030,3088705),(1031,4722911482203211169824),(1032,69823804983961882461659287),(1033,119311441690777),(1034,4464634536726706651168),(1035,13872496542763753201752),(1036,73752592536779443454320793),(1037,70376865300568),(1038,576514084792041504),(1039,576514084523606048),(1040,614091105937163543278098448591),(1041,131951059804241),(1042,3481959),(1043,576519583088295974),(1044,1107986125593845910),(1045,74962477695182193261347014),(1046,9076770979996071747719),(1047,8191331766408306016398),(1048,96218677297201),(1049,4722911480553876881456),(1050,116562259992721),(1051,1058448728514674830),(1052,11142297321521979711530),(1053,1666385744035799095),(1054,3506304),(1055,1108007568553402503),(1056,129204092354606),(1057,65289927079803932852248712),(1058,11142315338119512449038),(1059,11142887365099632590862),(1060,226507985649696),(1061,170436785004582),(1062,170436785922103),(1063,132506722082992),(1064,132506923376816),(1065,137455329452203),(1066,2629947),(1067,132506923630800),(1068,132502963167313),(1069,1044962122311065775),(1070,137453853401271),(1071,1126032413766205642),(1072,1085491219751624864),(1073,102816283861146),(1074,137454457438423),(1075,2892097),(1076,8892344075504450085024),(1077,1835137),(1078,3514703),(1079,9187564039927577780376),(1080,2892123),(1081,123157785616442),(1082,4464639028780387893288),(1083,1013426478418354380),(1084,131955220553809),(1085,123709555335328),(1086,1040449725382910154),(1087,123708950970521),(1088,15101305032),(1089,1040432131049119914),(1090,3481903),(1091,1441222257086529583),(1092,2213857013215481036822),(1093,8634076139976448901318),(1094,7674566190327541407759),(1095,4722830383871055749134),(1096,26599578134329822517215302),(1097,9076838516396282732694),(1098,136345952133207),(1099,136354474958935),(1100,213310893555784),(1101,75566091820550744108662930),(1102,842269349062525062),(1103,1062978718233223343),(1104,2213875031463086571546),(1105,1414163272303042586),(1106,137455464095951),(1107,132506252452049),(1108,123709890895984),(1109,2031745),(1110,136353804197974),(1111,9224471047120954818764),(1112,16644833409),(1113,132504909906065),(1114,9224362899149662388256),(1115,13208413754460270542886),(1116,15704318051),(1117,1053965465020031072),(1118,116560246309013),(1119,842269899086766219),(1120,1414216048928317490),(1121,10470228001),(1122,74357129233564152593047699),(1123,9076798001594171072659),(1124,9150670557827942449320),(1125,132505715417264),(1126,3481969),(1127,128453091245534903689412656),(1128,26297235985448724523532298),(1129,8892371093803075444872),(1130,1126029113016426669),(1131,8523395675534191083655),(1132,1441218404366417937),(1133,1040428282691068039),(1134,8634076139426088599690),(1135,6494024117452704669832),(1136,100617394946201),(1137,7969930299079226892424),(1138,70376865202264),(1139,102816485359770),(1140,137451504312474),(1141,136905037152437),(1142,137455329837237),(1143,609134509597083175698075664529),(1144,1918659564040838266886),(1145,32340684347767820887670790),(1146,1693423836756377685),(1147,11142315338119445266446),(1148,8191291231260732743815),(1149,13355924651155659382831),(1150,1053944579265749130),(1151,170428262178838),(1152,132505379938511),(1153,13208332681418425950255),(1154,1126036262123962580),(1155,1126029114626760843),(1156,1126029114626662539),(1157,8302034750498034417817),(1158,132506923581610),(1159,9076838540038265757831),(1160,1126029663242092732),(1161,16712130787),(1162,16577749175),(1163,136355885293748),(1164,67103316034431699526033555),(1165,13208350699117684908079),(1166,137451570896989),(1167,3481963),(1168,137454792966325),(1169,96723289783476537747570720),(1170,96218677321870),(1171,13355929156954645553199),(1172,3984978661710200496175),(1173,8892330556458223648903),(1174,609136020754384719434290413768),(1175,4722848401019082522671),(1176,1085497268072218825),(1177,11142761241211866308650),(1178,1630361895893065770),(1179,886440332837500368822245015622),(1180,1085491220020134095),(1181,10470162465),(1182,609136020754357694537386868870),(1183,129757137567925),(1184,14228807815),(1185,1040449725315760270),(1186,9076798001593969860743),(1187,74357129256082150528745622),(1188,1080963428250878096),(1189,9150670557827942711496),(1190,134704738697416),(1191,123709622509772),(1192,9076766473647597731975),(1193,136904298930380),(1194,15201202598604197003296),(1195,75264709168105197135397064),(1196,123709286916303),(1197,69521167552049472674644102),(1198,14228807835),(1199,132506252378321),(1200,14564352146),(1201,75567014396471601605968060),(1202,1013431976446238880),(1203,1013431976714641568),(1204,137454792941781),(1205,977398780709625990),(1206,1121531563521802409),(1207,576514084792107040),(1208,614086269754220192650973413528),(1209,576519582350196815),(1210,16577749207),(1211,3099408829990284967942),(1212,1108012515953549478),(1213,75264709082526907604025494),(1214,72543851211628798608523421),(1215,1121528813870252208),(1216,8892389113697934983342),(1217,8892375597952793968813),(1218,1126034609567867050),(1219,1040449725315375251),(1220,7932924208295196278922),(1221,999913480378343563),(1222,226507515887648),(1223,1126029114627186893),(1224,3247018815224130453529),(1225,13577312604388730871887),(1226,842258351462817825),(1227,1085494518957400233),(1228,8892389113697733558444),(1229,75264709168105747360973009),(1230,576493191252230170),(1231,16108036313),(1232,13577744960948678787176),(1233,9076798002144061571207),(1234,13355929156955920621615),(1235,999913480378728583),(1236,8191286724910715617415),(1237,1085491219147604103),(1238,609136020754362200886062203080),(1239,69521425946094587946287304),(1240,8120565792),(1241,1121520017039089872),(1242,1067476821644869837),(1243,1508732266602610702),(1244,13208413754460270772294),(1245,127008761438377),(1246,136904701657257),(1247,127008761110697),(1248,1121523315976364201),(1249,74357498236005668575887560),(1250,9076838540037728886919),(1251,1121530463808970968),(1252,9150688541435227218069),(1253,71032878404550149388493005),(1254,7464226349789387355817909219360840),(1255,9224435015574619799756),(1256,1121528812594897041),(1257,1040455773166624934),(1258,1121528814205984976),(1259,8892344075504718160017),(1260,1013431975707648145),(1261,1053937981860438159),(1262,65288156192370657376403591),(1263,4464621029226359152672),(1264,8892393607397393498144),(1265,8670987650768647307402),(1266,8590426144),(1267,569519521350406864456052703371),(1268,4746653366775841286068112920764616),(1269,579425459811504063240736440520),(1270,8228090128972771557515),(1271,1126034062026694813),(1272,792729753094414482),(1273,203426093613138),(1274,16443080872),(1275,198463056855046),(1276,9224457533572756652236),(1277,137454457438391),(1278,3984978661712146915407),(1279,12684984488),(1280,75567051285455598970831048),(1281,9224493562919128760520),(1282,544757697290793403921059741836),(1283,74357129229058902691332242),(1284,9224435015574619922637),(1285,14832697501),(1286,1108013066917298342),(1287,4132561606655254822952),(1288,1126036262123962585),(1289,123624987840968476690931730),(1290,175928370495513),(1291,9150670557827942645841),(1292,9076798002144061587654),(1293,9076883578784056942790),(1294,135255702618299),(1295,1121528814071767238),(1296,1108013067185733671),(1297,132506990485703),(1298,132506990485680),(1299,175933739761696),(1300,74357129233564151586414745),(1301,1504253408134668358),(1302,1558296054108479517),(1303,103915392925853),(1304,222108463186019),(1305,62871706699349633019265160),(1306,9076798001589942689863),(1307,1630361895557636173),(1308,136905372598441),(1309,1108012517094400166),(1310,8523395679932774531207),(1311,103916064104594),(1312,9224214310052061986962),(1313,132506923507913),(1314,9224218816400803995787),(1315,1058449279075721355),(1316,968358042658750598),(1317,118207768879242),(1318,8892344075504718610592),(1319,9150670557277918281902),(1320,1058468520529338522),(1321,70376529608786),(1322,1108007568553943241),(1323,1040453574210543817),(1324,8892389113150393884832),(1325,10201341985),(1326,1085496716772884681),(1327,75564800543959785588080774),(1328,205062408601640),(1329,137455665471710),(1330,1589841041165647901),(1331,74357498236005666428141736),(1332,1126034063436251341),(1333,9076635854412245549202),(1334,74357461139831894129655943),(1335,6509953049),(1336,9150666051479267893455),(1337,136903762043084),(1338,9187586561224451104966),(1339,74357498236005668777279694),(1340,8892389116998885998797),(1341,12081045676),(1342,9224425981984065831084),(1343,136901278662809),(1344,129207381745837),(1345,136903963140277),(1346,1108013067185471559),(1347,576504187979350030),(1348,9224218816401273946282),(1349,3394534208924291514397),(1350,117657945514073),(1351,129207381631133),(1352,136904701190243),(1353,136904970133726),(1354,136901480054956),(1355,136905372827817),(1356,136905372819625),(1357,136905640738984),(1358,797232803033186448),(1359,1121520016703463627),(1360,579418810166048820720061988999),(1361,8892389113149722820777),(1362,12684951709),(1363,9187491977385201008838),(1364,16510705886),(1365,137454792704093),(1366,8892393620597372199057),(1367,1126034063167815853),(1368,53199119357155448965939336),(1369,8523373161384681005198),(1370,1044962122311327951),(1371,69521425959608685430431946),(1372,137455128150189),(1373,9187586566172521988309),(1374,75264709150085300128153800),(1375,932325396946477190),(1376,113809252556943),(1377,1085496716772614289),(1378,9224218816399394660499),(1379,9224489058769745641677),(1380,1117021915305377992),(1381,134156593750236),(1382,1108004270019043529),(1383,999913480378474635),(1384,614091105900292574227858055366),(1385,224857711607857),(1386,121510599155912),(1387,9187564043225576104141),(1388,8670969628123868012742),(1389,132506923507916),(1390,1121524415823773900),(1391,544988887132012576),(1392,544988887400448032),(1393,9113732017739451981959),(1394,9076838540037728952455),(1395,9076843046386135392391),(1396,576519583088328746),(1397,12322861933837510909966),(1398,1126036262459506893),(1399,132507057422504),(1400,1121523315976560841),(1401,100067437764751),(1402,130306356682952),(1403,74962256307208068865097900),(1404,188022394642454),(1405,136903627759817),(1406,576487143736950822),(1407,576514083785015322),(1408,576493741612023834),(1409,1085489570551292105),(1410,7933036814229268979851),(1411,9224457526425327100105),(1412,66528037167136),(1413,75567051312482695367164113),(1414,1121520017173250208),(1415,576527280341049432),(1416,8892375600151817486536),(1417,137455665397975),(1418,1121520016837714127),(1419,9187582063123053093072),(1420,75567051289954250795983056),(1421,9224471047120954556593),(1422,137455665397943),(1423,111611974123661),(1424,70371898556433),(1425,74357129233564151586283658),(1426,9076770979996004442247),(1427,136351522807960),(1428,4722875442959758254112),(1429,9076811512392046551190),(1430,1058448728716075162),(1431,9076766471994505019527),(1432,123709890822301),(1433,8302034751047790559389),(1434,1441222253462593568),(1435,222104838873135),(1436,1126002723327918234),(1437,1013423729169260689),(1438,1112518865098072221),(1439,70372703862813),(1440,1085463728873414798),(1441,1058449279075868826),(1442,8191286724913870004363),(1443,1085463729074946190),(1444,8486322025257252274310),(1445,8633913992245169733770),(1446,129757137567931),(1447,1085463728604979342),(1448,4888640139939974792731066107494576),(1449,9113750031586930540682),(1450,8302034753246746378385),(1451,8117409653533988520083),(1452,932341891634348177),(1453,8117414157133615882380),(1454,8597218666330316988586),(1455,1040428282691272873),(1456,1126003273486385299),(1457,132505111339181),(1458,5091464235976380812002496802840776),(1459,96218677100583),(1460,1108014166697361574),(1461,5050916749743016164371898656440520),(1462,8892330556458291241158),(1463,134702389682322),(1464,9076838534540707881110),(1465,75264709168105746555707608),(1466,1099008064873668765),(1467,98416425255046),(1468,9224214310052397531275),(1469,175929444130848),(1470,69823804979453883109982342),(1471,170428262178854),(1472,11806492700365230940177),(1473,1630427866859126826),(1474,1080994218401956011),(1475,188022327394326),(1476,1540287703248658454),(1477,1666395639640449079),(1478,1062978720112394410),(1479,75566534713545849337929884),(1480,124808462950539),(1481,842273197957423274),(1482,75264709168092000244121752),(1483,609136019426047986247255867535),(1484,74357461319992925412966543),(1485,9187586566722344992934),(1486,134156258083003),(1487,1126020866880536749),(1488,1630362445917511722),(1489,13355929156956256165935),(1490,1040455223813464263),(1491,66496823744058005491163275),(1492,74357572027488309672788136),(1493,127008492937403),(1494,1049465171377447046),(1495,1035947225669755014),(1496,135255702642895),(1497,609136322690624141375013437585),(1498,1121528814205796553),(1499,1126029114627170474),(1500,113259361722383),(1501,100949475365906288218857486),(1502,111225898279992691517685777),(1503,9224457533572756381866),(1504,164378196393990),(1505,17531121683048928624328710),(1506,56826413423925238221193362),(1507,9224218816400871252138),(1508,9224218816400871252141),(1509,136355213959341),(1510,1117022462577959092),(1511,8523328107792261324935),(1512,74357461319992925412966534),(1513,137451504312490),(1514,11745444009),(1515,1126036262459244717),(1516,963883583378350231),(1517,65289410570967669760229511),(1518,6862977020473640075402),(1519,1117025214175502509),(1520,129207784300717),(1521,9224214306203972616334),(1522,609136020754357692334605484166),(1523,1085495068646342832),(1524,1504261104783188038),(1525,968374537145409671),(1526,8670987641421523443850),(1527,74962477717695242857513110),(1528,435806883542358030672054009992),(1529,9003092100536308555948),(1530,9224430507025579335855),(1531,1126002722925281450),(1532,9224471047120954556588),(1533,9224453029420823126188),(1534,6899893028269067485329),(1535,96217066512527),(1536,8191291231262276198539),(1537,123709286916241),(1538,96768768532615),(1539,132503232192687),(1540,1121528814205984944),(1541,72846082666535204345479328),(1542,9224457533572756398253),(1543,8633913992795529773222),(1544,609136927743901839185151672526),(1545,128655344132265),(1546,13577348635934797389871),(1547,132503232192657),(1548,65289410570967669760229521),(1549,83571004678233),(1550,70428415436174596618125454),(1551,1080981022584717456),(1552,96768768655499),(1553,16443400338),(1554,73753330487613782400401580),(1555,941344690761965702),(1556,117655865139289),(1557,136353803935833),(1558,135801967747161),(1559,12987084341975443939360),(1560,619036517499519420876337610896),(1561,8892344075503443116185),(1562,1085491219280551951),(1563,128104850071694),(1564,8634076139426289926282),(1565,918845935957803149),(1566,8302034750498034778272),(1567,134703866249397),(1568,1121528813870317781),(1569,14832787611),(1570,1121528814205788361),(1571,194069708595270),(1572,1612347497450889254),(1573,8744810635517526139046),(1574,130305752514731),(1575,96768767614991),(1576,114912791191690),(1577,1121528813870252205),(1578,74962293209700666021634215),(1579,569519521350402341061121892486),(1580,96768768565387),(1581,74962477695182193261084838),(1582,10469777501),(1583,135806062526684),(1584,7637740269920173834383),(1585,113811198722191),(1586,9187564045425672847533),(1587,15828315339213513621526),(1588,1630361895557521450),(1589,1035945026109628550),(1590,1058449279075877039),(1591,127008492708023),(1592,10470252679),(1593,85772310077578),(1594,7600851288121161212048),(1595,1058442681200779430),(1596,130302598029450),(1597,62871780364736984255660168),(1598,1072094761824330511264897974286),(1599,1126032412759138461),(1600,75264524642109965081100456),(1601,4482848325663525781442146834940040),(1602,842273747646120104),(1603,13208413754460539248710),(1604,69521536640073127620591777),(1605,13872528070710125273191),(1606,8670811983992216232071),(1607,34155733450810477590773809),(1608,15704121419),(1609,134156257820859),(1610,1062978719843836074),(1611,1666460512773005362),(1612,135805794074805),(1613,62871780292669494613074056),(1614,999920078052524128),(1615,102814874558598),(1616,1540297598852866070),(1617,103916399657128),(1618,12685107368),(1619,5030594721826793206153856773849240),(1620,7932924208295196156042),(1621,1126003273486483626),(1622,9150666053125984968876),(1623,1666460520423522354),(1624,1040455771018895529),(1625,118209782145048),(1626,85222285721734),(1627,235851150450710),(1628,126457662332999),(1629,16711606444),(1630,129208120230071),(1631,9224218816400804126867),(1632,8486430115490425069607),(1633,9187491980133442781341),(1634,4722848400468722704410),(1635,8302025739450220486801),(1636,70729023428980979902242951),(1637,10469466139),(1638,1396172513293557807),(1639,1085495067438088337),(1640,11806492730052850343968),(1641,777516413555760094553181634604),(1642,134705208270977),(1643,131953275027628),(1644,16644964481),(1645,16711516313),(1646,9150688561780017922200),(1647,9187564045425673183439),(1648,98967926202513),(1649,10847144907794660253719),(1650,1040455772025577638),(1651,1855553419180507165),(1652,8523395675534191108231),(1653,1504261104783187982),(1654,1914089222441812010),(1655,932341891634380939),(1656,932345739992227975),(1657,238047958810662),(1658,238048227287078),(1659,1013428677307007121),(1660,1657386792259280913),(1661,1666390692912095282),(1662,1013429227197423769),(1663,1085496718316142761),(1664,9150512881256066572303),(1665,132505111232685),(1666,8302034753247350784207),(1667,162181455118376),(1668,9187564039927511089312),(1669,132506923532405),(1670,68010268667061703579771020),(1671,1013431976714248337),(1672,132503634829481),(1673,1693419988130340967),(1674,8560262142083443261511),(1675,1396146124410445865),(1676,83571004612695),(1677,9187491980683266064544),(1678,75564763632451192010113178),(1679,9187491980683265704093),(1680,1121531013564604623),(1681,222655064268806),(1682,132506923434160),(1683,1085495068646301872),(1684,1013431976446197920),(1685,1121528814004240556),(1686,72845418363038630533013646),(1687,16779149493),(1688,1040455772025577647),(1689,1126032413833003184),(1690,824242854582894726),(1691,203421664428119),(1692,9187564043226247192749),(1693,1085497268072161425),(1694,1639371844329496620),(1695,1085494517279621265),(1696,1126032412759253165),(1697,15054209561986395963442),(1698,8892344075504718184601),(1699,70374918905882),(1700,1085495617529675945),(1701,8892389113150461157582),(1702,9187491980684071370912),(1703,75264524615086170910752925),(1704,103916399558813),(1705,8228094636420488208523),(1706,1085494517682217105),(1707,8265145765398272155791),(1708,10469777441),(1709,932341891634348167),(1710,96768164479022),(1711,936862535503691847),(1712,134702389682331),(1713,1121528813870096557),(1714,932341341542989959),(1715,1855553418375200785),(1716,9224457533572689395888),(1717,100067639189653),(1718,1121528812259319953),(1719,788225053955334286),(1720,842269349196734606),(1721,83568722632727),(1722,824254950418817166),(1723,1085481872895901865),(1724,8228094636420958159018),(1725,85772310036623),(1727,614086269754220188250242482257),(1730,9224435015574619644077),(1731,9150670554527864299720),(1732,842273747645841542),(1733,74962256293718160435437736),(1734,66498483964537087903039633),(1735,4787193422950786419182440184782988),(1736,122609305231517),(1738,1085481323140030609),(1739,67103057766502767789465771),(1741,747786513489713465411993206831),(1742,2877773149089082458118),(1744,70729023460506727251017897),(1746,9150666047630171045977),(1747,36574323054390371930439724),(1749,932356183070220359),(1750,69521167570066619963170950),(1753,9076748446053338235030),(1754,75564800543959784178663558),(1756,8670969628123867521163),(1758,48362825755862776908226697),(1760,6899906528621179781254),(1761,810742501195522185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501440,get4 s2501440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b26bec4050955 0x34ba6c0c6310bae 0x18fc3d64d838c62 0x36661ba87ae9b27) (w 0x1e72437c2a510dd 0x135c6a54d9f8492 0x36066c081749a97 0x368e31d82031b31)) (q (w 0x280a6c1cd8302e9 0x2d8c27883e107ce 0x22ac3188a971b06 0x2202501cda310d6) (w 0x18c431284f1176a 0x360430b8b72952f 0x165c319886f12a6 0x22ac5018a970b2a))) (q (q (w 0x21be31f87ad10d6 0x2a72501c60b0cad 0x178450e4a97843a 0x2ac02a8c7896e7) (w 0x2842074d818762 0x15c62b88938881f 0x33540ba4d839162 0x31142a685970c0a)) (q (w 0x36a62b8886a9b47 0x36be320863f0fd1 0x13fc394886f1431 0x21bc6d48daf12b2) (w 0x2e540b98c249b63 0x25b42888811054e 0x36bc43d85d5021a 0x2aa466c8abb16e2)))) (q (q (q (w 0xe7c46a410d90de 0x18840ba845516c6 0x2b2c3038d2f0842 0x17544b6886f0b16) (w 0x432153c10d1b06 0x1eda1cfcdb11b52 0x19043f287e70d2a 0x674610879d1023)) (q (w 0x20b4439829b0012 0x16c42d7860902ea 0x108431486230b2e 0x15c42f5859f0816) (w 0xa9c2ea896d0c0a 0x4360868d831882 0xa9e1cf848910d5 0x324a2b8cb6304a1))) (q (q (w 0x2da246ac6c91946 0x245c3144b69843e 0x2da4128817316c6 0x16542dd85b70a8a) (w 0xc241948ab31042 0x120424387611102 0xa9c4588cd907b6 0x2a5c2bc42a7873e)) (q (w 0x2b442c58aa310a2 0x12ec440831d0766 0xf6c3828939096e 0x178c2ef88b119b2) (w 0x21bc153862f12ea 0xe7e287890c854f 0x8741cf4975953a 0x16dc2a88a2512ea))))) (q (q (q (q (w 0x24c45118ad10766 0xf6c43789391102 0x1f321cfccd91162 0x1acc17945518c76) (w 0x1e6c16c8a2d0dde 0x52c25f84ad0c76 0xd1c693822d10c2 0x24e444084bb1116)) (q (w 0x336445883db10de 0x4aa4bac7a5080a 0x21bc1668b611316 0x154466c88b107b6) (w 0x187425f82a712ea 0x24e41cf858b0c26 0x30e254bccd91162 0x2a5c56781e5043a))) (q (q (w 0x162c44583471a4e 0x12ec440839f0b2e 0x22c466c83db1272 0x365c0f2439f90de) (w 0x2a5e0fa8acf06de 0x21bc25b84bb10ee 0x2a76697817490ef 0x1754302862f035a)) (q (w 0x7d42da85b31202 0x16541c08b6a8b67 0x36bc2d98a970606 0x29a2559c86f10ee) (w 0x16dc30486350bea 0x2b3c6d7859503ce 0x7d443784ff152e 0x29a42d9820694d3)))) (q (q (q (w 0xe7c15381f51566 0x25b40fb817494d3 0x2804314862f04fe 0xc242ea84b7170a) (w 0xf3e6d783d5079e 0x101416c811f0d45 0x235443986410f26 0x17540dc816f0b2e)) (q (w 0x153c46a46a3895a 0xc62b48d58b72 0x36620f2c1e513b6 0xf5c2f58a0b0d46) (w 0xf6c48082a7098a 0x1f92351c39f079e 0x7dc31449db8c82 0x1a8c6cc8b698b2e))) (q (q (w 0x17ac1e789010baa 0xdbc4d743cf873e 0x16f456785950a9a 0x58a351c97f0b76) (w 0x32644298175054a 0x14141cf86050c5e 0x21bc6d784ff097e 0x18fc20287e096d7)) (q (w 0x110c00989f6972b 0x209436e851d0346 0x1bac39b873906c2 0x1fcc3f7850b0b8a) (w 0x17345ca863f0fc2 0x2419b80b316d6 0xc2c4d389af175a 0x17ac567888b06de)))))) (q (q (q (q (q (w 0x13fc25d84ad0372 0x29a41e786a31b5e 0x2ce43782a7073e 0x2cc0d1cba51115) (w 0x1a8c6d784ff0976 0xa9c4378a69079e 0x25b44ff40b3873e 0xc244ea89ca86c3)) (q (w 0x23521e7cc451202 0x2a2c43986570b66 0x1e4c489857706aa 0x282c44082d306c2) (w 0x214c5658621095a 0x6e443783cf0baa 0xa9c1cf8641188a 0x2cc3038d930b16))) (q (q (w 0xd8632087e68167 0x21aa28ec2250f39 0x32ac43945b387b6 0x17ac31785e11022) (w 0x16542a689ea8caf 0x34942dd897f0b7a 0x1bae5b189fe8d47 0x1884314860716c9)) (q (w 0x15342a085b10bfe 0x103c60347378d46 0x181419085e11692 0x185c128888b138e) (w 0x31142a685970b16 0x218425f84bb1102 0x2cc51c886b1272 0xa9c1cf85b30d46)))) (q (q (q (w 0x2e844ed40b390de 0x94643983610386 0x18944908b6302e9 0x2ce0598d9286c3) (w 0x36ba1cfc2e70599 0x1fd2207ccd90932 0x28e437545b38c76 0x103a39cc8b10dd7)) (q (w 0x103e059886f1606 0x124c4d786490611 0x19043db485387b6 0x2a0c14d887316fe) (w 0x165c6b1862891ab 0x1b7c34e88d502ea 0x26f429484cf02ee 0x177450f830b0a22))) (q (q (w 0xa9c26284610a82 0x10a41e88adb0ff6 0x21aa46ac0b31202 0x2cc20788ab10a6) (w 0x214e6c9886f054e 0x17f42a785710c51 0xf442ca86a30b6e 0x15c605982a710de)) (q (w 0xc2466c84931b5d 0x103c059836515b6 0x361c4f449db90a6 0x22c466c83db13b6) (w 0x214c20782a710de 0x1a8c122837493b7 0x15c415389db10de 0x2cc4a9840f15aa))))) (q (q (q (q (w 0x18fc3d6885313b6 0x103c0598493025e 0x1b5a097c86b13b6 0x182443984051996) (w 0xc2c39c8623028e 0x222c02f84290856 0x165458f836f0612 0x337c4ea8c5315aa)) (q (w 0x22c46d784c511aa 0x2cc23082a710de 0x4bc4298355081e 0x254c3248d92854f) (w 0x22ac09780b3081f 0x103c27f40b3854e 0x284417412f90de 0x4be09788aa854f))) (q (q (w 0xc1c4f38adb06dd 0x33643828c89060a 0x4bc437850309fe 0xd1415388ca881f) (w 0x3364382840f0942 0x21bc281816109fe 0x364a153c12f0166 0x21bc27f82a71632)) (q (w 0x335439c8622854f 0x35b41b0859702ea 0x2cc15388b11b5e 0xf7c1ee8dae854f) (w 0x195c30243618166 0x162c30e85b11566 0x271c125879d0b3e 0x1a8c126817519aa)))) (q (q (q (w 0x2cc6b6886f06c2 0x2432207c8b11b5e 0xe04287836f03c2 0x311436489af13ce) (w 0x5d466a89c7081e 0x21bc351824d0496 0x36bc6b68361054e 0x21bc58988b10166)) (q (w 0x2c1c18441e19162 0x784213886f0b2a 0x103e6d78361054e 0x103c2db85f90c69) (w 0x21bc4588daf03c2 0x2841d941e186c2 0x1542207c5bb1446 0x12ec445831d12ea))) (q (q (w 0x2c1c434840f0b16 0x78443780b31102 0x165c1ba8361054e 0x22045838869081e) (w 0x2cc1b082a703c2 0x2841d886a710de 0x222c1a38d2710ee 0x21a4207858b0c3a)) (q (w 0x2cc4378881160e 0xa9c0f084bf0976 0x22020f0cd9306c2 0x2042153ccf7081e) (w 0x5d42f589d50536 0x1e7415388b110e6 0x16dc0d8824d0496 0x182405986130b76))))))) (q (q (q (q (q (q (w 0x21bc1b081e10c0e 0x18a2153cd930b3e 0x9340ba8cd50e72 0x13fc4588d6d0b76) (w 0x2cc4378361054e 0x434219431d9b26 0xc2430287370502 0x165430a860d02ea)) (q (w 0x35b46d1831d0b2e 0x2cc15384ff1162 0x21bc1b081e10c5e 0x247c128410d9b26) (w 0x1b6c3ce829b14ce 0x1a8c267824b0b62 0x222c539830b098a 0x16042cb859502ea))) (q (q (w 0x21bc1b086090c5e 0x43423086070a22 0x2cc4588d6d03c2 0x131c55b42519b26) (w 0xa9e4458a73175e 0x94418ec6030b6d 0x4346c983611162 0xdbc1ba8d8684a3)) (q (w 0x2d4455b824d13ce 0x43458186070e0a 0xd844378d9303c2 0x94409780b304a2) (w 0xdd4458412f86c2 0x4bc1c68881049a 0xd846c9810d1606 0x1f42059c86f0166)))) (q (q (q (w 0x5d2086c0b30c82 0x1a5c28c412f91d6 0x89403b81770732 0x313c1cc41e1844e) (w 0x1c6c3a4886d0a32 0x9462858c690e2e 0xd8643589530b65 0x1d32128c35b04a1)) (q (w 0x103e43580b312a6 0x142c12881b903c1 0x254c3f841e186b6 0xd82128c86b0c76) (w 0x103c1db860703c2 0x29320f0c86b07c2 0x13f427c886f12d2 0x98c4c844c590d6))) (q (q (w 0x131e31d87bf0f12 0x2244185852f18aa 0x253c36987a5080a 0x9442a0855106b6) (w 0x181c0f0851106c2 0x103c262862f0c12 0xedc23085b90a62 0x9420f0c86b07c2)) (q (w 0xd6c53b88910626 0x18bc3d28511080a 0xa14490894f06c2 0x1184059874d02ea) (w 0x21ac1f084f9076e 0x16d41228249025e 0x4be43584f903c2 0x78643583e112a5))))) (q (q (q (q (w 0x5d417184c70aa1 0x2244185852b0316 0x1f72262c85b080a 0x18bc31184c50c76) (w 0x1184059851114ee 0x144c43584f9076e 0x1b4c4a785af0b2e 0x13f4526835b0852)) (q (w 0x103c0f0886f09f2 0xf84097858b06c2 0x27f4456442990d6 0x7844a7842904a2) (w 0x16042c5840f06c2 0x21ac1f08461025e 0x8d44db8398825f 0x5dc31d87751a02))) (q (q (w 0x27f4128852b03c3 0xfb405985810b5e 0x2244185812f0f3a 0xd6c1db88ad080a) (w 0xf8456d8361081e 0x14ba214c46110d6 0x2844128862f03c2 0x224418584290626)) (q (w 0x14441ad88ad080a 0x124c2078adb06c2 0xedc23080b30902 0x1e741f683e109f2) (w 0x21aa097c86b025e 0x2bb2097c12f12be 0x254c45541e18976 0x165418e425190d6)))) (q (q (q (w 0x4bc455825106c3 0x18fc3eb412f9b26 0x57c28042518166 0x3044302440f897e) (w 0x12064348d288853 0x10342ef861b0819 0x12dc62f8604881b 0x24c444044938baa)) (q (w 0x2972262c4ff0c2e 0x2ed2263c88109f6 0x366444084f98b2e 0x22ac2f58d9309f6) (w 0x124c5b48c1c89fb 0x5bc2cb85d51882 0xf842f58d990612 0x13fc61a879d07ce))) (q (q (w 0x1dc097886f09fa 0x1eaa27ecd931156 0x22a42804519898e 0x4bc43784fd0a0a) (w 0x13f64358d930b3e 0x15464de8a990a21 0x165c5ba85d513a1 0x16ce31786228ae3)) (q (w 0x16da2fcc5df1431 0x22ac435854d07ce 0x13fa306cd930b2e 0x4bc437888107e2) (w 0x185e3068d9310d6 0x1e743d488fb0f41 0x18140b182a116ba 0xbb46b181fd03ee)))))) (q (q (q (q (q (w 0x182431788ab0c22 0x364c1f685010c2e 0xedc1cc86cb0e2a 0x4bc437886b09fe) (w 0x18a227ec4fd06b6 0x4bc43784fd0cb2 0x364c2cb886b1156 0x13f6435860d1102)) (q (w 0x13f424080b30a31 0x21bc0978d9310d6 0x175456587aa8a33 0x21bc27e8519086e) (w 0x364c455886b025e 0x146620287de89fb 0x364c45584fd06e9 0x188c317899a89fb))) (q (q (w 0x13fc13f860d8c52 0x1a543ce46118bae 0x1d443e987b516ba 0x5d43e08b7516d2) (w 0x187c2a785b50c12 0x120431f863b0926 0x13fc1f683e70c22 0x31042ea8acb0faa)) (q (w 0x434097886f086e 0x13f412880b30e9a 0x8d4660888887cf 0x97453044938f6a) (w 0xbcc14682730472 0x1acc34e8735080a 0x6e42b2871d0e2e 0x39c249879d17aa)))) (q (q (q (w 0x67c66d87b50efa 0x266c0ba86a50bc2 0x142c1f385810b2e 0x18343e987d505a6) (w 0x1754620876b1596 0x10dc30883ed082a 0x52c3a6863b09fe 0x94408680b30902)) (q (w 0x8e6437812f09fa 0x92c1228cdb02c5 0x153427d85bd097e 0x4bc24082391102) (w 0x2cc3a6810d10de 0x1f02179c4fd04a2 0x6b4494817514fa 0x18bc5da85810b2e))) (q (q (w 0x7d45c943e78faa 0x175c34a81750f82 0x1e741f38605035a 0x18fc31d87b505e6) (w 0x22042a684fb0b7a 0x1d3411c84c70faa 0x21bc097810d0902 0x2cc27e87d304a2)) (q (w 0xa84126816285e7 0xbcc14f829b02ea 0x120427d85bd097e 0x434440854d10de) (w 0x944059874d0472 0x271a179c12f09fa 0x8e427d82f3098a 0x1d3408682510902))))) (q (q (q (q (w 0x21bc059812f09fa 0x43632e88488167 0x18142cb8a391535 0x153c577412f8b6e) (w 0x34ac0974239825e 0x2204363810c84a3 0x153405985ff0c52 0x1e8442287aa85e7)) (q (w 0x93411682f287cf 0x8e41288b630b76 0x1014253412f825e 0x4bc0b983748473) (w 0x16c43758620825f 0x177c351862f0bea 0xdd2097c12f0c66 0x4be09785b70b2e))) (q (q (w 0xf7c36383b71039 0xf6c3d380b307b6 0x1cb43c94251825e 0x3172179c0b30f8a) (w 0x17ac6cc87a705da 0x12b4690860d07b6 0x2442097c12f04a2 0xdfc4e742518b16)) (q (w 0x4bc3d144818aee 0x16b432e87268927 0x270c1a18526898b 0xc6e202831a89f7) (w 0x13f60bb8bb9042d 0x72a2a7c4d70f45 0x35ba0e5c3630d06 0x1424294436383a6)))) (q (q (q (w 0x142452945ad82ee 0x17fe36e84428beb 0x20f2308c2e7173d 0x8dc08646178166) (w 0x1ccc0b387308c37 0x2cc3d28759080a 0x1ba4268851882cf 0x146605987590e0e)) (q (w 0x1d62324c25b02cd 0x195e20286538ca6 0x135431882e702cd 0x143c5f6465989ae) (w 0x1a5605988028d07 0x2ba34bc6cf0c59 0x3632352c085005a 0x2cc46a244bd897a))) (q (q (w 0x7408b46a79866 0x1b5e2a285bc8d97 0x37a36dc0d10281 0x8419840df885e) (w 0x1bae48f862c885f 0x7e113801f0449 0x1d2a136c0cb04d9 0x1c1e44087058936)) (q (w 0x18fc30d47179a1e 0x18240fa8caa8c37 0x1c760ed89228e37 0x13fc31185d512b1) (w 0x1ce60ca8d648e6f 0x175e0b985d717f1 0x14aa3a5c41f0d69 0x1d3611485bd074e)))))))) (q (q (q (q (q (q (q (w 0x324a3a8cc610455 0x1dae30482e3130a 0x18b448f835b0acd 0x1aa41d285bc8eeb) (w 0x14ac1a1842e874b 0x15140c586d70452 0x15942c08d32885f 0x57435346a98372)) (q (w 0x1df632e87448d4f 0x16dc1168531101d 0x2bcc1d947bf8b76 0xb2c3a782c88fa3) (w 0x1f7667986728e9f 0x203e1138c590121 0x1eac202835b0955 0xe044f448118f46))) (q (q (w 0x1b021c0c633135e 0x1c92417c46308d2 0x6b411947258d2e 0x214e4a789389093) (w 0x1b5623686d509d9 0x21a608f82d91601 0x21ae0a782d90d29 0x110618984411079)) (q (w 0x2b52437c58b113d 0x21ce1d883b3068a 0x27c00b81130071 0xd4c29683b30352) (w 0x12642a3831f0a0a 0x224a00bc4d70bba 0x1bb46be40398bca 0x44e0d68c20813f)))) (q (q (q (w 0x3084115808104b1 0x21de05987588933 0x4322b4c6eb0ad1 0x1a4c47f46eb8166) (w 0x9143ce48898d56 0x5bc2cb88c89123 0x227e131899c9127 0x2d7a193c3270a55)) (q (w 0x2b6c24948a98492 0x1dec07386d49157 0x181c1b746d58f8a 0xf3e2c683ce915b) (w 0x22c61b581dd0afd 0x2bc058804f00e9 0x23561bf8a329193 0x306247dc0c11589))) (q (q (w 0x25f41f7492982b6 0x34940d8885687df 0x25d62f18b709263 0x25f625f815d0a05) (w 0x76c11381a7106d 0x188c4c28d78834f 0x266e07a8d349323 0x2240408b5f0d05)) (q (w 0x1a0e0d381db048e 0x157a4cec0c71af5 0x49c09f455f80b6 0x125424d8ac8935f) (w 0x28e05280a2892b 0xe32052c56f075d 0x1ccc657438d8ff6 0x2a0432c49b790ee))))) (q (q (q (q (w 0x24ce3d889328cb3 0x26f63d68bbd0ec9 0x1f924eaca5b0f4d 0x57c6a648bb9176) (w 0x30ea4edcb3113b2 0x2c5455d4385870a 0x182430849e792b2 0x182c5df46118976)) (q (w 0x52c05386c693d3 0x274c5c88942814f 0x1cf639e86ea93d7 0x1eb24fbc1db1929) (w 0x1e724fec6b316f6 0xf141cd4a1f8486 0x28e647481749467 0x9f2418c8310f39))) (q (q (w 0x36840ba427d8006 0xed41bf83b2949b 0x140c581888086ff 0x188a43dc3db10f6) (w 0x298631785e719ba 0x19ca534c0890765 0x33ec3f749fd93fa 0x5cc5c94a778fe6)) (q (w 0x2a666a48be694fb 0x232e18488cb086d 0x2a6e5c28a7d0b39 0x4ba274c46b09d1) (w 0xc1c53c4ab394e6 0x243e2f1890e94f3 0x5a562c5e71649 0x182c5fa401787aa)))) (q (q (q (w 0x27a60eb89e895df 0x3342583c0051b59 0x179c4624b138c7e 0x12f60af84bc918b) (w 0x3c258cc60b1b09 0x58443f40f18c72 0x44e0d48112963f 0x208243dc4d710f5)) (q (w 0x181c4fc482187b6 0x1d0e065874293f3 0x1c6a592c4d51879 0x127424a471b83fa) (w 0x23be26a88ee892b 0xbda419c6371065 0x924217463f8c7e 0xfbe18283ee885f))) (q (q (w 0x1c722d2c6410b49 0x135c39b471d8c16 0x1efe31d87be8e6f 0x22d259fc151167d) (w 0x147c2bd463b8c76 0x2d1c02d8b8d0b72 0x9140e982250b1e 0xbe605982f88a3f)) (q (w 0x2c3a078c5eb01e1 0x30c3a1457b8c6e 0x18f631e8b288c6f 0x9423a1c60712c5) (w 0x181c6b442518c0e 0x258e3058b8e916b 0xfba4c8c6091321 0x190459f43ef860e)))))) (q (q (q (q (q (w 0x119c23886c08c83 0x1ff457a83b088e3 0x2bd62028a2c8ffb 0x101425686e91459) (w 0xa6c0ba4a2d8eb2 0x61e0c3879c961f 0x5d2594c909034d 0x2ca45f64b3f84f2)) (q (w 0x2d1e4b681749653 0x9142dd8c510af9 0x147e2c781d30a3e 0x12042dd86ad0b6d) (w 0x230a2c6cbb70b1a 0x522356c14b0286 0x4b6098812d00a2 0x1bfe17386ff1699))) (q (q (w 0x4c230fcaaf0c3d 0x7441154aaf80ae 0x16c1b84b519696 0x14003809086e3) (w 0x52c0a2876696c7 0x1ea464587ae96cb 0x27e23bec7ad0efa 0x18c444d458d8b1a)) (q (w 0x1eb40aa87649137 0x1e9c3d487af0ef2 0x1eb411f876482ab 0x2dae123818896d3) (w 0x16da5b8c8131085 0x3325c6c5bb0362 0x2abc0a34b8f81e6 0x4b40a1404f809e)))) (q (q (q (w 0x2e46189843c825b 0x11524cec99d0765 0xf543664b938e52 0x2e7e1ed8ace972b) (w 0x121e4a5848709fd 0x143c2e5825b0071 0x1fec5884ba18a12 0x53c3b74b11884e)) (q (w 0x10f20a7c7630f26 0x77424c47639972 0x1e2c16c88c083bb 0x268c65a84588933) (w 0x2e9617488c29183 0x50c165843101b9 0x3740938bfc81bb 0x275446184bf13de))) (q (q (w 0x1824670814b174a 0xb0463c8b4c81bb 0x13bc27a8bd50162 0x49c06080bd022e) (w 0xb2a5dec0070062 0x19263048c6d0c92 0x32e25dfc2bd17a9 0x21b4284839d17a2)) (q (w 0x1dc110883d0ad2 0x2f9e0dc87a50f46 0xd6c5f382e917e1 0x2efc59682d10f56) (w 0x2ff40038bbd0c92 0x1e8c31984d516d6 0x338443f87170166 0x2ef6018860902de))))) (q (q (q (q (w 0x1e9420280890e61 0x130c3fd8813015e 0x23ec5ab8117095a 0xba4636860901a2) (w 0x2cc3b38bfd177f 0x3745de803119c2 0x2c943a540dd8296 0x1ab425e84b91806)) (q (w 0x36d412d80bf0f3e 0x49c05980070596 0x12e6002814b1186 0x12f668f83e913b5) (w 0x2f1c3d181b918d1 0x1d6438a84bd09ae 0x1ea43d580b31172 0x1eb4083857a8d5b))) (q (q (w 0x2bc3cf83ed051e 0x52c0bb80190322 0x1d6c32a8229010a 0x1d2e2bd87ae8033) (w 0x1ab404280190f5d 0x2cc4ea84b90012 0x2e943bc814b148a 0x12e200cc6090f52)) (q (w 0x244ea84b98c12 0x2e9400c88db117e 0x27545d284b88033 0xb1c13d813e8973) (w 0xb1e09481d900ce 0x243c25e874b0f51 0x1ad420f810709aa 0x96c133879f0a22)))) (q (q (q (w 0x2cc12587ad0ef2 0x3384163800913aa 0x12e40a58ba50032 0x1ab630482c8820f) (w 0x160430484bf1241 0x18cc2ee8d7e8e97 0x14a42d5890f064e 0x16a445c85310f52)) (q (w 0x18b438a88cd0aca 0x1d2c3d585110eb2 0x41c35681b90436 0x275425c82c70012) (w 0x92c67087ad0166 0x2e940a58019045a 0x1e7c0bb87dc8033 0x2cc12d8267191a))) (q (q (w 0x338409382c90012 0x31b45a1860b148e 0xab410480191082 0x2b5200cc8c3174a) (w 0x2cec67b8d0f0e0a 0xe14056410789ae 0xf7459d80891ae2 0x20f43768810858f)) (q (w 0x1e9432481190973 0x31b4059871709aa 0x643b382c7194a 0x5c406e42c78296) (w 0x8244208bd281bb 0x1ab63048649855a 0x182435682831635 0x338413f8ce10496))))))) (q (q (q (q (q (q (w 0x2712163c0dd058e 0x22e41aa87a915c6 0x1c543d185650ace 0x1eac28887590eea) (w 0x1d2e06889ae8d5b 0x1ea416f88b90a71 0x14443568c5b0b0a 0xbd43d787ab0f5a)) (q (w 0x18b432e88250d56 0x86c14c8c990f3e 0x2cc15682c90372 0x18242eb822d04e2) (w 0x4cc093800904ee 0x23a46a88609148a 0x182412586490c12 0x5cc3048bfa8baf))) (q (q (w 0x292c08146ad98da 0x24a414c86a5177e 0x282c1c685fb0066 0x1f7606a80b30982) (w 0x176400485fb0d49 0x1ab43ee89ef16ae 0x182452280d50bae 0xb455845d79aa2)) (q (w 0x32fc00486ad810a 0x29142eb8ce102ea 0x3741638d510c12 0xfba00cc14b0032) (w 0x253206ecc0307da 0xb1e25f840f12ce 0x2c944a783dd01b9 0x184c2db40dd93b2)))) (q (q (q (w 0x1f765b488028baf 0x33da45fc2a11185 0x52c49d88c3093a 0x1d76202875c921f) (w 0x8dc3d0871d0f39 0x19740868ccb0d56 0x351a4a6c0b31a8e 0x291625689db8166)) (q (w 0x24ea523c7a11996 0x16d42ab4ad5897e 0x8b43754ae3869a 0x14045abc14b1637) (w 0x7f410086250c62 0x11ee23d87aa977b 0x2b725dfc8330f51 0x2b765de84bb096e))) (q (q (w 0x2f9e2a7888b0f45 0x2f9a5f8c50b0f51 0x1ea25f3cbbd0976 0x2b8c2988be70e16) (w 0x12b456e8881068e 0x1c2e3d58bbd02de 0xd1c3858aa70f49 0x1c2e5de84b71102)) (q (w 0x151c553c50f0af1 0x7d438586071102 0x18122a3cbbd0402 0x1e2a302c6210c5e) (w 0x2cc5168bbd097e 0xb343d04621977a 0x2024377470b8232 0x1014461870b094e))))) (q (q (q (q (w 0x12fc25681f5045a 0x8045de86050c1e 0x151c05982a103fa 0x151c38d87a08a8f) (w 0x1baa2a3c7a50c42 0x22041a185050296 0x8b42a384d50bf2 0x321a2a3cbbd096e)) (q (w 0xac68a45f98626 0x33e404d8a330a62 0xf1446686610d9e 0xa0408b402b847e) (w 0x1e2c57a87a08137 0x2d0a302c6e7095a 0x232466b8247194a 0x29746a3811914a2))) (q (q (w 0x183e05984050e62 0x183a310c8fb1135 0x12ec25f84ad09ae 0x13543d284f309e2) (w 0x351c3d2460f9102 0x1e2c30787a1023e 0x2cc25f84ad09aa 0x18143558b808c1f)) (q (w 0x19863c580b30f42 0x9dc149871b02e9 0x18c431046e7835a 0x6b465286e70c43) (w 0x1c241198b608dcf 0x6b465286e70136 0x8b43d287650cc2 0x12dc25f84d50c62)))) (q (q (q (w 0x198630784ef09e6 0x26c45e81390595 0x359a09cc631022e 0x3014146879d0d26) (w 0x96c14981030f3e 0x4e407088fb0c42 0xaa09cc0b30c62 0x1abc3d682290e5e)) (q (w 0x329417b85bb0352 0x2cc09c82d30c3a 0xae3d187651276 0x4e63d0860519cd) (w 0x1e943c588810056 0x13c425b84d509ae 0x24ec05984ef09e6 0xae33084bf0c1e))) (q (q (w 0x13c6318829305a1 0x1642788a470f49 0x74081809100ae 0x135c0158b630e12) (w 0x12dc27984ef0c1e 0x1e2a015c4d5097e 0x351a09cc0b30272 0x332c26a87a5095a)) (q (w 0x13be3d080b3097e 0x12fc49d80331101 0xb8c13b889a89e3 0xa845e5816689e7) (w 0x27b40ea825b14fa 0x1c2798ca502ea 0x13bc25f84d50c62 0x135c0158881006e)))))) (q (q (q (q (q (w 0x32fc590879c82cf 0x181652287a489e7 0x13cc51c460f89aa 0x24652860f0232) (w 0x2cc318876502ce 0xcc01b84f109de 0xae0158881005e 0x46408f8a510f41)) (q (w 0x5d420287311a8e 0x135426b87a50f16 0xbe05984bf095a 0x2a8c01bc94d0f59) (w 0xbc3d284050e62 0x12dc25684d509ae 0xac46180b30976 0xdc3d2402f897e))) (q (q (w 0x12fc01588c3095a 0x23a201bc4d51a96 0x2cc31884b90232 0xbc26a84d70f4a) (w 0x230c09c402f806e 0xbc3d284bf0056 0x147c177402b89aa 0x17342fa402f850a)) (q (w 0x4e66018cc6806f 0x21aa0b3c3ed198d 0x22d2177c765046a 0x12e41168b69005e) (w 0x1e94318802b10d6 0xbbc3ce87650166 0x13543c587a11996 0x11cc4aa402f89ae)))) (q (q (q (w 0x230c3bc865d05df 0x2ae44598d9902ce 0x13543d286310056 0x12e601783ed0166) (w 0xa143d581c31601 0x12e41258c170f3a 0xb6466580b30056 0x12e6017878b0f42)) (q (w 0xf9605983e50ce5 0x8dc3c587a105b2 0x266a277c4b90f5a 0x18fc36888c30102) (w 0xd542bf850f1742 0x101437e84ab0f3e 0x1cd40dc879d1022 0x2c0427786ed0d66))) (q (q (w 0x1eb441e86730eb6 0x2cc3d284d70972 0x1e2c3d082d91996 0xbe26a8631005e) (w 0x119c3af850d14a5 0x1bc438084b5083a 0xd5c1ae86430c9a 0x38c20284ab094e)) (q (w 0x9fc54a435d81ca 0x17342e786230f5e 0x143418685c50d82 0x1014318875f099e) (w 0x2c9a186c4710166 0x17ac311829704fe 0x172c13985cd04b6 0x28ac189850d0b8a))))) (q (q (q (q (w 0xc3417f8357094a 0x348c32787010e7e 0x1eac547835d0246 0xac319863109ba) (w 0x135c3d1802f0266 0x38c07080b3080a 0x13543d2877901ca 0x1ccc37686dd10da)) (q (w 0x34c43ce42ff90ee 0xdf41858927061b 0x2cdc17a43579456 0xac412f80390f3a) (w 0x12d420e865304b6 0x190c3d486f106ae 0xacc0918d230a16 0xd6c4b988110a22))) (q (q (w 0x1ccc35982ff0aba 0x137443b86730e2a 0x135c3d1802f0266 0x38c07080b3080a) (w 0x13543d2877901ca 0x29d2071c6ed10da 0x2a3c2ea83090a22 0xa6c0ba861f1b22)) (q (w 0x1ebc1858cb9053e 0x38c36e8ca10886 0x1de420280b3107a 0xac26b86330f3e) (w 0xbc26a87a50c62 0x396319882881c7 0x4ce05982630d69 0x13543d280e31ae6)))) (q (q (q (w 0xac665b883c81c7 0x45a071c0e30f41 0x30410280731b86 0x4b40a18149000e) (w 0x176c48b830701ae 0x30c4036813880e7 0x574318802b0292 0x188a09cc02f01c6)) (q (w 0x18c4015862500e6 0x1ce01780e302ba 0x2da431683c5119d 0x1ebc3d687650f52) (w 0x34443ce42ff8166 0x1654369435780f2 0x5740158507171a 0xe621aec02f01c6))) (q (q (w 0x20f41ad886d06ae 0x2cc3d187650f56 0x2b2c01b858c86af 0xac26b8357080a) (w 0x13543d280b30c62 0xac57680e302ce 0xedc1ae40378c62 0x1cc1768175006e)) (q (w 0x2f642964037805e 0x35c08b81b50352 0x6a44bc4357860a 0x135c31983571592) (w 0xac24a850709aa 0x6a601780e302ba 0xd3c0188c1f1591 0x314209435789ae))))))))) (q (q (q (q (q (q (q (q (w 0x35c08b843306bb 0x119c60182fe88cf 0x6a428784810c32 0x135c24a850706ae) (w 0x38c0ae86310056 0xdc2a78073005e 0x2fc0a041a989aa 0x23c2137c26f018e)) (q (w 0x6fc5c580eb0ba2 0x1e7c09081230eea 0x1e843d788110f56 0x9bc15880e101ca) (w 0xe241c7850708c2 0x176c48288af0b02 0x574318802b09ae 0x153c059802f01c6))) (q (q (w 0x21dc39986e9006e 0x6a40cf84d50f4a 0x17344dd877c833f 0x14440cf8307115e) (w 0x2cc01586310352 0x1cc1768175006e 0x176409c4037805e 0x5cc17580d50c46)) (q (w 0xbc071802b0c62 0xdc53f80e280e7 0x1ba4408403780e6 0x8140a288770232) (w 0x18c43128037151e 0xac26a87a509ae 0x1ce01780e302ba 0xda071cc370f39)))) (q (q (q (w 0xbe017807305da 0x2e1a01bcc6d0f39 0x2a442e240739972 0x1ccc36e8073080a) (w 0x25b42e68877107a 0x1e9426b80b30c66 0x135414f841f09aa 0xbc5418175054a)) (q (w 0x107c15841398056 0x2cc26a829f0f4a 0x5d409c849d08c2 0x4e6017802b1506) (w 0x1d920cfc24919fd 0x21b418587ad1466 0x2cc0d8883d0a5a 0x143c03b818b16be))) (q (q (w 0x76c3418b29034e 0x2c4a0d4c6330c62 0x15c16682d3174a 0x6d429641bf8f3a) (w 0x6fc04b8021040b 0x16442878cc7031e 0xedc1aa857d0afe 0xac319839b073a)) (q (w 0x1aac30b886d0c62 0x24c03b80b30cba 0x135c017854f0352 0x278c0da8a0c8043) (w 0x9be3198003031a 0x6fc29889a1198d 0x16042c8818f0a5a 0x16c484857d0a1e))))) (q (q (q (q (w 0x84185826f012e 0x18c401586330126 0x135c017854f0352 0x2cc32e87270d56) (w 0x52c1698b128043 0xd0c2ed85070c46 0x18c4198896b060a 0x1974355802b09ae)) (q (w 0x812049c4d50166 0x1ec20c7c633031e 0x154c2d4834d0156 0x2cc29881b1036e) (w 0x2a427b8352837f 0x24ec4014035806a 0xd2102c0b30f62 0x13dc219403587d2))) (q (q (w 0x36e66381af01b6 0xedc137c2370b55 0x81401a8ac901b6 0xb4c1748619037e) (w 0x241c02a8413059a 0x278c2bf8581000e 0x63c2878579176e 0x6a43ce86310126)) (q (w 0x197439384d70a9e 0x8426a81390166 0x63e015802f02ea 0x1d20dfc0b304dd) (w 0x81605580af02be 0x96c10285f70ed9 0x6c01280e5035a 0x3961db800309aa)))) (q (q (q (w 0x6dc2d482050f61 0x39429685310362 0x16040df83b7078a 0x18cc318836d0afa) (w 0x21dc39980b30a9e 0x278c2878509031a 0x2b22072c4d70006 0x63c0728303060e)) (q (w 0x5d40d4879d0042 0x1c9c26b802f0a9e 0x8609c80b30cba 0x3960028c711481) (w 0xd429687b109f9 0x63626b86330a96 0x6fa0c7c93b1625 0x2b240c780db076e))) (q (q (w 0x16042c88619031a 0x15c48386f30a1e 0x104c520812b00a2 0x1a3432e87270d56) (w 0x24c16980b30ce6 0x844c882e901ca 0x5d40d4879d0c62 0xbc26a854f0056)) (q (w 0x6ba028c13909ae 0x186421984f509ee 0xc1c1b680750afa 0xba401584d70c62) (w 0x152c01a4075805e 0x1d44828ac918f2 0xac05e80c9031e 0x153c0d4879d0c62)))))) (q (q (q (q (q (w 0x4e4059865d0d56 0x143c01782e905a6 0xd626b800713c6 0x142401a8d3705a1) (w 0x14400389e3012e 0x264417480e50126 0x1ccc31880210f4a 0x5d40d4879d10ee)) (q (w 0x135c017854f0056 0x863d684d50272 0x6c0d883b70409 0x270c3348bd1037e) (w 0x1c9c26b86331056 0xd626a80b30cba 0xd43d78c150f51 0x1974393821302ee))) (q (q (w 0x2cc339868d1266 0x176c18287ad09ae 0x188c2c085910ad6 0x1e740ef86310c4a) (w 0x153c01581750352 0x4e401081b9005e 0x2cc443402189ae 0x8416987ad006b)) (q (w 0x2cc32e879d0d56 0xbc2a781750352 0xa0c311402189ae 0x18c4015802105c6) (w 0x1dd43d54021805e 0x26140dc80518166 0x18943118af70b02 0x26ec3d440758c62)))) (q (q (q (w 0x52c28383b70e4a 0x14442a789e50166 0x1e943d582d30166 0x2cc4f2409389aa) (w 0x24a06dc2d3017b 0x15c04b40938056 0x6e412380e505a2 0x14405480b10df2)) (q (w 0x28443698581071e 0x24ec018809309ea 0x18c406d814b1186 0x1d417482e302ea) (w 0x153c010802b005e 0x2c2028c4d70272 0x1f7202bc031035a 0xe3c25080571276))) (q (q (w 0x28442ce8303060e 0x5d431884f509ee 0x1d416982e905c6 0x84059802b005e) (w 0x15e26a81390a9e 0x24ec049c0b30fb9 0x6360a580bc81cb 0x45c061829d147d)) (q (w 0x2e9405e418f8062 0xf8c4578431031e 0x3940c685071806 0xba40ba805100ae) (w 0xbc03a82d305c6 0xac09c80210a9e 0x20443d240218c62 0x135c165811900a3))))) (q (q (q (q (w 0x21dc3748631005e 0x195c3ef405789aa 0x1f3a03ac0b30eea 0x265c4db40e58cae) (w 0x39403a81b91512 0x15c12d8b3f04f2 0x1604288802f09ae 0xac31185cd0c4a)) (q (w 0x135401080b30c62 0x230c0b3893a80af 0x2cc16989e500eb 0x2bb4017805705d2) (w 0x4e4318802b0042 0x33fc116880280af 0x143c16982e900ea 0xa14059862502ea))) (q (q (w 0x2bb402b858b13f2 0x18c401584d70042 0x1962010c139005e 0xbc01086ff04b6) (w 0x1ba402840218056 0xbe1c9802b90ee 0xbc07289530e6d 0x308c4bd825b0166)) (q (w 0x2a0430f85cd0c22 0xa4c166811916c2 0xb9c31281fb0592 0xbe30480210bc2) (w 0x9bc02bca770fc1 0x1d6c3168735119a 0x18d45e485e50f3a 0x96c10085810166)))) (q (q (q (w 0x165c54081fb0592 0x13fc1db82e70c4a 0x182430f802f122e 0x8442e802102e6) (w 0x9f4095402f8c12 0x46430240758bce 0xbc0fd82e7059a 0x112c4ce40e58c12)) (q (w 0x184407289471726 0xb2403a84b70822 0x7ec1738b61059a 0xbc25f860913f6) (w 0xbc25b89590042 0x39658e8bcc80eb 0x1824173817300ea 0x75c55340758042))) (q (q (w 0x18240108cbd0b26 0x5cc01080e48273 0x1462072c2e70c12 0xb3408c84ad0bce) (w 0xbc09c80e503f6 0x182431a860905ce 0xbe03a87a30042 0x1d60ff80a904a9)) (q (w 0x253a072cd190f5d 0x16c3b4413994f2 0x178c416887d0766 0x63614188ec82cf) (w 0x63e1b9837b0ac5 0x6a60a585030d8d 0x1e020d8c307079d 0x1e4a0dbc77702a2))))))) (q (q (q (q (q (q (w 0x6de0db8157029a 0x2ea0dfc46b103d 0x70c41c41df803e 0x816059867283ff) (w 0x181c2c58a0913f1 0x12418b86b684ab 0xce4204840118d2 0x142c268839d031e)) (q (w 0x1b3c1ad8ceb12e6 0x20f4376862d123e 0x9be6428296831f 0xd2213cc02d13b9) (w 0x179457242938bca 0x6cc13382aa8563 0xaae0148297005a 0x1fdc3f48da515bd))) (q (q (w 0xac450e851085ff 0xd3444543498bca 0xd5e2ab83030642 0x280c0ba856f17a5) (w 0x2db41b7860b13d2 0xc181832107ae 0x16ec2cc836e8643 0x1e721b6c003134e)) (q (w 0x2dcc1ab437399e2 0x2c742ac43578aaa 0xd5c0da850f0642 0xc861a481b50c12) (w 0xc181834d1541 0x330c58a85008693 0x10ac4ac43579a3e 0xbc0d485011862)))) (q (q (q (w 0xb4c49d860915aa 0x1acc0a586c705ea 0x2cc3d88673021a 0x8a40e782068353) (w 0x1e7404681911aca 0xfd42e541a98352 0xf3e3d28207880a 0xb341aa81191af9)) (q (w 0x319a1f1c60b0afe 0xfa63f1883d103e 0x1b1c1db881f0f4d 0xfd605981a907b6) (w 0x22540598b210edd 0x6a41ed86c707ea 0x182458e43f58f4a 0x54c3b243f587ea))) (q (q (w 0x16dc100875682a7 0xc843ce83f50b7a 0x21ec36343218352 0x2c6c11443f58296) (w 0xfd4200c08d0322 0x81a0d4c1a90642 0x2cc590432184b6 0x1d94219c79d0827)) (q (w 0x10040d484d70d8e 0x6a60d484d70d8e 0x10063f589df0fd1 0xbfc3f289df0fd5) (w 0xf744ea87e3103e 0x6a405983b707be 0x10746d342ff8f3a 0x285408685f103de))))) (q (q (q (q (w 0x1d1433986b30be6 0x207c4b783790cba 0x1e1a225c0b30f5e 0x100422587890b4a) (w 0x1f92200c7e313aa 0x10043f887ef0b4a 0xf32200c9d50fc6 0x205c188837b0b9e)) (q (w 0x133c11b8833182a 0x30541bd83cc8897 0x11bc23282371066 0x1eb21bdc77f0f0e) (w 0x112a1e6c4730af6 0x1ebc1e6878706f6 0x100426e87a50f52 0x197436e87270e8a))) (q (q (w 0x6a404c80b30c2e 0x25521bdc3930f3a 0x2cc4ea87e30cba 0x15bc1278d1c879b) (w 0x31c46c0860b13d2 0x6c1c1815f06de 0x24ac1d9894b12e2 0x21c00184d71356)) (q (w 0xf343d744018352 0x143c17f837b0802 0xe0c2c5836e85ff 0x2ec49589a71296) (w 0xf7c17f80870006 0x2354315437b8352 0x135c0b089ab0d4e 0x21c00183df06f6)))) (q (q (q (w 0xdee0d482ff005a 0x2bc03a829d04a5 0x2d5c129c087005a 0xe0e17f81a906f6) (w 0x2c7c05d8385134d 0x2c641b789a6870b 0x2ac63c838500de 0xc129815b0706)) (q (w 0xdec58f80bb0a1e 0xbfc0d48087005a 0x1ebc11b8bbe80df 0x1bc1db80ab8f5a) (w 0xfa2037c79d06f6 0x2cc1db83dd13aa 0x65c15580e1179e 0x1bc19685e5010e))) (q (q (w 0x2b0c18042538352 0x275430d87ad1aaa 0x18c426b82930ae6 0xac412988d7075e) (w 0x1e74037832d179e 0x156a037c1a9010e 0x179457342538692 0x8b44ea810c8527)) (q (w 0x64405982290557 0xac60d4808700de 0xf7426b88f904dd 0x21c6b881911aea) (w 0x1bc0d482b104df 0xe041838ca685ff 0x30e415883dd152e 0x359400182ff0c66)))))) (q (q (q (q (q (w 0x2d3c12982930452 0x1bc0c88c8d1aea 0x8ca129c1a9010e 0x8a412982938532) (w 0x1bc0c88d651aea 0xa84037c1a9010e 0x59626b816484a7 0x1f8416981d707c5)) (q (w 0x96c5bd89e500ae 0x1acc30b86ed0a1e 0x2cc3ac87330ce6 0x230c26b84bc80af) (w 0x1e720ebc14b13aa 0x6c1d7405780ae 0xc1c1b6836f02ca 0xf7c4e889e9182e))) (q (q (w 0x21c001850f00ae 0x5d40d4825303ae 0x6e037829f0536 0x163c164863106d9) (w 0x9341fe81fb0406 0x2cc4fe405787be 0x5d400d805702cb 0x75c3ce829f0536)) (q (w 0x6e0d4806f04a6 0x6c573854113f9 0x17840d480b303ae 0x6e3ce825300de) (w 0x644114826f0555 0x1bc2f082530036 0x6e05981a9010e 0xc00d8bdd02e9)))) (q (q (q (w 0x8a40d6808d0322 0x15e14d808d0322 0x18a2037c1650f39 0x4bc2cb8601071a) (w 0xb4c11687ad02ea 0xa7c4f2810d16f6 0x1acc02b879d0536 0x10fa02bc0b30ce6)) (q (w 0x141e541a98dba 0x2d2c2ba89a883af 0x6446b288a503ae 0x94e26b8003011a) (w 0x2cc1ed8a270d45 0x19cc359806f09ae 0x1be2f082530166 0x1bc0a583571185))) (q (q (w 0x2b12037c2a109ae 0x6c03782538912 0x275402b406f84a6 0x254202bc06f0542) (w 0x15c56280fd12c2 0x28a02bc5e1000a 0x20d406b8117084e 0x2ac403581fd0152)) (q (w 0xb43b3829911c2 0x3d40a586c7010e 0x94e4808ad080df 0x2752137c0030db1) (w 0x22c371406f80de 0x91411242ab8006 0x1412112c191039e 0x135449d814b11de))))) (q (q (q (q (w 0xac63b388c30916 0x18a17fc4d51215 0x262c1b38069159e 0x8438b40638106) (w 0xc060b8894880d3 0xd262818cfd0a01 0x2ad44e985b50fa1 0x122428243578652)) (q (w 0xdb637289ac86cf 0x2d721bdc8710949 0x3721c0c1f71ac6 0x1ac61240dd82be) (w 0x276460182c71a1a 0xb1e25f80210a06 0x1b021c1c30b1441 0x25bc40f84af077a))) (q (q (w 0x20f437d8c2f08ee 0x436118810c870b 0x16921c6cc0b0a05 0x9243a643bd88fa) (w 0x19220c5c5450316 0x1940e543cb8c62 0xae425481ed0082 0x19ac35086e9026a)) (q (w 0x135c43985048083 0x4d6428825080cb 0x6ae0b781ab181d 0x72e0e7802f14f9) (w 0xe20f6c4fb0b79 0x544342425184ee 0xed403088dc8573 0x6440c980f0879b)))) (q (q (q (w 0x4d609a8d2487c7 0x2db21f4c3a70a4d 0x654646431f863e 0x10dc1d984c68803) (w 0x215c521821d068e 0x109e1828d25121a 0x252a225c5b116b9 0x2aa42c584270bc2)) (q (w 0x11cc31d44278a1e 0x98420185ca88cb 0x1c7c39086430d76 0x6942d08589141e) (w 0xcf4023801103e2 0x1a34624821915fa 0x1ccc31688250ce6 0x142c2b483770eb2))) (q (q (w 0x6ae0d585bc83e3 0x1402130c69717d1 0x52c4618403897e 0x2dfc34c82b488cf) (w 0x138421c84a688e3 0xe5c27184a88873 0x12bc258889888ef 0x125611b81fe8903)) (q (w 0x12863d78adf0f4d 0x13b2255c5dd0a51 0x840d144b58c72 0x12e634986668347) (w 0x131e132825d11e5 0xc0c2ca89110b75 0xd9e26a836689c7 0x2b42276c3db0761)))))))) (q (q (q (q (q (q (w 0xd1e2ac834707ae 0x115a1ebcccb0ea5 0x1e8a22dc45b0c66 0x332c45044ef9922) (w 0x1aec19f826089e3 0x7245e1867f062e 0x1d6c3a4835b0ad2 0x2f8c0ba43178166)) (q (w 0x76c3058b39034e 0xcfe5b486ea83b7 0x23920d1c4bb0345 0xbd225dc0b30a76) (w 0x220468742f58166 0x35c437c44f39866 0x13de6ab80ba89eb 0x2d4227ec0810f39))) (q (q (w 0x9e40ce451982ee 0x131605984c484f3 0x31da18ac3150731 0x24744b7451f848a) (w 0x1516059847d1036 0x2ea22a5cc1b0f5d 0xbea2a7c62f0c0e 0x2cc2f842fb8166)) (q (w 0x155605985f28aa7 0x16aa2abc0b30bdd 0x2cc2d3456b8166 0x13ae05984ea8ae7) (w 0x23d217bc0b305ed 0x2cc4b745758166 0x162605986b48afb 0x1972264c0b30991)))) (q (q (q (w 0x2cc40d458f8166 0x1676059875a8b33 0x25ca2d3c0b30c59 0x2cc3af45a98166) (w 0x173e0598a648b57 0x207a2f7c0b31669 0x2cc41345f18166 0x17d60598a528be7)) (q (w 0x2a1a2fbc0b31039 0x2cc49746058166 0x18460598ae88c1f 0x223a30cc0b315f9) (w 0x2cc57f46218166 0x18b60598b008c57 0x1bf2269c0b309a5 0x2cc47246398166))) (q (q (w 0x139605984e48c7f 0x1a220cdc0b30335 0x2cc49146498166 0x197605987308cb3) (w 0x31f2330c0b3185d 0x2cc44f46678166 0x19ae05986d48cd3 0x1102339c0b30e59)) (q (w 0x2cc2b444418166 0x19fe05987748ad3 0x1c92341c0b30e39 0x2cc27446858166) (w 0x1a2605989bc89d3 0x21a2329c0b30ca5 0x2cc66246978166 0x1abe059875c8d33))))) (q (q (q (q (w 0x63a086c0b30219 0x2cc32b418f8166 0xe1605983848caf 0x6fa15cc0b30571) (w 0x2cc0f841bf8166 0x2ce059826083e3 0x1e9a130c0210a01 0x1ad63d0878b0c82)) (q (w 0x19a235bc2d90179 0x165461f46d58232 0x1ed236cc6250c46 0x2c12371c9430cfe) (w 0x19fc11487b50d7e 0x16040b886e3033a 0x1eda371c7bb0006 0x1ed44ed84ed0966))) (q (q (w 0x47c37187a50cfe 0x16043d9878d0f76 0x169c2858cec8dc7 0x1b9e3e987d50dcb) (w 0x18bc318840d1359 0x1bc62b687aa8ddf 0x18bc62585b10a51 0x1bf606c81468de7)) (q (w 0x169c48f84ef0acd 0x15b437881b90b02 0x1bc62f887a689df 0x13aa37fc1770c31) (w 0x1fac3cd84b30b9e 0x311c27445cf8f9a 0x492384c4b308d6 0x1f143db811f05b2)))) (q (q (q (w 0x1a6c26741258e12 0x1e4c131846b0516 0x173c092878f0f1a 0x1b7c67a866a824b) (w 0x118424f84cf0dc6 0x1bf40a781250926 0x250c0c987190f4a 0x184c30a83930372)) (q (w 0x14c02e80070b2a 0xf7c1db87fd173e 0x313402c83b50616 0x2b3c35f8c2102ee) (w 0x78c0f384ef0c62 0x4962b681fb0c12 0x53e3e286970f25 0xae43cb85f30f29))) (q (q (w 0x12e4084414f829e 0x1e14147847d0213 0x12e63fa87bb0fce 0x1e0c4008109051d) (w 0x38425c85f30f72 0x109406b814b08b2 0x51452680cf0856 0x18bc31886fd028e)) (q (w 0x4943228ab3029e 0x1afc1858c2102ee 0x2e7c1da87fd076e 0x1740298059159e) (w 0x79c0f18c4d0006 0x182430a86130b2a 0x7ec2b681b90c62 0x2b3c0f3405389de)))))) (q (q (q (q (q (w 0x14c5c283890c12 0x18c42b681fb09de 0x1eac45c89a480a7 0x4c40a240598f52) (w 0x182460740cf96b6 0x14cc62441098c0e 0x17bc5698d42824b 0x1fec314413185f6)) (q (w 0x51e36e8616828b 0x1eca0a7c263040d 0x78e3e487c71236 0x1e942ce8735029d) (w 0x1e843cf8607029f 0xc8414b442b8c12 0x10fc070862f0c0e 0x1b7439a842b080a))) (q (q (w 0x1e9423086170b3a 0x18bc288899f0a52 0xf2464743218c0e 0xbca215c4af0793) (w 0x6de10286b3036e 0x1eda179c59b16e9 0x304c14f879d092a 0x181c3f386090f8a)) (q (w 0x5240a58130892b 0x23ac3db838f04c6 0x5d414d827f0502 0x6dc50582f3092a) (w 0x1f143f488bb0612 0x167439a85eb0c12 0x181c102868d0d66 0x1f2c5d187f28263)))) (q (q (q (w 0x1604625879d0c36 0x8b416984ad0c52 0x1bac05e857d123e 0x123423081310b4e) (w 0x182430086070906 0xc84248848913aa 0x15f416a842a8263 0x6de37580bd0be2)) (q (w 0x4c43e387ef0fca 0x1224248846113aa 0x12aa098c6090642 0x181c2888131133e) (w 0xa0613186988263 0x1bd2179c2d30d29 0x17342fa43218b1e 0x10ae2f78ad2871f))) (q (q (w 0x18a2246c14715f1 0x163c3554495962e 0x12e613f82a88957 0xba44be83891699) (w 0xedc27344ef8042 0xfae1f58aac8adb 0x5bc14381730551 0x173e3048d408b37)) (q (w 0x18a22f7c2630ca5 0xd441a58bd70bae 0x245c2cb8b7505da 0xb9c5e6434b82e6) (w 0x288c50c45d782e6 0x34244538b0c8c03 0x15341f546158296 0x1b1c1f5c5970ae2))))) (q (q (q (w 0x18522a6c59b0ece 0x15362cd854d0042 0x17544af8495086d 0x165c01084bf0c52) (w 0x7fc3f2443785da 0x17c434687c50fce 0x9143ce854f040a 0x12544c183b7045a)) (q (w 0x5bc14384610bfa 0x173c31485d50a9a 0x295437744958b2e 0x1f1a2a7c62f0c62) (w 0x195c13187c90d0a 0xedc1c9854f0f4a 0x30241228c808a9f 0x2e2c0f1457182de))) (q (q (w 0x91429887a50f3a 0x16dc3a487350dde 0x153c2ce8bb50b76 0x125424983930ae2) (w 0x2a3c2e685d50a22 0xa1c2e7862918fe 0x78e21b82ed0b2e 0x13e60f184f91415)) (w 0xedc25685f70f4d 0x78c21b854d09f2 0x1a5c34b03c7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(11,1121523315909451977),(12,102816082436129),(13,963884132261617799),(15,8486322025807343861928),(16,1843423),(21,128657223434266),(23,123707608981677),(26,175929444237359),(27,1058449279075876910),(28,1040432131183337622),(29,896308694488260742),(32,567608602161244327510371236169081812107281),(39,544750443661985150461935739019),(40,1558374128293625882),(41,16846266539),(43,136903090692231),(44,13356496678129605500975),(49,8191291231262745960587),(50,8302030243050049241230),(52,15100747921),(55,1008920128266493985),(57,1540357530223042582),(58,594274089530533616215502471304),(73,131951059501088),(74,1040450275608510671),(77,7969808679346279465096),(79,235851083235354),(81,66498631664601462463430801),(82,71637525718743957326094478),(83,8264934056631018258465),(85,1117024664418910255),(89,58829241442374),(93,123160269013145),(94,491552),(103,66497856892333821558620298),(105,64383048328715367900954771),(109,1548320),(110,1013431976378736785),(111,995394484165582994),(113,128104447197230),(114,136349643120727),(120,8486502173637977514081),(128,117657945956491),(131,8301967174510170022033),(132,1130500275238699174),(134,3154452512),(137,11745435787),(146,13208413754460539248678),(150,66497856892333821558685842),(151,136905372664015),(152,1130540411775557798),(153,3959873558),(154,132506923270320),(156,8892389116998886039767),(157,7464535870466947643140128429957191),(162,1099008066014814396),(163,343),(167,1053968771003670583),(169,10201727009),(170,9150666050929377345680),(178,16106512416),(179,69823657410009292852551878),(182,222104838832168),(194,6125540256393235927987932551790632),(195,100616656707630),(196,792729753027223687),(197,8892371099300633370793),(198,16779018421),(199,481941791152136206),(205,9150621010532305518689),(207,1085496718316134569),(209,8634116681719883628751),(211,1058448728514699406),(212,1932092624492707862),(213,72846414644858892733243561),(215,594274089419844137426158207116),(216,75264524660122166715080909),(219,508960090112876576),(223,544988887064903712),(227,13355924648406880313355),(229,123707608916141),(235,9076635854412849528967),(237,1058448728514576526),(238,72544219934816898037104779),(239,569520126145240954462455267481),(240,1126036262459547853),(241,1121528809977520183),(242,579425459811504062688765771947),(246,609139345669368582632476623024),(248,32947176651640216291196966),(252,126447528566823),(255,91277847448039477437923375),(258,432),(259,1666460520423284786),(265,1360149213027319846),(274,8892172917275381571719),(281,98967926169768),(284,190221686333466),(296,1040432131384664214),(297,614091105900292574228126490822),(298,1085496717980967118),(299,14832787602),(304,123709823844512),(310,116010692018355),(311,8634008573885799587975),(313,13726043988679308509266),(316,4665489053949179132450127045886097),(318,8486502190685306970251),(320,481917599413035034),(322,132506923532469),(329,824256050064851097),(339,616564870211069025041126121676),(341,8486434621845811880075),(344,1108003716303339553),(345,916185040805901156987932467227),(348,6510215197),(355,72544183266517527542603921),(367,2250764014361208225820),(375,124528251687765581783891993),(377,12683968544),(378,21475328048),(379,21475328032),(380,175925887369248),(381,21475229728),(383,1013428127618302105),(384,131953543487632),(390,1040455772025577518),(394,826970243478623977606033326094),(395,145657968840491532117740717651911742996490),(397,103375185313602399407554632),(398,1121528814205870288),(399,8892371097101610336457),(400,353),(403,8560329705973458714759),(415,16107307040),(419,614091105900306089425726202024),(420,8302034753246746378393),(421,1085486818819022903),(427,596756922740564275981603750065),(430,14363025559),(432,1121528812930728141),(433,1058442131310518414),(435,1121520016703488160),(438,609136020754362200886062227662),(440,128656686538895),(441,932345739991900206),(442,16712081580),(445,194069976989770),(447,999912930488664206),(448,616566985941785177053134708909),(449,1108013067184693287),(450,1837521979582971929),(454,8892344075503913009312),(455,16442474578),(459,1504246261309063238),(460,1504246261309063182),(461,1504246261309030414),(462,1504245711217672206),(463,1126002722791047322),(466,74962293151167066548863143),(470,129205167022126),(478,544997683828621337),(484,4169401056007138213937),(485,1058468520529404079),(486,8634076139426088837262),(487,1666460520424325170),(491,12766200854579981811771),(497,8191178623677325320289),(498,491568),(499,11142887365091176865806),(500,74357498236005668240351375),(501,1121528809977520273),(503,72543740504141109051113629),(504,137455128420525),(506,132505043861537),(507,12987016787981905813536),(508,1080987070167130256),(510,1085497266461343889),(512,8671010148973494280327),(513,1013431976445870237),(515,3210107309380807507974),(518,616563660990074480886256615624),(519,1013431976445845649),(521,3154378769),(527,117659959230487),(531,4888642615820053363488315760042145),(532,5050929131561555841342280952332494),(533,15090877866301538574368),(534,13356496611057450049583),(535,72846304045474638944657577),(537,11677204497),(540,104575662465883921071685655),(542,1540279456911474758),(543,1540279456911474710),(544,463919145969901590),(545,1540278906820018198),(549,72846525437937515333279914),(557,972895731106496662),(562,9224362895299089530905),(563,1013431976445804577),(568,777520042916281023267550453810),(571,856755456070445147123125329946),(573,70725112282324409625468942),(576,213311766110280),(579,5030634340139659691400424112971984),(582,5906292758),(585,136905372663886),(586,41709579284500874139425513939494346807),(588,172633795026994),(591,136903761952921),(592,1117015858796429344),(594,190221686292554),(595,190221686292506),(596,190221686226970),(597,321),(602,12987052816778656350240),(604,136352126910632),(605,66528037503049),(606,9187491980680044454033),(610,62129386946608),(611,32340795046248860879224838),(612,3579082729849385910298),(613,1126029114895097995),(614,12987052816778052313120),(615,188022394642502),(616,1558304301116940314),(617,3948067150369521066031),(625,1126032411752628400),(626,74962256289212361784475745),(627,544988887400505424),(628,12987052816778924843040),(629,1585320401323032608),(630,8892344075503846113422),(631,8302025737799812227225),(632,5755654399414306750502),(633,8892344075500691595409),(634,6899906538516717379726),(635,8265145765396795760783),(637,74357498236005668575912142),(638,79724190720046),(652,8633913992245639495719),(654,96768433111086),(655,1085496714558021798),(656,74660061741312600339505294),(657,8892371089404491858087),(658,1112498521582665895),(667,36573880323514957748928556),(668,13208413748962376736809),(674,9224218780111684763673),(675,1121520016770343085),(676,1666456662535790647),(677,136349643186265),(678,132502761431073),(679,341684873356644387786151011018169679208503),(680,136905372786857),(681,206716307144792),(682,206716307046488),(683,206716307144808),(687,14027415695),(692,58830449360938),(693,1657386792527724592),(694,941318849084227671),(696,75264524664630714949877933),(697,1657386792527921232),(698,206716306915413),(701,66528037625944),(702,53332488683552),(707,4021867640762111950892),(708,3691397142),(710,9224457533572756652212),(711,413),(716,8121122904),(717,16644415543),(718,420),(722,544997683829080096),(723,424),(724,58830046773327),(725,56630755123279),(726,1108013067184922663),(729,135806062395580),(735,13577312604388260962351),(740,67103352950441143818174599),(743,132505916629165),(745,13726043988679308247090),(747,136355281068205),(758,707145415577936006),(759,63777177821239),(760,53332220182560),(761,58830784872486),(762,7785431122),(763,53332488618016),(764,108203325476540737525571663),(765,132505379938449),(767,1932092074401251350),(768,609139345816901997328015720649),(770,43435675926542),(774,75264635367607107359219900),(775,481918149437308975),(776,58830784905258),(779,428),(780,26391433527334),(781,7583686688),(783,137455329837229),(784,463901001410535438),(789,53331481591834),(790,32989308600346),(795,74357424381469331073425555),(796,32989308706842),(797,1126020861242572832),(798,508960090113040416),(799,8121024600),(800,6510043165),(801,213856219643910),(802,69521425946094037854437510),(803,216055242899462),(804,463901001343385614),(805,213308745809960),(806,222652312666118),(807,224851335921670),(808,224853617901608),(809,7785300018),(810,3449143),(812,11807042209897038299168),(813,3547451),(814,128656685629522),(816,1585320400450592800),(817,3186967),(819,130868396936808676827742222),(820,32439284351002),(822,216057524879400),(823,932341341543014539),(824,216059672625224),(825,175925820129309),(826,16510599355),(827,3186983),(830,3186987),(831,59380809195562),(833,1441281085925613600),(835,579425459885164924444906749999),(836,13577884581332616077360),(837,67103057766500568564629638),(838,3547439),(839,33851841631294956146851856),(841,3383607),(842,4026925088),(843,3959767069),(846,3547447),(847,3383611),(848,3416379),(849,75264524601570973110100144),(850,62870636662092568835793031),(851,1085491220153868441),(852,896344155198518650376834343010),(854,435807790716356108556700885127),(855,544999332425162777),(856,100616858042521),(857,3547457),(858,15033909404),(859,3959685149),(860,3187015),(861,218258695880776),(862,222656742391880),(864,224306009833544),(865,549710062648836114465542234251),(867,15033565217),(868,136905036882101),(869,65287897906425678936473735),(870,8302034751047253360797),(871,3481935),(872,1040432130981970062),(873,123709622419609),(874,85216111026218),(875,1085494517749383337),(876,9224457525324674465973),(877,66496823744058005826723980),(878,3514711),(882,59380809392170),(883,8634112167667311427626),(884,3416411),(885,393248),(886,3514715),(888,123151208546336),(889,5091481569252993758552307342368934),(892,12282331289),(893,3514721),(895,91812442529834),(897,3911169165215450349574),(898,1013431975439179921),(899,1013431976781357201),(902,72846414644858892733243558),(903,15033663548),(904,198465338834984),(905,129208120230103),(906,3416427),(916,1013431426623332551),(917,9076798002144061022343),(921,3416435),(922,3449203),(924,1040445325121503367),(925,132505983885488),(926,9664061472),(929,9150670557278186832060),(931,132506923630768),(932,3449191),(933,56826413324833400894414988),(935,75566497648920365718945964),(936,932341341542989970),(937,1558374127755821082),(938,508960090381549647),(944,9150670554528199868616),(945,12618608887587232473170),(947,15033663521),(949,129754922918058),(953,1085494517279613073),(968,1085468127255675049),(984,131951059410991),(991,8892393607397393727520),(993,9150593984536695742522),(1005,1693419987324903511),(1009,1117015867252736089),(1020,12322934001327489499206),(1021,14832836817),(1023,1058448728581586990),(1026,8670969627573977489550),(1027,8670969627573977735313),(1029,8670983143871089336523),(1030,3088705),(1031,62266173752290751940788358),(1032,1558374127755780122),(1033,119311441690777),(1034,4464634536726706651168),(1036,73752592536779443454320793),(1040,74962293205220159091564751),(1041,131951059804241),(1042,3481959),(1047,1837521980254511180),(1048,93469628833838),(1049,544997684231667760),(1050,116562259992721),(1051,1058448728514674830),(1052,11142297321521979711530),(1053,1666385744035799095),(1055,1108007568553402503),(1056,129204092354606),(1057,65289927079803932852248712),(1058,11142315338119512449038),(1059,11142887365099632590862),(1060,12081045675),(1061,170436785004582),(1062,170436785922103),(1063,132506722082992),(1064,132506923376816),(1065,8892344074404871397580),(1066,2629947),(1067,132506923630800),(1068,132502963167313),(1069,1044962122311065775),(1071,1126032413766205642),(1072,1085491219751624864),(1073,102816283861146),(1074,137454457438423),(1075,2892097),(1078,3514703),(1079,1085496716370075823),(1081,8191349783555661750414),(1082,4464639028780387893288),(1083,416),(1084,131955220553809),(1085,132506252337312),(1086,1040449725382910154),(1087,123708950970521),(1088,15101305032),(1089,1040432131049119914),(1090,3481903),(1092,176475576131606),(1093,8634076139976448901318),(1094,7674566190327541407759),(1096,132503030833198),(1097,1117025214175510701),(1098,136345952133207),(1099,136354474958935),(1102,842269349062525062),(1105,1414163272303042586),(1106,137455464095951),(1108,1085494515534741673),(1109,1121528814138654798),(1110,138002401157258),(1111,9224471047120954818764),(1112,9224430507025914781835),(1115,13208413754460270542886),(1116,15704318051),(1117,1053968771675086944),(1119,136901479858209),(1120,74357129233564152391491722),(1121,10470228001),(1122,8191327264458348617875),(1123,9076798001594171072659),(1125,72846082666534654858330288),(1126,3481969),(1128,26297235985448724523532298),(1129,8892371093803075444872),(1132,1441218404366417937),(1133,1040428282691068039),(1134,8634076139426088599690),(1135,6494024117452704669832),(1137,7969930299079226892424),(1139,102816485359770),(1140,137451504312474),(1144,1918659564040838266886),(1145,32340684347767820887670790),(1147,11142315338119445266446),(1150,1053944579265749130),(1151,170428262178838),(1152,132505379938511),(1153,13208332681418425950255),(1154,1126036262123962580),(1155,1126029114626760843),(1157,8302034750498034417817),(1158,132506923581610),(1159,1121520016166191137),(1160,1126029663242092732),(1161,16712130787),(1162,16577749175),(1164,67103316034431699526033555),(1165,13208350699117684908079),(1166,137451570896989),(1167,3481963),(1168,137454792966325),(1170,96218677321870),(1171,13355929156954645553199),(1172,65289410557456870878118033),(1173,8892330556458223648903),(1174,609136020754384719434290413768),(1176,132506923434153),(1177,11142914397690499817514),(1178,1630361895893065770),(1179,886440332837500368822245015622),(1180,1085491220020134095),(1181,10470162465),(1182,609136020754357694537386868870),(1183,129757137567925),(1184,14228807815),(1186,9076798001593969860743),(1189,9150670557827942711496),(1191,123709622509772),(1193,136904298930380),(1195,75264709168105197135397064),(1196,123709286916303),(1197,69521167552049472674644102),(1198,14228807835),(1200,14564352146),(1201,8670987631525918793884),(1202,1013431976446238880),(1203,1013431976714641568),(1204,137454792941781),(1206,1121531563521802409),(1208,614086269754220192650973413528),(1210,1040450275608486038),(1211,3099408829990284967942),(1213,75264709082526907604025494),(1215,1121528813870252208),(1216,8892389113697934983342),(1219,1040449725315375251),(1220,7932924208295196278922),(1222,226507515887648),(1223,1126029114627186893),(1225,13577312604388730871887),(1226,842258351462817825),(1228,8892389113697733558444),(1229,100615582834826),(1233,9076798002144061571207),(1234,13355929156955920621615),(1235,999913480378728583),(1238,609136020754362200886062203080),(1239,56826413324833400558870668),(1240,8120565792),(1241,1121520017039089872),(1242,1067476821644869837),(1243,128658296438834),(1244,13208413754460270772294),(1247,127008761110697),(1248,1121523315976364201),(1250,9076838540037728886919),(1251,1121530463808970968),(1252,9150688541435227218069),(1253,71032878404550149388493005),(1254,7464226349789387355817909219360840),(1255,9224435015574619799756),(1257,1040455773166624934),(1258,15033630753),(1259,8892344075504718160017),(1260,1013431975707648145),(1261,6174728218),(1264,8892393607397393498144),(1267,75264709150085300732174543),(1268,1085496717980688557),(1269,8523364149784292212875),(1271,1126034062026694813),(1272,792729753094414482),(1273,203426093613138),(1274,16443080872),(1275,1062978719843836079),(1276,1085496717980844236),(1277,137454457438391),(1279,12684984488),(1280,75567051285455598970831048),(1282,544757697290793403921059741836),(1283,74357129229058902691332242),(1285,14832697501),(1287,4132561606655254822952),(1288,1126036262123962585),(1289,123624987840968476690931730),(1291,9150670557827942645841),(1292,9076798002144061587654),(1293,9076883578784056942790),(1294,135255702618299),(1295,97318390079534),(1297,132506990485703),(1298,132506990485680),(1300,74357129233564151586414745),(1301,1504253408134668358),(1303,103915392925853),(1304,222108463186019),(1306,9076798001589942689863),(1307,1630361895557636173),(1309,1108012517094400166),(1310,8523395679932774531207),(1311,103916064104594),(1312,9224214310052061986962),(1313,132506923507913),(1316,968358042658750598),(1317,118207768879242),(1318,70729023460508926341406892),(1319,9150670557277918281902),(1322,1108007568553943241),(1323,1040453574210543817),(1324,8892389113150393884832),(1325,10201341985),(1327,75564800543959785588080774),(1328,614092918772454603216626573464),(1329,137455665471710),(1331,74357498236005666428141736),(1332,8191291231262276444305),(1333,9076635854412245549202),(1334,74357461139831894129655943),(1335,6509953049),(1336,9150666051479267893455),(1337,136903762043084),(1341,12081045676),(1342,102816552427690),(1343,136901278662809),(1345,136903963140277),(1346,1108013067185471559),(1348,9224218816401273946282),(1349,3394534208924291514397),(1350,117657945514073),(1351,129207381631133),(1353,136904970133726),(1356,8892344070006086434985),(1357,8855504637148823773366),(1358,137454792573096),(1359,1121520016703463627),(1362,12684951709),(1364,16510705886),(1365,137454792704093),(1367,102264984453263),(1368,53199119357155448965939336),(1371,69521425959608685430431946),(1372,137455128150189),(1373,9187586566172521988309),(1374,75264709150085300128153800),(1375,932325396946477190),(1376,113809252556943),(1378,972895730905047175),(1379,9224489058769745641677),(1381,134156593750236),(1382,1108004270019043529),(1383,999913480378474635),(1384,614091105900292574227858055366),(1385,224857711607857),(1387,9187564043225576104141),(1388,8670969628123868012742),(1389,132506923507916),(1391,544988887132012576),(1392,544988887400448032),(1397,12322861933837510909966),(1398,1126036262459506893),(1399,1058470170803527855),(1400,1121523315976560841),(1401,100067437764751),(1403,74962256307208068865097900),(1404,188022394642454),(1405,136903627759817),(1409,1085489570551292105),(1411,8486470650642897944723),(1412,66528037167136),(1413,75567051312482695367164113),(1415,136901479989416),(1416,1085495068377948360),(1421,1450016),(1423,123708950913169),(1425,74357129233564151586283658),(1426,1013428127618662560),(1429,9076811512392046551190),(1430,1058448728716075162),(1431,9076766471994505019527),(1432,123709890822301),(1433,8302034751047790559389),(1435,222104838873135),(1436,1126002723327918234),(1437,1013423729169260689),(1438,1112518865098072221),(1439,1126020865135575208),(1440,1085463728873414798),(1441,1058449279075868826),(1442,8191286724913870004363),(1443,9187586568370605424812),(1444,8486322025257252274310),(1445,8633913992245169733770),(1446,129757137567931),(1447,1085463728604979342),(1449,9113750031586930540682),(1450,8302034753246746378385),(1452,932341891634348177),(1456,1126003273486385299),(1457,113259563843727),(1458,8265132240304329556001),(1459,96218677100583),(1460,16107307057),(1461,96218610016391),(1463,134702389682322),(1464,64987289796530653948436616),(1467,98416425255046),(1468,9224214310052397531275),(1469,175929444130848),(1470,69823804979453883109982342),(1471,170428262178854),(1473,1630427866859126826),(1476,1540287703248658454),(1477,1666395639640449079),(1479,64987511238522682488291475),(1480,12618036865563303231567),(1482,68010268680584050488115357),(1483,609136019426047986247255867535),(1484,74357461319992925412966543),(1485,9187586566722344992934),(1486,134156258083003),(1490,103916399427617),(1491,66496823744058005491163275),(1493,127008492937403),(1494,1049465171377447046),(1495,1035947225669755014),(1496,135255702642895),(1497,609136322690624141375013437585),(1498,1121528814205796553),(1499,1126029114627170474),(1500,113259361722383),(1501,100949475365906288218857486),(1504,164378196393990),(1506,56826413423925238221193362),(1507,9224218816400871252138),(1510,1117022462577959092),(1512,74357461319992925412966534),(1514,11745444009),(1515,1126036262459244717),(1517,65289410570967669760229511),(1518,6862977020473640075402),(1519,1117025214175502509),(1520,129207784300717),(1522,609136020754357692334605484166),(1525,968374537145409671),(1526,8670987641421523443850),(1527,74962477717695242857513110),(1528,15435915363),(1529,9003092100536308555948),(1531,1126002722925281450),(1532,9224471047120954556588),(1534,6899893028269067485329),(1535,96217066512527),(1536,8191291231262276198539),(1539,132503232192687),(1542,9224457533572756398253),(1543,8633913992795529773222),(1547,132503232192657),(1552,96768768655499),(1553,16443400338),(1555,941344690761965702),(1556,117655865139289),(1557,136353803935833),(1558,135801967747161),(1564,8634076139426289926282),(1568,1121528813870317781),(1569,14832787611),(1572,1612347497450889254),(1574,130305752514731),(1577,1121528813870252205),(1578,74962293209700666021634215),(1580,96768768565387),(1581,74962477695182193261084838),(1585,113811198722191),(1586,9187564045425672847533),(1589,1035945026109628550),(1591,127008492708023),(1592,10470252679),(1593,85772310077578),(1594,7600851288121161212048),(1597,62871780364736984255660168),(1600,75264524642109965081100456),(1601,4482848325663525781442146834940040),(1602,842273747646120104),(1608,15704121419),(1609,134156257820859),(1611,1666460512773005362),(1613,62871780292669494613074056),(1614,999920078052524128),(1615,102814874558598),(1616,1540297598852866070),(1617,103916399657128),(1620,7932924208295196156042),(1621,1126003273486483626),(1622,9150666053125984968876),(1624,1040455771018895529),(1625,118209782145048),(1629,16711606444),(1630,129208120230071),(1631,9224218816400804126867),(1633,9187491980133442781341),(1636,70729023428980979902242951),(1637,10469466139),(1638,1396172513293557807),(1639,1085495067438088337),(1641,777516413555760094553181634604),(1645,16711516313),(1648,98967926202513),(1649,10847144907794660253719),(1650,1040455772025577638),(1652,8523395675534191108231),(1653,1504261104783187982),(1655,932341891634380939),(1659,1013428677307007121),(1660,1657386792259280913),(1661,1666390692912095282),(1665,132505111232685),(1666,8302034753247350784207),(1667,162181455118376),(1668,9187564039927511089312),(1669,132506923532405),(1671,1013431976714248337),(1673,1693419988130340967),(1675,1396146124410445865),(1677,9187491980683266064544),(1679,9187491980683265704093),(1680,1121531013564604623),(1681,222655064268806),(1683,1085495068646301872),(1684,1013431976446197920),(1686,72845418363038630533013646),(1687,16779149493),(1688,1040455772025577647),(1689,1126032413833003184),(1692,9187564043226247192749),(1693,1085497268072161425),(1694,1639371844329496620),(1695,1085494517279621265),(1703,75264524615086170910752925),(1705,8228094636420488208523),(1706,1085494517682217105),(1708,10469777441),(1709,932341891634348167),(1710,96768164479022),(1711,936862535503691847),(1712,134702389682331),(1713,1121528813870096557),(1717,100067639189653),(1721,83568722632727),(1722,824254950418817166),(1723,1085481872895901865),(1726,190221350682650),(1732,842273747645841542),(1733,74962256293718160435437736),(1734,66498483964537087903039633),(1735,4787193422950786419182440184782988),(1738,1085481323140030609),(1740,16174645368),(1741,747786513489713465411993206831),(1742,2877773149089082458118),(1743,132503030800430),(1749,932356183070220359),(1753,9076748446053338235030),(1756,8670969628123867521163),(1758,48362825755862776908226697),(1760,6899906528621179781254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282c21bca231435 0x2f5c31786070a22 0x13e62cb81e305da 0x2ca30ac0e10265) (w 0x1f243e087bf076e 0x195e22c80950c2a 0xedc3e287c31029 0x17bc3bd87bf0d4e)) (q (w 0x175c2a684050d5e 0x78c2e68bd70c62 0x165c17684f90c52 0xc2c32b45ef886a) (w 0x15342f787a508aa 0x181c31786310bae 0x108c2e6834b17ae 0x18a40f181730bb6))) (q (q (w 0x1ebc2cb82ed09f2 0x2c6c449434b83c6 0x78e0f1854d0696 0x18e20e8c1d119dd) (w 0x1e5c3e4811f05b2 0x47e303860903c6 0x18a424985cd0a9d 0xc1c1f0873b092a)) (q (w 0x14442cd85710c12 0x165c2dd82870c0e 0x125649a87a88697 0x51227cc5a7123e) (w 0x6e427c84930bfa 0x15c40b7801f0702 0xa1c30385110b36 0x165c2dc85bb023e)))) (q (q (q (w 0x1ea43a4891a828b 0x14c40a2879d0b3a 0x14442cd85710b72 0x47c14385970c0e) (w 0xe060bf8618828b 0x9143ce81c30f52 0x166c2b88145045a 0xa1c2cb86070a22)) (q (w 0x254c306411f823e 0xc243e285d5096e 0xb4c1db834b0572 0x2c6c05e8a250b76) (w 0x18242cd811f0f1e 0x47e0f1854d0b2e 0x2c6c05e82d31a65 0x47e08f854d0b2e))) (q (q (w 0x5160b781cf003d 0x78e2ab880d05ed 0xa361468ce30515 0x16ec603827f127d) (w 0x64c69886f3074e 0x32721a5c5110c12 0x16d44f0846108d6 0xd5c10f87a50a52)) (q (w 0xb4c17584f08927 0x24040bb85d90c52 0x18c424985bb0212 0x62c0ba82630c5e) (w 0x4263cf811f1b32 0x222a1f4c5af07d1 0x1bcc57983e90a46 0x182431786310b2a))))) (q (q (q (q (w 0xfd408443e98a22 0x2241a587a107d2 0x18fa084c5110c12 0x1e7422a86871852) (w 0x14c41a887af0532 0x16dc5da822d0496 0x17ec21b8a23144a 0x18bc31884111416)) (q (w 0x181c28886130c12 0x1b1c3b389d50982 0x1d143ed86868697 0xfa65a0858f0f3a) (w 0xfa4129824b012d 0xd443d78a190f4a 0x16dc5da822d0a62 0x79c21b8a23144a))) (q (q (w 0x1c14c8a0b0bf6 0x2754260834b000a 0x184c36385110ece 0x18c431786090c0e) (w 0x101432e417382e6 0x12b4697858b04a7 0xcc0b98b710f4a 0x27540a586c71416)) (q (w 0x13dc1d7434b8986 0x2d3a1a2cb03068a 0x16f21d7c0bb09ee 0xebc3228347013a) (w 0xa6413c80c1027e 0xa8c1a2809b11a6 0x165c30e836f02ea 0x17ec00380050b16)))) (q (q (q (w 0xcc5b880d10982 0x2765058d950986 0x9340ba81731a5d 0x52c6ca809d07fa) (w 0xd2c4ea86c71416 0x93403580b0813b 0x5d41278d7684f3 0x17ec019809d04f2)) (q (w 0x52c36389d51416 0x7e204ec7670982 0x1a74081828f0646 0x16c41a98205004a) (w 0x94a081cd2f01c2 0x1b1c12580bb1606 0x275424787a51486 0x1ea42d587a283f3))) (q (q (w 0x7e469f8ccf04a7 0x118424783510f4a 0x130c18489d5095a 0x7e63b386c70982) (w 0x2b045ff86cb012d 0x2c4057813d00ce 0x26c081879e8647 0x305c3ce81730532)) (q (w 0xcc0fc83230496 0x52c36389d50bf6 0x13042618309013a 0x11ac2bd409d8ece) (w 0x230c25f89d48207 0x5cc010870682e7 0x17d20fcc7671276 0x2b2191c3ff083a)))))) (q (q (q (q (q (w 0x92c1a2c6a50bda 0x6e45b3828a8697 0x98c2ce86550cd2 0x50c13d8d6a86a3) (w 0x98c23843538596 0xfd625984c887d3 0x221ffc6e910ed 0x17fc30b44018802)) (q (w 0x115613780f0886f 0x75a238c46b0b49 0x178455d41d781fa 0x130655f86c68927) (w 0x5640628c630865 0x51c21f44338eca 0x51e3d287af08d6 0x113c22884d91431))) (q (q (w 0x13fa21fc35d088a 0x54c19f44c389b2 0x24e426183dd0993 0x111407c843f0842) (w 0xa544f5443f86ba 0x20e041829592ae 0xa521dec3bd0f5d 0x1eb41de80830866)) (q (w 0x3e44ea87a71966 0x2421f83050846 0x111422880c5158a 0xdec275408386ba) (w 0xedc0a0878b0966 0xecc1aa805500be 0xfec2198169076a 0x2b14004844f09b2)))) (q (q (q (w 0x27543d380c5088a 0x108421280f9087e 0xf7c600405586ba 0x2422784d900aa) (w 0x3141ae8445158a 0x15606284110106 0x2e9a041c50513a9 0x1364554429582b6)) (q (w 0x2e721bdc35d08a2 0x21dc38a85630b02 0x1e740bf828e877b 0xef41aa83b518c6) (w 0x10842e582630f42 0xfec50c8c231172 0x81434e87ab09b2 0x3843d4859d0e6a))) (q (q (w 0x113c2288445018a 0x1543cf837b06ba 0x280430486b4877b 0x2b3453883f9052a) (w 0x33ba1fcc3070a22 0xf3402f83f906ae 0x3fc5be8c63168a 0x10844e98b230046)) (q (w 0x59c50c8511084a 0x136402a80c5077a 0xd742278451088a 0xf34115402386f6) (w 0x3fe12b84fe80ab 0x52c1ed83dd067d 0x3fc4ac842104c2 0x13642228023018a))))) (q (q (q (q (w 0x18843d4402386ba 0x35409f40c58f3e 0x59e18a839a81ff 0xa1c3bc841f1941) (w 0x220212bc6170dba 0x95c3d243158936 0xd5e00c86c684af 0x20421aec0191275)) (q (w 0x12b4541437b87fe 0x17d21dec11913b6 0x8c4ba43f9923a 0x2b5c5398095812a) (w 0x8b4169813487ff 0x78a210c2fb05ee 0x14c41698a0b1a16 0x162c2dc813510a2))) (q (q (w 0x108e41285a683c7 0xfca219ca231295 0x21fc27785030d4e 0x12fc010896700d2) (w 0x10fe305851087e7 0x116a04fc09f0c2d 0x145c2e5830b07f6 0x20dc0d3819c888b)) (q (w 0x230c06e8152833b 0x102c069445193aa 0x152c0b9857c81a7 0x2da434444c3895a) (w 0x5360a6867289df 0x13c603e807b0c85 0x4361c2810d0ca1 0xe7a12ac2550509)))) (q (q (q (w 0x11ac25a43858c12 0x12d60df87ae873f 0x137c240833b0165 0x95612a858c8677) (w 0x122c0ae81b31085 0x17cc14484428367 0x110e28587f28513 0x2cc226fc8890ce5)) (q (w 0x14121a4c3490936 0x5760ae8349172a 0x1c00281271b81 0x126e26b8b548693) (w 0x25ea06ec4d501b9 0x148e2ef84f989aa 0x259a207c021081d 0x17745cd454d8042))) (q (q (w 0x15c60108a588a9f 0x27ba21fc43f17ed 0x181c42f458d8c12 0x16ae26b8d048b37) (w 0x2ff22d7cd4f1a11 0x332460745b199c2 0x16e61ed89e68b6f 0x119a12ac60704a9)) (q (w 0x178453044678042 0x13e003804e8baf 0x422243c4d5090d 0x179453641098c0e) (w 0x1d9411a88468bb3 0x41c46145db8f3a 0x41e0a587671276 0x17b62bd8a35116d))))))) (q (q (q (q (q (q (w 0x1e611a80790429 0x20ba211c4231891 0x3a421d8a131456 0x185c2e181a88877) (w 0x39e07385990b12 0x6a60c98089169d 0x17622e1c0e50af5 0x1cc3d245d9800a)) (q (w 0x17be30b86dd00e7 0x28722fec085169d 0x840018bed122a 0xa6426445ff811a) (w 0x2d4c0e9808502ea 0x644535808d0006 0x74e2ff8005003a 0x2140e9829d0991))) (q (q (w 0x1764046850f04aa 0x8a200ec01d0bfe 0x5cc37541d394f6 0x9dc14b862f031a) (w 0x74c114822d0532 0x7441b800317ba 0xbac2eb418d8322 0x119c6ba854d02ea)) (q (w 0x52c0a981731186 0x8465e85ee82e7 0x74e0c680e101fa 0xf542b782d31221) (w 0x74c1d983b50d2a 0x94114822d0456 0x84303863502e6 0x20dc5ee818d01ea)))) (q (q (q (w 0x7600e81910006 0x71a012c0fd165d 0x12415b417386be 0xbb40a4418d856a) (w 0x52c1a2419180d6 0x1b1c5ff8d5914b6 0x6d43a341c789ba 0x7c437241b58492)) (q (w 0xa5e27089da83a7 0x1de2189c3130c09 0x1d9412580bb14de 0xc8427583c310f2) (w 0x13543d384d90f46 0x8045554321845a 0xbac53d41fd83fa 0x188c0d689f48403))) (q (q (w 0x12cc3c584ad0402 0x135419081fd0f4e 0x130c31d41fd8c62 0xa7414f87af0a96) (w 0x80626a87a70c62 0xa2c14685150b8d 0xd242d8432184ba 0xadc2518652868b)) (q (w 0xd143d082d504be 0x2b4c13883210f3e 0xd0424086c10cee 0x188c2c085cd0ae6) (w 0x1c9c34e865b0e6a 0x12b425784b11556 0x163c102859d0f16 0x1e9c31e82b90bee))))) (q (q (q (q (w 0x36c11b879d047a 0x18c43d6887916d2 0x135437587a70f46 0x11d435d425f89b2) (w 0x90413a86910b32 0x7bc33084cd0d1e 0x7be30b80bd0df6 0x32442c085c10ac5)) (q (w 0x155c699828b0f56 0xb4c0d281a10842 0x1acc34e8745123e 0x163c2d380bd03de) (w 0x167c3d387a3040a 0x18c455c8d990f3e 0x7bc03b8aea83df 0x2ec0dc8209044e))) (q (q (w 0x32442c087790cfe 0x108469985450f56 0x2f443686b305a6 0x1e9c3d18617040a) (w 0x7be3188ab91b32 0x6e428588830f51 0x169c48f867f0ac6 0x18c413f8d328483)) (q (w 0x1eac6488240856f 0x90615b85810b16 0x2ec117810d0ef1 0x5d413882410f3a) (w 0x2ae43d387a30402 0x1bac12f81ef0c62 0x43626c84d503fa 0x7be451885505ed)))) (q (q (q (w 0x7f61758a0b0db1 0x1b5a100c4ad0c75 0x73c32c4241849e 0x97e26a87a6849f) (w 0xb2a121c2430d8d 0x143188269132a 0x26bc0368b70856f 0x1d9c363803101a2)) (q (w 0x18c465f82b702ea 0x2ec12f810d0296 0x1ab40ba42b789aa 0x1b1c0048ce116d6) (w 0xc8605d814b0ece 0xa4036821b014d 0x26c65584471026 0x2407b802d0532))) (q (q (w 0xc843638bff0ece 0x2ec086814b0c62 0x1d9a014c2b709aa 0x2ec08680291aa6) (w 0xb404d402989aa 0x1604697421b81ee 0x18c42c787270ad6 0x1eb41e08ce1045a)) (q (w 0x2ec3d186c70496 0x97c08684d509b2 0xa0c40c8308856f 0xa0e06488131252) (w 0xd0626a809d0219 0x2407989291415 0x1eb43aa84610436 0x1e8c0a584ad0682)))))) (q (q (q (q (q (w 0x97c3b380d50d8e 0xd0626a84d9021a 0x50c03680f30505 0x3541a080cf025a) (w 0x1b1c3b380290296 0x2dc20a1c10d09aa 0x1ac03681750062 0xc8436387670296)) (q (w 0xa0e26a810d0286 0x3cc64180331415 0x33c36380d1056e 0xc840a580290506) (w 0x135408687670286 0xcc06b83088053 0x29c09f8b65070e 0x19c0408c59038e))) (q (q (w 0x1b1c15b8029000e 0x97c086814b0ece 0x5d2014c4d50176 0x29c0a0803101aa) (w 0x19c040814b18b2 0x1e7a0a1c7670d8e 0x1e840ba83e9053a 0xb4c05d82e905da)) (q (w 0xadc26a810d0ece 0x196c34e802904fe 0x135408689d5040a 0x3440c881748053) (w 0x123c07b8bda821b 0x116406b84108323 0x177c248872a838f 0xa441f425f8052)))) (q (q (q (w 0x433280ee8507 0xc865a5879c856f 0xc240ba832511c5 0xaa2192c06d00d6) (w 0x97c39581ad0bce 0xb410d80a90162 0x1b1a12fc14b0052 0x52c014825f0a0a)) (q (w 0x97e0a580290106 0x20e0a580290105 0x141c598813d0321 0x45c06b8324827b) (w 0x4f4363802d0436 0x52c12f808301ee 0x20c28287668107 0x2a2041c14b0052))) (q (q (w 0x1b40a5802d0506 0x122c36387671026 0x179c062413d8106 0x8b43ce813d0bc6) (w 0x2a40588077010a 0x1d9c363802d00da 0x20c0a5848b1026 0x230c06e81528107)) (q (w 0x20c058c9d5010b 0x24ec24586cc8107 0x52c01481530d8e 0x230a062c083069e) (w 0x6464ea813d81ba 0x8aa062c0c5005a 0x172212fc2291092 0x35c2808b310822))))) (q (q (q (q (w 0x3dc08b80050052 0x3140a580850916 0xc9406f8500864b 0x3dc245809b022e) (w 0x140a58029010a 0x2ac3ce409b818a 0x177c15481ad0312 0x28f410d83b70bce)) (q (w 0x45c06b85fb0052 0x2754062814b01ee 0x20c04d86c70ece 0x37c4a089a281bf) (w 0x31407b811701ae 0x52c014876713aa 0xcbc50340c58136 0x142bd87a90bc6))) (q (q (w 0x12443d7846101ee 0x121401485fb0f5a 0x275406280830d8e 0x20d41d840838136) (w 0x140452a8b308137 0x1412062c029129e 0x12e206fc14b0052 0x4f207bc1170062)) (q (w 0x6cc613411780d2 0x122c041814b1086 0x122c0a58402827b 0x45c01481531276) (w 0xe2c36d8410822f 0x36f20c4c307070e 0xa5210dc8430192 0x25740c4429581ae)))) (q (q (q (w 0xaa601487128313 0xedc18580b30f56 0xd0c04183330f46 0x117c31789048167) (w 0x1d9c0a581890052 0xe2424287fb0922 0x29a192c9d51026 0xb4c55783e5045a)) (q (w 0x3cc085812d0282 0x1d9c0a583250222 0x204c1c587fb0166 0x28a2053c11713aa) (w 0x1172085c0290bce 0x2d3a088c0290c2a 0x5dc0bf879d0102 0x4442f187a90516))) (q (q (w 0x1e7c13182050d3a 0x44636389d50216 0xfbc208861508b5 0x42c3cf87670052) (w 0x20c004811113aa 0x45c3d080b3014e 0x88e111879c8223 0xcc20581890611)) (q (w 0x444079884308ae 0x52c01480b3014e 0x45c363876713aa 0x206401180f6814f) (w 0x16042e68a0b0c52 0x1c9c3a285731a26 0x1ebc27285330b1e 0x275406b86c70296)))))))) (q (q (q (q (q (q (q (w 0x8e3d487ad0ece 0xa401185df1575 0x204c3d380950106 0xf4c1ef83d9106a) (w 0x29c1db89d50d8e 0x54c0ae893a8047 0xa4053802307ba 0x54c48586c68047)) (q (w 0x37a053c14b0052 0x2243ce40b38046 0x252c6268b4081bf 0x1b545c740f78112) (w 0x2314205879f04ee 0x2440380d50612 0x6e456788fd0466 0x20c114822b048e))) (q (q (w 0x29c04487a10ece 0x22dc0bb80230052 0xecc18580f70f5a 0x16743a480890762) (w 0x1ebc0148023014e 0x256a07bc0b30f52 0x1e7a088c5e70c6e 0x4460798111199a)) (q (w 0x81434e80830982 0x44208bc79d0f52 0x1e9a088c79d0106 0x7fc3cf818981e2) (w 0x36e405687ab045a 0x45c088800900ce 0x1a3434e80f70f3a 0x20c0a58029040a)))) (q (q (q (w 0x1e843b38023014e 0x3de05987a90f5e 0xcc64d8b710011 0x2cc3b380f70606) (w 0x8c05380830296 0x20c014818881ef 0x44607b848b0f5e 0x8b4298884f0f59)) (q (w 0xc2c31088b70a36 0x1d244028ad900ee 0x23da08bc17f0b3a 0x45c3d581ff111a) (w 0x1a34088879f02fe 0x52c014879d040a 0xc2403687a90f42 0x8c053848f090a))) (q (q (w 0x3dc24587af0ece 0x90c51780ce8223 0x2a405688730062 0xa403181110112) (w 0x1214184806d0296 0x1d9c01180a7091e 0x29c0c880f70916 0x52c17f40638046)) (q (w 0x1802053c0b10046 0x18bc014894b060a 0x4941b88b66819f 0x282c03687ad0722) (w 0x121424788130ec2 0x11740408a4881ef 0x26e40bb830b0456 0x3dc06787ad024a))))) (q (q (q (q (w 0x6e40e185810f3a 0x142c1ad89350ac6 0xa431786070f56 0x1ebc36387670106) (w 0x16743a488770e2a 0x171a067c7a30f52 0x1e7c131853910ea 0x26e4185830f0216)) (q (w 0x1d2428585830b0a 0x86c22b40f78b3a 0xc0c0048a4b0666 0xa42bb89cf06d2) (w 0x1b1c3b380830296 0xd6c07b85628217 0x19c437040f78a16 0x15ec2ab841b08fe))) (q (q (w 0x264c2b983bb077e 0x3dc3d5810b0b02 0x143c08284350a66 0x163c3a287270f5e) (w 0x1ea443b87330e2a 0x29c3d080cf0f46 0x1eb401180630162 0x2414182894a81ef)) (q (w 0x142c1ad85630b02 0x27457689f90f56 0x1ea443b87150a1e 0x3384056410b8f46) (w 0x363c1c882eb06e2 0x158c0e185810f3a 0x1eac285835b126a 0x1b43d187a10296)))) (q (q (q (w 0x282c56387670d8e 0x3dc242848f1026 0x21dc38a80cf0216 0x29c3b387a10f52) (w 0x18e05880630046 0xd9c3b38afb1415 0x4cc3cf40a78296 0x2b65f280e101f2)) (q (w 0x24b4181803316e2 0x177c0418029014e 0x275424886c70ece 0x2b2019c14b06ce) (w 0x29e2ef80830052 0x231c49e89290819 0xa405380f301a2 0x1b1c3b385df0106))) (q (q (w 0x3632053c9d50922 0x231c22c83090192 0x2b601480f301a2 0x1174611830b126d) (w 0x43c2ef802908b2 0x1eac285859d0e92 0x2b40048db91936 0x20c01480a715f6)) (q (w 0x1ea436387670bbe 0x1e8401989d50922 0x8c031814b06ce 0x18e24789288067) (w 0xe404b8595035d 0x52c10186390f3e 0x1e9a01cc2d30106 0x185c43686ed08ee)))))) (q (q (q (q (q (w 0xc2c01c839106aa 0x261c3d0845f0f46 0x122c08c80c9018e 0x1b405681410292) (w 0x52c03183091416 0x231c07980070046 0x34401480330bc6 0x2cac01d88428073)) (q (w 0xe4363848b0366 0xcc2f180830296 0x178c07982b101e6 0x295c50540398066) (w 0x2cc3b380330052 0x3840e381488077 0xa431c813305a6 0x4c15b40638296))) (q (q (w 0x18c14588ff0242 0x178c21a879f04c6 0x19c01f87a1020a 0x1d9c04180390012) (w 0x81434e803b0d8e 0x4b201fc0330166 0x116420880d7154a 0x52c01480f9053a)) (q (w 0x2cc3b380330bc6 0xce01f803b0072 0x1d9a01dc24b0f39 0x1644216403f9416) (w 0x1c5401f83910b02 0x1d9c03387a110ee 0x2043d1879d0d8e 0xc2401184c100b6)))) (q (q (q (w 0xe40048485091e 0xcc24586c70106 0xfc08a80a8807f 0x1d9c363800900ce) (w 0x52c01c80330916 0x8e05880230106 0xce06a82e1027d 0x2409481d50709)) (q (w 0x52c03582e50e96 0x1d9c4ea80230106 0xa745e240398d8e 0xba40a580230066) (w 0x4a40198175000e 0x52c01189d50ece 0x6b446f403f8072 0xcc0ba8031007e))) (q (q (w 0x2754011814b0252 0xfe01c86c70ece 0x5d401881ad1905 0x3cc06880330282) (w 0x52c01f8009024e 0x1d9c4ea80230106 0x34a019c0390d8e 0xc4184817504d2)) (q (w 0x49c07980d11252 0x1b4004881316e2 0x1b1c01c803300ce 0x20c0a589d50ece) (w 0x1c1469440338046 0xcc245814b0052 0x2409e85048073 0xa424580391276))))) (q (q (q (q (w 0x21401980830296 0x33dc49d40398066 0xa4228815d0916 0x24ea01fc0330296) (w 0x1c1c49d405b80d2 0xa4228848b0a02 0x1e72031c0330296 0x2de434681b91266)) (q (w 0x18bc2f382051482 0x4a435380dd018a 0x122c282896500c6 0x8c0a5802908a2) (w 0xfc01c80070066 0xce235857c8047 0xe62f888590c7d 0x17ca01fc1bb0b0d))) (q (q (w 0x15a2008c00f0022 0x1e72024c0490096 0xa43d24063839e 0x2060148a8c80db) (w 0x136a041c2250f39 0x2043d340858052 0x18c447440818042 0x1e9c2618464812f)) (q (w 0xa43d286310f5e 0x8042be40a793aa 0x2c61db89e08153 0x1e72059c6590f39) (w 0x1a0c3d040c583b6 0x1de401080a6819f 0xeac0d38174814f 0x8426d40d195de)))) (q (q (q (w 0x1ae424040d38052 0x1b7426783390636 0x35e30b857d0be2 0xe4c26b80f38f4e) (w 0xa428987a501a6 0x94c3d240d38102 0xa404080d301ef 0x22e45478cba81f3)) (q (w 0xc4435e873f04e6 0x12c425984cf0f16 0x1b7439984ad095e 0x185c43b857d083e) (w 0x29c2f58081091a 0xa43d284050f52 0x34c07c84d70f4e 0x20401089d48103))) (q (q (w 0x29e44b806c8103 0x1b4042839301e5 0x1292053c0a70a26 0xa8404040d386b2) (w 0xf2c65182c881e7 0x1e8410486311082 0x14bc0bb828e81f3 0x96c13180f90a22)) (q (w 0x18cc21b85890616 0x1e9420282050d3a 0x3e604082a50052 0x1c0435e8d230c55) (w 0x21dc399883b0a1a 0x1e94289855d019e 0x33e014858f0d56 0x212c0ba80890a31))))))) (q (q (q (q (q (q (w 0x17344e382a3067e 0x1ccc3d287a11716 0xa4102869d10ee 0x25a085c081054a) (w 0x25e01487a5077a 0x25c0ba81cf14f9 0x3e407580cf0216 0x11a415280f30f3e)) (q (w 0xe4c06b846108c6 0xa43d387a5010a 0x29c28980810176 0x35d41498228814f) (w 0x22404081930da2 0x2dfc29885ac819f 0x33c3cf87db1076 0xa43d286330f5e))) (q (q (w 0xd5c3d087a70d8e 0x20ba067c0810176 0x14ba069c4e101a6 0x34c267830b109a) (w 0x348c32787010a1a 0x48c284858901d6 0xd4441d82630242 0x1e8406780f30f3e)) (q (w 0x22420287a706ae 0x1bb4399869d010a 0x21dc10287450dba 0x2ec319858f0c2e) (w 0x1e9436385130102 0x362a053c029014e 0xa140ba40cf937e 0x2d041d280a481f3)))) (q (q (q (w 0x92c1ef83af07fa 0x20405d80890052 0x42e37c8080814b 0xe2087ccdb0101) (w 0x24c454e4111845a 0x30342c5859b0742 0x18c4053850f010a 0x1eb208ac0810176)) (q (w 0x225408bc7af0b4a 0x336a036c11500da 0x2ec053850f17c2 0x1b63d3806d0102) (w 0x2ea08ac0291855 0x3cc053808117be 0x9240d540f38216 0x20466d81148243))) (q (q (w 0x17c46d584ce822b 0x22c5a48061022a 0x1e9404080bb0006 0x29c30b86dd01e6) (w 0x7a030c0850052 0x17c41db81211636 0x79c05380f3022a 0x20405d806d00c2)) (q (w 0xedc55585f6803f 0x77c0fd81f70b76 0x18c400f816f048a 0x3cc05380810176) (w 0x21dc399883a803f 0x7c3e287b71176 0x3cc3d2806d014e 0x9140a2401f8052))))) (q (q (q (q (w 0x1ebc04b8a7e80c3 0xa43d2808108d6 0x12b431d8d98822b 0x18431881150afa) (w 0x7c07980810176 0x30aa00fc7a7014e 0x3ce01480810542 0x187c202850b071d)) (q (w 0x45625686310fea 0x452090c1030f59 0x3cc2be81210542 0x2043d287a90216) (w 0xa4053806d003e 0x20ec3d040f38f4e 0xa43d2879f1172 0x29c43b87330f52))) (q (q (w 0x5d208ac0f300da 0x17d42e6896d049e 0x22e43d78405012e 0x18cc318846108d6) (w 0x163c35580810176 0xa43d287a9022a 0xbea04bc0a700da 0x81c257825d0792)) (q (w 0x15f42f8879f0f5a 0x1ccc2c786ab012e 0x1b4053801f10ee 0x1e9c01480f30f4a) (w 0x2ec5f0810a803f 0x1b6053850f0102 0x34b41a5800703cd 0x1eb40408b4107be)))) (q (q (q (w 0xa843d7810309ea 0x1ea43b386c709ee 0x20405d806d010a 0x7c3d2814b014e) (w 0x5dc09240078052 0xa64150825f0f5e 0x1f9404080bb0fd2 0x1c03687e7014e)) (q (w 0x1c696810a800f 0x1d9c36380850112 0x7c0a580810176 0x292003c59d0e92) (w 0x2ec0448363021e 0x40c3d7406d8102 0x18cc1518b46812f 0xd946af40a58102))) (q (q (w 0x125c24f84cf106a 0x173405240f388c2 0xf2c06840a59716 0x25c07980a50f42) (w 0x2241b1806d0f5a 0x2ec3d486c7010a 0x1e7c3d2850f0102 0x185c36e801f000e)) (q (w 0xa405388770e66 0x20ec00c87a080db 0x2ec3d486c70a16 0x1c3cf87a50102) (w 0x1ccc00f806d0f56 0x1e9c01480a710ee 0x7e20d8976800f 0xa32003c021000d)))))) (q (q (q (q (q (w 0x94412f40219a0e 0x3743d240298326 0x2065b18a6a80db 0x64c14e8bb30d61) (w 0x1c65e40858bca 0x2960038aa8812f 0x282c31181fd17dd 0x1dc47b40a7800e)) (q (w 0x1c67283b302ee 0x1044212812c8177 0x178c22c8a57015a 0xb1a056c00702b6) (w 0x2632068c15f1552 0x1c06840f3847e 0x11ac04a87a481a3 0x1c4fd410b88c2))) (q (q (w 0x12fc0af849a821f 0x40413f80fe822b 0xa4670805d00ce 0x64c1148b4b0da2) (w 0x204014405d8112 0x1e72033c1930bca 0x8f40104081819e 0xc7a044c2d705aa)) (q (w 0x113c6d940cf800e 0xdf409d8a2a81ff 0x22604482f68243 0x52c0ae849b02a5) (w 0x19fc3734125800e 0x4f625584208277 0x2a2a0a0c50f04a9 0x920a2c4b305b2)))) (q (q (q (w 0x1c07880258bce 0x5be00384548293 0x3c40c4c5e703ad 0x5dc2f64191800e) (w 0x179c0c4893d1b66 0x181c4c741a7800e 0x1c0c484e48357 0x133423a89cc835b)) (q (w 0x6be1e0863d07ee 0x1563ce800700a9 0x2220c8c1910f39 0x1ee413189b11612) (w 0x19542c786ab0fde 0x1c53440898b3a 0x5be0b7879c8367 0xabc2b28d3d0ad1))) (q (q (w 0x194439187410ba6 0x167439a82d505ae 0x6940d084228377 0x142c05e86eb0376) (w 0x71e023864c8377 0x89c1f6804f0121 0x156402985bd1a4e 0x232c18280d90db2)) (q (w 0x1c2ca8171097e 0x14e00389d6809f 0x1a9a048c15f058d 0x3f407840d9800e) (w 0x24ac50b40fd800e 0x73e00380f1073e 0xff20eac26f0f39 0x2340a441d78496))))) (q (q (q (q (w 0x27320edc00701e2 0x12ea0efc2fd06f2 0x7ee01187a508de 0x52c20184610af5) (w 0x17542fd41ff800e 0x162c30388571616 0x92c14d8c808403 0x314c4bf824102ea)) (q (w 0x13ec2418c408437 0x15042ee821b0bf6 0x8960038a928437 0x89e14d819304bd) (w 0x64c2888b9904bd 0x177414d80071552 0x8ae11e82fa8453 0x8ce00385e11551))) (q (q (w 0x8f61b18d7502e9 0x219211fc0070c69 0x3fc6724241800e 0x26640fa813481ff) (w 0x86a0fac981121a 0x15042ee82010a22 0x255c1fd89f28403 0x86e00385df135a)) (q (w 0x2a120aec00702b9 0x1842121c1770a62 0x77c2fb424586aa 0x40c3d241df878e) (w 0x77a125c0230493 0x20ea0efc58f0e4e 0x1ea2127c0eb0e06 0x240a129c7a1199a)))) (q (q (q (w 0x164285817f03e2 0x1c542ce87490f52 0x28c202cc1c310ee 0x12d20f8c83b1a46) (w 0x177c214426f90f2 0x442034273800e 0x9cc3d28bbb08d2 0x171c2e585cd07f6)) (q (w 0x22e42308173146e 0x1eb4131863d07ee 0x21b43d087a30f52 0x167439a86170df6) (w 0x325a008c8770e2a 0x2544ab87a90b9a 0x167439a8afb0bbe 0x9de003845c82e7))) (q (q (w 0x141213fc00708bd 0x1c27f4293800e 0xabe00383b28547 0xed2158c0070a05) (w 0x1c1d842b7800e 0xb860038458858f 0x1b0a175c0070d15 0x1c4a242fd800e)) (q (w 0xc16003891885ff 0x2762187c007134d 0x1c33a4311800e 0xc960038a62863f) (w 0x26d2197c0071395 0x1c55b4333800e 0xd060038b028673 0x2cca1a1c0071115))))))))) (q (q (q (q (q (q (q (q (w 0x1c4954345800e 0xd2e0038b228693 0x19121a7c0071871 0x1c6744351800e) (w 0xd7e0038d0e86b3 0x25c21b1c0071a3d 0x1c0784365800e 0xd9e00384e481e3)) (q (w 0x66a1b4c00715a1 0x1c351419b800e 0x79600381e486e3 0xa9a1bcc00718dd) (w 0x1c46e42a7800e 0xe1e0038baa870b 0x9f21bfc00706fd 0x1c460427d800e))) (q (q (w 0xe2e00384bc8713 0xdb20d8c0070361 0x1c213436d800e 0xd1e0038346871f) (w 0x13ca1c8c0070799 0x1c1c643a1800e 0xe960038d1a871b 0x16ba1d5c00709d9)) (q (w 0x1c1f143af800e 0x26e003809a8763 0xe2003c0070805 0x38422243b38a96) (w 0x1a7445c826311fe 0x167439a8749040a 0x39e23980e6876b 0xeee3d88bb90c41)))) (q (q (q (w 0xe921dec5df0149 0x366a1d2c3db0362 0x6621dfc79d0f62 0x2343ce41998412) (w 0x6560ca879c811b 0x1e72047c209011d 0x64c3ce41d983b2 0x886110879c8327)) (q (w 0x1e7210fc21f0f39 0x8743ce408b8116 0x91e123879c843b 0x1e72175c20905d5) (w 0x24943ce42fd85fa 0xf2e1048a668793 0x1e721e6c5210f39 0x2d643ce43d39692))) (q (q (w 0xf665bc879c87ab 0x2df21f1c209172d 0x2f7c3ce43e98412 0xff65e3879c87df) (w 0x1e72201cc070f39 0x2f543ce440b93e2 0x106e5f6879c881b 0x1e72212cbeb0f39)) (q (w 0x30843ce44279676 0x10b662a879c8853 0x1e7221acc7b0f39 0x16dc3ce443790b6) (w 0x111e65f879c888b 0x1e72227c2091901 0x32a43ce443f887e 0x1156337879c88a3))))) (q (q (q (q (w 0x293a22bc209160d 0x1e443ce44598412 0x117e52f879c88bb 0x1e720fac20903e9) (w 0x236c3ce44638e1a 0x119e3b9879c88cb 0x792234c9890f39 0x258c3ce41e58412)) (q (w 0x11ce5a1879c88df 0x1e7223bcb2d0f39 0x8243a7447f9766 0x1216407879c8907) (w 0x1e72245c9f70f39 0x10bc3ce448f97c2 0x1246458879c885f 0x1e7224bc86f0f39))) (q (q (w 0x22a43ce41138226 0x127e39c879c8937 0x1e72251ca4d0f39 0x1d443ce40198032) (w 0x12ae5ff879c894b 0x1e720eec1dd0f39 0x82403a44af8d5a 0x12c6670879c80eb)) (q (w 0x1e720c5c18b0f39 0x356c3ce42ab8556 0x72e0e5879c896b 0x1e721c7c38f0f39) (w 0x147c3ce444b8896 0xec61d8879c8973 0x1e7225dc89d0f39 0x27143ce41098212)))) (q (q (q (w 0x186030879c897b 0x1e72200c4010f39 0x1bcc3ce41d183a2 0x130e607879c8983) (w 0x1e721abc3570f39 0x6743ce435d86ba 0x41e083879c833b 0x1e72264c2090bb5)) (q (w 0x97c3ce41a98352 0x13362fe879c84bf 0x1e72128c2510f39 0x6d43ce401d803a) (w 0x50e0a1879c836b 0x1e720d6c1ad0f39 0x13c3ce419f833e 0x19e033879c809f))) (q (q (w 0x1e7211ec23d0f39 0x89c3ce42298452 0x69e0d3879c844f 0x1e7226acc750f39) (w 0x6cc3ce40298052 0x216042879c8367 0x1e720edc1db0f39 0x75c3ce41898312)) (q (w 0x17602e879c83af 0x1e92104c209077d 0x92c3d643bf8046 0x92e3d387af0f52) (w 0x5b226bc5e9047d 0x77c35e823b04ea 0xbec115855705ee 0x1d141df847508f2)))))) (q (q (q (q (q (w 0x163c081857b0d56 0x1e9c2ae87ad0a66 0x5b2081c7a90f5e 0x6040bd82d71a46) (w 0x2dfc15a82bb04e2 0x78c349869f0806 0x514210878b0d56 0x162c3d381d70d8e)) (q (w 0xd540dc825504c6 0x143c22c859b0af2 0x181c3d487af0f42 0xe7a081c1030b16) (w 0x15b2058c46b0162 0x14c45658857095a 0x11ac2cc863f0b9a 0x1184207878a828b))) (q (q (w 0x2f42bd833f05b2 0x1ea409e81818f5a 0x9820ebc7a10206 0x1e0a5800703f2) (w 0x2b6c4b483e10ec1 0x15ec3d6858b0ae2 0x1ea4303800708c2 0x40e08181d70296)) (q (w 0xac20ebc50f03e9 0x40c3d7406580ca 0x5dc1ea8b688207 0x1a74375822d1096) (w 0xef408141df840a 0xfdc21d8b8883c7 0x1eb43d188790c7a 0x78c3d287a70f52)))) (q (q (q (w 0x1b74436858f0dea 0x336a0efc1df0c2e 0x77c4ea850f091e 0x1a7412941df8206) (w 0x2af20efc1df040a 0x8ae2ef8afb14e6 0x7ac0e680b71781 0xa2c1478045001a)) (q (w 0x5fc310883916fe 0x35ca05bc237006a 0x1a7447f833f00d2 0x1e940e6c7a1040a) (w 0x230a0f1c1df03c6 0x12744a981530622 0x40c0f1823b800e 0x57c1c541df83be))) (q (q (w 0x52c661812483c7 0xe4c0d588aa824b 0x40e08181df0a1e 0x6ae0a580230749) (w 0x40e081814103bd 0x1ebc3d3846b022d 0x45e08b87a683bf 0x1e9204ac09508c2)) (q (w 0x25604a825383be 0x12b405642558206 0x11842a580e10f16 0x162416982d915c2) (w 0x2f443c8117067e 0x98c08187af0f4e 0x2b612982550f42 0xb4c16c80d10f15))))) (q (q (q (q (w 0x178c3d080bd067e 0x2b2068c0ad0206 0x2b606887a5039a 0xb5c16a81a10041) (w 0x1a7405e86eb16fe 0x632010c263040a 0x19e4323866d05ae 0x14f42e8884b0306)) (q (w 0x1a8434e80eb01d2 0x8142c4863f0b32 0x11ac068c26310ee 0xefc28987a70307) (w 0x1e843d687af015a 0x1184003418d8206 0x1e3d083bf01a2 0x144c3d787ad031a))) (q (q (w 0x2c2056c0ad0206 0x2c62c5842110ce 0x1ebc05882a90f49 0x27407c40b18f4e) (w 0x2c605881b5023e 0x47c25f819f01f1 0xa340b58cd281a3 0x4c326867b0d02)) (q (w 0x46c349869f0516 0x137c0f786ab023a 0x3443c582d90ce6 0x34613185130aba) (w 0x54c1f6846706c9 0x24ea07cc0230296 0x52c07c80d90742 0x40c3d080b101a2)))) (q (q (q (w 0x10c33440ad815a 0x199c0b682110c9a 0xb5c16a8b7f1a2e 0xf9434e80eb01d2) (w 0x98c1028589077e 0x1eb43d0861b046e 0x34609e80b1815a 0x46e075817d0521)) (q (w 0xefc2ce87350a91 0x34405880ad03ea 0x220415140ad8f42 0x2b411281028163) (w 0x3460928106815b 0x40e10b82430735 0x1e9423085330769 0x1e840ef81170f5a))) (q (q (w 0x41e05687af0f52 0x2b43d380110f55 0x11840db4011820e 0x1eb410387a502e6) (w 0x1e8413181070f4e 0x44056859d0e6a 0x1e84285883a8023 0x41e1df87ab0f52)) (q (w 0x2b42ce87350022 0x1f540d787ec8023 0x1bd43f387f30fea 0x1fc208bc58f0e4e) (w 0x110c3f740898112 0x168c1798628823b 0x1142688399095a 0x10242e683170092))))))) (q (q (q (q (q (q (w 0x21b42e585c7082e 0x167439a86170dda 0x160c2c28581126a 0x21dc38a835b0ac6) (w 0xcfc08a84988093 0x98c00882050cb6 0x1224139416b8f42 0x2240c087ae82db)) (q (w 0x5b40a74089850e 0x171c1fd85cd0112 0x98c3d58bf10b96 0x1e840b5859d0e6a) (w 0x242008c0ad0022 0x1cd4083408985a6 0xefa048c0ad0b3a 0x2440084107840e))) (q (q (w 0x24628980208023 0x4428980210f41 0x1e9c0c187ac8043 0xefc00885130f5e) (w 0x193a0a7c0210f42 0xefc06984390246 0x17c14a883481a7 0xc2c15b82af070a)) (q (w 0x3a43d380d3099e 0x282c202858901d6 0x275406f814f15e2 0x14443d586c70ece) (w 0x1bb436e83bf0022 0x843d082630c2e 0x1c3d7405f815a 0x17c06880078f5a)))) (q (q (q (w 0x17e01080110a26 0x48c3fc812111a1 0x3a46be841d0f4e 0x2e2c2c4835b0b52) (w 0x1e8c2ee87ad080a 0x4428887ab029e 0x21b42c78727077e 0x1e8413186170dda)) (q (w 0x2b42ce87350042 0x8ec003405f80be 0x84008851300be 0x3a42b0824e800f) (w 0x19a40998d7d009a 0xefc41d86170dda 0x1a010c59d0e6a 0x5e4478404d82ca))) (q (q (w 0x84c16a82d701d2 0x82021c0430266 0xefc2ce873503e2 0x183c02188448043) (w 0x8dc01081c30502 0x1a74131811b0d1a 0x1e843d683bf040a 0x13400380110a26)) (q (w 0x4620e8536800f 0xe4331846b01dd 0x26c416b822d0c96 0x1a741458013017a) (w 0x1c1318589040a 0x172c05c81070027 0x1ea42e8850b02f6 0x16243d587a7136e))))) (q (q (q (q (w 0x1a74145859d0e6a 0x98c3d780ad040a 0xec26140218f42 0xa2c0bb80910d8e) (w 0x2b400382050d3a 0x11f4088404384c6 0x10c010815714de 0x1e9c3d08007023e)) (q (w 0x8b426140218f5e 0x2b414589b102ee 0x1fd40dd87f08087 0x1a7408f859f0086) (w 0x98c43b8715040a 0x24400380ad0f42 0x36424c40438f42 0x8c10282570cb6))) (q (q (w 0x98c00387af0086 0x4a010c0210f42 0x23fc05a803908fa 0x81434e87af0502) (w 0x8b43d080bd05aa 0x1c3d586eb0462 0x14a2009c021015a 0x183c0bb82d30b66)) (q (w 0x144402c826316fe 0x17343d582050d3a 0x11ac3ed85990a62 0x1e9c00983bf013a) (w 0x163c3a287a10f5e 0x4e05680070042 0x1e2c01cc4bf00a5 0x236433980438eca)))) (q (q (q (w 0x1a5c03c8042809b 0x1340a5887b0f46 0x814355868d0026 0x1ebc3d581c30b1e) (w 0x8400380ad0f42 0x8623580a88027 0x113a021c7110a7d 0x47c1ba404d8aa2)) (q (w 0x3662003c0070026 0xec1c64013823e 0x36449d405987da 0x92203cc0f900bf) (w 0x1ea43d787a70322 0x246003879f0f5a 0x1e7c3d7816f0f4d 0x25404840a9800e))) (q (q (w 0x256003879e8123 0x2b604a82330121 0x5a441a8a1f0869 0xc1c5058071140a) (w 0x2bec11582a1007a 0xbb414d829f00ae 0x1bb41598d7c807b 0x1c542ce87350c2e)) (q (w 0xcfa038c40510ee 0xd541a880d381be 0x1e2c01e87a500e2 0x1eac0ba88b90c82) (w 0x2b43d487a10f4e 0x24414d829f00ae 0x744251403d812a 0x2440698226815b)))))) (q (q (q (q (q (w 0x40201ec03d012a 0x274c01483210542 0x8f2014c1930a22 0x1b1c4ea80df0532) (w 0x1c01e879f0123 0xd441aa807081d7 0x1b1c3d480df0a16 0x1eac1df806f0046)) (q (w 0x1e7c3d080eb00e3 0x1d9a075c007007a 0x8c0a586c700ba 0x176003879f0122) (w 0x155201ec03d01d6 0x35f4665815d01ca 0x179c3d2835106aa 0x1e8401e801d1762))) (q (q (w 0x1ea43d687af0a66 0x163c3a286170dda 0x25411980d3012a 0x35f40ff8cca81d7) (w 0x1ea43d783bf06aa 0x54a077c6170dda 0x3bc213893b02ba 0x3ac3d080d10f5a)) (q (w 0x34c02a40eb807a 0x312428b81770616 0x1674299850b0e92 0x1ebc3d587a90f5a) (w 0x151c056405581d6 0x17844528953115a 0xc0c54f8334815b 0x5d415782c7015a)))) (q (q (q (w 0x75401e829b0b72 0x2b614f85e101d6 0x122457d85b90161 0x15406980ac8163) (w 0xd3c19a4055812a 0x7fc49d40ad870a 0x37c03240eb8f5a 0x1ebc3d480eb07ba)) (q (w 0x15407cc14b01a2 0x2ec401e4055807a 0x40602a80950bca 0x254083c5110101) (w 0x46e08080550223 0x180c1a281630525 0x10dc06f83a70542 0x4042888029061a))) (q (q (w 0xf408d8017012a 0x332c020401780aa 0xb4c25686f70f16 0x1d0c14281cf03fa) (w 0x15741c9858b0c0e 0xdcc201808d0692 0xec407884cd0eca 0x5c0ed87a50f5e)) (q (w 0xa63d087af012a 0x1e9c1ed838f10f5 0x8cc04a80170052 0x16042194029812a) (w 0xeac15783550ac6 0x8b417d403d87b6 0x79c22e83471a4e 0x22c2c786ab07de))))) (q (q (q (q (w 0x142c43b8715007a 0xa405487ab0f52 0x1bc2020c017012a 0x4bc23082a7076e) (w 0x1560148041002e 0x1542ca83d10639 0x1560208017025e 0xf6c045c361054d)) (q (w 0x5c014812f00aa 0x25404b80298082 0x220414c87e28083 0x1304084840313c2) (w 0x274c00b810f08c6 0x1ebc0c985e51476 0xa404a830d074e 0x64c02085110642))) (q (q (w 0xbf202ac029012a 0x154080c4290b6a 0x144421b89d31476 0x64c2f280170082) (w 0x3192020c0950052 0x153c0ba85111122 0x10414d829f00ab 0x2540148193002e)) (q (w 0x1061ed80648053 0x19603780f10f4d 0x218419786d302a5 0x1ebc03283db00b2) (w 0x54a084c0230296 0x16443082b1062a 0x5c08480a907b6 0x1c014879f0296)))) (q (q (q (w 0x6a403c80908153 0x17444082b080f3 0x28ec0808321074e 0x1e4288830d086e) (w 0x5c05485e50326 0xa43cf80230296 0x6ac048405d800e 0x1e84068807080f3)) (q (w 0x1e7c02e801700f2 0x152014c0070052 0xa7c01481930536 0x1c3cf801700ba) (w 0xa4a014c165002f 0x8c0a580ef0672 0x19441983b70f42 0x1eb43d787a9046e))) (q (q (w 0x15604a80170052 0x104c177806d0ec9 0x163c3d780d90ef2 0x8d458f876480bb) (w 0xb640a682f90ef2 0x5c1ed805d0f16 0x1762c786ab0f42 0x1b602a81d7002d)) (q (w 0x6fc1db8245061d 0x1e9c07881490f4a 0x1ebc02a87a900ba 0x1eac0e180070f3e) (w 0x1c63d0801700da 0x1c403b80870991 0x1743d380f100da 0x1e7c3d782050d1a)))))))) (q (q (q (q (q (q (w 0x1b602a8017000e 0x1543d7887b00c9 0x1c036879f0296 0x1c04b879e80ab) (w 0x2e0a036c05500cb 0xca443e80bb06aa 0xe4c06b40718386 0xedc03887a50a26)) (q (w 0x21dc56f868d0e2a 0x1b43d5879f040a 0x42c00380170f42 0x1e9a038c7af00aa) (w 0x5c0b2807100ba 0x54c08a88c280bb 0x1312038c14b10fe 0xc429880af076e))) (q (q (w 0x179462d85291962 0x131429d86708063 0x1fc1db84150cbe 0x11c1bb82c70136) (w 0x14242b489a506aa 0x275436380990062 0x1c540a587af0726 0x1dc0bb823710ee)) (q (w 0x70c3d68213001e 0xf9c03882050d1a 0x1e8402a87ad046e 0x1b43d582050d1a) (w 0x1c3cf805d002e 0x133c18580ba801f 0x1b741df87a10a22 0x1eac102868d0c2e)))) (q (q (q (w 0x1c3cf801700da 0x3c02e86c707be 0x1ebc02a87a70216 0x1740a5800f10f6) (w 0xc615089d4801f 0x4944874047812a 0x3c023802880ab 0xa6007802900aa)) (q (w 0x11842f883b70115 0x1760078029025e 0x1b61c981b11155 0x314c6b18d210c51) (w 0x14444e081750b2e 0xa6c1a08b1100da 0x1b61ff8541025e 0x1e600b81d70051))) (q (q (w 0x1b403c805d0f4d 0x1760148095001e 0x2ebc1bf80a105d5 0x21ec058837112a6) (w 0x178402b83db025e 0x25402e8029002e 0x34e41ba4017801e 0xa4007805d002e)) (q (w 0x5c023800e802f 0x3e007801700aa 0x9bc3d280970359 0x3c003879f0f4e) (w 0x5c119879e802f 0x11fc0ba4017800e 0x64c007806704a2 0x85c1c1839a8053))))) (q (q (q (q (w 0x5e0b2801680ab 0x9bc04081910f49 0x1b0202bc00f0f5e 0x28dc10d83370856) (w 0x1eac3d687a91172 0x1064230858f0d56 0xb845bb845080bb 0x64c07f842900db)) (q (w 0x1ccc230822d00ba 0x18f42fb86eb0e2a 0x3c3d183c110ee 0x144402b85e10f5a) (w 0x2543d387a10312 0xa843bc405d802e 0x1743d2863d08da 0x1e9c02b87ad0f46))) (q (q (w 0x25400b8511001e 0x62407f806c802f 0x186c00b40578326 0x1a407240178f5a) (w 0x5c0d387a501ee 0x1d9404a85a7104a 0x1e8c3d7853319f2 0x3c3d4858f0e4e)) (q (w 0x3743c5405d8f5a 0x3840398cb3029a 0x1b7467c876500ba 0x185c29986ab0e4e) (w 0x1e843d187ad0b1e 0x3c00b87a90f5e 0x17cc3d5405d812a 0x36cc18581770466)))) (q (q (q (w 0x12242f084f904ee 0x1b600b805d012a 0x12b425f83d70f41 0x124c208836d1366) (w 0x1bb403680fb0466 0x3c04a85e10c2e 0x1ea400b805d0912 0x332c119881080db)) (q (w 0x1e9400b809503c6 0x3c03686170dda 0x5e3d0833f00ba 0x5a02ec5c30f5d) (w 0x294083401782ca 0x5c003879f0bca 0x15c27e825e80db 0x4c4288829b0452))) (q (q (w 0x64c2ee800f0466 0x135202bc017064a 0x64c00780671636 0x15c00b8067812a) (w 0x1eb430d806d012a 0x8f40f38222802f 0x12ac25883b1095e 0x1e7c14c80050006)) (q (w 0xd9c055814b000e 0x27543b386c710f2 0x5c003879f0f4e 0x17202bc7af001e) (w 0x5c3d483bf00d2 0x1c9c277405780ae 0x3c3d1858f00ae 0x15e3d787a90a66)))))) (q (q (q (q (w 0x8c4cd829d0051 0xa6003879f0bca 0xa40a1824703b9 0x8c007819308fe) (w 0x2754003879f0bca 0xc8c01f4029802e 0x149c0bb85090c32 0x101c21e830b0a5a)) (q (w 0x14c402a807b00fa 0x8dc2df84c506fa 0x1b3c36e84ad0052 0x7ec2738727110a) (w 0x15742c785a70c2e 0x1e7c2f287a30f42 0x11ac0078879000e 0xa600b83bf0f4e))) (q (q (w 0x14f40c282d507c9 0x16fc0e184c50b0a 0x23344428111046e 0x21e401487ab0b4e) (w 0x1e843d780070f4e 0x15c289800f0f46 0xfe03280568053 0x1aac461808905e9)) (q (w 0x8dc03480170b1e 0x15c014803f0222 0x82428884368053 0x169c26288850a62) (w 0x2da43b283c5007e 0x3c3d180570052 0xa63d680070f3e 0x54a01fc38b117d)))) (q (q (q (w 0x1e7c01480578542 0x1e7a032c007002e 0xa400380170062 0xa40a58065007e) (w 0x5e00380170f3e 0x17c2014c3b10999 0x2ac41db83e3185a 0x305c14e817504f2)) (q (w 0x3d414c8005002e 0xa4003879f005a 0x1e9c003879f01e2 0xfe3d7801701b2) (w 0x1ac06380bf027d 0x5d40fb84690956 0x2146ae84290532 0x3c1d8803b0a3a))) (q (q (w 0x1c3cf829d0f5e 0x3544e44065802e 0x1ae552812d0c52 0x282c03582990219) (w 0x1eac49385811a76 0x3c3d187a1012e 0x194003879f053a 0x1c5400b80d90f4e)) (w 0x1fc03f10ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(3,1523767),(7,1695930),(8,299616854461565931801964609580),(9,16174219319),(11,1966266),(12,102814068359201),(13,963884132261617799),(14,1058469619772219438),(15,35364364099998630740639750),(16,1125966433806376992),(17,1761313),(18,968387731620216967),(20,72844532793208556596502574),(21,128657223434266),(23,123707608981677),(24,136904231542817),(25,544988887400505376),(26,175929444237359),(27,1058449279075876910),(28,132506251927697),(29,132503030603822),(30,7342846367627657389564294243115106),(31,74960263725564691095887904),(32,1085491219147260046),(33,36271907132028932963270696),(35,136904231567393),(36,2292177235514501602016275883999264),(38,9187564043226314096687),(39,2765620476202553940696024432849808075783192622),(40,1558374128293625882),(41,1085491220019650705),(42,55501394720857166046902814037028233230),(43,136901479759905),(44,1085491215993020462),(45,123705528360993),(46,1116976278055739479),(47,1085491215523250209),(48,8892366574258851520558),(49,102815948431406),(51,1040433778168021024),(52,15100747921),(55,1008920128266493985),(56,15101190177),(58,594274089530529105467841511471),(65,8892172917275247042606),(66,69823362217050521348481070),(70,113809051148334),(71,648596970684858415),(73,131951059501088),(74,1523894),(78,132506185343009),(79,5839077402),(81,66498631664601462463430801),(82,2015467),(83,5071216493530233359930268700614806),(85,1117024664418910255),(86,70730646913613842355404934),(89,11807042209896701739040),(91,792375328036005895255970209839),(94,491552),(98,1058448727105191982),(103,1085494517682487497),(105,1080977719619338272),(108,132506251927705),(109,1548320),(111,113809185431598),(113,128104447197230),(114,136349643120727),(115,66526292402201),(117,8855450544469701353505),(120,1035928528602734689),(121,1855549574513688593),(123,126458200178776),(124,8855473107003830026273),(126,8486470648441726771297),(129,55501394720856859166868403804927549454),(137,11342536750),(138,123708950945937),(139,614090803668837671669940961312),(142,1080992568865325155),(143,16174653495),(154,132506923270320),(156,8892389116998886039767),(157,8634112167667311665194),(158,16175161376),(160,132506923614414),(162,1085496710933520471),(163,1117010361842286614),(169,10201727009),(170,9150666050929377345680),(178,16106512416),(179,100948516049636716015927310),(195,100616656707630),(197,8892371099300633321518),(199,481941791152136206),(201,127005875298350),(202,127004801294382),(204,819747502366441519),(205,1117019163707097185),(206,71032878246906565814698030),(209,8634116681719883628751),(217,936862535235280942),(221,109412214398163619653574688),(227,1823999081979174918),(229,123707608899630),(233,3948067141571280453670),(236,102815813951534),(239,1117024664016314400),(240,1126036262459547853),(241,136904298438801),(242,70730646913613844368941103),(246,609139345669368582632476623024),(252,14832336929),(253,66528037380129),(256,1121528813870235793),(258,432),(259,1666460520423284786),(270,97318255845422),(271,97317987409966),(272,94019452526638),(281,16712032439),(284,190221686333466),(285,16711950369),(287,2048246),(288,16779108567),(293,1117024664420089889),(299,117657945710647),(310,116010692018355),(315,1108004270018969750),(318,1035945575932190859),(319,1108003719927611542),(321,135254359793799),(324,846783329437295936797848035379),(331,436898097961115674),(337,123709823844560),(341,8486434621845811585070),(343,114363102445710),(348,6510215197),(367,2250764014361208225820),(368,1108004270019068054),(375,124528251687765581783891993),(377,12683968544),(378,21475328048),(379,21475328032),(383,1108003719927357575),(384,131953543487632),(386,7933045819780329840787),(393,463918595677175822),(397,103375185313602399407554632),(399,2015419),(402,16779256039),(403,8560329705973458714759),(409,130307229155533),(413,14315155339691296497743),(415,16107307040),(417,1053956675907190982),(419,74962293200720958181728424),(421,9076770979995400331402),(423,1053956125748215946),(425,619036517499586986965577474202),(427,123157852045345),(428,1040445877024596103),(430,102814806556705),(431,123709823328401),(433,1121520016233332893),(435,9150666050926625734753),(436,74962293200719307437891782),(442,16712081580),(444,15503679671),(445,128656685588506),(448,463901001410535466),(450,1053956125546889354),(451,15503909051),(452,9076770979996205539466),(456,1053956125547126926),(459,1504246261309063238),(462,1504245711217672206),(464,1085491215993086097),(470,129205167022126),(471,1121528813467205789),(473,74962292939467642257547296),(477,8855364976075572961327),(479,704545),(484,93469830922286),(485,74357498236005666428092463),(486,74660061741312600339234862),(487,1666460520424325170),(489,8486322022506594091054),(490,932341891030196270),(492,9224214310050988122158),(500,69823804979453883109654575),(501,1121528809977520273),(504,137455128420525),(505,1013412731234263193),(506,3579064712148986077210),(508,1126003267513065554),(510,9224218816400871211054),(512,71032915140374922225860654),(513,132503232192558),(517,792727003308638254),(518,11409891374),(521,3154378769),(525,8670987641421523140654),(527,117659959230487),(528,175938035605536),(529,58830852251686),(530,968374537145081902),(534,74962293209700666021568558),(535,72846304045474638944608302),(539,1044962122311065646),(542,1540279456911474758),(543,1022419931294416942),(544,463919145969901590),(546,8633913992795328143406),(547,9224218816400669696046),(549,72846525437937515333238830),(554,932338592696590382),(555,8486470650642897723439),(557,972895731106496662),(558,1085468126920122414),(559,75564800543959784178630702),(562,1040428280677720110),(567,8670987631525918638126),(568,544997683829071904),(569,1058449279075696686),(571,1058448728715903022),(573,70725112282324409625468942),(576,213311766110280),(577,75566497648920365718929455),(578,62266173729764506728448046),(579,614091105974079552172769075408),(581,1062978719843835950),(582,5906292758),(584,9224430507025914486830),(586,1630429516126609450),(587,1085496716370075694),(589,1085494515199189038),(591,1040445324785672238),(592,1117015858796429344),(593,70729023460508926341382190),(594,932338592495321134),(595,190221686292506),(596,190221686226970),(602,932341891030114350),(604,1085496714423746606),(605,842267148361449518),(606,9076838540037728559150),(609,8633913992795328397358),(610,62129386946608),(611,32340795046248860879224838),(613,1126029114895097995),(615,188022394642502),(617,3948067150369521066031),(619,1126036261721260214),(625,1126032411752628400),(627,544988887400505424),(628,12987052816778924843040),(632,1751943688910684175),(637,74357498236005668575912142),(657,1121520016703504534),(658,1112498521582665895),(668,13208413748962376736809),(677,136349643186265),(681,206716307144792),(683,206716307144808),(687,14027415695),(692,58830449360938),(693,1657386792527724592),(698,206716306915413),(702,53332488683552),(708,3691397142),(710,134155184070813),(711,413),(716,8121122904),(718,420),(722,544997683829080096),(723,424),(725,1013430876934668495),(735,13577312604388260962351),(743,132505916629165),(760,53332220182560),(761,58830784872486),(762,7785431122),(763,53332488618016),(764,108203325476540737525571663),(770,43435675926542),(779,428),(781,7583686688),(784,463901001410535438),(790,32989308600346),(799,8121024600),(804,463901001343385614),(806,222652312666118),(810,3449143),(814,128656685629522),(824,216059672625224),(830,3186987),(836,13577884581332616077360),(838,3547439),(842,4026925088),(846,3547447),(852,896344155198518650376834343010),(857,3547457),(859,3959685149),(867,15033565217),(868,136905036882101),(876,9224457525324674465973),(878,3514711),(882,59380809392170),(884,3416411),(885,393248),(886,3514715),(895,91812442529834),(903,15033663548),(906,3416427),(916,1013431426623332551),(921,3416435),(922,3449203),(926,9664061472),(937,1558374127755821082),(945,12618608887587232473170),(947,15033663521),(949,129754922918058),(1005,1693419987324903511),(1023,1058448728581586990),(1029,8670983143871089336523),(1032,1558374127755780122),(1040,74962293205220159091564751),(1041,131951059804241),(1042,3481959),(1048,93469628833838),(1065,8892344074404871397580),(1073,102816283861146),(1078,3514703),(1083,416),(1084,131955220553809),(1088,15101305032),(1090,3481903),(1096,132503030833198),(1097,1117025214175510701),(1098,136345952133207),(1106,137455464095951),(1111,9224471047120954818764),(1116,15704318051),(1121,10470228001),(1132,1441218404366417937),(1139,102816485359770),(1140,137451504312474),(1145,32340684347767820887670790),(1155,1126029114626760843),(1161,16712130787),(1165,13208350699117684908079),(1167,3481963),(1168,137454792966325),(1176,132506923434153),(1178,1630361895893065770),(1181,10470162465),(1191,123709622509772),(1193,136904298930380),(1198,14228807835),(1200,14564352146),(1226,842258351462817825),(1240,8120565792),(1257,1040455773166624934),(1258,15033630753),(1261,6174728218),(1268,1085496717980688557),(1279,12684984488),(1280,75567051285455598970831048),(1285,14832697501),(1287,4132561606655254822952),(1288,1126036262123962585),(1311,103916064104594),(1312,9224214310052061986962),(1336,9150666051479267893455),(1342,102816552427690),(1348,9224218816401273946282),(1356,8892344070006086434985),(1357,8855504637148823773366),(1373,9187586566172521988309),(1392,544988887400448032),(1403,74962256307208068865097900),(1404,188022394642454),(1413,75567051312482695367164113),(1415,136901479989416),(1421,1450016),(1423,123708950913169),(1426,1013428127618662560),(1435,222104838873135),(1436,1126002723327918234),(1438,1112518865098072221),(1439,1126020865135575208),(1446,129757137567931),(1456,1126003273486385299),(1460,16107307057),(1463,134702389682322),(1467,98416425255046),(1469,175929444130848),(1480,12618036865563303231567),(1490,103916399427617),(1494,1049465171377447046),(1496,135255702642895),(1499,1126029114627170474),(1500,113259361722383),(1510,1117022462577959092),(1512,74357461319992925412966534),(1529,9003092100536308555948),(1532,9224471047120954556588),(1556,117655865139289),(1569,14832787611),(1577,1121528813870252205),(1589,1035945026109628550),(1592,10470252679),(1593,85772310077578),(1602,842273747646120104),(1608,15704121419),(1609,134156257820859),(1615,102814874558598),(1622,9150666053125984968876),(1645,16711516313),(1653,1504261104783187982),(1661,1666390692912095282),(1665,132505111232685),(1673,1693419988130340967),(1689,1126032413833003184),(1695,1085494517279621265),(1706,1085494517682217105),(1710,96768164479022),(1712,134702389682331),(1726,190221350682650),(1732,842273747645841542),(1740,16174645368),(1742,2877773149089082458118),(1743,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x42032c039002d 0x18fc11782d50772 0x2f4250857d0b32 0xa43d387af0dd6) (w 0x1e9c2a5801181e2 0x1ebc00b87a900ca 0x1e8c3d080070f3e 0x1e9a032c03f001e)) (q (w 0x34fc50580530766 0x14e3d786eb045a 0xfe01f801700ca 0x1ebc00b80110f51) (w 0x1e8c3d080070f3e 0x57c3d3854b001e 0x5a008c03f02b6 0xfc0ad801100a6))) (q (q (w 0x10b402787a68023 0x111426184a301e2 0x8b41698893026a 0x1ebc00b86eb017a) (w 0x4439e80070f3e 0xfc0088066807f 0x4600887650826 0xe82014c02901e1)) (q (w 0x13e3d3803f82c2 0x1adc3d040298052 0x1b1a008c0110f16 0x5c014805380be) (w 0x44003879f0f5e 0x275402c81528053 0x212032c14b002e 0x1940148053001e)))) (q (q (q (w 0x8c003879f002e 0x12c31640298022 0x1ec10a831305e2 0x3b433280010382) (w 0x1b743468b910172 0x1c30b82050882 0x3c4235800b077e 0x1c3cf87af0f4e)) (q (w 0xefc00787a30f42 0x4143d480290022 0x36401f893a8003 0x4400b8001007f) (w 0x407280f68003 0x3c0088023077e 0x144411681ec8003 0x18fc0a282f50a62))) (q (q (w 0x1c3cf85e5001e 0x11ac2c786ab002e 0x1bfc5e8404b8f5e 0x3c3d585110386) (w 0x12c1df40538046 0x14a2025c7a70046 0x14c42888053032e 0x12c178863f028a)) (q (w 0x1e7c2f287a1002e 0xefc3d3846b000e 0x4400b803f0f5e 0x230a000c0010052) (w 0x44ea81530072 0x1eaa000c0170022 0x17ac2cf82330376 0x1ea43d088770e2a))))) (q (q (q (q (w 0x4003879f002e 0x144425c8174800f 0x10dc14d8193053e 0x4600b8541012a) (w 0xfc411a860708f5 0x314c3b28bb9076e 0x1e8400b83750402 0x1c008800f0f46)) (q (w 0xfac1ba40078002 0x40238006801f 0x600380010476 0xb6c5074007855a) (w 0xbdc16e856906ee 0x1fcc08e85390dca 0x1ef43f787f70f32 0x169c412858f0d56))) (q (q (w 0x163c35580b28023 0x200bc0010ece 0x9a4000402984ce 0xfe17180008073) (w 0x2023c60b0001 0xafc000404b875a 0x196094800080a7 0x2033c2c50001)) (q (w 0xb24000406b824e 0x1ce166800080db 0x203cc2cf0001 0x1824000407b8596) (w 0x206174800080ff 0x722042c2d10001 0x18c0004087800e 0x2260ec800080c7)))) (q (q (q (w 0x2045c2c30001 0xaf4000409184d6 0x25e1738000812b 0x204cc2e50001) (w 0xc7c000409b8582 0x2a659e80008143 0x2058cb610001 0xff400040b987b2)) (q (w 0x2fe20d80008177 0x2063c6c90001 0x321400040d191d2 0x35e649800081ab) (w 0x206ecbcd0001 0x239c00040ed95ee 0x3d65f9800081df 0x207dc4470001))) (q (q (w 0x1c16f40ff887e 0x41664f80008203 0x2083c4570001 0x2654000410988be) (w 0x2ce05980008217 0x2086c3790001 0x11bc000410f9512 0x46e23980008223)) (q (w 0x208ec4770001 0x1dac0004121870e 0x4965a680008247 0x2093c4830001) (w 0xdc00041298916 0x4b624b8000806f 0x2097ca9b0001 0x290400041318ffe)))))) (q (q (q (q (q (w 0x4d64f480008267 0x209fca7d0001 0xbc00040198032 0x50e5d28000805f) (w 0x20a2c58d0001 0x173c00041498556 0x6e00d8000829b 0x2041c0830001)) (q (w 0x2ce4000414f8396 0x56e656800082af 0x20aec4bb0001 0x184000415f86a6) (w 0x586200800080c3 0x20b1c3570001 0x3624000416986ba 0x5b61f9800082d7))) (q (q (w 0x20b7c19d0001 0x218c00040c5818a 0x1e00380488003 0x1a52024c3c902e9) (w 0x920b9c1e903d6 0x1d8a012c01b011a 0x5520bbc7a5112a 0x9b411f85e9060a)) (q (w 0x55c09980df0752 0x2edc062811d0afe 0x55603f850f0096 0x1ec0bcc2d305ed) (w 0x5ee10286b300fe 0x2540bec03901d9 0x554031818182f6 0x9c1c2418382ba)))) (q (q (q (w 0x62604684b5030b 0x8c36380df0159 0x55405c81890306 0x63658d818380fe) (w 0x1d9c0408a0b02bd 0x8741a7818d0296 0x1fc0aa80b90306 0x1cc040801682ab)) (q (w 0xbfa00bc07f02aa 0x3574013834b12c2 0x2fe20aac0050506 0x12543d1415f96de) (w 0x247c0dc81838f56 0x5c05f818d8b4e 0x5e03f80b90a1e 0x1cc16980810e1d))) (q (q (w 0x5da00bc07f002e 0xf543b84177880a 0x5c42e685251a26 0xb8422d80ed01ea) (w 0x4140ae8c730192 0x169411684610312 0x26c03181491362 0x12c2c780f30e8a)) (q (w 0x622064c4710f4a 0x444d88105045a 0x12c0dc81490192 0x135a008c0170f5e) (w 0x5c008802300ce 0x6cc25680a28023 0xc0413d80270952 0x2c408784a50012))))) (q (q (q (q (w 0x1bb401b811100da 0xd540a4861701b6 0x464023850f0afe 0x2410f8184804f) (w 0x36c05880bb094a 0x5c013814900fe 0x189a004c24b0022 0x155c57085cd095a)) (q (w 0x163c3a285a10b46 0x24d43eb40118b02 0x444d840278fde 0x1fc449a87d88023) (w 0x45c09d80270022 0x6e4033804b0136 0x242d3891f002e 0x11c48380be8023))) (q (q (w 0x2c40af806c804f 0x28e03f80db006f 0x143c0138011027e 0x5da008c0170012) (w 0x8c1df86170dba 0x9a004c0090022 0x243d340118a1e 0x1e2c41182b88013)) (q (w 0x1cc062808101be 0x27a00bc07f0096 0x15fc1aa80170232 0x1e94287807f0096) (w 0x27e06f8092802f 0x1ec18582d30722 0x101412d8289010a 0x1fc3cf87ab040e)))) (q (q (q (w 0x185c36e87a50f52 0x2ee00b859d0e6a 0x12cc2e681450f15 0x10144ed85f5095a) (w 0x1ea405d81191172 0x8fc2ef87a5002e 0x2e405f401780fe 0x29448980b9804e)) (q (w 0x5cc04340bb80fe 0x24d433e8ceb008a 0x169c19d886d123e 0x1eac2f885f70c2e) (w 0x2ec3d187a910f2 0x2572004c009002e 0x5e2ef82e11576 0x263d381630011))) (q (q (w 0x5d4024855f1261 0x12c2c5812d0246 0x2e2024c00900c2 0x2ca043c0470a1e) (w 0x247c169822d0d52 0x169c05e89b10d66 0x1ebc3d588b9040a 0x24024807f0f52)) (q (w 0x26004806106ea 0x22024c25b00f5 0x940cd400982c6 0x2fc001819a80f7) (w 0x2428787a700f6 0x2403d87a68173 0x9dc4b0827e80f7 0x109205dc5e701fa))))))) (q (q (q (q (q (q (w 0x17e400387a504b6 0x1ea43d787a31172 0xd9c2d38825022e 0x17e43d740078f5a) (w 0xefc3d587a90f46 0x169c41287ad000e 0x5546cf80d4800f 0x20c00185e7084a)) (q (w 0xc61480f68007 0x2400387af01e2 0xe3d3807b0172 0x2c3a003c5e10141) (w 0xa03dc29f00c6 0x3ea001c009000e 0x2603f8175012e 0x2ec4151880b0bd1))) (q (q (w 0x4a42af80838c3a 0x21c062811b0afe 0x25e28780470096 0x49421880950199) (w 0x16ac183812f115e 0x220422684530892 0x2294044834f0722 0x22942f480d300fe)) (q (w 0x2e6001809700fe 0x78442987290685 0xe4205fc07f07b6 0x2e40ae808d0656) (w 0x25c45285e9017e 0x2a6205cc00300fe 0x100c064c45b18d6 0xe40658b7702ea)))) (q (q (q (w 0x7842f4894f02f6 0x25c0ae81810142 0x1fc04480630006 0x160409d87aa819b) (w 0x5ec51f8b6f01ae 0x25c05c80cd000a 0x60a05cc1b90006 0x1ca066c5a7123e)) (q (w 0x2e605c807f01b6 0x2420180bf0191 0x253c00280cb0186 0x4cc0ab80850bd2) (w 0x25c03f80a103c2 0x26c43d740058006 0x26c031815a8013 0xaba064c04b0172))) (q (q (w 0x17a206bc08d0656 0x32411f80f3817e 0x2e4033804b0006 0x3260dc804b019a) (w 0x4c4638811504b1 0x44207ac16f0792 0x157c04182a3097e 0x2ec42f4880b01ea)) (q (w 0x4a4023857f029e 0x31cc22d40838a1e 0xf4c62181370752 0x2c9406b81391042) (w 0x8fc1ed844b0bd2 0x15fc5db81290106 0x5242878003008e 0xf4c19583848107))))) (q (q (q (q (w 0x22942f480d30292 0x3cc05040d380fe 0xc04180d30006 0xda069c0c90172) (w 0x53c051403780fe 0x34c04380c90006 0xfb420184848147 0x2a4243892118e2)) (q (w 0xc03f80a10bd2 0x185c3768753095a 0x32442b185810232 0x247c3d488b90f46) (w 0x28c04387ab0b4e 0x28e05c80c901a6 0x4ac6b084bf0289 0x25a054c0b100da))) (q (q (w 0x12c00180870106 0x25e04c80fe8107 0x26600180710145 0x50a058c083019a) (w 0x1401b808100b6 0x20c0518003029e 0x54a002c0b10372 0xde0a5805900be)) (q (w 0x1402cc1191021 0x28c1df86170dda 0x3aa002c0830132 0x663d487af0032) (w 0x16e1d1861d0545 0x2a202fc0c50236 0x164c02f80f500b6 0x4a4043836b12a6)))) (q (q (q (w 0x11c025857f176e 0x16e2878003000a 0x280423083070b55 0xd3c1858881099e) (w 0x22942ef87a5070a 0xb4c024405f80fe 0x17c06f8093040e 0x1fc45285df0f4a)) (q (w 0x21dc3998003000a 0x52402d86170dba 0x20e199812e8093 0x126024805b0319) (w 0x30c0658523079d 0x124099808504b6 0x1ccc001800500fe 0xfe2024c05b10ee))) (q (q (w 0x22e420284a705e6 0x37c3d287a916d2 0x524452805f0bbe 0x21dc3748003000a) (w 0x46402d86170dba 0xe2202fc07f0092 0x31c20881750226 0x5c0418abb0182)) (q (w 0x1440a784890bbe 0x1ba4002800300be 0x12408c805b10ee 0x1841ba8004802f) (w 0xc002823b002e 0xfc2068174800b 0x12c023801780da 0x12440b5806d0406)))))) (q (q (q (q (q (w 0x74023850f0252 0x12602580050006 0x31408e84cb02d5 0x14001801d008e) (w 0x740248010803b 0x22404f80ac8023 0x5aa00ec2d3004a 0x179c00e808508aa)) (q (w 0xbc01f88a502ea 0x9408480110006 0x1200ec07f000a 0x3e400e403f80f6) (w 0x2fc001401d8006 0x2eb410e85bc8093 0x940448049015a 0xc1ed8369000a))) (q (q (w 0x35403f8084804b 0x11741a385bd1122 0xc1ed8005004a 0x44002801d000e) (w 0x760dc8011019a 0x1a5200cc0190005 0x3540c380191062 0xbc039808505a6)) (q (w 0x1400e800300fe 0xbc06a80848033 0xa7c01f804980fe 0x6600280030032) (w 0x6400e845d0091 0x56a00cc0050006 0x6404d80630022 0x4401280cc803b)))) (q (q (q (w 0x3b200ec01d0372 0x6400b802900a6 0xbc03f8011003a 0x1b2008c003000a) (w 0x5e03f802f13fe 0x1400e801108ba 0x100c20540258006 0x4401280290122)) (q (w 0x4600c8005003a 0xa7c00b4019807e 0x6400880050006 0x5c01780d4802f) (w 0x14008829f0006 0xd34071855a8007 0xcb404682af0a56 0x43b34005832a))) (q (q (w 0x230c1af893a8023 0x44000801783f2 0x18c0af400182f6 0x5f402580950116) (w 0x4025809500c6 0x4fc0ab81748003 0x1034000801180fe 0xf3415740018002)) (q (w 0xcb404684bd0a56 0x8841c84019832a 0x76025832913a6 0x18c0c580ef02e9) (w 0xc000804b0a22 0x5d400c815d0072 0x18c00080030316 0x5d2012c04b0a22))))) (q (q (q (q (w 0x18c0778121085e 0x9400180010a22 0x150c19340298096 0x1ebc01987a6807f) (w 0x5740ca803f1102 0x5d459f8039095a 0xc09087a5085e 0x12c28880630002)) (q (w 0x96014808b004a 0x4012803702c5 0x424d8010804b 0x95a000c0250006) (w 0x1e7c0ef833f00d2 0x12c2888a710f4a 0xa008c7af0006 0x14400080670482))) (q (q (w 0x46400886170dda 0x1d9a008c04b0002 0x574035802580e2 0x12c2888003000a) (w 0xa602c83be800b 0x441df800506f5 0x1602580010232 0xdbc0d180cf0db1)) (q (w 0xfd2008c1e107b6 0x1e2c3d3840508d6 0x22408c80110f5e 0x62c0ba80670136) (w 0x1ac00e87a500c6 0x12c288801902ba 0x460008003000a 0x46400181210055)))) (q (q (q (w 0x46008804b0002 0x1ac01d846502b9 0x4401b87670d8e 0x160008003000a) (w 0x1acc002807f0165 0x4140124011840a 0x440028003093e 0x25c08740198002)) (q (w 0x9c20581610602 0x11c001806b00ca 0x44002800102d2 0x1bb4014401d8032) (w 0x7400880190c2e 0xdc36340198002 0xec035840a803b 0x6401b801d0ece))) (q (q (w 0x43400280010022 0x1fc19240018006 0x60018001000b 0x2001c25b00f1) (w 0xa2a008c7ad0c36 0x157405b401984ba 0x22142c786ab0f5a 0x1ea42ce86550b4e)) (q (w 0x14d4263401d8f3e 0x108c67d81d30632 0x5fc00e87ab0be6 0x1eb43cf83bf0f52) (w 0x4400088770e66 0x162c06d80dc803b 0x5e406e4025803a 0x163c35586e50b02)))))))) (q (q (q (q (q (q (w 0xb4c0dc8002804f 0x2f40bf80270516 0x19543d4879f0f56 0x403f80250b3a) (w 0x17ac009879e8007 0x10a001c01d0006 0x188432481a5037a 0x8c2f480a48027)) (q (w 0x96287813506ea 0xa3c07488f303a5 0x169c41280190a72 0x17cc18c859d0caa) (w 0xf7c363402782fe 0x4c03b8041055e 0x1e8c18580270032 0x246c26985f3067a))) (q (q (w 0x195401287ab1172 0x5fc2d3859d104a 0x52c1df879f0f52 0x742cf80010006) (w 0xc03f80d08007 0x27425f81f88007 0x2dec21087ac8027 0x76000858f0d56)) (q (w 0x17ca012c20d0dd5 0x5fc012802783a6 0x99400a864c804b 0x85c59b828b051e) (w 0x1a743468019004a 0x17cc01381c5040a 0x43d487ab02fe 0x159a012c79f003a)))) (q (q (q (w 0x43d5820b1922 0x1fc1168d330b02 0x54648839c8053 0x864145826511e6) (w 0x29c3c582db0052 0x81434e868d0bc6 0x21dc38a861710da 0xb4c00082310f56)) (q (w 0x13a00ac0e100fe 0x543d2841f0042 0x8b469f80bd00fe 0x1d94288804d0012) (w 0x1aac08f8d9911b2 0x4401280010b1e 0x162412d8126802b 0x2f4169807f002a))) (q (q (w 0x560088001023e 0x12dc3d284e90f4d 0xd6436c83e9095a 0x1e8c6aa83df02ea) (w 0x34fc2718309002a 0x2364169822d0eca 0x1346cc80bd0012 0x1fc0128011023e)) (q (w 0x163c37a86ab0a22 0x71c2b340158002 0x16040068b3704ca 0x34cc14780190516) (w 0xb4c116820f041a 0x9402680bd0012 0x81434e851100fe 0x43d588770e2a))))) (q (q (q (q (w 0x1e7c0008165002a 0x9a004c011027a 0x22006c20d041e 0x9346814015821a) (w 0x12b42fb83c30eca 0xfc4017814d0f4e 0x24008807f06ea 0x540a040198f46)) (q (w 0xa8c3d340218022 0x160450881070176 0x12b41db830b0f4a 0x33ac30283130ac6) (w 0x1ebc0048c91031e 0x21b445c87ab0032 0x8443b87150c2e 0x543d480010f46))) (q (q (w 0x34375401980fe 0x401087ab0032 0x282006c0150f52 0x9f404740198bce) (w 0x7943bc8085163e 0xf6c01e802f05de 0x1ebc078807f0f4e 0x6c103825b000e)) (q (w 0x1c5400880190f4a 0x163c2ce88770e6a 0x1eac00a87a91172 0x4004800d003a) (w 0x260f18056800f 0xe5c19b8265003d 0xcc42e285cb087a 0xf2c29685090616)))) (q (q (q (w 0x1b7443684050332 0x362ce87350c2e 0x14242e285cd1615 0x1cd4202802309f6) (w 0x177400383bf0b3a 0xa940064011808e 0x15403e89d50046 0x21b4102868d0bba)) (q (w 0xefc26285310c2e 0x1e7c3d18879046e 0x1c3d380010f5a 0x2bc03a8cda801b) (w 0x52c008800d005a 0x16fc2c089d50d8e 0x15403b858f0e4e 0x21b4102868d0bba))) (q (q (w 0x1c26285310c2e 0x1eb411b87a710f2 0x1892006c0010f46 0x1974256807f0102) (w 0x16042028767001a 0xefc2c787270b7e 0x1e9c3d18001000e 0x13c40b3400d8f5a)) (q (w 0x139c2ba80e90902 0x1ebc0a381fb08d6 0x163c4368745001a 0x8c3cf84050c2e) (w 0x43d68007077e 0x363d388790f46 0x13c41ca80b51af9 0x14c424084cf00aa)))))) (q (q (q (q (w 0x21b436e86ed0d1a 0x123426281fb09ce 0x1ebc2358617040a 0xefc00685e50062) (w 0x43d68237000e 0x363d388790f46 0x8c08c829701ed 0xa840014011877e)) (q (w 0x15ac1e38670802b 0x40418d81f30d8a 0x15d429e853b04ea 0x5443ed80350aa6) (w 0x1acc30b86dd046e 0x163c3a28727040a 0x1ebc23583930002 0x143d38007077e))) (q (q (w 0x163d68513001a 0x21e400880150155 0x400389d50f4e 0x3a457c400d800a) (w 0x2c11c8d9d09c2 0xe0408c810b008a 0x5643cf80030c42 0x1bb436e82370f4e)) (q (w 0xefc00087ad0c2e 0xe4c00287a9000e 0xc41b34003801a 0x14006800300de) (w 0x512001c7a7000e 0x162a985cd0026 0x12005c7af08d6 0x1d9a002c58f0e8a)))) (q (q (q (w 0x1c3638003001e 0xc2c787450016 0x1c1df87a70ece 0x1a241db81028007) (w 0x5c0f183631772 0x8dc001814b0bba 0x814346861710da 0x43d6858f0e4e)) (q (w 0xa005c7a3000e 0x1de2006c007002e 0x52c3cf80e702da 0xefc3d7800d0006) (w 0x1c4005810d000e 0x1e7a005c0070006 0x5c0f180090776 0x1a434440098002))) (q (q (w 0x243d7805d0a66 0x1c9c11b80030f46 0xefc00087ad0b1e 0x1c400587a9000e) (w 0x12000c003000e 0xebc06c87af01ca 0x52c0018001002e 0x7077e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h31 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2501440 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1115 82),(R u57 (R u45 Z2070 45) 57),(R u92 Z3113 92)⟩,⟨Z329,(R u92 (R u82 Z1328 82) 92),Z2250,Z3524⟩,⟨(R Z560 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2484 u128 128),Z3773⟩,⟨Z937,(R u98 Z1936 98),Z2753,Z3931⟩⟩,⟨⟨(R u65 Z127 65),Z1167,(R u98 Z2148 98),(R (R u126 Z3225 126) u128 128)⟩,⟨Z387,(R u92 Z1430 92),Z2273,Z3591⟩,⟨(R u45 Z637 45),Z1779,Z2629,Z3813⟩,⟨(R u18 Z971 18),Z1986,Z2872,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z200 1),Z1205,(R Z2195 u59 59),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u65 Z443 65),Z1481,(R u126 Z2374 126),Z3641⟩,⟨Z719,(R u34 Z1813 34),Z2678,Z3849⟩,⟨Z1037,Z2019,(R u57 Z2921 57),Z4053⟩⟩,⟨⟨(R u65 Z239 65),(R u57 Z1245 57),Z2223,Z3395⟩,⟨Z512,Z1532,Z2448,Z3726⟩,⟨Z821,(R u45 Z1872 45),Z2719,Z3886⟩,⟨(R Z1070 u81 81),Z2051,(R u127 Z3051 127),Z4120⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1129,(R u57 (R u45 Z2083 45) 57),(R u127 (R u126 Z3154 126) 127)⟩,⟨Z336,Z1355,Z2255,Z3540⟩,⟨(R Z588 u28 28),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2488,Z3789⟩,⟨Z949,(R u98 Z1943 98),(R (R Z2779 u50 50) u62 62),Z3938⟩⟩,⟨⟨Z139,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),(R (R u126 Z3229 126) u128 128)⟩,⟨Z401,(R (R u92 Z1442 92) u96 96),(R (R u45 Z2300 45) u61 61),Z3613⟩,⟨Z652,Z1789,(R Z2642 u119 119),Z3828⟩,⟨(R u92 (R u82 Z998 82) 92),Z1997,(R Z2881 u55 55),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z211 1),Z1215,Z2204,Z3321⟩,⟨(R u65 Z450 65),(R Z1495 u95 95),(R u63 (R u45 Z2385 45) 63),Z3680⟩,⟨Z723,(R u98 Z1829 98),Z2682,Z3861⟩,⟨(R Z1044 u17 17),Z2028,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4060⟩⟩,⟨⟨Z277,Z1267,Z2228,Z3445⟩,⟨Z528,(R u126 Z1536 126),Z2458,Z3735⟩,⟨(R (R Z828 u79 79) u96 96),Z1888,(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨(R u18 Z1077 18),Z2055,(R Z3068 u121 121),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1141,(R (R (R Z2115 u97 97) u109 109) u121 121),(R u126 Z3210 126)⟩,⟨(R Z348 u79 79),(R (R Z1367 u31 31) u59 59),Z2259,Z3547⟩,⟨Z600,Z1754,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3800⟩,⟨Z960,Z1955,(R u126 Z2787 126),Z3950⟩⟩,⟨⟨Z184,(R u32 Z1187 32),(R u98 Z2163 98),(R u127 Z3255 127)⟩,⟨Z405,Z1453,(R u45 Z2331 45),Z3618⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1794 u97 97),Z2647,Z3833⟩,⟨(R u82 Z1009 82),(R Z2008 u119 119),Z2898,Z4030⟩⟩,⟨⟨(R u65 Z225 65),(R Z1229 u96 96),Z2212,Z3328⟩,⟨Z486,(R Z1499 u95 95),(R u63 (R u45 Z2396 45) 63),Z3686⟩,⟨(R u32 Z793 32),(R u98 Z1839 98),Z2692,Z3868⟩,⟨Z1052,Z2040,(R u57 Z2969 57),Z4105⟩⟩,⟨⟨Z293,Z1288,Z2232,Z3493⟩,⟨Z541,(R u32 Z1620 32),Z2463,Z3742⟩,⟨(R u82 Z907 82),(R (R Z1904 u97 97) u109 109),Z2743,Z3912⟩,⟨(R u18 Z1089 18),Z2059,(R (R Z3094 u28 28) u59 59),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),(R u126 Z3221 126)⟩,⟨Z353,(R u92 Z1423 92),Z2266,Z3577⟩,⟨Z618,Z1766,(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨(R Z964 u81 81),(R Z1982 u55 55),Z2795,Z3957⟩⟩,⟨⟨(R Z188 u66 66),(R u32 Z1196 32),Z2174,(R u63 Z3270 63)⟩,⟨(R u1 Z421 1),(R (R Z1471 u31 31) u61 61),Z2368,Z3633⟩,⟨Z704,(R u34 Z1800 34),Z2656,Z3840⟩,⟨Z1023,Z2013,(R (R Z2907 u119 119) u128 128),Z4044⟩⟩,⟨⟨(R u65 Z232 65),(R Z1234 u96 96),Z2219,Z3337⟩,⟨Z504,(R u32 Z1503 32),(R u127 Z2425 127),Z3719⟩,⟨(R u32 Z797 32),(R u45 Z1860 45),(R Z2697 u114 114),Z3882⟩,⟨Z1063,Z2044,(R u126 Z3010 126),Z4112⟩⟩,⟨⟨Z310,(R u82 Z1319 82),Z2240,Z3500⟩,⟨Z548,(R u32 (R Z1630 u31 31) 32),Z2472,Z3760⟩,⟨Z922,(R u34 Z1916 34),(R Z2748 u119 119),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u82 Z1108 82),Z2063,Z3105,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1120 82),(R u57 Z2074 57),(R u92 Z3117 92)⟩,⟨Z330,(R u92 (R u82 Z1329 82) 92),Z2252,Z3525⟩,⟨(R Z564 u79 79),(R u98 Z1735 98),(R Z2485 u128 128),Z3774⟩,⟨(R Z940 u17 17),(R u98 Z1937 98),Z2756,Z3934⟩⟩,⟨⟨(R u65 Z128 65),(R Z1176 u95 95),(R u98 Z2151 98),(R (R u126 Z3226 126) u128 128)⟩,⟨Z395,(R u92 Z1436 92),(R u45 Z2283 45),Z3595⟩,⟨(R u45 Z638 45),Z1780,Z2630,Z3817⟩,⟨(R u18 Z974 18),Z1988,Z2875,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z205 1),Z1211,(R Z2196 u59 59),Z3317⟩,⟨(R u65 Z446 65),Z1491,(R u126 Z2375 126),Z3642⟩,⟨Z720,(R u98 Z1826 98),Z2679,Z3854⟩,⟨Z1038,Z2020,(R u57 Z2922 57),Z4054⟩⟩,⟨⟨Z244,(R u57 Z1248 57),Z2224,Z3422⟩,⟨Z516,(R u126 Z1533 126),Z2450,Z3729⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1875 u33 33),(R (R Z2721 u55 55) u61 61),Z3896⟩,⟨(R Z1071 u81 81),Z2052,(R u127 Z3061 127),Z4122⟩⟩⟩,⟨⟨⟨Z88,Z1130,Z2094,(R u127 Z3165 127)⟩,⟨Z342,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2256,Z3542⟩,⟨Z595,Z1746,(R u57 Z2499 57),Z3791⟩,⟨Z950,(R u98 Z1944 98),(R u126 Z2781 126),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z141,(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),(R u63 Z3235 63)⟩,⟨Z402,(R (R u92 Z1446 92) u96 96),(R (R u45 Z2302 45) u61 61),Z3614⟩,⟨(R (R Z666 u79 79) u109 109),Z1790,(R Z2643 u119 119),Z3829⟩,⟨(R u82 Z1000 82),Z1999,(R Z2883 u55 55),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z212 1),Z1218,Z2205,Z3323⟩,⟨(R u65 Z452 65),(R Z1496 u95 95),(R u63 Z2388 63),Z3682⟩,⟨Z777,(R u98 Z1836 98),Z2683,Z3862⟩,⟨(R Z1046 u17 17),Z2031,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4061⟩⟩,⟨⟨Z287,Z1273,Z2229,Z3452⟩,⟨Z532,(R u126 Z1545 126),Z2459,Z3738⟩,⟨(R u18 Z890 18),Z1894,Z2733,Z3906⟩,⟨(R u18 Z1081 18),Z2056,Z3071,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1151 u31 31) u55 55),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u126 Z3211 126)⟩,⟨(R Z350 u79 79),(R u92 Z1370 92),Z2261,Z3572⟩,⟨(R u92 Z608 92),Z1763,Z2594,Z3801⟩,⟨Z961,Z1958,(R u126 Z2788 126),Z3952⟩⟩,⟨⟨Z185,Z1189,Z2166,(R u127 Z3258 127)⟩,⟨Z406,Z1464,(R u45 Z2333 45),Z3619⟩,⟨Z671,(R Z1795 u97 97),Z2652,Z3835⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2009 u119 119),Z2901,Z4034⟩⟩,⟨⟨(R u65 Z226 65),(R Z1230 u96 96),Z2216,Z3331⟩,⟨Z489,Z1500,(R u63 Z2399 63),Z3691⟩,⟨(R u32 Z794 32),Z1850,(R Z2694 u114 114),Z3875⟩,⟨Z1053,Z2041,(R (R Z2991 u50 50) u62 62),Z4108⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1297 18),Z2233,Z3495⟩,⟨Z542,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2465,Z3756⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),Z2745,Z3914⟩,⟨(R u18 Z1094 18),Z2060,(R (R Z3096 u28 28) u59 59),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1156,(R u34 Z2131 34),(R u126 Z3222 126)⟩,⟨Z378,(R u92 Z1424 92),Z2267,Z3578⟩,⟨Z624,(R Z1769 u33 33),(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨(R Z966 u81 81),(R Z1983 u55 55),(R u126 Z2799 126),Z3959⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1197 32),Z2179,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u1 Z424 1),(R (R Z1473 u31 31) u61 61),(R u126 Z2369 126),Z3635⟩,⟨Z713,(R u34 Z1801 34),Z2664,Z3841⟩,⟨Z1025,Z2014,(R (R Z2909 u119 119) u128 128),Z4045⟩⟩,⟨⟨(R u65 Z233 65),Z1235,Z2220,Z3339⟩,⟨(R Z506 u66 66),(R u32 Z1512 32),(R (R Z2430 u79 79) u109 109),Z3721⟩,⟨Z814,(R u45 Z1866 45),(R Z2699 u114 114),Z3883⟩,⟨Z1064,Z2045,(R (R Z3015 u114 114) u121 121),Z4115⟩⟩,⟨⟨Z316,(R u82 Z1322 82),Z2241,Z3505⟩,⟨Z554,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2476,Z3762⟩,⟨Z926,(R u34 Z1917 34),(R Z2749 u119 119),Z3924⟩,⟨(R u82 Z1109 82),Z2064,(R u92 Z3106 92),(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1121 82),(R u57 (R u45 Z2076 45) 57),(R Z3118 u128 128)⟩,⟨Z332,(R u82 Z1332 82),Z2253,Z3536⟩,⟨Z565,(R u98 Z1736 98),(R Z2486 u128 128),Z3784⟩,⟨(R Z941 u17 17),(R u98 Z1938 98),Z2757,Z3935⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),(R (R u126 Z3227 126) u128 128)⟩,⟨Z399,(R u92 Z1440 92),(R (R u45 Z2297 45) u61 61),Z3596⟩,⟨(R Z639 u15 15),Z1781,Z2640,Z3823⟩,⟨(R u18 Z983 18),Z1989,Z2878,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z206 1),Z1212,Z2200,Z3318⟩,⟨(R u65 Z447 65),Z1493,(R Z2377 u109 109),Z3644⟩,⟨Z721,(R u98 Z1827 98),Z2680,Z3858⟩,⟨Z1039,Z2021,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4056⟩⟩,⟨⟨Z262,(R u57 Z1251 57),Z2226,Z3427⟩,⟨Z521,Z1534,Z2453,Z3732⟩,⟨(R (R Z826 u79 79) u96 96),Z1881,(R (R Z2722 u55 55) u61 61),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z1072 u81 81),Z2053,(R u127 Z3062 127),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1132,(R (R (R Z2111 u97 97) u109 109) u121 121),(R u126 Z3208 126)⟩,⟨Z345,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2257,Z3543⟩,⟨(R u92 Z597 92),Z1751,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3792⟩,⟨Z951,(R u98 Z1948 98),Z2782,Z3944⟩⟩,⟨⟨Z172,Z1182,(R u98 Z2160 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z403,Z1447,Z2329,Z3616⟩,⟨(R (R Z667 u79 79) u109 109),Z1791,(R Z2645 u119 119),Z3830⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z2005 u119 119),(R Z2884 u55 55),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z213 1),Z1224,Z2210,Z3325⟩,⟨Z455,(R Z1497 u95 95),(R u63 Z2390 63),Z3683⟩,⟨(R u32 Z789 32),(R u98 Z1837 98),Z2690,Z3864⟩,⟨(R Z1048 u17 17),Z2033,Z2965,Z4063⟩⟩,⟨⟨Z288,(R (R Z1285 u81 81) u121 121),Z2230,Z3488⟩,⟨(R Z533 u15 15),(R u126 Z1546 126),Z2460,Z3739⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1900 u97 97) u109 109),Z2735,Z3907⟩,⟨(R u18 Z1082 18),Z2057,(R Z3092 u59 59),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1153 u31 31) u55 55),Z2117,(R u126 Z3212 126)⟩,⟨(R Z351 u79 79),(R u92 Z1375 92),Z2262,Z3574⟩,⟨(R u92 Z611 92),Z1764,Z2598,Z3803⟩,⟨Z962,Z1971,(R u126 Z2793 126),Z3955⟩⟩,⟨⟨Z186,(R u32 Z1190 32),Z2170,(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128)⟩,⟨(R u1 Z417 1),(R (R Z1469 u31 31) u61 61),(R Z2355 u62 62),Z3620⟩,⟨Z695,(R Z1796 u97 97),Z2654,Z3837⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z2010 u119 119),Z2904,Z4038⟩⟩,⟨⟨(R u65 Z227 65),(R Z1232 u96 96),Z2217,Z3333⟩,⟨Z497,(R u32 Z1501 32),(R u127 Z2414 127),Z3716⟩,⟨Z795,Z1852,(R Z2695 u114 114),Z3880⟩,⟨Z1057,Z2042,(R u126 Z3003 126),Z4109⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1306 18),Z2235,Z3496⟩,⟨Z546,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2466,Z3758⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1910 34),Z2746,Z3916⟩,⟨(R u82 Z1103 82),Z2061,Z3099,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1158,(R u34 Z2134 34),(R u126 Z3223 126)⟩,⟨Z382,(R u92 Z1428 92),Z2268,Z3579⟩,⟨Z626,Z1777,(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨(R Z967 u81 81),(R Z1984 u55 55),(R Z2802 u114 114),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1200 32),(R Z2191 u59 59),(R u63 Z3272 63)⟩,⟨(R u65 Z437 65),Z1478,Z2370,Z3637⟩,⟨Z715,(R u34 Z1802 34),Z2665,Z3847⟩,⟨Z1027,Z2016,(R (R Z2910 u119 119) u128 128),Z4046⟩⟩,⟨⟨(R u65 Z237 65),(R u57 Z1239 57),Z2221,Z3341⟩,⟨(R Z509 u66 66),(R u32 Z1514 32),Z2435,Z3722⟩,⟨Z816,(R u45 Z1867 45),Z2700,Z3884⟩,⟨Z1065,Z2046,(R u127 Z3049 127),Z4118⟩⟩,⟨⟨Z319,(R u82 Z1323 82),Z2242,Z3517⟩,⟨Z558,(R u34 Z1719 34),Z2479,Z3763⟩,⟨Z934,(R u34 Z1922 34),(R Z2750 u119 119),Z3928⟩,⟨(R u82 Z1113 82),(R u45 Z2065 45),Z3111,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1126,(R u45 Z2077 45),(R u127 (R u126 Z3152 126) 127)⟩,⟨Z333,Z1341,Z2254,Z3539⟩,⟨Z572,(R u98 Z1739 98),(R Z2487 u128 128),Z3787⟩,⟨Z948,(R u98 Z1942 98),(R (R Z2778 u50 50) u62 62),Z3936⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),(R u126 Z3228 126)⟩,⟨Z400,(R (R u92 Z1441 92) u96 96),(R (R u45 Z2299 45) u61 61),Z3602⟩,⟨Z650,Z1782,(R Z2641 u119 119),Z3826⟩,⟨(R u82 Z997 82),Z1991,(R Z2880 u55 55),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z207 1),Z1214,Z2201,Z3319⟩,⟨(R u65 Z449 65),(R Z1494 u95 95),Z2382,Z3670⟩,⟨Z722,(R u98 Z1828 98),Z2681,Z3860⟩,⟨Z1043,Z2025,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4059⟩⟩,⟨⟨Z275,Z1262,Z2227,Z3432⟩,⟨Z522,(R u126 Z1535 126),Z2456,Z3733⟩,⟨(R (R Z827 u79 79) u96 96),Z1882,(R (R Z2724 u55 55) u61 61),Z3900⟩,⟨(R Z1074 u81 81),Z2054,(R u127 Z3063 127),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1135,(R (R Z2112 u97 97) u109 109),(R u126 Z3209 126)⟩,⟨(R Z347 u79 79),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2258,Z3546⟩,⟨(R u92 Z599 92),Z1752,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3799⟩,⟨Z952,(R u98 Z1950 98),Z2783,Z3945⟩⟩,⟨⟨Z176,(R u32 Z1184 32),(R u98 Z2161 98),(R u127 Z3253 127)⟩,⟨Z404,Z1452,(R u45 Z2330 45),Z3617⟩,⟨(R (R Z668 u79 79) u109 109),Z1792,(R Z2646 u119 119),Z3832⟩,⟨(R u82 Z1008 82),(R Z2007 u119 119),Z2897,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z221 65),Z1227,Z2211,Z3327⟩,⟨Z459,Z1498,(R u63 (R u45 Z2394 45) 63),Z3684⟩,⟨(R u32 Z791 32),(R u98 Z1838 98),Z2691,Z3866⟩,⟨Z1051,Z2039,(R u57 Z2968 57),Z4103⟩⟩,⟨⟨Z289,(R (R Z1286 u81 81) u121 121),Z2231,Z3489⟩,⟨(R Z534 u15 15),(R Z1547 u96 96),Z2462,Z3741⟩,⟨(R u82 Z906 82),(R (R Z1903 u97 97) u109 109),Z2736,Z3909⟩,⟨(R u18 Z1087 18),Z2058,(R (R Z3093 u28 28) u59 59),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),(R u126 Z3220 126)⟩,⟨(R Z352 u79 79),(R Z1393 u95 95),Z2265,Z3575⟩,⟨Z613,Z1765,(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨Z963,(R Z1979 u55 55),(R u126 Z2794 126),Z3956⟩⟩,⟨⟨Z187,(R u32 Z1191 32),Z2172,(R u63 Z3269 63)⟩,⟨(R u1 Z420 1),(R (R Z1470 u31 31) u61 61),(R u126 Z2367 126),Z3632⟩,⟨Z701,Z1799,Z2655,Z3839⟩,⟨(R u82 Z1012 82),Z2011,(R (R Z2906 u119 119) u128 128),Z4041⟩⟩,⟨⟨(R u65 Z231 65),(R Z1233 u96 96),Z2218,Z3335⟩,⟨Z498,(R u32 Z1502 32),(R u127 Z2416 127),Z3718⟩,⟨(R u32 Z796 32),(R u45 Z1854 45),(R Z2696 u114 114),Z3881⟩,⟨Z1058,Z2043,(R u126 Z3004 126),Z4110⟩⟩,⟨⟨Z300,(R u92 (R u82 Z1316 82) 92),Z2236,Z3498⟩,⟨Z547,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2468,Z3759⟩,⟨Z917,(R u34 Z1911 34),(R Z2747 u119 119),Z3918⟩,⟨(R u82 Z1107 82),Z2062,Z3100,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1161,(R u98 Z2145 98),(R (R u126 Z3224 126) u128 128)⟩,⟨Z384,(R u92 Z1429 92),Z2269,Z3589⟩,⟨(R u45 Z628 45),Z1778,Z2624,Z3810⟩,⟨Z970,Z1985,Z2859,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z194,(R u32 Z1202 32),(R Z2193 u59 59),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u65 Z440 65),Z1479,(R u126 Z2371 126),Z3639⟩,⟨Z718,(R u34 Z1811 34),(R Z2673 u50 50),Z3848⟩,⟨Z1032,Z2017,(R Z2911 u128 128),Z4048⟩⟩,⟨⟨(R u65 Z238 65),(R u57 Z1242 57),Z2222,Z3384⟩,⟨(R Z510 u66 66),(R Z1525 u62 62),Z2446,Z3724⟩,⟨Z818,Z1868,Z2706,Z3885⟩,⟨Z1069,Z2047,(R u127 Z3050 127),Z4119⟩⟩,⟨⟨(R Z322 u15 15),(R u92 (R u82 Z1325 82) 92),Z2245,Z3521⟩,⟨(R Z559 u79 79),(R u34 Z1723 34),(R Z2482 u128 128),Z3764⟩,⟨Z935,(R u98 Z1932 98),(R Z2752 u119 119),Z3929⟩,⟨(R u82 Z1114 82),(R u57 Z2067 57),(R u92 Z3112 92),(R u82 Z1114 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
