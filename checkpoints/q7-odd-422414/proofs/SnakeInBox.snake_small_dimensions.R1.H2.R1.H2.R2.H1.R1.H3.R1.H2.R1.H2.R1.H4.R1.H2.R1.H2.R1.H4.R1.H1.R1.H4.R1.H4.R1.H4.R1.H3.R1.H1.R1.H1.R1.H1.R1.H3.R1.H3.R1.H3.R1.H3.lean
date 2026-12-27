import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2577981 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10939924496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003266567) (lf 1679437) (lf 68727060930605)) (node (node (lf 43432789811215) (lf 131951999451166) (lf 43432789811215) (lf 43432789811215)) (lf 97318524510375) (lf 123709085524113) (lf 1711436585663037500)) (node (node (lf 117108525670547) (lf 15369453626) (lf 117108525670547) (lf 117108525670547)) (lf 170427993702422) (lf 52233044189259) (lf 3359023)) (node (node (lf 8043492070650799079562) (lf 15704408170) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1646787) (lf 53332690051161) (lf 3211615))) (node (node (node (lf 2617368583) (lf 86871619387416) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 52232238784587) (lf 9298240007367613317292)) (node (node (lf 113810124972175) (lf 15033172003) (lf 113810124972175) (lf 113810124972175)) (lf 7583703087) (lf 981901281160872082) (lf 3285391)) (node (node (lf 87421443301511) (lf 1597542) (lf 87421443301511) (lf 87421443301511)) (lf 102816351084699) (lf 120960977617050) (lf 3522871)) (node (lf 1288081172555055126) (lf 113812943986823) (lf 1876069) (lf 3342697))) (node (node (node (lf 13745036271623) (lf 10201481240) (lf 13745036271623) (lf 13745036271623)) (lf 102816082649227) (lf 114363102478478) (lf 132506722107568)) (node (node (lf 82209907429028706310520840) (lf 102266258800686) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1466419) (lf 16443482325) (lf 3178773)) (node (node (lf 17044376608779) (lf 13825359950) (lf 17044376608779) (lf 17044376608779)) (lf 68723570860061) (lf 53332555702301) (lf 3178821)) (node (lf 15100747921) (lf 15638012103) (lf 1908841) (lf 3539313))) (node (node (node (lf 10403045515) (lf 131951865233436) (lf 10403045515) (lf 10403045515)) (lf 90673421238059478307651596) (lf 53331750363153) (lf 7852433461)) (node (node (lf 5570453523) (lf 13825065014) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 5973385241) (lf 3522847)) (node (node (lf 87421711769739) (lf 138553498501216) (lf 87421711769739) (lf 87421711769739)) (lf 21475328048) (lf 139103322218701) (lf 3457359)) (node (lf 1384611) (lf 58829174300683) (lf 1630362445917470762) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 5167996941) (lf 139104396091627)) (node (node (lf 43433863536651) (lf 11678277678) (lf 43433863536651) (lf 43433863536651)) (lf 792729753094504590) (lf 8855446076609906966672) (lf 139104597410012)) (node (node (lf 1237015) (lf 12483182650) (lf 1237015) (lf 1237015)) (lf 12416516248) (lf 52232909905995) (lf 3522863)) (node (node (lf 10478164998020038606868) (lf 16912449650) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1745097) (lf 1585320401457348688) (lf 3490145))) (node (node (node (lf 4765048839) (lf 10200989720) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 43435743043599) (lf 62129722499121)) (node (node (lf 113811198697611) (lf 1876131) (lf 113811198697611) (lf 113811198697611)) (lf 3288670225) (lf 7852433491) (lf 3416479)) (node (node (lf 10671546503) (lf 16107724912) (lf 10671546503) (lf 10671546503)) (lf 103366643761306) (lf 1810525) (lf 3473723)) (node (lf 10671579279) (lf 1646665) (lf 958565) (lf 3457387))) (node (node (node (lf 110511187370119) (lf 10940022812) (lf 110511187370119) (lf 110511187370119)) (lf 6862972516324592599178) (lf 53331750412365) (lf 63228563054643)) (node (node (lf 11879456911) (lf 119858445107246) (lf 11879456911) (lf 11879456911)) (lf 63225475784723) (lf 14564352199) (lf 3375385)) (node (node (lf 50029725442067) (lf 15369715802) (lf 50029725442067) (lf 50029725442067)) (lf 8389107757) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 123155906789520) (lf 14027399305) (lf 7047274537) (lf 3539315))) (node (node (node (lf 13624369291) (lf 10940039198) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 123709085573325) (lf 134705476960436)) (node (node (lf 12013723795) (lf 1876022) (lf 12013723795) (lf 12013723795)) (lf 11363716799950764785684) (lf 5973286937) (lf 3260709)) (node (node (lf 120407060603027) (lf 15705350250) (lf 120407060603027) (lf 120407060603027)) (lf 21475328048) (lf 139103053652125) (lf 3260753)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 129758144512202) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 9664503824) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 14027432139) (lf 139104127639725)) (node (node (lf 43433863667727) (lf 12483584058) (lf 43433863667727) (lf 43433863667727)) (lf 96768768655502) (lf 63227623530515) (lf 1139544861982818492)) (node (node (lf 30238650343447) (lf 14630469699) (lf 30238650343447) (lf 30238650343447)) (lf 32439015923739) (lf 12765570287955624935450) (lf 3309875)) (node (lf 14832345243) (lf 1876181) (lf 15101305041) (lf 3342691))) (node (node (node (lf 13355786375) (lf 113259898847256) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 12322848423588720590862) (lf 1657386792527724592)) (node (node (lf 113811198828687) (lf 15704809578) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849709) (lf 6241820693) (lf 3547567)) (node (node (lf 48929945346057) (lf 16913031292) (lf 48929945346057) (lf 48929945346057)) (lf 4094124085) (lf 53332555816989) (lf 3350935)) (node (lf 10671595665) (lf 5973352521) (lf 2007269) (lf 3244397))) (node (node (node (lf 1138699) (lf 13087506460) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 44535523123217) (lf 1666395090623021106)) (node (node (lf 1204243) (lf 11677777966) (lf 1204243) (lf 1204243)) (lf 63225878437907) (lf 1728711) (lf 3375389)) (node (node (lf 32437673615379) (lf 14630666330) (lf 32437673615379) (lf 32437673615379)) (lf 139100906021045) (lf 123709890977949) (lf 3260743)) (node (lf 352291) (lf 8560262142083443769480) (lf 132506789159081) (lf 3408249))) (node (node (node (lf 9887797121270329483274) (lf 13087522846) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189349415) (lf 132505178595529) (lf 25233883224)) (node (node (lf 7748434236364146507923) (lf 933942) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 15101272265) (lf 3211559)) (node (node (lf 102815008776339) (lf 1876082) (lf 102815008776339) (lf 102815008776339)) (lf 680003) (lf 6510338139) (lf 3342675)) (node (lf 1876149) (lf 129207314800843) (lf 1941613) (lf 3441023)))) (node (node (node (node (lf 1006706695) (lf 131951059927056) (lf 1006706695) (lf 1006706695)) (lf 11879653543) (lf 15906513101) (lf 139104127393965)) (node (node (lf 87420906365063) (lf 13825064995) (lf 87420906365063) (lf 87420906365063)) (lf 26941189365777) (lf 14698586323) (lf 3195139)) (node (node (lf 10256524826167014998022) (lf 1876035) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1414162721943142426) (lf 121510733439131) (lf 3408183)) (node (lf 1302559) (lf 56630151012359) (lf 63229100089443) (lf 3457383))) (node (node (node (lf 11208417415) (lf 15369175064) (lf 11208417415) (lf 11208417415)) (lf 90068884532266470469812234) (lf 114912858267791) (lf 132507057660081)) (node (node (lf 1187857) (lf 1335410) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 16443416787) (lf 3211535)) (node (node (lf 10268893321) (lf 15369617486) (lf 10268893321) (lf 10268893321)) (lf 33539064504349) (lf 68725718605853) (lf 3473729)) (node (lf 15100797073) (lf 7047028745) (lf 1612345848116297798) (lf 3375473))) (node (node (node (lf 2885902347) (lf 10469810204) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 62128917192781) (lf 7852679221)) (node (node (lf 3422740499) (lf 138550143057966) (lf 3422740499) (lf 3422740499)) (lf 102266662445218) (lf 118761350283414) (lf 3408159)) (node (node (lf 50031738740763) (lf 15033221216) (lf 50031738740763) (lf 50031738740763)) (lf 851282596235411612) (lf 121510733389981) (lf 3195211)) (node (lf 1400995) (lf 58829979623499) (lf 59930565173323) (lf 3506553))) (node (node (node (lf 25839664226315) (lf 10604027934) (lf 25839664226315) (lf 25839664226315)) (lf 1360113478899417126) (lf 132505178595473) (lf 68727329366077)) (node (node (lf 46732801187861) (lf 113262180548666) (lf 46732801187861) (lf 46732801187861)) (lf 16443154581) (lf 123709622395033) (lf 3244331)) (node (node (lf 120409073901723) (lf 16107044966) (lf 120409073901723) (lf 120409073901723)) (lf 1728707) (lf 6376087583) (lf 3391835)) (node (lf 56628003282983) (lf 8634058124478226456770) (lf 68726792478797) (lf 83572547584016))))) (node (node (node (node (node (lf 1138823) (lf 95667175669776) (lf 1138823) (lf 1138823)) (lf 56628540137479) (lf 5436448843) (lf 110016382146554406048989228)) (node (node (lf 43433863553039) (lf 10604134430) (lf 43433863553039) (lf 43433863553039)) (lf 97318524510351) (lf 132506252353681) (lf 1711436585662906428)) (node (node (lf 99516339658901) (lf 12483084346) (lf 99516339658901) (lf 99516339658901)) (lf 170427993604118) (lf 52233044189211) (lf 3408175)) (node (node (lf 8043618171440365453450) (lf 138554169589866) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1679555) (lf 53332690051153) (lf 3318163))) (node (node (node (lf 4764852231) (lf 10200834072) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 44535523139599) (lf 1974385)) (node (node (lf 113811198713999) (lf 15033720928) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688721) (lf 1744981) (lf 3293443)) (node (node (lf 10671562903) (lf 15704342595) (lf 10671562903) (lf 10671562903)) (lf 846779546229620890) (lf 120960977551514) (lf 3359035)) (node (lf 1288081172555055118) (lf 13490512007) (lf 827491) (lf 3359083))) (node (node (node (lf 40133852274697) (lf 138548666662936) (lf 40133852274697) (lf 40133852274697)) (lf 129205167055019) (lf 114363102445710) (lf 1085497268139327664)) (node (node (lf 10035389090457605750796) (lf 11677491246) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 32439284441139) (lf 14832803989) (lf 3277077)) (node (node (lf 32437673631771) (lf 138552290541646) (lf 32437673631771) (lf 32437673631771)) (lf 4094074909) (lf 68725987057693) (lf 3195205)) (node (lf 86871888822416) (lf 13490512009) (lf 7584161895) (lf 3359091))) (node (node (node (lf 11476787339) (lf 10469916700) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 62127843385361) (lf 112434676543674628493180980)) (node (node (lf 10403094675) (lf 14630469686) (lf 10403094675) (lf 10403094675)) (lf 4094074901) (lf 6510288969) (lf 3178789)) (node (node (lf 102815008792731) (lf 835685) (lf 102815008792731) (lf 102815008792731)) (lf 2621500) (lf 123709890863261) (lf 3490127)) (node (lf 1417379) (lf 58829979607051) (lf 1630362445917274154) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 113259361976336) (lf 1204363) (lf 1204363)) (lf 95668787273890) (lf 6241787981) (lf 132507057873101)) (node (node (lf 25840603750407) (lf 442403) (lf 25840603750407) (lf 25840603750407)) (lf 96768768688294) (lf 8855446076609772716176) (lf 139104597409980)) (node (node (lf 17044108140563) (lf 138550948364346) (lf 17044108140563) (lf 17044108140563)) (lf 1531963) (lf 50033349713947) (lf 3211569)) (node (lf 10478164998020038606860) (lf 1876169) (lf 1585320401457315920) (lf 3514795))) (node (node (node (lf 9597689991) (lf 102264782405656) (lf 9597689991) (lf 9597689991)) (lf 58827831877675) (lf 12322848423588720623686) (lf 62129454063665)) (node (node (lf 96217938911367) (lf 835619) (lf 96217938911367) (lf 96217938911367)) (lf 7583703081) (lf 6241853525) (lf 3449251)) (node (node (lf 711652314142883974) (lf 933955) (lf 711652314142883974) (lf 711652314142883974)) (lf 846779546229620890) (lf 53332555817045) (lf 3506491)) (node (lf 10671546511) (lf 5436416071) (lf 1876195) (lf 3506539))) (node (node (node (lf 756688309946753158) (lf 95667980976156) (lf 756688309946753158) (lf 756688309946753158)) (lf 8633859947400709554314) (lf 62127843434573) (lf 1666395641519816786)) (node (node (lf 14026940559) (lf 123156980039726) (lf 14026940559) (lf 14026940559)) (lf 32439284424723) (lf 1777875) (lf 3490073)) (node (node (lf 32437539397643) (lf 14630568026) (lf 32437539397643) (lf 32437539397643)) (lf 8389107741) (lf 123709890978005) (lf 3342661)) (node (lf 123155772539024) (lf 15638143177) (lf 7584161865) (lf 3342709))) (node (node (node (lf 13624500363) (lf 95668115193886) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 132505178595533) (lf 7852597337)) (node (node (lf 12013756563) (lf 835638) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 12691792317210304249880) (lf 3309861)) (node (node (lf 102814874558603) (lf 16107044965) (lf 102814874558603) (lf 102814874558603)) (lf 1597507) (lf 8265136760400524181660) (lf 3162451)) (node (lf 1876137) (lf 120410416455883) (lf 129758144512170) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 15369109520) (lf 1597587) (lf 1597587)) (lf 3288670217) (lf 14832738507) (lf 130307900154029)) (node (node (lf 81605370723237347941498886) (lf 1597475) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96218677297294) (lf 63228026183699) (lf 3129438)) (node (node (lf 30238247673863) (lf 14631329882) (lf 30238247673863) (lf 30238247673863)) (lf 1414163272303001642) (lf 12765561280206010400794) (lf 3326259)) (node (lf 14832345237) (lf 1026937276964864194) (lf 15101272273) (lf 3359079))) (node (node (node (lf 10134610055) (lf 119856968712216) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 12322848423038629232654) (lf 1657386792259289136)) (node (node (lf 6420178585566483398790) (lf 16107044899) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318524493969) (lf 7852433429) (lf 3383707)) (node (node (lf 1261056275853262868) (lf 119860592590926) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 4094124077) (lf 68725718605909) (lf 3375425)) (node (lf 15100797085) (lf 7047094345) (lf 57731273482311) (lf 3309933))) (node (node (node (lf 1812062219) (lf 113260167282716) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 62128917192783) (lf 2007157)) (node (node (lf 1812111379) (lf 128654538260526) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 14161600663) (lf 3391773)) (node (node (lf 50029859659795) (lf 138553095848026) (lf 50029859659795) (lf 50029859659795)) (lf 139100906021037) (lf 139103053766869) (lf 3342663)) (node (lf 417827) (lf 1663051) (lf 131957033566376) (lf 3424633))) (node (node (node (lf 918828892453707914) (lf 113260301500446) (lf 918828892453707914) (lf 918828892453707914)) (lf 26941189349391) (lf 114912858284177) (lf 25233784920)) (node (node (lf 15944596496403) (lf 16912449590) (lf 15944596496403) (lf 15944596496403)) (lf 12685090997) (lf 15101272217) (lf 3309863)) (node (node (lf 120407194820755) (lf 16912449637) (lf 120407194820755) (lf 120407194820755)) (lf 811075) (lf 6510338127) (lf 3277145)) (node (lf 1026919682631073954) (lf 120410416439435) (lf 68727060930667) (lf 3473791)))) (node (node (node (node (lf 2617319431) (lf 9664610320) (lf 2617319431) (lf 2617319431)) (lf 15637749927) (lf 15906611405) (lf 9298240007368016167116)) (node (node (lf 96216999387271) (lf 13825761358) (lf 96216999387271) (lf 96216999387271)) (lf 3288719401) (lf 14295916691) (lf 3219847)) (node (node (lf 10256632912558071889926) (lf 1597541) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 103916399648939) (lf 121510733373595) (lf 3424567)) (node (lf 17044242358287) (lf 12027628456416746422278) (lf 106993846205060452603936802) (lf 3539303))) (node (node (node (lf 13355901063) (lf 10201382936) (lf 13355901063) (lf 13355901063)) (lf 102816082665643) (lf 113813078204559) (lf 132506990739664)) (node (node (lf 26939175854093) (lf 16912449571) (lf 26939175854093) (lf 26939175854093)) (lf 132503030800529) (lf 14295916693) (lf 3244303)) (node (node (lf 7969822186296669536392) (lf 13825261646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860085) (lf 68725987057749) (lf 3506497)) (node (lf 10537345169) (lf 99135754527527676485877768) (lf 1612345848116297766) (lf 3441009))) (node (node (node (lf 5033385995) (lf 15369207836) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 53331750395921) (lf 68727329415221)) (node (node (lf 5570224147) (lf 12482723894) (lf 5570224147) (lf 5570224147)) (lf 98968060313746) (lf 1777753) (lf 3440927)) (node (node (lf 50031738707987) (lf 128657893703776) (lf 50031738707987) (lf 50031738707987)) (lf 1135011022429913244) (lf 139103053766813) (lf 3244363)) (node (lf 1466531) (lf 58829040082955) (lf 59930565173291) (lf 3539321))) (node (node (node (lf 17043571204103) (lf 15369224222) (lf 17043571204103) (lf 17043571204103)) (lf 1360113478899417102) (lf 132506252353741) (lf 68727329235005)) (node (node (lf 10182981059645284720658) (lf 119859250413626) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 9002857885867424759956) (lf 1008925627771322520) (lf 3260715)) (node (node (lf 120409073868947) (lf 933990) (lf 120409073868947) (lf 120409073868947)) (lf 1859779) (lf 6375989279) (lf 3490139)) (node (lf 56628540153895) (lf 8043708269824413548682) (lf 68726792478765) (lf 85771570872336))))) (node (node (node (node (node (lf 1204359) (lf 9664118800) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 6241755211) (lf 110016824868412175078228012)) (node (node (lf 25840603750411) (lf 138549069316126) (lf 25840603750411) (lf 25840603750411)) (lf 97318524477583) (lf 8265082710607389065360) (lf 1711436585126035516)) (node (node (lf 954862087250813074) (lf 128655343566906) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146124410372118) (lf 51133398278219) (lf 3440943)) (node (node (lf 1286173) (lf 16107061360) (lf 1286173) (lf 1286173)) (lf 1745091) (lf 53332555800657) (lf 3375457))) (node (node (node (lf 2617434119) (lf 10939990040) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 44535523106831) (lf 62129722695761)) (node (node (lf 96217938911371) (lf 1876003) (lf 96217938911371) (lf 96217938911371)) (lf 3288702993) (lf 5973385299) (lf 3326211)) (node (node (lf 10268893319) (lf 15705071722) (lf 10268893319) (lf 10268893319)) (lf 103366643826858) (lf 990912328639266970) (lf 3391803)) (node (lf 1288081172555022350) (lf 13893165191) (lf 860261) (lf 3391851))) (node (node (node (lf 9740205152083657170950) (lf 86871887822876) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129204361715851) (lf 113813011087502) (lf 64329148555315)) (node (node (lf 10035389090457605734408) (lf 13087653934) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 63225610018867) (lf 16443416725) (lf 3211543)) (node (node (lf 50029859676187) (lf 123159932829786) (lf 50029859676187) (lf 50029859676187)) (lf 8389107765) (lf 68725718556701) (lf 3227973)) (node (lf 1008893188419813520) (lf 14564335817) (lf 62129454243913) (lf 3391859))) (node (node (node (lf 13624270987) (lf 138548935098396) (lf 13624270987) (lf 13624270987)) (lf 12684992683) (lf 62128917192721) (lf 139104664330421)) (node (node (lf 12013707411) (lf 15033172022) (lf 12013707411) (lf 12013707411)) (lf 7852236853) (lf 53332287234073) (lf 3195173)) (node (node (lf 120407194837147) (lf 1876070) (lf 120407194837147) (lf 120407194837147)) (lf 21475328048) (lf 139103322218653) (lf 3539279)) (node (lf 1482915) (lf 99739700883462732043010058) (lf 1630361895557480490) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 119856431841296) (lf 1335435) (lf 1335435)) (lf 92370185240710) (lf 7315529805) (lf 132507057873069)) (node (node (lf 43432789794823) (lf 1335350) (lf 43432789794823) (lf 43432789794823)) (lf 792729753094504590) (lf 1728595) (lf 139104597278908)) (node (node (lf 30238247673875) (lf 13825065027) (lf 30238247673875) (lf 30238247673875)) (lf 33539064487979) (lf 12765570287955625001034) (lf 3162419)) (node (lf 10478164998020038557708) (lf 1745101) (lf 1585320401323098192) (lf 3539297))) (node (node (node (lf 10134560903) (lf 10201096216) (lf 10134560903) (lf 10134560903)) (lf 32438747488267) (lf 12322785372643846045710) (lf 1657386792527921232)) (node (node (lf 113810124955783) (lf 1335398) (lf 113810124955783) (lf 113810124955783)) (lf 7583703057) (lf 7852466261) (lf 3482023)) (node (node (lf 1253401) (lf 1597554) (lf 1253401) (lf 1253401)) (lf 102816283967642) (lf 53332555817037) (lf 3522875)) (node (lf 87421510402190) (lf 5973286983) (lf 1908965) (lf 3539307))) (node (node (node (lf 900812294115631238) (lf 10469425180) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913990596238000266) (lf 53331750412361) (lf 1666395641519816754)) (node (node (lf 14027202705) (lf 11677769774) (lf 14027202705) (lf 14027202705)) (lf 63225878470707) (lf 1777863) (lf 3522841)) (node (node (lf 50029725442059) (lf 128657491050586) (lf 50029725442059) (lf 50029725442059)) (lf 95509714816837451367415836) (lf 123709890977997) (lf 3162439)) (node (lf 1335331) (lf 14564270217) (lf 7584161833) (lf 3252619))) (node (node (node (lf 15944059559947) (lf 10603642910) (lf 15944059559947) (lf 15944059559947)) (lf 15906349229) (lf 114912858316945) (lf 206715971502168)) (node (node (lf 14161240211) (lf 15704342582) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 15101272277) (lf 3326245)) (node (node (lf 120407060603019) (lf 16108003440) (lf 120407060603019) (lf 120407060603019)) (lf 581699) (lf 9298154428528259072156) (lf 3277139)) (node (lf 1482925) (lf 129206509478091) (lf 129758144315562) (lf 3383707)))) (node (node (node (node (lf 873787397950750854) (lf 9664512016) (lf 873787397950750854) (lf 873787397950750854)) (lf 7046832169) (lf 15906480331) (lf 139104396091597)) (node (node (lf 96216999387275) (lf 1335363) (lf 96216999387275) (lf 96216999387275)) (lf 1450033) (lf 12470404363979179180050) (lf 3162371)) (node (node (lf 30238650327059) (lf 15033172035) (lf 30238650327059) (lf 30238650327059)) (lf 1414163272303001626) (lf 12765570287405265141786) (lf 3391797)) (node (lf 14832607389) (lf 1630279) (lf 123709823844560) (lf 3408231))) (node (node (node (lf 11208351879) (lf 123155503644696) (lf 11208351879) (lf 11208351879)) (lf 90067113590792198824411146) (lf 114912858300615) (lf 13577312604388730732592)) (node (node (lf 7600770206283894702214) (lf 16107462768) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030849705) (lf 14564368595) (lf 3326217)) (node (node (lf 1261056275853262856) (lf 123159127523406) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 4094124061) (lf 51133398294557) (lf 3408193)) (node (lf 10671562897) (lf 5436416009) (lf 57731273482279) (lf 3342701))) (node (node (node (lf 2885804043) (lf 119857237147676) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 53331750412305) (lf 8389566579)) (node (node (lf 3422724115) (lf 131953073193006) (lf 3422724115) (lf 3422724115)) (lf 92487031319405306755432466) (lf 1728663) (lf 3490077)) (node (node (lf 32437673615371) (lf 15033213024) (lf 32437673615371) (lf 32437673615371)) (lf 139100906021021) (lf 121510733455517) (lf 3424585)) (node (lf 811043) (lf 50033081294923) (lf 128108407095464) (lf 3449251))) (node (node (node (lf 1171471) (lf 119857371365406) (lf 1171471) (lf 1171471)) (lf 26941189316623) (lf 132506252353743) (lf 2072701)) (node (node (lf 46732801122323) (lf 12482797626) (lf 46732801122323) (lf 46732801122323)) (lf 16443187381) (lf 14564270233) (lf 3326247)) (node (node (lf 102815008776331) (lf 16913309820) (lf 102815008776331) (lf 102815008776331)) (lf 1630403) (lf 6510338079) (lf 3342681)) (node (lf 1368103) (lf 129206509461643) (lf 62129722712141) (lf 3506559)))) (node (node (node (node (lf 4764803079) (lf 138548129792016) (lf 4764803079) (lf 4764803079)) (lf 11879653513) (lf 1695823) (lf 8855504637150434525356)) (node (node (lf 113809185431687) (lf 14630469667) (lf 113809185431687) (lf 113809185431687)) (lf 26941189333009) (lf 120410819158163) (lf 3227907)) (node (node (lf 87421443301523) (lf 1876163) (lf 87421443301523) (lf 87421443301523)) (lf 103916399648923) (lf 120410684874907) (lf 3473719)) (node (lf 52228882915351) (lf 12027736542807803314182) (lf 106994141370980030466244642) (lf 3178857))) (node (node (node (lf 13356032135) (lf 128653061865496) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 114363102478534) (lf 132506990739632)) (node (node (lf 10035244958226898321416) (lf 16912769148) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 797232803100295312) (lf 14832836821) (lf 3375377)) (node (node (lf 1269787) (lf 128656685744206) (lf 1269787) (lf 1269787)) (lf 33539064438813) (lf 53332555767837) (lf 3522881)) (node (lf 15100780697) (lf 14027399367) (lf 1612345848116068390) (lf 3457393))) (node (node (node (lf 5033517067) (lf 10469818396) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 62127843418129) (lf 8389566549)) (node (node (lf 3422773267) (lf 548918) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 6510288981) (lf 3473695)) (node (node (lf 85232590957988797898440714) (lf 131956428636256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1135011022429847708) (lf 139103322218709) (lf 3359055)) (node (lf 1859747) (lf 58829979639883) (lf 58830516477995) (lf 3187075))) (node (node (node (lf 43431850270727) (lf 10604036126) (lf 43431850270727) (lf 43431850270727)) (lf 1360113478899384334) (lf 123709085556881) (lf 68726792364093)) (node (node (lf 10182981059645553156114) (lf 123157785346106) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 30239992635415) (lf 1794139) (lf 3309867)) (node (node (lf 120409073868939) (lf 16912449638) (lf 120409073868939) (lf 120409073868939)) (lf 630857) (lf 12913153249393756454942) (lf 3539291)) (node (lf 30239724199943) (lf 8634004080183119200394) (lf 59930564993069) (lf 86871082516496))))) (node (node (node (node (node (lf 1335431) (lf 102264245534736) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 7315497035) (lf 110016824881924623227781164)) (node (node (lf 43432789794827) (lf 11677319203) (lf 43432789794827) (lf 43432789794827)) (lf 96218744414351) (lf 8855378520966094717072) (lf 139104127525053)) (node (node (lf 954862087519248530) (lf 131953878499386) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416614552) (lf 51133398212635) (lf 3457327)) (node (node (lf 10478020865789331144716) (lf 138554572243056) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1679561) (lf 1585320401457348696) (lf 3440993))) (node (node (node (lf 4764917767) (lf 95667712540696) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 52232104534087) (lf 62129722695729)) (node (node (lf 113810124955787) (lf 1335397) (lf 113810124955787) (lf 113810124955787)) (lf 7583703085) (lf 6241820755) (lf 3350935)) (node (node (lf 10671546515) (lf 16107044931) (lf 10671546515) (lf 10671546515)) (lf 103366643826842) (lf 120410617757850) (lf 3440955)) (node (lf 10671579287) (lf 927851487757353094) (lf 893029) (lf 3441003))) (node (node (node (lf 110510650499207) (lf 10469269532) (lf 110510650499207) (lf 110510650499207)) (lf 129205167022219) (lf 1712209) (lf 64329148424243)) (node (node (lf 9731956873) (lf 113261375242286) (lf 9731956873) (lf 9731956873)) (lf 32439150206995) (lf 9003002018649834406036) (lf 3277079)) (node (node (lf 32437539397651) (lf 14630559834) (lf 32437539397651) (lf 32437539397651)) (lf 4094009373) (lf 68725718491165) (lf 3260741)) (node (lf 123155906789528) (lf 15638077641) (lf 7047274569) (lf 3424627))) (node (node (node (lf 11476885643) (lf 10603487262) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 101553901283135817486237712) (lf 138554908639412)) (node (node (lf 10403111059) (lf 827446) (lf 10403111059) (lf 10403111059)) (lf 7852171285) (lf 6510288921) (lf 3227941)) (node (node (lf 102814874558611) (lf 15704342629) (lf 102814874558611) (lf 102814874558611)) (lf 2621488) (lf 139103053717661) (lf 3211601)) (node (lf 1417385) (lf 99740291179273090748661770) (lf 130307900137643) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 123154966773776) (lf 1597579) (lf 1597579)) (lf 1384489) (lf 7315628109) (lf 139104127639757)) (node (node (lf 43433863536647) (lf 12482723875) (lf 43433863536647) (lf 43433863536647)) (lf 96768768688270) (lf 63228026200147) (lf 139104060407996)) (node (node (lf 17044108140551) (lf 13826023502) (lf 17044108140551) (lf 17044108140551)) (lf 33539064487963) (lf 12765570287955625000986) (lf 3277107)) (node (lf 12684861595) (lf 1876173) (lf 15101305049) (lf 3162467))) (node (node (node (lf 11208302727) (lf 13087473688) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 12322848423588720623630) (lf 1657386792527921200)) (node (node (lf 113811198697607) (lf 15704342563) (lf 113811198697607) (lf 113811198697607)) (lf 91882494582086001678942224) (lf 7852499029) (lf 3514795)) (node (node (lf 13745439023113) (lf 16912449603) (lf 13745439023113) (lf 13745439023113)) (lf 1548349) (lf 68725987057755) (lf 3277117)) (node (lf 10671595673) (lf 7047028807) (lf 1941733) (lf 3178861))) (node (node (node (lf 900812294652559497) (lf 102265050841116) (lf 900812294652559497) (lf 900812294652559497)) (lf 8633913991695749628042) (lf 62127843434569) (lf 1666395641519685682)) (node (node (lf 7674638247921714299016) (lf 15369355310) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610002451) (lf 14564253847) (lf 3244315)) (node (node (lf 50031738724379) (lf 131956025983066) (lf 50031738724379) (lf 50031738724379)) (lf 103916399665309) (lf 139103322218715) (lf 3211591)) (node (lf 319523) (lf 15638012041) (lf 108807456308923179341512744) (lf 3375481))) (node (node (node (lf 24740957921293) (lf 102265185058846) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 123709085573321) (lf 25233883240)) (node (node (lf 14161436819) (lf 16107044918) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 14564368537) (lf 3162407)) (node (node (lf 120409073885339) (lf 933989) (lf 120409073885339) (lf 120409073885339)) (lf 614467) (lf 9298167940976408625308) (lf 3293523)) (node (lf 1876141) (lf 129207314784459) (lf 129207784521898) (lf 3408255)))) (node (node (node (node (lf 1105927) (lf 128652524994576) (lf 1105927) (lf 1105927)) (lf 7046766601) (lf 14832771277) (lf 139104396091565)) (node (node (lf 113809185431691) (lf 1597603) (lf 113809185431691) (lf 113809185431691)) (lf 3288719405) (lf 12470512450370236071954) (lf 3187075)) (node (node (lf 30238650327047) (lf 15033983072) (lf 30238650327047) (lf 30238650327047)) (lf 1414163272302936090) (lf 121510733439179) (lf 3359031)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 1859683) (lf 3424615))) (node (node (node (lf 13355835527) (lf 10201374744) (lf 13355835527) (lf 13355835527)) (lf 90068884478223274941366282) (lf 114912858300559) (lf 132507057856689)) (node (node (lf 7600842263877932630150) (lf 933923) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030849681) (lf 14832804051) (lf 3178765)) (node (node (lf 10268893333) (lf 13825253454) (lf 10268893333) (lf 10268893333)) (lf 8389107771) (lf 51133398229021) (lf 3440961)) (node (lf 15100797081) (lf 7047159881) (lf 56631493189671) (lf 3285391))) (node (node (node (lf 5033287691) (lf 123155772080156) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 62127843434513) (lf 7852679253)) (node (node (lf 1812127763) (lf 11677876270) (lf 1812127763) (lf 1812127763)) (lf 102816485367955) (lf 1630359) (lf 3359007)) (node (node (lf 50029859659787) (lf 15369764960) (lf 50029859659787) (lf 50029859659787)) (lf 139100905906333) (lf 139103053766861) (lf 3162443)) (node (lf 1368227) (lf 58829174317131) (lf 1925227) (lf 3473785))) (node (node (node (lf 17043571204107) (lf 123155906297886) (lf 17043571204107) (lf 17043571204107)) (lf 25841409253391) (lf 123709085573265) (lf 68727329366109)) (node (node (lf 29139004497941) (lf 13087752250) (lf 29139004497941) (lf 29139004497941)) (lf 16443220149) (lf 123709622493337) (lf 3162411)) (node (node (lf 120407194820747) (lf 15704342630) (lf 120407194820747) (lf 120407194820747)) (lf 1663171) (lf 6376087631) (lf 3359067)) (node (lf 30239724216359) (lf 129207314768011) (lf 62129722712109) (lf 3539327)))) (node (node (node (node (lf 1543626759) (lf 85772107743256) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 44535523139655) (lf 9298226494919463764140)) (node (node (lf 96217938927759) (lf 14631067738) (lf 96217938927759) (lf 96217938927759)) (lf 3288719377) (lf 14698569875) (lf 3260675)) (node (node (lf 10268893331) (lf 835651) (lf 10268893331) (lf 10268893331)) (lf 103916399583387) (lf 120960977617098) (lf 3506487)) (node (lf 1288046537603203086) (lf 13893181639) (lf 125359560868002) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 131951596797976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 936862535504150670) (lf 132506990543024)) (node (node (lf 10035389073414974177288) (lf 11677384750) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1080961228892078224) (lf 16443449557) (lf 3457297)) (node (node (lf 17044376608787) (lf 131955220676686) (lf 17044376608787) (lf 17044376608787)) (lf 68723570860077) (lf 68725987057741) (lf 3547567)) (node (lf 15100780689) (lf 14564270279) (lf 1612345298024710182) (lf 3482023))) (node (node (node (lf 11476770955) (lf 128653330300956) (lf 11476770955) (lf 11476770955)) (lf 7315234829) (lf 62128917192777) (lf 8389566517)) (node (node (lf 5570256915) (lf 1597494) (lf 5570256915) (lf 5570256915)) (lf 4094074931) (lf 53332287332377) (lf 3490079)) (node (node (lf 87421711769747) (lf 15033319520) (lf 87421711769747) (lf 87421711769747)) (lf 1135011022027194524) (lf 123709890928797) (lf 3408207)) (node (lf 10773348927599370633250) (lf 50033081278475) (lf 1630362445917470794) (lf 3219847))) (node (node (node (lf 25840603766799) (lf 128653464518686) (lf 25840603766799) (lf 25840603766799)) (lf 1360112928808026126) (lf 132506252353737) (lf 1711436585663037532)) (node (node (lf 86321931657363) (lf 12483076154) (lf 86321931657363) (lf 86321931657363)) (lf 170427993702438) (lf 52233044189267) (lf 3391789)) (node (node (lf 6862900449933387776138) (lf 131957099724906) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 11953940565911115726914) (lf 1843297) (lf 3244381)) (node (lf 56628540203047) (lf 8634058123378647646346) (lf 68727060930637) (lf 9663963152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262e40782a31195 0x200a4c6c5a70c09 0x16e24c7c2ad0542 0x16ea4c8c36d06e6) (w 0xe4a4c9c1cf03aa 0xef42204995878a 0xe542dc4997888a 0x266e4c786329333)) (q (w 0x1b5a3c9c7ed0f25 0x684399899d8fda 0x26863ea8704933f 0x20ea4d1c5c312b1) (w 0x1fb439949a589ce 0x2574273883e934f 0x26ae0ac81a09353 0x11024d6c0e7064d))) (q (q (w 0x1ac439e49af88da 0x25624d9c3671363 0x1f543e949a5934a 0x1eea4dbc737136b) (w 0xd9a4dcc7d30faa 0x56447e49bb855a 0x13ee1e284fa937b 0x1c024dfc4f50725)) (q (w 0x1f543c349c18fda 0x27162c589c38fa6 0x19b24e3c2ad0c65 0x1fd434949c98b86) (w 0x273636f86af1397 0x1fac34949cf834a 0x274e3e789d18d66 0x1faa4eac7ed0f9d)))) (q (q (q (w 0x1fae34987850fda 0x1e4c3e749d78b16 0x27662e189c90b72 0x20524edc7ed0e45) (w 0x1baa4eec97908ca 0xdfc0ef87490f06 0x274e4e9867093bf 0x16fc4f0c6ad0f31)) (q (w 0x27963e7866e93c7 0xd9c4f3c9a70e01 0x27ae150827f13d3 0x147a4eac9d50e2d) (w 0x90c19249ed87e2 0xddc1bd85e893df 0x27ce208899493e3 0xe4a4fac7ed0f71))) (q (q (w 0x19c2236c46d08e6 0xf2401f49f79386 0x1ac437049f9886e 0x1d143e687b08dc3) (w 0xa4a302c37f0c0a 0x7fc13c49fb8486 0x27fe113832893fb 0xd9a500c9c10f71)) (q (w 0x28164658a038542 0x281e4a7853110c1 0x282638387bf0db9 0x2182505c9e904f1) (w 0xe542214a0d866a 0xd8c19a8854941f 0x21ac121886e9423 0x285605882909427))))) (q (q (q (q (w 0x266a50bc1590345 0x15d443a499b8b86 0x15e443b4a198ae2 0xd9a50cca19128a) (w 0x1f743864a1b8e66 0x28761e085d48e1b 0x18ba50fc33706c1 0xe4a510c6731372)) (q (w 0x288e1de83a708d6 0x289614780650bd9 0x692513ca090345 0x99c3454a298222) (w 0x276c3994a2b84ca 0x28be1b18313145b 0x182431d4a31866e 0x214c1f8885e9467))) (q (q (w 0x1c1c13e4a3590aa 0x18242f44a378d5a 0x22fc05888e09473 0x28f635987e09477) (w 0x1cec3c4c78b0f11 0x28fe3df87608e77 0x1c6a3b1c78b0ec5 0x1f9439a4a418d56)) (q (w 0x29161b28a438fc6 0x291e0b4816d0029 0x1e14524c7ed0eed 0x2936357872a9497) (w 0x1dea527c7e50e49 0x291c47d4a4d949a 0x52528c8f71122 0x5ac529c913113e)))) (q (q (q (w 0x2946528816f02ce 0x295645e89310029 0x295e45189170029 0x296647b88910029) (w 0x296e2a6846f0725 0x1a4a52ec49f0029 0x15741c947f18fe2 0xfac2914a5f8ac2)) (q (w 0x13bc4df4a618aae 0x1cee39d836489df 0x26fe46480b11265 0x298e52980a71265) (w 0x1ce2532c6ad0e0d 0x29c49a4a37946e 0x2c44654a6794ae 0x29742934a69926a))) (q (q (w 0x29ae26b844494bb 0x5fa536c4690725 0x52537c00f0026 0x29c61c988a99152) (w 0x29ce0b981770029 0x29d61bb83790a3d 0x29de4ab85711291 0x29e64b0857112a5)) (q (w 0xc0a53dc7ed0e2d 0x29f6472867113aa 0x1cca53fc9b70ce1 0x2a0e1818a8194f6) (w 0x1b7c18186af0e3d 0x16bc2d88688950b 0x2a264fa86d6950f 0x67a545ca410db5)))))) (q (q (q (q (q (w 0x1ac43e04a85950a 0x1cf639e8a8d8c66 0xd94547c9d10e65 0x237c44680149523) (w 0x2a563df87f29527 0x9f4383c6930e0e 0x2a663588708952f 0x1f8a54dc5570725)) (q (w 0x1abc36f4a9d8fca 0x1acc39183148d5f 0x2c40d64a9f8e66 0x2a8e058828e9543) (w 0x1ba416a86a10e1d 0x2a9e3a0837e954b 0x2aa62d785b10d15 0x1a9e0ef86a70dd9))) (q (q (w 0x1622376c3f30a45 0x5e40d64aab8fd6 0x29c05288c6955b 0x5d40b88a52955f) (w 0x90c1454ab182f2 0x5d40b880149567 0x23945418368956b 0x27de4fb858c956f)) (q (w 0x148255cc2c1064d 0x1fb43ae4abb8a9e 0x1de255fc785157b 0x2a2c0cf4ac18fca) (w 0x2b161cf84429587 0x9f44d0c9a10e35 0x10f403280b2958f 0x15ec4354ac98886)))) (q (q (q (w 0xfcc28f4acb918e 0xcdc19a8864959b 0x2b461a58a90959f 0x2b4e481833510b9) (w 0x2b5643183351211 0x2b5e425834b11b1 0x2b6642f834b1305 0x5256dc5c30b79)) (q (w 0x5256ec889118a 0x21f256fc90f1136 0x21fa570c9590aea 0x2b964418ae38b32) (w 0x257c573c59912b5 0x1632574cae50aea 0x21dc42288850a86 0x21ec2ba895695d7))) (q (q (w 0x228c2ba886895db 0x215c0a2894495df 0x2bce120828e95e3 0x288c3204af58152) (w 0x18f41e385d49447 0x1e2c3fa4af78c7e 0xf2c32046df8dbe 0x1ab43de47f5878a)) (q (w 0x258429c894495f3 0x9b42f64afb90ae 0x10643104afd84ca 0xe342454aff8b5e) (w 0x268c3164b018712 0x2c163f687a29607 0x26e43394b078f9e 0x268c585c62d1613))))) (q (q (q (q (w 0x8bc18b4b0d8be6 0xc1a588c341161f 0xd9a183c30903d2 0x28dc1b34309853e) (w 0x2c4e0ff8a37853e 0x2c561e9848d0a4d 0xe5458bc48d09b1 0xca407582da9633)) (q (w 0x28043174b1b864a 0x2c7e3ea87c6963b 0xb3418a864d0e4e 0x99c30f4b218682) (w 0x190431e828b0832 0x7d40ff895d1196 0x19bc17f85c11346 0x1acc35487cf0e32))) (q (q (w 0x255c32687c30f8a 0x19544ad89590b32 0x10441ff4b2392c2 0x1362592c443088a) (w 0x27d43d14b2789b6 0x2cae583866e9653 0x2cb62f989a30bc2 0x1ccc3f6c7ed0f85)) (q (w 0x2cc61d28442965f 0x269e1b189a70f45 0x149c599c41307f9 0x26fc0588b358a42) (w 0x13442224b3784de 0x15cc50c88730a4e 0xe9401f4b398aea 0xdd41bc84d89677)))) (q (q (q (w 0x7fc51b880c967b 0x15c449989bf0142 0x238c59fc0750ae6 0x2d0e05680149683) (w 0xd8a5a2c19506bd 0x2d263418b479486 0x2d362a18b4b8696 0x13bc26c4b4f90a6)) (q (w 0x47c29383eb0876 0x2c4c3fe4b51893e 0x2bc04e8b5390d6 0x170c3164b5580ea) (w 0x22043dc8b578be6 0xe4c3e184710d66 0x111c24684990c96 0xe94092844309b2))) (q (q (w 0x21c427788830caa 0x15cc5aa887296b3 0x290c3414b558aea 0x21bc0b7832c9487) (w 0x193411382c1059a 0x1acc3d187c30bca 0x208427386710f9e 0x11141e983eb16b2)) (q (w 0x21b42b98873074a 0x2d6e2ba88830caa 0x177c5aecb050fc1 0x11c444085f30cfe) (w 0x15541c9839f0886 0x5424f85210a52 0x2ce41e983f307d6 0x2bb450c8b5b148e))))))) (q (q (q (q (q (q (w 0x21c42b9887315de 0x15d4441865515c2 0xb34196886e96b7 0x179432682270582) (w 0x1f3c35987a30f86 0x2d4441084e70ce2 0x21cc1e983f3002a 0x220c43688710ae6)) (q (w 0x2d5c4404b5f8aea 0x105c223839308e2 0x13445644b5790e2 0x2a435987b916ae) (w 0x192c00a87c3012e 0x148c246849f0932 0x21cc5238b5f0a4e 0x220c32a88710ae6))) (q (q (w 0x1fb43dc4b5f8aea 0x12645ab864b16c3 0x149c291843d091a 0x22025abc8830caa) (w 0xa5415185f10c7e 0x1c043d1827d0bbe 0x2d9624c839296c7 0x136c2e084d907a2)) (q (w 0x1acc3e786710cde 0xf4c1f5843716c6 0x1c625b1c07510e2 0xbfc5b3c7c50fca) (w 0x2dae166864d16d3 0x2d8c5ab816f10de 0xcc43587fd03fe 0xe94057809d0056)))) (q (q (q (w 0x2bb450c8b5b16be 0x21b42b9887315de 0x15d4441865515c2 0x1a0c51e87c296af) (w 0x28f616683410c9a 0x27da5adc3a50889 0x110c410844709ce 0x15cc43983a516b2)) (q (w 0x150c2ba88830caa 0x149c0b2856e93ef 0xde41c1838514ea 0x150c51e438586ee) (w 0x2d7e25e84d896b3 0x14841f5843b0ade 0x49c0b9849f0a4e 0x2db63e7867296c7))) (q (q (w 0x2cca5b7cb290bc5 0xcb4293852100c6 0xb3424688f902f2 0x243c326864b0582) (w 0x4a409380149667 0x149c0d683f316e3 0x2dd62d7861e96e7 0x2c2e2f985c31615)) (q (w 0x2dde17582f3064d 0x19fc5bcca9d0fa1 0x13545b94b7b8cde 0xa444654b73835a) (w 0xd8a5bec1f503fe 0x2a7c1b14b7f8e66 0xcdc5c0c2cd153f 0x26864d082fe9707))))) (q (q (q (q (w 0x2e16166822f04fe 0xcb45c3c2650495 0x2b455a8b89864e 0x18c5c34b8b814e) (w 0x25125c3c327065a 0x5e45c6c9350aee 0x228c5c389171716 0x2e463ee8694971f)) (q (w 0x2e4e0ef80010dc6 0x203a5cac2290462 0x295c04e8b979626 0x28642bd817b126a) (w 0x2e1c0308b8f10ee 0x228c4af8b8511fa 0x2e3e160826f00ea 0x137c5ccc6570ce1))) (q (q (w 0x8c42f283db06fe 0x1a6436380010232 0x1a5c34d86a10e82 0xe6c3a6874f0ea2) (w 0x16941b683af004e 0x1e5c18185bb0b7e 0x1aac3e787a50e36 0x1c0c38286b30d52)) (q (w 0x16642ba85730e02 0x21bc05088068233 0x26440643db91f2 0x5234dc1791562) (w 0x21cc3fe817b013a 0x1a6c50c8aef10e2 0x15c41ed832d00c2 0x89c51b85750ae6)))) (q (q (q (w 0x2e14167811904fe 0x46616081d300ea 0x25040508a371035 0x15cc2ba81191106) (w 0x241208cc075171e 0xb3449e887f1716 0x22c44c085730aea 0x9bc08c895b124a)) (q (w 0x139c33841198582 0xa54591895e8d37 0x1c6c355870504fa 0x1a8603a811905fe) (w 0xd8a363c4370c81 0x2c8e1948751865e 0x2cca5c5c0ad1562 0x250449986550b32))) (q (q (w 0x1acc3998b8b1286 0x1c6435487c50e2e 0x1a842b98571044e 0x1c6c355870504fe) (w 0x2cce03a811905fe 0x24f40508a37102d 0xf6a5c5c57300ea 0x2e2c1178b33146e)) (q (w 0x1c6c355870504fe 0x15cc03a811905fe 0x1932599c6a10aea 0x221457288830caa) (w 0x1f1435085751666 0x46417f87190d52 0x19545a688448233 0x221443f888316ae)))))) (q (q (q (q (q (w 0xcbc19346a18aea 0x13643f080e90d06 0x29f438b84db0d66 0x14a421d81110606) (w 0x2d442908527106a 0x257c32a891702f6 0x2cce24f857b126a 0x23f25c5c7e50f89)) (q (w 0x2a452b8b3316d6 0x15ec32a8935015e 0x2584465887712be 0x28645768ae90d42) (w 0x127c59a4b338232 0x2ac4a28a5702e6 0x232c20e8577014a 0x2cda5b5c91714d2))) (q (q (w 0x2ac56f8173093e 0x2cde55789bf118e 0xb0433889d505fd 0x64c41380f109ce) (w 0x127c5b18b510a42 0x5432a8173024e 0x235c467888911b2 0xe1459b80b1015a)) (q (w 0x15c42b989bf155e 0x46608c8b3316d6 0x19c432687ed0f9d 0x209c07884e70582) (w 0x2d8c5a885210326 0x19540b98127093e 0x222446c80150b32 0x2b446988d7119e)))) (q (q (q (w 0x2abc1c28b370162 0x2dac2b88573137e 0x19345b3830093ab 0x187c31f895c9667) (w 0x89c1418265165a 0xb3447e8327065a 0x10dc0888b330582 0x2d44293883507d6)) (q (w 0x19544ad891715da 0x295c24f895f12c2 0x15ec49a80a9015e 0x2ba435088cb10ee) (w 0x4640ff89d51432 0x215c59088fc965b 0x2cb409e8a4702f6 0x24d405780a914ae))) (q (q (w 0x21dc4af857b0caa 0x1a8448b89611196 0x275450c8aef15d2 0x256408cc11903fe) (w 0xd9c4d28a7e8d43 0x540b9829f16a2 0x28405688d1102a 0x252c4b280a70162)) (q (w 0x24ec456892115c2 0x46435085730ae2 0x1a8432a897c8d43 0x193208cc11912f6) (w 0x1ccc16086b30f86 0x14840c9836701e2 0x49c24f8b63053e 0x1664402801502e6))))) (q (q (q (q (w 0x29c05080ad0caa 0x23b451d88eb11e2 0x23cc47188e110da 0x15c408c88df111a) (w 0xd9a0c9c5750ae6 0x8bc13f46a1852a 0x27563998308934b 0x46608c819311c9)) (q (w 0x64e3268b670609 0x21c44108b510029 0x2c40548aed15de 0x21cc4878b369643) (w 0x2cde32a8884965b 0x279e13d89e706c9 0x1a5634b86950001 0x178a527ca4f0f29))) (q (q (w 0x110a5b1c6b30f46 0x3cc34a4b8f8076 0x1e40ef81870dc6 0x9fc14c829d0176) (w 0x1954327407984f2 0xa663598b7e8177 0x89c14ec3170e46 0x2e7614c87169737)) (q (w 0x98c1264b9f8606 0x2e8e3f287029743 0x2d325d2c2931195 0x2e841484ba78caa) (w 0x7641494ba98526 0x2ea65d48bab83ae 0xa72516ca2d062d 0x2e9c4274bad866e)))) (q (q (q (w 0x17925d7cbad1212 0x166419a8bb1934e 0x25f44c488651216 0x25725d7cbaf1306) (w 0x2ebc4b0895b161a 0x9345d0826715ee 0x3340e54b0d844e 0x2ea41048b0d051e)) (q (w 0x136426d84fb0722 0x110c1e9851d088e 0x59400a83a5088a 0x4f40bb817902e6) (w 0x4645d58b73034e 0x75c10544fb870a 0x166432a8b58961b 0x22b445c88491122))) (q (q (w 0x295c00a88b1111a 0xf240274b5994aa 0x2352027cb0d1676 0x241a1e4c8d11616) (w 0xf2411789031616 0x26045d3885e8793 0x2eb2585cbaf0792 0x2c2c4ad88fd0792)) (q (w 0x23641178bae8793 0xf244b089831216 0x111c23c84d909b6 0x110c0e583d30a3a) (w 0x2d6409483a5088a 0x5dc0bc817302ca 0x13ec1c28119027a 0x224416681928793)))))))) (q (q (q (q (q (q (q (w 0xcb40ff85990caa 0x223445688b91112 0x7640ed88bd1162 0xf240d68b730212) (w 0x64e1c2811909f6 0x216c4b88ba712e9 0x147426c84ef12ae 0x2d641d2844507d6)) (q (w 0x5dc0bc817302ca 0x4640c98123035a 0x15cc5a74193870a 0x15cc4a043c98caa) (w 0x15cc47044fb92be 0x15cc4b048bd91ca 0x5e42904b0b9286 0x123429488fd169f))) (q (q (w 0x19343258683059a 0x1acc35487c30fc6 0xd2c1b187330e6a 0x256c4ac88570b32) (w 0x13ec32a88bd0792 0x16641668b3296b3 0x256c4ac88fd1743 0x24ec5d088f8974f)) (q (w 0xca45d38573127a 0x6542ac83fd00d6 0x42426a85210a4e 0x22f45ac8165035a) (w 0x149a5acc4fb0caa 0x2d645854ba180d6 0x64e08c83850326 0x2e342b885731265)))) (q (q (q (w 0xb04035832c96b3 0x49c599844514a6 0x6b408484d70252 0x2e364a888e302c6) (w 0x1aac09e87270629 0x193408487c7035a 0x23ec16683371666 0x19545a68855171a)) (q (w 0x238c4a589510b32 0xc525c6c571129a 0x1c9c19b86830a06 0x1f1c35986ab0fc2) (w 0x140e166864d0f86 0xcb409382ed05b5 0x58c11381ad0652 0x228c2808afb0bca))) (q (q (w 0x166432a850311fa 0x257c4a2895912b6 0x29e45ac8b8d11ca 0x2cca280c1190326) (w 0x257c47281ad0212 0x110c23583fe974f 0x2ad40ba83a5088a 0x19fc2f9895d174e)) (q (w 0x1aac3f087a70a02 0x19343e187c70d66 0x140c47e88a3122e 0x25644ad85990caa) (w 0x2e34472895f128a 0x4640c98a7916b2 0x5d41d28b248a03 0x1ac52b4b25956a))))) (q (q (q (q (w 0x135c0948127088a 0xb0459281ad065a 0x195428188fd0a02 0x25644af89450b32) (w 0x245c451895b11ca 0x64c53c8b59171a 0x2d742f241938232 0xcbc11386830a03)) (q (w 0x27fa281c327065a 0x1e9c34185e5065e 0x1f1c35986ab0fc2 0x140c160864d0f86) (w 0x1484293852907a6 0x177c2f9895c8a07 0x1aac1c987a708e2 0x110c3e383d307d6))) (q (q (w 0x134424c864b088a 0x257c32a8917091a 0x2c9626d867093ff 0x67c149807f1195) (w 0x2e925aec1090072 0x67c53e807f03ea 0x136c27788350222 0x239448b8b5d09b2)) (q (w 0x29f62bd8935074a 0x232c5aec1ff0605 0x136408480390526 0x1aac3e7871b164a) (w 0x29f436b86db0d66 0x17cc4ae8479101e 0x23942f285df044e 0xf4c221895f0caa)))) (q (q (q (w 0x15ec49a83a5088a 0xc0c3508b7c8daf 0x1c6459284d90212 0x1acc35487330f9e) (w 0xfac36b87a30f4a 0x5f452b83a5088a 0x2394281813d02f6 0x24d44ff895f0caa)) (q (w 0xe426c46d78af6 0x291c0b68ba9074a 0xd0411788571196 0x245c09e83150632) (w 0x257c47e82cd12b6 0xcdc34146db91ca 0x111253ec5210a52 0x2c9436d4b7d87d6))) (q (q (w 0x1f3c3f0872714fa 0x1f0c3e386b30d56 0x1b5c47e82cd0c9a 0x19542bd893513fe) (w 0x256c472895f10ee 0x2bb450c811912c2 0x64c5708ae915de 0x150c3c3858c8daf)) (q (w 0x2d5c3e988450d56 0x133422184470ce2 0x19542b9887309b6 0x1a0a36dc5751106) (w 0xc94422832f0a86 0xb34437850302de 0x21aa3c3c5750582 0x27fe0fa81ff0526)))))) (q (q (q (q (q (w 0x16fc084839509b1 0x27fc38c8795060a 0x1e1c32687c50d52 0x15d4441865510da) (w 0x5ec1a0886e8f0f 0x291c00a8683108a 0x147c1d280670a52 0x17941e984451672)) (q (w 0x1e9c3f38787044e 0x21cc5708aef1432 0x220c32a88710ae6 0x27da36dc6db0aea) (w 0x21141d2844507d6 0x5ec0b7817d002a 0x1934166886f0a06 0x286436d86ab0f8e))) (q (q (w 0x21cc5708aef15da 0x1954438886d0ae6 0x2202281c5751106 0x1e9c23885df0be6) (w 0xf4c1f586ab0726 0x192c22284430f8e 0x140c24684d10932 0x21fc43888830caa)) (q (w 0x15cc2ba8873110a 0x2bb45708ae90dae 0x46608c81931432 0x5bc52380af0491) (w 0x16042918aeb0327 0x1f8433f85290b06 0x220c44286550f0a 0x18c2f482670be2)))) (q (q (q (w 0x21cc50c83f10bde 0x15d4438859f0ae6 0x140e08c8aed15de 0xe4a0c9c0630325) (w 0x10f4310858188e2 0x148c26884990836 0x39c00a45838a4e 0xb3418c46d78066)) (q (w 0x1e1e0ff827e8db7 0x1c0439186db1426 0x21b403a85030d66 0x4f4113888315c2) (w 0x17a42f782670b06 0x4641f88aef0b3e 0x15d42b9887310e2 0x1cb2281ca1915da))) (q (q (w 0x1fa436d86b18d62 0x5ec33f886f0e5b 0xe9428f80150a52 0x140c033844509a2) (w 0x99c1138583027a 0x17a42f786550be2 0xfc42cf886d1106 0x2bbc439888510e2)) (q (w 0x15cc08c8a1915da 0x195434145038aea 0x214c2a183410f2b 0x545ad89f79616) (w 0x15cc1c2817302ca 0xd0442a49ff8a06 0x17c4529868102be 0x11142f483a50caa))))) (q (q (q (q (w 0x29e45ac89130b3e 0x15c408c89ff14ee 0xd0434149ff8a06 0x2c9426c4a7d8a86) (w 0x57c5298129074a 0x193c2468a7d10aa 0x15c453c8b590caa 0x1f843e782cd0a06)) (q (w 0x1aac3e387230d66 0x5944fb4aeb8e4e 0x19c4ff8aeb07e2 0x76428185730232) (w 0x27de39186b30fc2 0xc024ffcb7310a5 0x140c4fb81ad0212 0x1c943548719059a))) (q (q (w 0x26fc3c3894a93ef 0x2eb45854aeb80ea 0xfc40568a5c9673 0x76408c8b3914bb) (w 0x27dc575838500c6 0x89c39286a90e06 0x2ce628185710ae6 0x5405580ad118d)) (q (w 0x18c0ec8b3902e6 0x1c0c4fb8aeb070a 0x15cc11387250d52 0x17a259cc5030ae2) (w 0x24ec133859f07e2 0x9fc0ff824912ca 0x2bac1c28b3904de 0x140c2b985710232)))) (q (q (q (w 0x1c0c185822703b2 0x18c03a87250d52 0x1a6c4184b3993ee 0x195453e8853035e) (w 0x4f41c28a5d1616 0x27dc0318b3915d6 0x1aa43e787e10e06 0x46439187250d66)) (q (w 0x76428185730ae2 0xcdc58549f7844e 0x76408c806314ba 0x5259cc503070a) (w 0x49c5abc4d51742 0xe1459c81ad0252 0x29e259cc1d90a06 0xc4c09e8b39066e))) (q (q (w 0x89c16689f70db6 0x2dc0d883c893ef 0x297458588f90486 0x140058127035a) (w 0x7644fb85730232 0xf2259cc503070a 0xf2634d8831035e 0x9fc38086b30f9e)) (q (w 0x2ac32a88c703fe 0x297400a8b0b1276 0x4640d6807500c6 0xe140ec82270ae6) (w 0x2d5a5c6cb390a06 0x76459c8b8d0252 0x2d6a59cc503070a 0x23e400a83f1015a))))))) (q (q (q (q (q (q (w 0x2ce40bc806702e6 0x140c2b98119070a 0x215259cc1d913ee 0x15c432a8163169a) (w 0x2d5e59f81ac969b 0x2e362b8894b0246 0xc0c5d2c1090359 0x1acc380871715d6)) (q (w 0x2e34419869b0f9e 0x90c46481ff169a 0x29e44a588fb0caa 0x15c408c89f71672) (w 0x27de11385030ae6 0x92400a80b116b5 0x160c0bc806702e6 0x167c1f885e904ce))) (q (q (w 0x76447488e115d7 0x4644fb88e3070a 0x27de28185730ae2 0xe144a0897115d5) (w 0x76428185730232 0x15c44fb895113ee 0xfc42cf85ee93ef 0x2bae4a089711172)) (q (w 0x2baa59cc1ff0b7d 0x15c408c8951070a 0x2bae4fb85030ae6 0x2e9e0ee85ab0b3d) (w 0x1f8c35487d10791 0x127c29085290cfe 0x15cc32a85eb0be2 0x2e9c2f783f11616)))) (q (q (q (w 0x4644fb8503070a 0xa7c13e43c995d6 0x2ebe3f086b30e02 0xcbc194833711f1) (w 0x231c0ff8baf0d02 0x5404c80ab1016 0x17ac2f880750792 0x24ec44d88bd07ee)) (q (w 0xfc458585730caa 0x140c1c28ba70bde 0x6b4575811913ee 0x15cc1f8889b16e2) (w 0x27dc5d385ef07ee 0xf2628183850232 0x2ebe18a89db0fc1 0x214c166834114fa))) (q (q (w 0x4f40bc816511f2 0x22f458586550792 0xe145d385ef07e2 0x27dc28185730232) (w 0xcdc18a438595d6 0x4f43f086b30e46 0x15c45a688fb059a 0x29f619b86808793)) (q (w 0x19545a688fb0792 0xfd45b88b570ae2 0x252c2f585ef0be2 0x244c44f88e30b3e) (w 0xe1453b8a7916b2 0x15c428189f715d6 0x1ab438e43858232 0xb3419688fc8793))))) (q (q (q (q (w 0x2e5c53445038582 0x27de0d680750142 0x23945ac841d1432 0x1112534c38512b2) (w 0x49c5b88a6707ea 0x228c48b84d70252 0x1a42f74a79883a 0x2ebc3414aeb80ce)) (q (w 0x57c57d88570682 0x2ad447e82cd14ae 0x28644b088a3122e 0x58c47e4b0b827a) (w 0x144c3278afb059a 0x1f4459284d9091a 0x1acc35487770f86 0x4f44a287e10fc6))) (q (q (w 0x2e9c5758b0b074a 0x286453c8a69122e 0x23944af89610caa 0x4645ac83d3070a) (w 0x89c2f885ea8eef 0x23f419b8bad0d02 0x11143bb813d02c6 0x2e9c5758b0b074a)) (q (w 0x286453c8a69122e 0x257c4b086550232 0x2d365ac838511ca 0x2bec42b834b0d05) (w 0xe942228777169a 0x245c5d38aeb1616 0x46450c8a7914d2 0x23944af89610caa)))) (q (q (q (w 0x2c2c0568b59070a 0x195453c8a6915d6 0x2d644728ba712be 0x258448b81191432) (w 0x16d417f4777870a 0x1f1c32689590cde 0x1aa435587cf0e32 0x1c8c39287270d66)) (q (w 0x257c1c282cd062a 0xfc42224a69870a 0x2d3632a895e9617 0x215c1a088e514d2) (w 0x25840bc816511fa 0x29a609e8777070a 0x14a447e872d0cfd 0x134452b851f02f6))) (q (q (w 0x25845a6813d074a 0x89c575895f11ca 0xfc42f485f10bde 0x1ddc43b857b126a) (w 0x29a41c28917174e 0x2d7c28f472d8232 0x2bfc23883930932 0x111421e86d70832)) (q (w 0x17bc2f482670e5a 0x2e9c49a8aeb07e2 0x46453488770af6 0xe144ab88a3122e) (w 0x99c2c146d78eee 0x2e9c1f885ef0bd2 0x203c58988ca8b07 0x127c52b80990156)))))) (q (q (q (q (q (w 0x23944ac80750a4e 0x160c49a857b10ee 0x245c4ab87770dae 0x1902396c3850232) (w 0x10b4534c4470d42 0x268c26c895d072a 0x1f443378b250b82 0x1acc354875d0e6a)) (q (w 0x145c33f87e10fc6 0x25845a680750a52 0x15ec43b88a316e2 0x255c36b8583126a) (w 0x1cb41e98385122e 0x2392592c7770232 0x193a281c95f0a06 0x7fc28182ff16ce))) (q (q (w 0x127c52b80ab1196 0x179c5928521091a 0x25644b08b4d0be2 0x15ec43b88e512be) (w 0x1ddc36b8583126a 0xe1408c891712ae 0xa0c31e4b258e5a 0x17044d188cb12ba)) (q (w 0x1f3c382866f04fe 0x1c5c38d86b30d56 0x1c025afc22700ea 0x232c197827f0532) (w 0xb3447e8243064e 0x1d45af82ff0582 0x23944af8961169a 0x2c942f582270dae)))) (q (q (q (w 0xe1448b8ba70232 0x18fc1e384848533 0x16dc3264b5f8c7a 0x1acc3ae87c3085a) (w 0x115c4d1866f0f9e 0x23f41668b5f12ba 0x27c1218283101e 0x17ac14c81ff1196)) (q (w 0x1cb41e983ef164a 0x23944b08b4d00ea 0x21dc5d3895f12b2 0x1b5c2c189350af6) (w 0x46448b89570eee 0x1942f74299870a 0x2e9c14c85b780c6 0xa661c289170232))) (q (q (w 0x24d2396c4d50359 0x46443b85830af6 0x1ddc1c28957122e 0x135429345838dae) (w 0x160c0d687770f87 0x2dc2592c6d70532 0x160c0d68b2507ee 0x228c3bb86d70532)) (q (w 0x46608c8385122e 0x7fc31a8a0104f9 0x202c46382a308ca 0x1d42b980990156) (w 0xd9c54082fe8533 0x231c0ff83858542 0x1ab439c89ba8b07 0x1b5e31686358f7a))))) (q (q (q (q (w 0x160c04f880b08ca 0x1a1c19488f9059a 0xa6456f849f0a42 0x17c4304893f0b86) (w 0xa662b9893b0bd6 0x1acc39183350625 0x11944e385838f72 0x2d7c166893f0b86)) (q (w 0x90c141880b11f2 0x1dde1138573013e 0x24fc35985c316d9 0x20c431f870109ce) (w 0x6d406480cb04fe 0x1ddc46380b703fe 0x127c290855b10a6 0x13ec45e811915be))) (q (q (w 0x89c03a85731276 0x28062e186728eef 0x2ac4058b13118d 0xa642f387770132) (w 0x24ec5b881ad00ea 0x2e9c08c85731136 0x22f41f783f706ee 0x17aa14cc3f109f6)) (q (w 0x115c58147778c12 0x2c0e2f8860912ba 0x115c359875d0859 0x1824581895d0f72) (w 0x18cc4fa875c964b 0x115c4d182ad085a 0xef4592863b12ba 0x13d426c83950782)))) (q (q (q (w 0x154c2ad83930396 0x2ac52b849f0a42 0x4644078b131196 0x24d44ab83ef07a6) (w 0x2dc40d6807512b2 0x22f41bb83f71146 0x1ce2216c29907e2 0x27ac4ae44f58d5a)) (q (w 0x1d762f5863f044e 0x257417f82a1158d 0x1d742f386090a06 0x32406588cb03fe) (w 0x6b403a842d013e 0xa64451895916e2 0x4641fb83f1117a 0x27da14cc377174e))) (q (q (w 0x1074472895914f2 0x253a216c29916b2 0x2dc45ab475d8c82 0x15c4471889f1296) (w 0xa645ac83f5085a 0x15d4439429986ee 0x15ec43b442d8ae6 0xfc4216c42d126a)) (q (w 0x194c34449eb9432 0x7d41138292958f 0x1c5c39182ff0632 0x2a7e19a8a9e964b) (w 0x23f442b8b4d859a 0x4f40bc816516af 0xa645afc95f11ca 0x13042b54b6793d6))))))))) (q (q (q (q (q (q (q (q (w 0xab44ae4baf8d1e 0x6c4347880f0c12 0xd8c42b832f0322 0x4f408c8a9f06ce) (w 0x2ece39989eb0532 0x232c5dac243051d 0x2ede1b38295053e 0x2cee10c821d1675)) (q (w 0x1ccc0d48bb7101d 0x28125dbc9eb0532 0x11e4066895d176a 0x2ad41d28443176e) (w 0x2d9c5ac88a306ee 0x1ccc4f582990352 0x23f41668bb2940b 0x28164af88e5140a))) (q (q (w 0x2c9417f81ff1195 0x232a5d9c717059a 0x2ede0fa81ff13f6 0x2cec308835103e5) (w 0x90c5da85eb064a 0x13d627a87bc9773 0xa843188bbb86ce 0x17ac2f8860912ba)) (q (w 0x2ebc3454bbd8232 0x2ef42f3831f175f 0xbfc1608bb91196 0xe942218447176e) (w 0x2ecc47e8ab502c6 0x6a450286b30e2e 0x255c09e8ba70232 0x2dc44af895911ca)))) (q (q (q (w 0xddc14c80691146 0x2d9c5ac83ed13d6 0x226c1f8889e940b 0x194c197868c96cf) (w 0x1f3c392869b062a 0x1c5c38c86b30d52 0x23e45a68852976f 0x13ec0bc8165177b)) (q (w 0x15cc09e8b59117a 0x2efe4f58299140a 0xb3459286b31435 0xa4c14a824311f6) (w 0x7d40ff88c90522 0x2c243194b258ae2 0x11942e0875c9613 0x1f3c2c68673088e))) (q (q (w 0x2edc35985290f0a 0x15c416682ff0e2e 0x89c3bb475d89ce 0x9e406689f90916) (w 0x2cec46484430416 0x23ec5588bb9074a 0x1c5c17f82c1059a 0xd9c39986b30e02)) (q (w 0x29dc1f68ba7052a 0x4f40d4894b164a 0xddc5b888e312a2 0xa64034857316ce) (w 0x28142b8811913d6 0x1a22105cbbf07e2 0x12e45808b3b8c12 0x13bc26c84a1096e))))) (q (q (q (q (w 0x58c1d281cb0886 0x2ee60d48ab102e2 0x2a7c41981af10a9 0x2ee447d82cd0eba) (w 0x2c9453b83ed101a 0x254409e81a91296 0x2d9c1bb8b7111c6 0x27ac14c80690ae6)) (q (w 0xfc450285710232 0x2c223aec20b177e 0x11e44a785c30542 0xe944648443088e) (w 0x2d3447d8ab1176a 0x6c4419885509ce 0x252c105875d036a 0x2efc1f888e312a2))) (q (q (w 0x6a45028571027a 0x2972105c9eb0532 0x20d214ccb73014e 0x21b23aec8210aea) (w 0x19424f5c8e50aea 0xdec2cf4a05859a 0x2d3447d459f83ba 0x6c409e8ab110aa)) (q (w 0xe7c26b848b035a 0x2cfc2228441074a 0x15c447189511296 0x183c3048b591432) (w 0x82c53b859f0bd2 0x57c5ab4a5d8232 0x11141d28a57156a 0x286409e81a900ce)))) (q (q (q (w 0x167c2f781d916b2 0x239448b820b14ee 0x10744fb8a5d12be 0x23945ac8a1914f2) (w 0x122a4fbca5d12b2 0x29762228441073e 0xa645d381d90bdd 0x9ea14cc52706f2)) (q (w 0x19ac32549e993d2 0x82c0d4829894f3 0x154c54d4b0993ee 0x29c2592c51f1537) (w 0x5dc0b985530aae 0x134414c83a50a3e 0x11142208375077a 0x27dc10581191612))) (q (q (w 0xe8c53985268533 0x160c3164a7389a2 0x202c2e182cd08ca 0x24ec429893f11f2) (w 0x27d45d94583926a 0x256440788fd1606 0xa0406785830ae6 0x13641e283cd007e)) (q (w 0x69c0398249002a 0x4f40bb817902e6 0xa6427d88bd0a4e 0x18442f882270ab6) (w 0x16bc1c98a730c12 0x4642ab85530bd2 0x27dc5d385ef03b2 0x146439640738416)))))) (q (q (q (q (q (w 0x245c2b9890e819f 0x27dc06780728b07 0x2d5a039c2990b06 0xa6427d88bd0ae6) (w 0x148c0b28179027a 0x2ef44fb820b00e6 0x148c09e817902ca 0x82c45e84fb00e6)) (q (w 0xb6a039c29913ee 0xf4419385d303d2 0x2ac01584890492 0x1a1c00a83930132) (w 0x1344265849f0932 0x16bc30886090c1e 0x149c29181d900c6 0x2e9c0d485ef0bd2))) (q (q (w 0x46414c858300e6 0x9ea039c9f70416 0xa66465898b163a 0x127c29381930391) (w 0x27dc14c80af002a 0x18442f8822715de 0x17bc0318075085a 0x18244ae89a3122e)) (q (w 0x82c576859f0bd2 0x149a0c9c0730232 0x12260bd8299893e 0x28c04e8249002a) (w 0x27dc48b81930e5b 0x4642f4861115de 0x167c2f78063085a 0x64e105807315da)))) (q (q (q (w 0x2c82396c0630e59 0x284c05786db027a 0x19cc273878710d6 0x1aac38087230fa6) (w 0x18b43dc87bb0d66 0x170c39687fd08ca 0x21c443688831102 0x27dc03a81930aea)) (q (w 0x17bc1138ae115de 0x17a430486110be2 0x4641058aed0b3e 0xe4a0c9c073085a) (w 0x13441cf851f0aa6 0x10b40c9844506ea 0x2bb42cf85e90c1e 0x27dc105811900e6))) (q (q (w 0x15d45aa886c80e7 0x295c2ba88708327 0x1362105caef002a 0xe7c21e8723878a) (w 0x19a4515472d8726 0x12fc33447d383da 0x13640f68a2b1317 0x127c0bd80e7049a)) (q (w 0x15d45d8887e93eb 0x27de0398ae115d2 0xcbc4fb8bb112b5 0x27de0398ae115d2) (w 0x232c08881ff156d 0x71a509c8e510ee 0x4c5a881190ab6 0x5ec290842d15da))))) (q (q (q (q (w 0x2ade50c820b093e 0x2c0e1b18a810601 0x291e2ad8a470a41 0x2b0e0888ac30601) (w 0x4c277811f09b1 0x2c760a18ac29613 0x2c72590c5c107a1 0x21dc47e8857059a)) (q (w 0x71258ec8e512be 0x2bbc523842d0146 0x2e1259fc1191432 0x2cfc4354b5583fe) (w 0x21b4441886f16aa 0x1d7458e857510fe 0xfac21d8ab71612 0x2b842168aed00e6))) (q (q (w 0x4c24f8a4700ea 0x46450c8aef0416 0x154c2ab872c956f 0x2adc293851f01ce) (w 0x4641058013093e 0x1cb62168aed1432 0x10f42a985571329 0x2d544354ab78a3e)) (q (w 0x21fc436888310de 0xca258ecb1d0aea 0xb6c0f682ed0496 0x146c2ad8b1d1712) (w 0x2bbc50c80730232 0xbc43464b1d95c2 0x2c6e1928b1b167f 0x284a0c9c19310ed)))) (q (q (q (w 0x15d4465880f053e 0x2bc04e832f0326 0x99c1254a13885a 0x284c5abc68f1636) (w 0x2c745708aef00e6 0x2adc1f584ef0eba 0x4645768009074a 0x1cb4002842d015e)) (q (w 0x284e50c84cb00ea 0x257c47e82cd1585 0x284c0c9857511ca 0x1d7458e8521027a) (w 0x132c55b83eb09de 0x2b845768a190232 0xe94004800500ea 0x64e216872d015e))) (q (q (w 0x19443c38ba30f89 0x21ac3aec2cd045e 0x21fc436888310de 0x23f43ae88ca9427) (w 0x15d44ad88e512be 0x19423aecae91426 0x7ca509c1ff16d2 0xc94107835106a6)) (q (w 0x2b1a55bc227172a 0x2b1e3258ac38be2 0x1aa43d287c50bc2 0x146455b87870e06) (w 0xb0416282cf170e 0x23944af88cb1426 0x228448a895512b6 0x2bb450c81190aea))))))) (q (q (q (q (q (q (w 0x1d7400b8ae915de 0xe940c984d9091a 0x10b439680af0066 0x64e0398ae100ea) (w 0x21b248ac7d30495 0x274057819316a6 0x1d4570842d0e5a 0x1cb61a882da8327)) (q (w 0x1d74509cb870652 0x2a40328527091a 0x64c005806100c6 0x2864039811900ea) (w 0x64e570842d15de 0x2e2448a872d1635 0x11141f9851d0a2e 0x1d76268849f0932))) (q (q (w 0xe4c1cf87230885 0xb6c1bb855301d2 0x298419685270a42 0x1a24238861c8e47) (w 0x1ff255bc6690726 0x7fc5cb8575146e 0x232c2ba886a9637 0x2c6e58d8ae0963b)) (q (w 0x15d443f89a70bbd 0x21dc03f880e934f 0x187423c8b1b134e 0x2b8457486890be2) (w 0x286422283eb07a6 0x10b40c983a50886 0x27ac08c807315da 0xd8614a8360934f)))) (q (q (q (w 0x1e642dd85c1044a 0x1c7435986ad0e66 0xb418183070e2e 0x136408481250072) (w 0x146c55b89a7097e 0xe94222844307d6 0x1c8c0bd820b0012 0xd441a981f30496)) (q (w 0x27ac0ff8ae9065e 0x64c3ae8ae1163a 0x28645768aef085a 0x1a32016c11900e6) (w 0x269e29487238ca6 0x154c58dc17b0a41 0xe7c1d283930416 0x464220844307d6))) (q (q (w 0x64c2168aed1432 0x1364092820a96a7 0xfac21a84ef1612 0x2d9e2168aed1432) (w 0x11140bd83a50415 0x64c2168a190a4e 0xca42a9891496d3 0x146c5ab4b858a42)) (q (w 0x1d740168b69170a 0x2bb4577842d0326 0xb608c80731432 0xb40be83f30a4d) (w 0x286403981190eba 0x64c2168aef15da 0xe7c54d8acc805b 0x3c1f9844509a2))))) (q (q (q (q (w 0xdd41cf8a9a8ebb 0x21fa5abc4450a3e 0x7125b4c95b0aea 0xe7c2218b6708e6) (w 0x1d742a9855b0726 0x64c5ab83eb06ee 0x10b450c811915da 0x2d9e3df87a8838b)) (q (w 0x1b6c2f28b858e52 0x257c47e8b97845e 0x220c5cb886e9747 0x148409e8ba30aea) (w 0x4645ab83d3038a 0x2ba42168aed1432 0x2da44f5819315c2 0xb60168b1d00e6))) (q (q (w 0x2c340f381e9156d 0xfac28b839313f2 0x126422284430416 0xde426a84d1093e) (w 0x64c3ae8073005a 0x46450c8aed085a 0x1a3c17b8688805b 0x11c455b861d038b)) (q (w 0x9ac34449eb8726 0x7b43e98669051e 0x145c4f5c44313d6 0xfac1bb84d10932) (w 0xe4c1cf89ea93f3 0x99c135828e93d7 0x994134828e956f 0x2ba655b868f15c3)))) (q (q (q (w 0xe45d4831f0525 0x12fc26c80e70416 0x1d74039868f0d12 0x464576842d0326) (w 0x2c3650c8521005a 0xe434684bf09b1 0x27d4126820b063e 0x187431c828f0522)) (q (w 0x1d745778435161a 0xfac4f589f90a42 0x2bb421683771432 0x64c0168ae900e6) (w 0x864147420b8232 0x2ea4126820d13d7 0x82c2218b53074a 0xddc3ae8aef15d2))) (q (q (w 0x10b40c9802d13f2 0x4640398a1915da 0x86401c820c8417 0x19a24fac28f0526) (w 0xc9c3458b0d85e2 0x1f4c30e824d13ee 0x11c426c89f5044e 0xe4c1cf844313e6)) (q (w 0x27e410585530a36 0x1cc1bb83d307d6 0x10b40c9875d15de 0xb408c8a1915da) (w 0x11142688b56805b 0x2bb42168193005a 0x2d5a016c1191432 0xdd40bb81731152)))))) (q (q (q (q (q (w 0xe9426b81ad09a2 0x228c2b8889e8327 0x10b65a688548417 0x4f40168a5302be) (w 0x15c44a888fb11c6 0x227c0b0842c913f 0x15c4471895111f6 0x6b41058ab5027a)) (q (w 0x10b61ba802d09ae 0x227e5d480670525 0x16fc17f83c90f31 0x22a644f88ca8793) (w 0xf244fbc1f503fe 0x257c47e8599059a 0x10b44ad88e512b2 0xe940c9820b156a))) (q (q (w 0xe541ba80730232 0x64e01684d7035a 0x255c216ca730725 0x10b2451c3751146) (w 0x228c2b9889b1272 0x2d6428f85530aae 0xdd401681190326 0xbdc334419389a2)) (q (w 0x10b620a868f0d12 0xff449c851b071a 0x1a4039811916b2 0xe34209842c9137) (w 0x1cc08c8a7707fe 0x16fc52786da885b 0x22442cc81ff045e 0x22b445c8bab1112)))) (q (q (q (w 0x2ac400a88b1111a 0x15c42b9889b074a 0x5cc09e839500e6 0xdd40c98069085a) (w 0x228e01684d7035a 0x166401e8ba31151 0x23944ac895f14ae 0x5cc451817912b6)) (q (w 0x64c1e98069085a 0xdd426b81ad027a 0xb20c9c02d00e6 0xb3418a48a396be) (w 0x1ab446087291153 0x93431c87a9051e 0x17c4136861d0bbe 0x12fc3468689065e))) (q (q (w 0x1c09484d913e6 0xb40bc813d00e6 0x110c1f58119150e 0x147445185731136) (w 0xf4c034842d0a36 0x2eac56e49f98326 0x10b40b989f9002a 0x1e24fcc02d00d2)) (q (w 0xbfc32c80d9172a 0x1c0c38c86710606 0x1aa410786d10f9e 0x1e94403804f0d66) (w 0x18742ef84790f46 0x1a2419785f104da 0x27cc25f882b0d1a 0x5c26c84db09de))))) (q (q (q (q (w 0x23fc47a801516e2 0x2e5c448884f111e 0x1cc4fc826f03fe 0x5940b98179027a) (w 0xfac08c8a87005a 0x228c2b9889b0886 0x1a4216851b0a3a 0x234a03cc19307a6)) (q (w 0x93431c81ff051e 0x2edc136861d05fe 0x12fc41e868d0d12 0xb3426c84ef13e6) (w 0x22c4368c90516e2 0x5e409e807300f2 0xfac08c8a87005a 0x228c2b9889b0886))) (q (q (w 0x1a4216851b0a3a 0x2e5c4fc40798326 0x1cc03c89771206 0x10b40bc813d07a6) (w 0x178a03cc02d00d2 0x1ab446887a9045e 0x93431c8729051e 0x17c4136861d062a)) (q (w 0x12fc3468689065e 0x2dc416684d913e6 0x1cc2cc88ad1206 0x2a1c0168179027a) (w 0x226c22183eb0232 0x146c28e88a30ae6 0x64c1e98069085a 0x1b444bb407980f2)))) (q (q (q (w 0x4f403980791162 0x464543802d02f2 0x15cc44d844307d6 0x10b428d851d1146) (w 0xc5a03cc19300d2 0x235c11785e3170a 0x18741268639051e 0x1a2419785f104da)) (q (w 0x13644f984bf0d1a 0x260445c890916e2 0xb40bc813d00e6 0x110c1f58119150e) (w 0x147445185731136 0xf4c034842d0a36 0x1ca458746d18326 0x1ea414786ad117e))) (q (q (w 0x18742ef824d0c72 0x1a2419785f104da 0x13644f984bf0d1a 0x23ac46d8b710b32) (w 0x1b4403c88ed111a 0x15cc44d83eb0886 0x146c28e8a871146 0x4f4034842d02f2)) (q (w 0x64c01680730232 0x15c4471407987a6 0x22f44728b73085b 0x2b0a368c02d111a) (w 0x163434d85df0a52 0x1aa43c287cf0f4a 0xc0c38b87190d66 0x166427381ff088e)))))))) (q (q (q (q (q (w 0x252c41988c90886 0x4645ac894d12a2 0x1ca62b8819300e6 0x3cc10b801d1729) (w 0x19cc2f285bf05ce 0x1e6409981350d36 0x1ab436487cf0f4a 0x1c6438e86b30d52)) (q (w 0x139c0ff83030e2e 0x24ec41888c70b32 0x24f444c890d126e 0x2dcc52389ff09f6) (w 0x1cc08c85730e52 0x48c26a810907a6 0x5403589f50da2 0x1e40d68129024e))) (q (q (w 0x1cb4196401d805a 0x17c4117868b11fa 0x1aa43d285df0bca 0xc0459987190ca6) (w 0x257c28188cb0b32 0x27d400e895b12b2 0x1cc08c801500d6 0x4a4093810907a6)) (q (w 0x1e4368802d035a 0x85e3f287a4803b 0x8bc18185e50e32 0x166456e889103fe) (w 0x22b445c8bab065a 0x340ec81db1162 0x49c09486d1003a 0xf4c03c81ad0212)))) (q (q (q (w 0x6b200ec02d00e6 0x15cc56f40798f86 0x8ac0ef42e794ae 0x1b6c37186590b92) (w 0x1c9434b869b0ce6 0x1acc354874d0f9e 0xf2438b87190736 0xf3401f81f505fe)) (q (w 0x13bc1c988310752 0x136425e855709b6 0x243444c80170a3e 0x24ec2cc8939126e) (w 0xf3616684450ae6 0x1aac39383350629 0xf3424686510f8e 0x23e44298599059a))) (q (q (w 0x4642b9893d1276 0x4f427d88bd00e6 0xb9c094816502f2 0xb403c817702e6) (w 0x64c00e844516b2 0x17c4329868a85cf 0xc542ef864d065e 0x1aa439287a50f8a)) (q (w 0xbfc1e48719084e 0x23f42cc82cd13ee 0xb9c4ad8959126a 0x13ec03c813d02f2) (w 0x742228b59117a 0x64c01680730232 0xddc2228582803b 0x110a00ec193003a))))) (q (q (q (w 0x18e430e419388e2 0x1f1c3ea87a685cf 0x72a1e4c64b0bca 0x1d44f443cd8142) (w 0x24ec5a883cc884f 0x2ac419483551296 0x259448185710ae6 0x1400e811912b2)) (q (w 0x204a1e6c02d0026 0x72c5c68b51146e 0x4c00e80750142 0x2cd45ac4583805a) (w 0xca41aa80ef0b06 0x9bc03981191712 0x160e00980110016 0x2a6c48387f509b1))) (q (w 0x149c29082a30876 0x23e448083db093e 0x66408c858311f6 0xb40938013003a) (w 0x15c414a83cd03fe 0x3db8ae6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(14,15033548895),(22,15033679967),(39,4239536166933935209913535662506119),(57,15772418143),(60,986399379740115086),(93,1666400589322010674),(103,995415928333394062),(140,16913268831),(201,1085481323140268174),(226,139104060407989),(261,123159933378655),(267,3416427),(332,120410080493715),(334,32989308600346),(371,71637488915328902368731308),(387,1515672),(388,21475221521),(432,21476286524),(450,508936997818458150),(484,35063092001900240965287978),(486,8264907037779482632250),(493,37221832272940228928142855165450788911),(531,78618302996522),(534,119853277765686),(566,8412670175645416308881),(580,120410080764051),(631,1026940025743884441),(634,3023169),(637,123159127670879),(640,1715930288477519914),(641,1008899785354903603),(704,72846193301957053192437954),(705,37222177113519689728539991577725362214),(719,1868003),(731,129207784038539),(770,2515288693821595292415957181939756),(794,24764096529),(842,14351864145614343323654),(845,206715971444761),(848,2621617),(851,15089887040847405711394),(855,3514655),(856,3547451),(867,8892375592454631850127),(875,508966138500743185),(877,11585073224686030372890),(879,3137823),(880,3547423),(886,990912328437547147),(899,2482270),(902,3186995),(913,139102986403957),(925,23689920560),(926,1445717609772875824),(936,2621629),(942,9335079442422489530507),(945,3514703),(955,1139543212648317098),(963,11142297321521912561678),(964,3514721),(969,3383655),(970,1711436585595797564),(1001,1139536064278798507),(1013,2891870),(1014,3383667),(1016,3440734),(1018,132505715417264),(1103,8633913992245169840270),(1108,11585073225236054728730),(1118,123159127515190),(1162,626468390451520031307223810186),(1221,134705477001396),(1222,13429788191944845393964),(1223,95667176218673),(1224,196819561537603),(1225,196819561537571),(1226,8412692695292954902722),(1227,113813011112078),(1228,1612398074985767010),(1229,13577587343757813801040),(1230,3383583),(1231,1445707159513022486),(1232,166579703005222),(1233,123152886472800),(1234,11142315338119445266446),(1235,139100838338653),(1236,1080987066072694873),(1237,10551960998558575091734),(1238,846779546229465235),(1239,932357836364718222),(1240,3547457),(1241,3547184),(1242,3449209),(1243,3088705),(1244,3088753),(1245,21475762193),(1246,8264979067335235330075),(1247,8043496567099238236206),(1248,3383599),(1249,3088737),(1250,1697910392141578320),(1251,1657386792259289105),(1252,1693417239149863000),(1253,3506270),(1254,2351198),(1255,51679127060494),(1256,3383390),(1257,7785398360),(1258,27649237009),(1259,53332622901328),(1260,4280153588489935061062),(1261,3383611),(1262,1080943082252017745),(1263,2028448957264014187371642338213922),(1264,3481959),(1265,1914086473058533414),(1266,27649802344),(1267,270242369075757070),(1268,26391433527310),(1269,788223404620963982),(1270,1058466873409683663),(1271,1058449279075893423),(1272,15839617219),(1274,788223404151070862),(1277,1058448728514674830),(1278,11142297321521979711530),(1280,206715770167384),(1281,21475762223),(1282,13651108582383788974135),(1283,8855419025868775497821),(1284,2482463),(1285,26391433527334),(1286,1080949679992578107),(1287,114363101986887),(1288,1441271737995706427),(1289,5132029042185960474849879637770383),(1290,932341891634348191),(1291,10551960998558575091726),(1293,3375152),(1294,128108407087272),(1295,175930249535536),(1296,508966138500808752),(1297,596757225045761111140496441478),(1298,8707921645472109117579),(1299,1364642366220353550),(1300,10551960978765486694414),(1301,139104596893867),(1302,1445688469694529562),(1303,32989308665898),(1304,68723436568618),(1305,1139543212648366288),(1306,7490080713748104462364),(1308,1139543212648317130),(1309,716150961068228654),(1310,309520072913306433269021466653),(1311,3481935),(1312,3449143),(1313,1445724207648047164),(1314,25568968752),(1315,76472638710392165332394118),(1316,3383643),(1317,2892123),(1318,2842939),(1320,707150362641645626),(1321,981864992377716826),(1322,1134987379708313724),(1323,1008886590141939808),(1324,837749804301860922),(1325,564568668145934013705353814210),(1326,72543814250580058970390670),(1327,9335079445721964413122),(1328,1139531116141191322),(1329,65892323891216899329704014),(1330,3481903),(1331,67705712620638843091812430),(1332,175938035581009),(1333,113813010702478),(1334,68917073707745066117300418),(1335,878304192523108507),(1336,64080595611984007657504902),(1338,14765744323),(1340,13651108586233153658962),(1341,3383607),(1342,1711436585663037499),(1343,21542895704),(1344,2629943),(1345,176475307556886),(1346,2029313001938065997838),(1347,16980418780),(1348,3023135),(1349,2547999),(1350,1941113568783630384),(1351,2629726),(1352,6308724784),(1353,80273610948662),(1354,3465599),(1355,423364756406321166),(1356,3547439),(1357,9335079443522806939842),(1358,3416445),(1359,32438948700186),(1360,932341340804694166),(1361,932341891634380959),(1362,88558022405657761937637394),(1363,14315123807345938333762),(1364,16980418748),(1365,53332622934096),(1366,986391133402873998),(1367,716150965162065966),(1368,842260551895662682),(1369,1058448728581857446),(1370,7158178962800737738886),(1371,130303873360014),(1372,103366643630131),(1373,1139534415481421978),(1374,3383631),(1375,2892111),(1376,3416411),(1378,114363102470286),(1379,111834973357709642949214290),(1380,62871780463815627174445190),(1381,927837191353917486),(1382,990912328639307915),(1383,138548934582331),(1384,68725785362461),(1385,102265051201597),(1386,102265051299901),(1387,1135002774078464046),(1388,1135035759427665981),(1389,1612350795918393382),(1390,783706608773414958),(1391,927821796849270862),(1392,103915594293390),(1393,8633787858466026315806),(1394,1053929181136314398),(1395,8634085096041432768608),(1396,1139531663749259406),(1397,129207784136843),(1400,8265123215508995563547),(1401,842269899086741643),(1402,932347939015483531),(1403,1085497267870630056),(1404,3481969),(1405,9298167939323382202461),(1406,129206173802669),(1407,1135039063399211180),(1408,1080987070167130256),(1409,32989040230422),(1410,3383659),(1411,3088747),(1412,8412661165696778182803),(1413,1058466322848465038),(1414,134705476960435),(1416,94905289007684416478355482),(1417,463901001343180814),(1418,120406858686539),(1419,118760544583763),(1420,118757322809415),(1421,990912328639144083),(1423,3449203),(1424,7969930299079226622057),(1425,175934411194522),(1426,76472970792326687528386754),(1427,115462009700441),(1428,3023211),(1429,24361468008),(1430,70729761150078405027676190),(1431,3039553),(1432,114363101986951),(1433,4280162592937524740118),(1435,1134993975368638494),(1436,13208332681418425950255),(1437,1139544862318485724),(1438,14497112214),(1439,1139531664621740211),(1440,65892323877684107732050010),(1441,62569069231428219704565898),(1442,1135028614817284268),(1443,3121212),(1444,68727262117948),(1445,68727262117917),(1446,517946396431851546),(1447,990912328639144095),(1448,564566854240583135817444253839),(1450,34760565381055563520401422),(1451,76472970792326687863947406),(1452,123159933730911),(1453,113813010628743),(1454,1396172513025056790),(1456,3039601),(1457,1860046026913169450),(1458,8412701701942118252738),(1459,3481963),(1461,70730425304951790875959342),(1462,27649704024),(1463,1661887643308867626),(1464,873787398823272586),(1466,1135037413930401964),(1467,102816753819802),(1468,3121529),(1469,563013732344332380),(1470,986402131606552718),(1471,3375164),(1472,517946946456313882),(1473,563013179299782682),(1475,70729060331475776149078159),(1476,70729060331475776149078154),(1477,3416435),(1479,936862532081139847),(1480,3186947),(1481,2028404384168011861222355525255174),(1482,17780452848007417922643620327522975750),(1484,206715904262229),(1485,94012271190042),(1486,2547772),(1487,32989040132118),(1488,986403778591932555),(1490,87421510336535),(1491,1859778),(1492,8633913992245169733770),(1493,11745386638),(1494,68723436503066),(1495,76473265962754263198695580),(1498,1058448728581857422),(1501,3022896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577981,get4 s2577981 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577981 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6c0b98ab111f5 0xf6e002802d0ae2 0x140c1978b9d05fd 0xf6c47e8ab50652) (w 0x7403a81ff04fa 0xb40098011000a 0x2d440e543db879a 0x2ad4194835511c6)) (q (w 0x239446d80a10ae2 0x4c1ed88e9117a 0xb408c80050022 0x29c5a143db803a) (w 0x140e46f888d117a 0x284c47c857311f9 0x46400a8061014e 0x1a5e00e802d00e6))) (q (q (w 0x82c44881790659 0x298a105c02d03b6 0x10740568a670ae2 0x2b447c46d196b2) (w 0x23dc47e86970ae6 0x1a5e105801d005a 0x1b4434b81791425 0x7401680730232)) (q (w 0x2c4c47446978416 0x2840e58b511026 0x149c290841307fa 0x2c00e807500e6) (w 0x251238cc02d0026 0x1c9e00e802d1682 0x2394394c1ff05fd 0xd5438c87270ae2)))) (q (q (q (w 0x2e1c19482c101de 0x82c00e80730232 0x1c14355871b079a 0x82e137869707b6) (w 0xf4c31d85f10bbd 0x127c2938437120e 0x23ec47c85c10b86 0x15c42b985990b76)) (q (w 0x236c47e890903fe 0x1e941e6801d0416 0x1aac3cb87030d52 0x9bc34b83db0e0a) (w 0x23ec2b888fc879b 0xf341edc17302e2 0x9bc016822f0d2e 0x19044bf4727844e))) (q (q (w 0x9f423282950e5b 0x1aac3c287050b1a 0xf2c38b871b0d66 0x139c16684d905fe) (w 0x10dc21d85291536 0x149c290883d120a 0x5cc24f8b510b06 0x2845b88015102e)) (q (w 0x253449e80a7015a 0x26042b8857303fe 0x22c44b488ed12ee 0x89c393895b124a) (w 0x1d401680730232 0xb344d04583803a 0x25dc4c0878703fe 0x1cc00e807511da))))) (q (q (q (q (w 0x27742f8863a8e4f 0x1e143d2858d0bc6 0x1c0438186b30d52 0xa8c32089788b1b) (w 0xf2c2c6827b052a 0x4644b288151536 0x136c294801d00ea 0x4452385830e32)) (q (w 0x28408c83d3000a 0xff421d84d9086e 0x1cc00985210826 0x49c293801d0016) (w 0x257a2c6c49f005a 0x23944ac870196aa 0x7403a87270b1a 0x2d544a8458d8b06))) (q (q (w 0x7403a87010ae2 0x25642b8894a8e03 0x10b621688e48e33 0x1c044ad85711299) (w 0x1cc2c68719085a 0x257c2b889508b1b 0x1c0c35487250db6 0x5cc38c842d0f0e)) (q (w 0x1d4016858d027a 0x2412216c583003a 0xf6c03983cd0416 0x1a3a105c02d085a) (w 0x99c3e983cd8982 0x92c0f782651456 0x46400580110416 0xb6a105c26f00e6)))) (q (q (q (w 0x92c0bc8b8703da 0xf6e0ec8063049e 0x15cc00a80ad1279 0x149a216c95b124a) (w 0x24ea2c6c37706f2 0x1632354c9590ae6 0x7436880150352 0x2d543544701805a)) (q (w 0x10b438080ad09f6 0xf6c34b850300ea 0x1cc016801d0da2 0x7fc4d0442d84de) (w 0x13ec16686a90f0e 0x7403a802d014e 0x22b45aa88b889f7 0x1a5c27d842d1162))) (q (q (w 0x82c28186d107b6 0xb4039826f0b06 0x1daa105c01d00ea 0x10b63a083db8fba) (w 0x72a27dc37f092a 0x5cc24f8b51148e 0x22244628add119e 0x2abc05680b10142)) (q (w 0x15c42b98b2d137e 0x1cc08c820b16d6 0x7600e802d0332 0xf943a087dd0ead) (w 0x19544a1402d86fe 0x4662a58a5a80e7 0x153c105c4750b29 0x2b40588adc8a07)))))) (q (q (q (q (q (w 0x1a5e1f885268b07 0x1aa619681d91711 0x1b4646a829f1031 0x1b42380c26f0542) (w 0x17cc34246d1931e 0x1c96113832c8e33 0x18c2393c35f064d 0x1f543cb47578be6)) (q (w 0x1e5e03084408ed7 0x147a3d1c54d0725 0x12f41c947a58a9a 0x1ea605884408f4f) (w 0x14823e1c39f0879 0x5cc0d647c58826 0x1f4e0f682be8f8f 0x9e42dd85db0c5d))) (q (q (w 0x18fc10f85d48bb7 0x13c41c948898c76 0x145c26c888d89da 0x12dc1c948918826) (w 0x228e2a587a29137 0x176a45ecac70bbd 0x1ab43dc87050f32 0x1c6c38e86b30d56)) (q (w 0x7fc2e183030e2e 0x194c33745db8546 0x1ab61fb85268d57 0x29b2382cb670bc5) (w 0x28421f471b88de 0x2c4222471d88ee 0x26fe23a843c9343 0x27ce46f81ff1241)))) (q (q (q (w 0x9f42e18a8d0e11 0x111c03a89f31242 0x1c26151843d088a 0x268456e89bf1252) (w 0x4c1ba871d1012 0x5238ec009001e 0x1c72412c82f104a 0x15dc4a4471d86ee)) (q (w 0x2e443a049f39272 0x2e4a3a0c37f0002 0x52165c2c30596 0x15dc56f41e183c2) (w 0x11fc1c949f794a6 0x238c2bb88e093f3 0x20c42bb883293ff 0x286625f86889427))) (q (q (w 0xb344bd81ff11ad 0x1acc38b83010606 0x161a359c3670e66 0xfc421e47178e76) (w 0x28ae2a7868c8e77 0x236251bc07f1009 0x2a940ef4a478d1a 0x1f163e28526949f)) (q (w 0x274a36cc7e50db1 0x1fac2c34a5b8caa 0x299e56087ee94c7 0x1d02536c6930a1a) (w 0x2dfa1eac3d507be 0x1a41fe43df8696 0x692539c5210a3e 0xd8a53bc3011516))))) (q (q (q (q (w 0x29fc1b14a8b8696 0x16540df848694ff 0x187a546c38d0712 0xc44328461f8836) (w 0x133c26343118bca 0x17cc2ef44d389a6 0x1b6636c8778954b 0x13de27c84f70725)) (q (w 0xa5427cc5c10c81 0x27e23bcc3670ce6 0x51428849f988f6 0x9ac30f4aaf87ba) (w 0xc9255ac6410c76 0x682561c2f105ee 0x27143394ac78286 0x14424e2c5c309ce))) (q (q (w 0x27ac1494aed8a5e 0x1e5e034879693d7 0x2bbe2878a4b0b0d 0x1b7e34986df0345) (w 0x18b2587c60f0bd1 0x68258ec5c508be 0x2044e749cd939a 0x2cd6229862c965b)) (q (w 0x23525a0c44d0b15 0x27325a1c58b08a6 0x1fbc3494b5182b2 0x2d562a18a6296a7) (w 0x14c446c83551095 0x14bc5238b598a5e 0x2d7e2978a62948f 0x1fba523c529148d)))) (q (q (q (w 0x1f8e34987e30fca 0x1d2c1bf47ef8cfe 0x1a4c54a87988e97 0x1e6646a85c30b72) (w 0x1a4a54ac0a70359 0x2da63df87f38fe6 0x1fda3ccc79911a1 0x2dae34983190d62)) (q (w 0x26e64e489b90c59 0x170c5b8c9d116d9 0x1c825bfc8d516e7 0xc043fb87218e7e) (w 0xdc21e4b858d26 0x2da43de4b878882 0xc125c4c62d0f7b 0x114c2c44b8d8e42))) (q (q (w 0x106c20c85949723 0x2e762e185b8972f 0xd8a3a2c74506fd 0x15c45af4ba395ae) (w 0x2ec60ac831896bf 0x1e925d9c1b910d5 0x56428847a587de 0x1d263a4837e976f)) (q (w 0xdfa302c25b0c09 0x1e2c3bd442d885a 0x1d865b487608ef7 0xfea5b4ca631195) (w 0x2ee62f585e900d6 0x2aaa5dec9b706c5 0x299c2874bbf8a52 0x152c4f64a678d26))))))) (q (q (q (q (q (q (w 0x2f0e23b899a9783 0x200a5e2c0810345 0x120c2188bc78102 0x111c5e14bc9888e) (w 0x2f2e1bd8ba69787 0x19a25d3c375174d 0x76c16d46698b62 0x12861bc84a085b7)) (q (w 0x932124c1d90491 0x764125424d83b2 0xfee1bb83fa8497 0x2872106c1d70419) (w 0xdd41d34a1d8b5a 0x199e2d88666874f 0x93a16cc1db05b1 0xddc1ff424f83b2))) (q (q (w 0x18762d7861c87ff 0xfe21fec37707f9 0x16b42e943f986ee 0x18862d786208ba7) (w 0x175230dc5af0c35 0x29c2c145d58b5a 0x262e2d8898a8b07 0x8da586c5b11619)) (q (w 0x16942e7423783a2 0x198e2d486628b9f 0xfa21cec36d0739 0xdbc1f343e986de) (w 0xf961b783e487cf 0xb5211cc1d10471 0x74c16942d583a6 0x8160e7820485a7)))) (q (q (q (w 0x180a303c5a70c0d 0xdc424a46038b4e 0x125e1b88496892b 0x81a11ac1d10469) (w 0xdb41cd4207839e 0x166e0ea859a8737 0x28a22cec1d50b39 0x16bc1734a298aea)) (q (w 0x26ae2bc89aa85cf 0x27d2576c57115d9 0x15d450b49f59756 0x2a362af8a8c9757) (w 0xf525cac1d11729 0xddc44843d586de 0x15c62b88aee9123 0x2452511c3751445))) (q (q (w 0x1a8c000491583b2 0x1a9635280008d47 0x234cc6990001 0x1a7c000469d8d3a) (w 0x1a7e37181de8003 0x77a371c6e503bd 0x1ba40ef46e58dce 0x77e37581de8dcf)) (q (w 0xba2130c6ff04c1 0x1d0c1bf42e98e2a 0xdfe3a3837e8dd3 0x15f21ddc7550775) (w 0x1fdc349457d8f02 0x1b4e3f286d28d27 0xba2130c7e504c1 0x1f541dd42e98fca))))) (q (q (q (q (w 0x1afe3df86be8777 0x1b52365c78b0d95 0x1cfc36646d58f16 0x1bae3ee878e8d9b) (w 0x1bba37fc7dd0e99 0x1f7437b46ef8fba 0x1c563ef87588def 0x1b8a34cc7df0d31)) (q (w 0x1f7c37446e38fbe 0x1a763e6869c8dd3 0x1d12372c7cd0dc9 0x1edc37d473f8f9a) (w 0x1d0e3db87688df7 0x1b9a000c7b70001 0x1edc1bf46e78f6e 0x1d163c1876e86ff))) (q (q (w 0x1d22351c7830d45 0x1cc435a47478f06 0x1bd639886f48d6b 0x1a92389c7310e25) (w 0x75c00a46a58e62 0x7960f2801483af 0x520eec1dd0029 0x76400a41cd839a)) (q (w 0x76e0ed801483b3 0x520f1c1e30029 0x229c00a4731912a 0x1d3643480148e93) (w 0x523aac8ad0029 0x22d400a47599172 0x1dbe42480148ed3 0x523c0c8b10029)))) (q (q (q (w 0x1c0f940159002 0x3600681f2800f 0x7ca008c01103e5 0xdcc2cd41f3912e) (w 0x16761b9859c8b37 0x16722cdc5a30b35 0x86c50e459d8b46 0x1e2e25c8b0c8f07)) (q (w 0x7320eec37b03b9 0xdac39841cd9126 0x1cc648d874886d7 0xb9a0f9c91d03e5) (w 0x21c43a642e78832 0x1d3649087548e93 0x1da23aac92d0eb1 0x21443b747599252))) (q (q (w 0x1dbe49287808ed3 0x10f200ac8090029 0x17543204781872a 0x1e3e5ba826b03ce) (w 0x27444f247b79112 0x3400381da8f7f 0x1f560a78a9e8f9b 0x29b23eec33506c5)) (q (w 0x106c31f47df87ba 0x171c2e489de8fcb 0x2006033824a8fef 0x212600580ed0d51) (w 0x18c2434c9b106c9 0x1c423dec98f0f7a 0x27441ef48958d46 0x2eea1efc8d91096)))))) (q (q (q (q (q (w 0x18544444897931e 0x22b60d1886a914f 0x110c21e806507fd 0x19041358b749163) (w 0x2d9c3f948b58c76 0x22e646988d5154a 0x2796346826d0c39 0x10ba50ec3490d4d)) (q (w 0x2bbe2238483178e 0xd9a5ddcaf90c61 0x1a943c84bc7951e 0x1d863b0842e979b) (w 0x1a9a5e7c0630495 0x26dc3394bd1842a 0xa542e08bd386ce 0x2b725eac63f0c76))) (q (q (w 0x2f5e0068011000e 0x212c19b816f1181 0x14825ecca8b06c6 0x104428f4bdb891a) (w 0x1f41cc843097bb 0x2f7e24983d480fb 0x2f862bb850f0a22 0x14a456b8a431515)) (q (w 0x236432a855f1096 0x233c1c988d70aba 0x2a3c1b14a43918a 0x2f962f8863e97c7) (w 0x143432585d90cfd 0x12e434645d9953a 0xd2c522868297cf 0x21aa5f4c6550a72)))) (q (q (q (w 0x99c3104beb8342 0x2fbe2f485ef17db 0x2a342f8868f15ad 0xd8c5e1862d065e) (w 0x170c4e887330f72 0xe4c2ca844711a2 0x235452188c5119e 0x2fce01a81d697e3)) (q (w 0x1a345fac32f17c5 0x13b45f84bf791b2 0x2fe646288cf0726 0x212c04081450dbd) (w 0x1b7e0db81bd10d6 0x2fee30187470f65 0x2bbc4354bfd84ba 0x1f442583d50366))) (q (q (w 0x272c39987631516 0x221c46688d113a2 0x111c24188030926 0x82c46384a30b2a) (w 0x233c1c988d71486 0x16cc2ef4bff918a 0x17c4304866f11a6 0x1a34347842b0ca6)) (q (w 0xd8c03e832f07aa 0x1ccc3e782170ec6 0x23444e88b531396 0x221c4668bff11b2) (w 0x111c24188030926 0x82c46384a30b2a 0x233c1c988d71486 0xeec3f84bff918a))))) (q (q (q (q (w 0x13a446885c7072e 0x1b7c4138bff0086 0x16542418803088e 0x10e521820b118e) (w 0xeee371879f0b9d 0x6cc2d98bc910d5 0x195456b866f0c96 0x166446946df8cea)) (q (w 0x1a3c32986090c96 0xcbc36f88d90d1a 0x1f3c5c5876306c6 0x27445a989cb0e66) (w 0x231c2ca804311a2 0x10e46b8a430416 0x136c25f8a5b17ed 0x233c1c98bf90086))) (q (q (w 0x10e46b8a43118a 0x16644e48b071549 0x1d450746df8caa 0x27265478bd88f3f) (w 0x2b72507c0750889 0x2c1e28e8797170e 0x68c36e8a3f15dd 0x2bbe24188030102)) (q (w 0x212c460833517c5 0x2bbc43581b302f2 0x147c29083d3027a 0x82c2ca88c70932) (w 0x2314467839317e2 0x2bbe02188c91486 0x272446c8bf51455 0x2bbc25a84bf0a42)))) (q (q (q (w 0x233c1c980431192 0x2f0a021ca43118a 0x21ac2ca81b9112e 0x231c10588d50af2) (w 0x12d646488d10aee 0x212c4608b4d117d 0x4f456581b302f2 0x2c240928adc897f)) (q (w 0x272616282fe912f 0x1ce457c8bc311a1 0x11dc46a88031376 0x12d429084bf0416) (w 0x12d424c859511ae 0x233c1c9804309da 0xd8a021ca43118a 0x274439984b5866e))) (q (q (w 0x290e32a88d8897f 0x180630085ff13bd 0x2b72577c2950c65 0x29fa5e1c17702e6) (w 0xd2c53f4bc9866e 0x27964f2868897b3 0x2fba5f8c3d30a3d 0xc7c1244bef87e2)) (q (w 0x2fde19b8a9097eb 0x143a39ec73d06cd 0xd9a5fcc1450a72 0xbdc3474bff931e) (w 0x300e17b86689803 0x2ae25ffc1bf17fd 0x300c3474c05827a 0x104c2f44c038d12)))))))) (q (q (q (q (q (q (q (w 0x177c12a8606980f 0x2f5a605c5e51813 0x10b424b4bd7919e 0x14a45ac868e981b) (w 0xe76011839c96b3 0x234c1ee85990bbd 0x1d4a607c5f10c12 0x15a41c94c118d4a)) (q (w 0x1a9c3da45678ace 0x304e50288c08ad3 0x2f5a50cc4bd1431 0x300a15cc2bb0572) (w 0xc4428a42bb9432 0x10ac3a7839c97af 0x138c2c286e9085e 0x30562f9867e873b))) (q (q (w 0x209c0dd898f1435 0x162c29884e71096 0x272c4e887890b12 0x9743014c1788a6) (w 0x2f8260cc67f0d06 0x5144e681a3003e 0x6ec0da884b10d6 0x23342c484551006)) (q (w 0x13742738827110e 0x1e243bd86af09c6 0xe725f0ca631396 0x182460788d307ba) (w 0x14ac29688c3119a 0x2eaa1cec52f11b2 0x2304401886b0102 0x23645ac81bb035e)))) (q (q (q (w 0x209c298884b0a5e 0x1d8c10b839d09ce 0x2f844e58b530d5e 0x1de21cecc1711aa) (w 0x272c3c4858b088e 0x1a4c3f889b1136a 0xe761ce8c1711aa 0x2eae46a84531555)) (q (w 0x2f861e083bd0c75 0x18f21cec39d11ad 0x12121e3c63f078e 0xe3431d863d0572) (w 0x19b42e08c030712 0x1a3c344865305ee 0xbde20a83fc8573 0x121639f877f0a91))) (q (q (w 0x12522a4c45313ad 0x1dfe326864b01c2 0x303e30583ef0bd1 0x10c4215805707d1) (w 0x305e52d88d687d3 0x2641d18047007d 0x7d44358bc30252 0x108c40185bf0346)) (q (w 0x4f42c58455083e 0x16642ef83d30a46 0x29cc24c839311a2 0x17c4304861511a6) (w 0x107446788c50572 0x1a4c37085290afe 0x85c3f889b50ed6 0x23644e5878916a6))))) (q (q (q (q (w 0x2d0c1ce88c9182e 0x11e46b89cb0f12 0x16641f485b30cdd 0x1cfc3ad858511a2) (w 0x138c26e88c3119a 0x1d8c3bf86550a7e 0x1fc44e58b1f136a 0x14fc32a8aa707b6)) (q (w 0x137427188c3119a 0x4240918bea8573 0x18cc207860487d3 0x14822d9c5c30c5a) (w 0x12e413283f717ea 0x300c34785e90bd6 0x16cc46a86091676 0x14a446188cd0bae))) (q (q (w 0x1a32302cbcb11b2 0x1dfc5a1c6530ea2 0x230c4668aa707b6 0x10142ef4bc38b32) (w 0x26c45e14beb881e 0x234c3f88b1f0d26 0x1814469859917d6 0x1fcc10b8af911a2)) (q (w 0x14a415c88d916a6 0x1374271839d1192 0x11e46b80470b0a 0x1ecc60c42b994c6) (w 0x11242c44bc38e8e 0x230c46685d71786 0x195431184dd09c6 0x305e216877e97eb)))) (q (q (q (w 0x2fd446985990bf2 0x2c7c54e87890cfe 0x23443f88b531396 0x230c46688d70caa) (w 0xe7402384dd09c6 0x9941244bf58572 0x3066290868f063e 0x2a6c5f0889709b1)) (q (w 0x225e46788c51832 0x225c24c85171805 0x17a42f583ef07ee 0x177a44bc6091796) (w 0x306634f83d70bfa 0x17942fe80550469 0x11241eb842f0bbe 0xb343b686fb06fe))) (q (q (w 0x230c466864d0efe 0x306660c8aa68df7 0x2b7416780510d29 0x42408f8125170a) (w 0x300a60dc8871186 0x177c19685f10a32 0x230402883e1122a 0xb0416782cd0d2a)) (q (w 0x136424684990ca2 0xe640fd8c191836 0x19642dc85bb072a 0x166445f86fb0cd6) (w 0x2c7c10b876311a2 0x1fc45a989cb0ed6 0x233c46b889711a6 0x136c44388c3119a)))))) (q (q (q (q (q (w 0x139c41384dd09c6 0x23641ce88c90572 0x195460a42b997ea 0x11c15c8baa873b) (w 0xcb41a9824a808f 0x1bee0b783268573 0xca448ac2ed05b5 0x28ca5fac32d1757)) (q (w 0x2b721e2c3c50796 0x296a1e5c125023e 0x17c43214c1589b6 0x212607788488c87) (w 0x188260cc2a703bd 0x2ffc5d14c1b847e 0x17bc60d85e897ff 0x1a4c4d88bfe9837))) (q (q (w 0x11ec0214c1d91aa 0x235260fc59508fe 0x26c460a8c1f17fe 0x235c02388cb0d26) (w 0x17043214bff91b2 0xd9c337867f052a 0x2d4c4d889b5153a 0x232c2c886930fe2)) (q (w 0x236446b8655008e 0x232c5ff8c1d0a52 0xf4c2914643808e 0x1d1c32c8c1897ff) (w 0x172c5cc89d306ce 0x230c4668b6d0b9a 0x1fc44da89d1110e 0x2db626d86931362)))) (q (q (q (w 0x185420c88d50b2a 0x11c46586431806 0x3066200838d11ae 0x10a60ec6151805) (w 0x306602388cb1832 0x3086329832f1455 0x1a4c4d889d306c6 0x300c2f887bc9847)) (q (w 0x307c46a84470712 0x190c27885950902 0x1ef602388cb1832 0x2ee63048bcb1771) (w 0x16642f282271645 0x4f40a788d11182 0x1dec10b89b10a22 0xf744e58b530d26))) (q (q (w 0x23242b2884b0a52 0x11c46587bd0a9e 0xf52591c8d70c86 0x6842478493021e) (w 0x209c0a2850f0a22 0x23340dc81c110d6 0x115c4e34c19910e 0x170c60c8803138f)) (q (w 0x1abc3bd8af911a2 0x2ee446a89cb0fe6 0x212c4648b2311a6 0x15842b2854f0752) (w 0x23143de852914be 0x232c321841d119e 0x274a023c8d7008e 0x190e34989b11686))))) (q (q (q (q (w 0x15562ac85550725 0x17a42f7841b17d9 0x1b9437c82368ab3 0x12341e988bc846f) (w 0x17a23dec5210a46 0x19c12448bd8c16 0x184e2f485ef0c26 0x265625e84171329)) (q (w 0x2bf63088afd0d1d 0x1a3a1f7c3ef161d 0xb6a587c61106a6 0x2c8e192832901d6) (w 0x2fb634f86f70469 0x30663f88b1f0c95 0xd5e30883570d1d 0x10a60fc2630579))) (q (q (w 0x28ca612c389071a 0x124c3524c2793f2 0x1d2c4608bd70466 0x2334296852b16b2) (w 0x17c42f288871186 0x123c5ef4c298bbe 0x1c5e19b871697bf 0x14a429883571095)) (q (w 0x30ae199869e86af 0x18fa616c4470c81 0x4440d04c2f888e 0x106c20a851e9863) (w 0x30d620b83929867 0xd8a61bc1790651 0x185c3454c39868a 0x1e061e987809877)))) (q (q (q (w 0x22b2016c05d0059 0x9222c1c0750b06 0x1b8c38548ad84ce 0x25c56e42af855e) (w 0x12e44f6470b813a 0x18ac1b34c3d8982 0x310609e8582987f 0x310e32d82c50c99)) (q (w 0x31161c9860f1805 0x19fc5e1840d0b11 0x311e3c586909787 0x310245ec3ed1179) (w 0xfc44f68523093e 0x2c1e0768b069883 0x31261f889ed0a46 0x1ba24e1c9c30b0d))) (q (q (w 0x2342625c74f08b2 0x1ba43a74b7f96fe 0x1624625839a989b 0x1e642e185bb0052) (w 0x11c46188cd11aa 0xa9c15586a69897 0x11643a58367189f 0x221c46188cd0b12)) (q (w 0x1e143e7866f0cb2 0x137427189d10e66 0x314646888d50b86 0x23343c287e11785) (w 0x19544e886231186 0x22225e1c8d90bae 0x29b2629c39f086a 0xf2c62984d9091a))))))) (q (q (q (q (q (q (w 0x17a446483d307ea 0x136c5e18609112e 0x139c41384dd09c6 0x232c46b8b6918a2) (w 0x11c46388cf0b3e 0x1e142cc8c4a8797 0x138c3f8876b13a2 0x167e4688a6309ba)) (q (w 0x225e2e481fb0b75 0x19bc2e08a690b11 0x167c3e787850e66 0x3044014a6993a2) (w 0x10f4222847900ea 0xf4c201840904a2 0x17f402285df0bc2 0x1d4c37486e30d6a))) (q (q (w 0xe54014839b0e9e 0x196433585b90b76 0x139c2cf889714d2 0x85c53184e309ba) (w 0x1fc45a986bd0ed6 0xf2c469859913a2 0x230c46688bf11a2 0x232c02388c7110e)) (q (w 0xf4c220404591ae 0xf2e20987a68183 0x102609e817b0b05 0x2b742cfc3f50881) (w 0x11cc22183a10e16 0xfb44d744738e16 0x2314239870b0726 0xa41cd4473919e)))) (q (q (q (w 0x105431d45fd8b76 0x160623585808d6b 0xe4a35ec4710f85 0x1c2e30483c51432) (w 0x1e3a3a7c39f1161 0x1ad445a478f882a 0x1e3e3c788888d6b 0xb4a3d3c4131135)) (q (w 0x89c2f2489b8e1e 0x28661608650935f 0x2be42f08b1d0059 0x2d4c3f988b9042e) (w 0x11c46188cd0b32 0xb646988d50be6 0x234245cc3b30b71 0x184c5f7402d805a))) (q (q (w 0xfc4291816f1796 0x14fc29d8529005a 0x14bc46485431096 0x231c465804511b2) (w 0x2d92016c8d7008e 0x31244f6846b08e2 0x232429488cf118a 0x231c46580450a5e)) (q (w 0xecc2164613808e 0x162c32a866d0efe 0x2d4c3c287cf1716 0x2334468859913a2) (w 0x14bc29f853b1186 0x234c46c88cb008a 0x19542718c16885b 0x23442cc8b531716))))) (q (q (q (q (w 0x14ec46188cd085a 0x232c022852f0a7e 0x1482216c8d311b2 0x184c216449d893a) (w 0xb646c88d7005a 0x131a216c2cd1605 0x8cc2f246138cce 0x17ac1fa824894d3)) (q (w 0x18241ab8b590bd2 0x124c01486a486af 0x8cc2dd85b90f6a 0x23042e0860717ae) (w 0x17945ac863b04aa 0x22c41e986150bbe 0x19d444388c3087a 0x166431188c90a5a))) (q (q (w 0x57c078488791a6 0x194c16080b309a6 0x1944005849b0202 0x2e422085830c96) (w 0x119c1e985070a0a 0x18543b385df0726 0xecc31d86e90be2 0xe7c1d285b90b82)) (q (w 0x162c2238887072a 0x1dec10b8b8b0ed6 0x2d4c3f887850d5e 0x234c2cc89d11396) (w 0x2f2c5bf862306ae 0x233446788c511a2 0x235c295852d1186 0x232c46485311096)))) (q (q (q (w 0x231c0228529005a 0x138c2d94101808e 0x23544e887b90b0a 0x175c4688bcb06ae) (w 0x14ac33a88c3119a 0x231c02288cb1192 0x16643cc4357808e 0x170c2dd44d391a2)) (q (w 0x2a9c37f839b0052 0x233446a84d3075a 0x114295852d1186 0x1dac2cc80471196) (w 0x30a2269c8d10fe2 0x21ac28381a500f6 0xfa6084812307d2 0x12e45238c13117d))) (q (q (w 0x209c1f484d9091a 0x200c1c984e309ce 0x221c23c846b08e2 0x136c46488cf118a) (w 0x302a1f4c8d30b32 0x1ecc335864b0a0a 0xe542dc83b70e8e 0x1dac269862307d2)) (q (w 0x1abc3bd82171716 0x16644e58b530fe2 0x4041ab88d311a2 0x11c46388c3119a) (w 0x14ac296802d0cea 0x232c02288c911ae 0xd5e1c68c1c8203 0x160c0d1817310d5)))))) (q (q (q (q (q (w 0x23521f4c075027a 0x16e42e086250c76 0x111c22185f1072a 0x1dac2c583e90bbe) (w 0x1fc43c286af042e 0x16644e889cb16a6 0x14844f683d311a6 0x11429488cb0a3e)) (q (w 0x23440808047118e 0x111c58343e991ae 0x85c5c5858b0f7a 0x16644e88b530f0a) (w 0x1b84204446b91a6 0x13443c68249088a 0x148c2f7858b15d6 0x31241f88afd088e))) (q (q (w 0x231c02285291196 0x2f2c0168101008e 0x232c1f4846b07d2 0x40401680450a52) (w 0x235c4688047118e 0x18145448c4087d3 0xe4c23983a914ba 0x92418f868d187a)) (q (w 0x17a457580ed0c12 0xfbc57e85230bde 0x233c46289ed07e2 0x11c46386750a52) (w 0x2f2c468802d0202 0xfa425588cb0b0a 0x17f42dc402d808a 0x1bfc1ed877f0cd6)))) (q (q (q (w 0x230c46684e3154e 0x85c5c5876b17d6 0x234c2cc8b530fe2 0x11c27e88cb005a) (w 0x12ac46b88d10202 0xe4a016c04507d2 0xe3430e4045914e 0x162c61f86728203)) (q (w 0x27443c489b50e66 0x29fa1f4c9cb0fe2 0x6fc01644098caa 0x165460a88d688d7) (w 0x231c0168c250e36 0x236446288cf008e 0x309438d8ac488e7 0x23144678047118e))) (q (q (w 0x1362269c02d0086 0x2b2400280330942 0x309438d839f0b07 0x233c02388c7005a) (w 0x163c0d984d3118a 0x11cc2b185510086 0xc5a235c46b005a 0x11ac1ef4473949a)) (q (w 0x11ae52f8c4487bf 0x309423584f10059 0xb41ef88c5119e 0x10c2008b6c89a7) (w 0x22c22fec8d5005a 0x134c2fe8387077e 0x231c0168c250e36 0x235c46288cf008e))))) (q (q (q (q (w 0x10c52f835689a7 0xb41ef88c5119e 0xefc1e288b08bfb 0x1c6c26985fd070e) (w 0x11c463802d184a 0x134e1ef88c5119e 0x14444c781451765 0x272c4d8877b06ce)) (q (w 0xe7c21e83d30d26 0x212c52f85291192 0x1c6c26985950aca 0x231c46288cf184a) (w 0x23541ef802d008e 0x17ac0648c1e8bfb 0xf0431f8bcb0886 0x297c61386090ba2))) (q (q (w 0x309438d84d30b2a 0xb446288cf07be 0x181602388c70bfa 0xf043208295178d) (w 0x15842fe86051162 0x1c6c269859514be 0x233c02388c7184a 0x134e01683df118a)) (q (w 0x153c2ca84db1845 0x309438d83df09a6 0x231c01688c5119e 0x44453b402d808e) (w 0xf7e3b187aa808f 0x1802269c7210605 0x21322fec65f0cba 0x14bc29888f306aa)))) (q (q (q (w 0x189629787168c0b 0x2a4a32ec2450bd9 0xcd4548465f82be 0x1d9e121832c8e2f) (w 0x197a3ccc33506c9 0x91c196465f82c2 0x13d627a87568f7b 0x1a92443c4e714c5)) (q (w 0x1a7a453c15102aa 0x1a8a460c2970536 0xe4a462c15302ae 0x16542afc5630abe) (w 0x233620686069197 0x77a4c7c33106c5 0x149a523c2970536 0x742c54a4d82f2))) (q (q (w 0xbb41964a5d8afe 0x2a4a53bc32914db 0x2b164748011001a 0x1fa2564c55d0d1d) (w 0x115440247e99366 0x2b160038ac495bb 0xa42583c3550d1d 0x90c1944b1d8136)) (q (w 0x2d96158828e96b3 0x2da64f5820d0525 0x147a3d1c4bd0f45 0xa2a5b6c52301da) (w 0x2c42214b7f849a 0x2f0e2c788e49767 0x11145ebc41107fd 0x5c45494c0b9766))))))))) (q (q (q (q (q (q (q (q (w 0x10541fd4c1382ea 0x2b1260ac5ef0bd6 0x28c1484ac591d2 0xa842e18bd2983b) (w 0x307e10d820c97a7 0x308e19480eb0649 0x2b72613c2690c7d 0x28ee45f8a3b013e)) (q (w 0x2b760a285790345 0x2761d2809d0885 0x18b2614ca9b0a41 0x17c42f04b6196c2) (w 0x310617882da987f 0x18ca372c6e50eb5 0x2bda3adc5e51652 0x2582622c1e70562))) (q (q (w 0x49c3e34c49954a 0x312e176835e8f8f 0xd9a581c3351605 0x3a40ed4a839506) (w 0x148c25b8c3498a3 0x314e1de8c358a4e 0x2da410681e70499 0x31565b480671752)) (q (w 0x19ba5ebcbd70885 0x94c5c94c57936a 0x316e1208bf498b3 0x287e15684f5143d) (w 0x31760ec81d70525 0x317e1ba83771341 0x3186220806b16d1 0x3641668bcd0b39)))) (q (q (q (w 0x16fc117822d003e 0x9e413e830305fe 0x1ccc4e08a7b0f26 0x8b614f81ff06ce) (w 0x9f25e6c41b0c41 0x22b42f44c6383fe 0xcb447c48ad8bde 0x2092632c2c1059a)) (q (w 0xe542df4c67824e 0x1114629844098d3 0x31ae1f885ee98a7 0x2e4a636c9a30cdd) (w 0x192a637c20103f2 0x1bdc34f4c718b32 0xdb4626839a98e7 0x31d620b848a989b))) (q (q (w 0xbfa63bcb8b0c9d 0x168c5c94c79859a 0xcdc52c4c7b86e6 0x31440ec8a55065a) (w 0x31fe166831298fb 0x16b42d7863b12d9 0x320e5bc866e9903 0x2e2c2f28b150ca1)) (q (w 0x16643c38703042e 0x2c5613686208e07 0x19ba381c22f0e05 0xb343814c858caa) (w 0xae615c83268e07 0x110a0c9c3a10325 0x321e23888b50782 0xe242a98be71851))))) (q (q (q (q (w 0x111c27c45538b1a 0xb0c19d831297cf 0x254432a89528587 0x2c0e1668b029913) (w 0x8a403785f704c1 0x1bc5c94261868e 0x1664326406d80da 0x17ac20a85ee80df)) (q (w 0x20c04887fc9917 0x21cc03f880a991b 0x2b2c0164c8d991a 0x1c1e383827e991f) (w 0x2a5a648c091139d 0xd2c42b4a9783fe 0x214a64ac9611927 0x325e47c88730286))) (q (q (w 0x241c440814310c1 0x326e30685ea9933 0x32762ca81910ad9 0x211264fc453085d) (w 0x2c541944ca19516 0x1bf258acc8b0bd6 0x1d52651c2350d46 0x32964b8800d000e)) (q (w 0x2404006800714b1 0x7640eb828a994f 0x32a60f9800d000e 0xa3c145806117e5) (w 0x329e0088ca697e7 0x14a429c868f11e5 0x32b66118bf29957 0xca2654c0111951)))) (q (q (q (w 0x12dc2504cad995a 0x291438c4caf8a32 0x19a2522c34b0a72 0x1a3c3458cb18982) (w 0x32d62e18c569967 0x10645ba4cb78fce 0x6b265cc63d0c82 0x79265dc11d02e2)) (q (w 0x19c265ec0a50156 0x3bc29349c39386 0x33061798324997f 0xff2661c3531645) (w 0x331629387c50162 0x31121e6c3cd0cd1 0x18442f54cc78c2e 0x2ac0d64cc9847a))) (q (q (w 0x8ec57083289997 0x33061758cc0999b 0x24fa1e6c3cd0ccd 0x2192667c45508ca) (w 0x207a668c52f0a62 0x139c4194cd389ce 0x335e4fc864099ab 0x213a4e2c4651389)) (q (w 0x18f266cc8fd0a62 0xf742154cdb8c12 0x337e1ee842e99bb 0x338629387c507f9) (w 0x1f1a665c1291995 0x332c0ec849f198a 0x90c12081790b1a 0x338e01b81ac998b)))))) (q (q (q (q (q (w 0x338a672c2db064d 0x2ddc6724ce38252 0x21542a1895296ef 0x1cc4a04cd199a2) (w 0x339e32a898099cb 0x33a640e86551035 0x23aa675c65512a1 0x106c30e4ced8b32)) (q (w 0x30561218c1499df 0x15b2678c2430bdd 0x2bea679c3870712 0x33bc3464afb99a2) (w 0x33be17a8cd18d16 0xe4a58ec2091639 0xa4223ec47d0902 0x15aa67ac0330072))) (q (q (w 0x159c20b8a5f1536 0x8f464d456b8982 0x33e62e1862e99ef 0x1bfc34f4cfb8542) (w 0x18246008b3a99fb 0x1a2c2b5868e9803 0x15dc1ee87608ad7 0x15fc00e8a628ec3)) (q (w 0x33fe29484db14c7 0x1a2a680c9f90b29 0xf742884d038c12 0x341e0b785209a0b) (w 0x18925c4c5f31711 0x1782312c57f003a 0x14bc43a4d09845e 0x34361f884409a17)))) (q (q (q (w 0xd6e1ad81ed06b9 0xd762cc89e30fe5 0x121a4f1c4e71041 0xa2a687c389071a) (w 0x1d41444d1180c6 0x2a46304d13844e 0x28961228a2498c3 0x3232688cd110521)) (q (w 0xa42646c4750906 0x321a68ac21f0436 0x49c0d64c87870e 0xe1c1ff89969a2f) (w 0x346e0528af29a33 0xc9c194824118a1 0x23bc22988e09a3b 0x348604888e09a3f))) (q (q (w 0xb9a691c6650725 0x3b465742e784d6 0x1c7638e801c995f 0x83230fc5af0c3d) (w 0xddc1e54d25807a 0x1e9e1bc87a68797 0x1f325dbc579176d 0x7bc66347cd8022)) (q (w 0x2abe2bb8aae998f 0x2f125fcc57917f1 0x15e450b4bc58af6 0x31ee0ea8c7a942f) (w 0x3032693ca7514e5 0xc6304c0d86e2 0x30d62c68c3498c3 0x154a651c1d11945))))) (q (q (q (q (w 0x169c30045538722 0x2ee61c08bb88c03 0x31ba2fec5a70bf9 0x16943fb4c6f839e) (w 0x17ac03583fa8fef 0x7cc3e64d298bd2 0x327e2b98c9e8f9b 0x31125c8c5731721)) (q (w 0x2c62d4c4583de 0x1f7e2bb87de98b7 0x302a5dcc3871771 0xab45224c0b8162) (w 0x34ae133861c948b 0x1aee34e86bb0125 0x34b6034851b07fd 0x5fa653c901194d))) (q (q (w 0x242a697c003000a 0x1d45d24d319696 0x34d62cc85ba9a67 0x277a69bc3f118a5) (w 0x207269cc5f70bea 0x214a69dc94308aa 0x2dd269ec7fb08aa 0x16bc31e4d3f870e)) (q (w 0x34fc2ea4d418b5a 0x350e2e1897c9a7f 0x9226a2c0a30885 0x351e2f585e900d6) (w 0x24d26a4c0ad0325 0x18826a5c80f08ae 0x25ea310c5eb1916 0x170c4bb4d4d8b86)))) (q (q (q (w 0x35460088c5c9a9f 0xe9a6a9c3dd0bc9 0x133421e4d558712 0x356607381809aaf) (w 0x30ea400c801064d 0x313261dc617079a 0x19544ba4d5b89c2 0x19546524d5d92e2)) (q (w 0x1c006801114aa 0x90c2f54d5f9aba 0x358e00881d69ac3 0x359640d84571281) (w 0x359e4c386551309 0x1cba5f6c25317d9 0x12e417d46e78dce 0x195447844bb8976))) (q (q (w 0x35a607783268e5f 0x308c19480690301 0x35b62e1866e9ad7 0x32fe0bd8cbf064d) (w 0x306a6b7c2431959 0x35c61bd83770706 0x62407980f700d9 0x4fc35240f38316)) (q (w 0x5bc291413f8282 0x35ce15b828e8313 0x1d2a038c0710319 0x7b46774d75989e) (w 0x1e2c657868c99df 0x32cc08086688f17 0x17c4317410199a2 0x188413585ea9aef))))))) (q (q (q (q (q (q (w 0x35ee15187fc9af3 0x149a69fcd3f1971 0x1ac2204d7d87a6 0x1f8c3ca4d7f80c6) (w 0x36060bd8bf28fc7 0xc9a6c1c2cd0601 0xd2c1b24d8586a2 0x89c28087949b0f)) (q (w 0x20ac193832d065e 0x31444148655147a 0x224428d83f30066 0x14a421e844307a6) (w 0x153c4218551103e 0x20f441d88410b32 0x152c1c9839f0e76 0x742a6882f1072))) (q (q (w 0x19545a5881e8a03 0x224600e88410366 0x140441985791042 0x2c4c4144a3d8a52) (w 0x110c5d98075104e 0x297c1cf81b90ff2 0x15e44108a3d1086 0x20bc41c85011066)) (q (w 0x742c8883b003a 0x28f62c8801c8a03 0x153c41088911085 0x14044188a130af6) (w 0x319a280c529003a 0x1c3b748918252 0x319e4b48011001a 0x7626c4c23b1845)))) (q (q (q (w 0x23826c5c011000e 0x21526c6c93b03fe 0x68c50b8d8f8286 0x364e2cc894a9b23) (w 0x365649a83dd1289 0x25026c7c1591b1d 0x221c4154d978106 0x294a443c01d11fa)) (q (w 0x36663b48a570a62 0x34008800714ad 0xd4126828e9b37 0x5644224d9d8006) (w 0x15e44394d9f829e 0x5144274da18aee 0x23b466f88e09b47 0x9ec5048a1699bf))) (q (q (w 0x255e4ab8d9a9413 0x3400880070e99 0x446524d9b92ca 0x8bc03f8a08994b) (w 0x9e402a8c589413 0x50c6184c5984fa 0x35de14a8d769b4b 0x7626d3c2a106c9)) (q (w 0x14426d4c11f024a 0x824148447388e6 0x180e3d986029b57 0x28726d6c53b0e8d) (w 0x313c3e54a1d868a 0x36be02a82388f97 0x14ee29f853b0e95 0x9f26d8c3f70bdd))))) (q (q (q (q (w 0x2d026d7c2791b5e 0x14fc6d64b4189c6 0x36ce01282069b5b 0x13ea6dac0a31a19) (w 0x30227dc4ff094e 0x2d1c34040c180ea 0x1a7c377820689ff 0x2bce04a8af2968f)) (q (w 0xa3a6dbcb670bc1 0xfc45b64db98152 0x2e1e1f88b869b77 0x36f604b83f30881) (w 0x1a5225fc575097d 0x120c31f4dbf82aa 0x15d62ba8be29b83 0x19426e1c3ed0bd9))) (q (q (w 0xa5467a4dc5892a 0x37260db801c9b8f 0x372e1138295051d 0xa226e6c0750521) (w 0x373e03a828983ea 0x1a526e8c3bd0c81 0x89c1464dd3822e 0x375634383c6851b)) (q (w 0x307a6bac4591ae9 0x1c6c2ca4dd7806a 0x376e377869e9bb3 0x2cea59fc2ed167d) (w 0x9941ac4ddd8ca6 0x31fe1138c7e9bbf 0x110219ec33d0d3d 0x2aaa63ac99718ea)))) (q (q (q (w 0x106c1c94de18a62 0xc126f1c63f0fea 0x36fa6f2c27f0336 0x36fe34f815182a2) (w 0x379419f81fd03ee 0x2a645b583130586 0xb0e34986b10e42 0x1a8a19fc1151ba5)) (q (w 0x18fa6e9c08b010a 0x8bc5174de58c12 0x379e4d987c8945f 0x16526f1c4bd1bc5) (w 0x11d43204de989b6 0x16dc0338c529bd7 0xadc31f4ded8bde 0xbd4179868a9bdf))) (q (q (w 0x2dfe6888b7e9be3 0x280a616c2951859 0x12b43314a8f951e 0x181a331c66f0ce6) (w 0xa8450d45698ad2 0x37d61e9843e9be7 0x1a9c20387b50c0d 0x17923dacd090bca)) (q (w 0x34262cc8b53042e 0x37de2dc83ad0cd9 0x28aa6fcc091142d 0xe4a355c32f0d56) (w 0x3042f14dfb8ba2 0x1c8e2b287228183 0x37f6431865510c9 0x57244ac89505a9)))))) (q (q (q (q (q (w 0xa420aec69d0d9e 0xa44016469d815e 0xa5403a81f504ea 0x74c06e88948d9f) (w 0x37fe1ca843e912b 0xd32700c2a906cd 0x1b9e16f834d8dce 0x572701c34b10a5)) (q (w 0xa4a702c087011a 0x114c40c4e07815e 0x2752667cccf1016 0x11544994e0993a2) (w 0x161c2c5852f1c17 0x3486690886c9c1b 0x2a4264dc23f1935 0x346c54e0f8542))) (q (q (w 0x183c6e14d8b83e6 0xd4c1a889569b87 0x2006400832492af 0xbda652c9711949) (w 0x41a17bc06b0bce 0x2032083c0e3098a 0x2212708c81d0a5e 0xd2c4c34d0b9a16)) (q (w 0x5144a74e1390c2 0x1a543d74e1590c2 0x150429e874a9c2f 0x15066d4813a8a7b) (w 0xdc448887df1245 0x386e10f82bc9c33 0x19b62d485a50cd9 0x2ff270ec6af15b9)))) (q (q (q (w 0x2ff633f8683081a 0x2aac56084030a21 0x60270fc52d16a6 0x14ea710c003000a) (w 0x56446d4e23943a 0x18fc70d863a9c4b 0x282614f8a089c37 0x1fea713c6c50235)) (q (w 0x59c52b4e29866a 0x2f7c2874e2b82d6 0x17cc49f450f8a22 0x443ac4bdf927a) (w 0x277a716c00d000e 0x38be4a3889d1222 0x22cc4b5892713bd 0x38ce03a843e9c63))) (q (q (w 0x2ec2292c48d0a49 0x14c45574bb1845e 0x38de1318d8a9c6b 0x38d44274e39843e) (w 0x7fc69a4e3b920a 0x240c6b689069c7b 0x35ee6bd88809c7f 0x3906483822f12fd)) (q (w 0x390e4858a171109 0x391647c809110dd 0x20c2716c96d1c59 0x139c3fc4e4789ce) (w 0x161c2c48e4708aa 0x392e27388429c93 0x34ea726c4e71055 0x162e2c585870a5e))))) (q (q (q (q (w 0x162c724852f1c95 0x391c22989a88b17 0x1fac2bf85870b12 0x391e5ef89428fd7) (w 0x1b660d186d91a09 0x351a727c3f11159 0x33547064e518c12 0x39242c58e1112a6)) (q (w 0x335672189528b17 0x3836485815912a5 0x390e4c38a5b1309 0x340f980071ac5) (w 0x186425c8d269ac7 0x1866346868f0cd2 0x23ea66cccd911f5 0x1ba729c84f028a))) (q (q (w 0x39564c2897f1ace 0x2152673c5f319cd 0x1fba72bcac71356 0x7642f74e598be6) (w 0x289e513827a9cb7 0x397669d85431a79 0x397e3fd846510c1 0x34b26cbcd971035)) (q (w 0xbe40834d2d8826 0x22460918890820f 0x3372677c2f319dd 0x3a44d64cdd8aee) (w 0x15ce2b98b40935b 0x30ea57bcd4115ed 0x7445f64b4183da 0x2fee2d38bfa97db)))) (q (q (q (w 0x15a227dc37109f5 0x350451145698b4e 0xb2e0e982ca9447 0x341261dc57b1921) (w 0x35046f14c918aee 0x143e2bb850e9a0b 0x25e26f1c455085d 0x16643a64e559caa)) (q (w 0x1a341ab8d229cc3 0x92a691c1f11536 0x17cc4ad426384c6 0x2b045c585d89cc7) (w 0x2f461680be8bb3 0x30b62a78594817f 0x19a42ca8c3d1a1d 0x19a62a78a2b1316))) (q (q (w 0x262e5b88a5b1a85 0x257c4b08afb0fc5 0x399613686208fc7 0x399e42e814f1295) (w 0x39a61218d711959 0x226a5b7cb6f0ead 0x262c6a6489b8002 0x34fc57b498b96e2)) (q (w 0x1a0429c8dfc9a7f 0x33ae3408ceb0d0a 0x1d1a4c5c98b1c85 0xb7c3fb4e6b88c6) (w 0x16ec0148c4c9cdb 0x315e62b87ba9cdf 0x39c64bc82a31029 0x357c33785c31b35)))))))) (q (q (q (q (q (q (q (w 0x195c6264e739c5a 0x1d4e3a9839a9ceb 0x39aa73bc5991305 0x334c42b4e6b88ba) (w 0xddc059844499a7 0x2ce0048375001e 0x2ea2608cc110735 0x3dc1744e7983ea)) (q (w 0x39ee1ca8b9c81ef 0x9e273ec1d90c41 0x5dc2914e7f8542 0x111c6ff4e8187e6) (w 0x11041358afe9bff 0xfd4054828f0bda 0x15645b64e83848a 0x317c62e4e8587e2))) (q (q (w 0xe7c53083929d0f 0x89c19789e69d13 0x1da24f3c32d064e 0x15d2745c17102c6) (w 0x26c45014e8d865e 0x3a463ee88609d1f 0x36c2331c7cb0cc5 0x156c29047cb848a)) (q (w 0x3a4e4d883089b63 0x3a560e981d50ca1 0x1de261fc227187d 0x9945a047798e66) (w 0x1de2132ce510eee 0x105444447798f9e 0x22c421e8387071e 0xae60ed82b89ca3)))) (q (q (q (w 0x4ea74bc30d06c5 0x10f21dfc3bf0786 0x29d472d4e998b02 0x31a63c98c689cb7) (w 0xfea705ce0b1019 0x16646a94e9b886e 0x36f623c8dbc9d3b 0x368443a857b1265)) (q (w 0x1e6651687989b43 0x22b2334c3590cd1 0x28b600183f11796 0x24e274fc58f07a1) (w 0x24ea49cc87b0af6 0x24fa750c87d0af6 0x1022751c8810af6 0x2b5c2044ea58696))) (q (q (w 0x19ca753c8d711b2 0x1e4c4da85b91ab6 0x117423187330e6e 0x170c156873d1376) (w 0x252c2bc887c88c7 0x254c2bc88849ab7 0x21ec2bc89489d53 0x252c2bb893a90f7)) (q (w 0x253c2bb893e9d57 0x3abe2bb880c9d5b 0x322667285771911 0x3a1a698cd31109d) (w 0x15ec56f4e878162 0x15ec4a14eb18e92 0x2b3c5a44eb3910a 0x15e45294eb59a62))))) (q (q (q (q (w 0x15e44404eb78e92 0x15e44354eb9929e 0x170c39e486b9192 0x7452f85949d77) (w 0x26ec71488069d7b 0x1b7c4404e2986c6 0x1f7275fc87d1106 0x2cac5524ec19362)) (q (w 0x2542595c5990b86 0x356c36f8ebf0af2 0x15e443f4ebf9d72 0x15e44064ec3929a) (w 0x7b413686189d8b 0x29cc24c8c030c3a 0xf4230cc01d0a9e 0x2502025c5d30096))) (q (q (w 0x2b942cc8ec78af6 0x18b43dc8b05154a 0x15ec49e4ae58be6 0x3b1c4414ec990fe) (w 0x3b2e2468c709d8f 0xf4c3dc851f0fda 0x170c32a8ae50c5a 0x2b967638ec90be6)) (q (w 0x3aec33782ad19d1 0x15e44414ecd8b86 0x1e044ec4ecf92a2 0x35742cc86df0f03) (w 0x10f24ecc97112d2 0x26e2768c37506ee 0x25a44ba8d5d0be6 0x4c75b49b98b86)))) (q (q (q (w 0x2ca43164eb7801e 0x2d846384b298bbe 0x3b146bd4b618be6 0x726bdceb90546) (w 0x5cc24e4ec58b1e 0x25ec5698408893b 0x13c40224ed392fa 0x132428f404589da)) (q (w 0x1ad276ac01d137e 0x1eda3c7c78f0b5a 0x1123dbc8b50b5a 0x106c3db4ed788ea) (w 0x3b66728839f1112 0xcb476dc6551d69 0x76c52a875503b2 0x16b42d7863a9dbb))) (q (q (w 0x3b7c76b8ebc9dbf 0xe9a770c01d08ea 0x15dc47d4ee38782 0x250a773c8f91dcb) (w 0x23e2774c9530aee 0x1f5649988530faa 0x2c6a2cfc0a70b3d 0x4c7584eeb893e)) (q (w 0x15ec4374eed801e 0x115c4064eef91f2 0x15dc4644ef18aee 0x3abc40548c7918e) (w 0x214c2bb88549193 0x202c2bd87fc9d5f 0x349c1fb851e9de7 0x223420c82ba87ef)))))) (q (q (q (q (q (w 0x21b42bd88e08833 0x3bb60048eec8af7 0x31c4246878f0a3d 0x195433887cf0fda) (w 0x13c426d83571d66 0x165449c8eed111a 0x3a847638ec9003a 0x3bde1218c8e9deb)) (q (w 0x18625eecbdd14e5 0x186600e8c03172e 0x132c7518bf10dbd 0x742ca8ef509b6) (w 0x2fc67648ea11d8e 0x2b9424c89f91d45 0x745f8844717ba 0x2b967508eed1272))) (q (q (w 0x223415d84cb1865 0x27e430c4bf1803a 0x16545ee84990c33 0x745728eb317e2) (w 0x1e92572ceed1272 0x13623d2c88d0996 0x3ac61d38eb101ce 0x2c4a5c1c13d1705)) (q (w 0x360477acacb191a 0x3bcc2bd86390bce 0x3be6776801d0906 0x3be42f582431de9) (w 0x120c7798b831dde 0x14842ca8ea10af6 0x39fa5c1c01d0a3e 0x90c5658ef583fe)))) (q (q (q (w 0x17ac11386db1dde 0x1ac457c862d0be2 0x19bc3ed87d71532 0x4f45c18ea30b86) (w 0x111c750857b0a42 0x2b2e32a801d0b2a 0xa8c7778ef70bd5 0x18b431982cd0be2)) (q (w 0x1f5c3f68af90176 0x3bcc2e1866f0f9e 0x12644fc847d1d46 0x24e432a8acb091a) (w 0x111c7508eed0af6 0x34ba565c01d0b2a 0x3ac4347831f031e 0x7423f86090eee))) (q (q (w 0x26d435588a89707 0x743e087bb0d62 0x34be3328dde8d57 0x17ac344868f151a) (w 0x1aac31685f11806 0x742ca84470616 0x2a365a1866e8d57 0x1f043dd89b1136a)) (q (w 0x377e18f868e8f77 0x18b42f88eb18bd6 0x170c3558eef0f76 0xfdc09e8b831d46) (w 0x111c750857b0a42 0x2b2c75983ef0b2a 0x7449c8eed0f4a 0x1aae5728bcb1d8e))))) (q (q (q (q (w 0x3bcc2f885c30dad 0x27e423e8c031d46 0x2b2c75986ab0932 0x2b943d28595088e) (w 0x3b1c7768bcb1d42 0x223223ec01d1272 0x25b2355c37707d6 0x2a0a36bc9651372)) (q (w 0x3b7c35547a583fe 0x25d24dcc01d1daa 0x1aac4b2896d13b2 0x10f24ecc01d09b6) (w 0x2764565c51f0992 0x2b2a4dcc47d1372 0x744dc8a870d56 0x13244f649b988fa))) (q (q (w 0x165423e89b90e76 0x2fbc36b49b9803a 0x7426d888d0b56 0x23bc75d88ea93b3) (w 0x1e9435989029597 0x2ea402186d11596 0x5fc0de812b0072 0x5fe0738109003a)) (q (w 0x23c43978b2b11d5 0x1ace47788ed11e6 0x2a160ff807f1509 0x1b840008077033d) (w 0x179424a87ad0eda 0x235414982270792 0x166459982cf150a 0x220445989271032)))) (q (q (q (w 0x67a1e4c97912fe 0x39c403f87571512 0xa545b747ad902a 0x10c1498291044e) (w 0x21f44bb85f30f5a 0x166459447ad803a 0x2be45774a898be6 0x19bc02187d70522)) (q (w 0x2a2443f8817150a 0x195400e87ad0b86 0xf24251871a8f5b 0x111c32a87ad12da) (w 0x11a4237847708ea 0xa543ad43c9803a 0x10c1498291044e 0x20742cc85c30bb6))) (q (q (w 0xf244c1897d130e 0x11bc23b8475088e 0x2d8a1e4c01d08d2 0x18b414987b9044e) (w 0x26242ed85f30086 0x25ec40d8d4d1302 0xe435983c9130a 0x11d4223812b002e)) (q (w 0x74234846f08ee 0x184c538412b8212 0x4ac092813703ca 0x10dc21a84d901ce) (w 0x148428f813d07a6 0x276423784fd159a 0x11d453a844708d2 0x4ae23e801d1372))))))) (q (q (q (q (q (q (w 0x25a44b285c316c1 0x25b44ba89711aba 0x4ac24684990e36 0x26e423a844714ea) (w 0x1c6a095c47d003a 0x27b45f784990b56 0x26e4095846908ea 0x4ae00e847d14ea)) (q (w 0x2da42e186d10e79 0x4946d487590e9a 0x111c0bf8d070386 0x11bc5e08acd08ee) (w 0x39c21b846908ea 0x106428f843509b2 0x2a1c38d84990a42 0x11f400e89b90256))) (q (q (w 0x15e4471412594ea 0x7fc5f6412b90da 0x1a042ef805d0b4a 0xb3416285b90b7e) (w 0xe542f888970bc2 0x3944444859900de 0x2c143f68a9d1ab6 0x19c43e787d10f26)) (q (w 0x7410584db09e2 0x1954095887b1b42 0x4de0928ec31d9e 0x19546d087811d7d) (w 0x3b3c6ad85991d72 0x3b0c00e81371bd2 0x315c3164137824a 0x3ae42f98d5b0b86)))) (q (q (q (w 0x3b0c09b844708ea 0x3b3c32a8da1003a 0xfb44464137824a 0x182c446417f86ee) (w 0x26fc44483750793 0x11f610584f102fe 0x742edc17f1aad 0x21ba309cda110f6)) (q (w 0x16522bcc8fb0af2 0x3aa409b801d0c26 0x31e42bc4613824a 0x17ac121829103ea) (w 0x35ec43585e9086e 0x18b431985f1052a 0x1f6c3eb872115f2 0x170c5e5812b0cde))) (q (q (w 0x4dc22384771ab6 0x3ae47678ea90caa 0x368400e861308ea 0xdd47284137824a) (w 0xaea309c01d1dae 0x22c421e8415882a 0x1f3c3c98b9d072a 0x16643098eb91402)) (q (w 0x21ec2ca84db1ab6 0x7409b8da11d9e 0x3ada309c1251d86 0x36a40e1475b8012) (w 0x15e457a8b070516 0x17c414a886b09b2 0x7d40ff8395059a 0x2e74037862d0c66))))) (q (q (q (q (w 0x1e4c3f68af90b76 0x12e433787cf0fae 0x111c09589e50ca6 0x11a4446871b08ee) (w 0x166443d875b026e 0x356c2e18ecf1d86 0x7430984751d72 0x11aa309c1251b42)) (q (w 0x742ca84ed09e2 0x17c43dd862c8f03 0x2f2c22385e90f5b 0x11d475c8d5b0b86) (w 0x4dc3ad86130f02 0x4946d0801d10f6 0x170c3d686889373 0x7423a8eb91ab6))) (q (q (w 0x21ec3ad8781088e 0x4946d081370c26 0xa545da886a8f5b 0xc0c319857903fe) (w 0x4243908af91b06 0x19bc26c87db0fae 0x10d43d686530972 0x356c2e189b9086e)) (q (w 0x1c6c223812b1d9e 0x1e0420c84751d72 0x21ec3ad81370c26 0x4960928da1003a) (w 0x1d5a09bc1bf1089 0x18fa309c2ad0c6a 0x2a7433f85f10d42 0x19bc3ed87d11362)))) (q (q (q (w 0x4942948ab50b82 0xe7231aceb31272 0x3a8431a8ea3196e 0x153c75985290caa) (w 0x3b1c00e81251d92 0x17c43f4867e8c6b 0x1e06320863b052a 0x134a3d6c1250a52)) (q (w 0x19bc26c87db0212 0x7fc3d685c10782 0xcbc4f744d38af6 0x360c34182c11dde) (w 0x4243908a9d0602 0x19bc26c87db0fa2 0x323c3c085c10782 0x15ec092852909a6))) (q (q (w 0x17043c044d38caa 0x19fc3f389b50cde 0x145c2f485f10f03 0x152c1c9852909a6) (w 0x15347768939111a 0x742a78eb30caa 0x3bd42bd44d3824a 0xd040ce88448f5b)) (q (w 0x90c7778d830db6 0x17ac11387ad191e 0x2a74341867f0be2 0x1f4454c87210d62) (w 0x3a8c2e1866f0fb6 0x19545e58ea109a6 0x15ec76385510a52 0x49431a854f1d66)))))) (q (q (q (q (q (w 0x3b14092419d803a 0x1640148c1089a7 0x67c2dc85bb0bca 0x1f3c3708793160a) (w 0x1664068866f0fb6 0x23ac4768a930e5e 0x23cc47888dd1116 0x7fc5cf419f90da)) (q (w 0x19541a5897b11ae 0x242a2bdceb51bfa 0x15ec4c488651606 0x34fc13682670652) (w 0x70c05180c90c7e 0x4942a8854f0a52 0x10b4653426d803a 0x1d540f1832d18fa))) (q (q (w 0x9b45848da903ca 0xf4c1d4841d033e 0x17442e080750a36 0x4242a7873b0d6a) (w 0x1364221803318a2 0xfcc269839f0a2e 0x153476f83930d7a 0x3b4400e81250a96)) (q (w 0x2de41ce419f833a 0x25d44b889691ce6 0x7c40f581ef12da 0x25f438188d884db) (w 0x15ec48589891306 0x79c1af824b0652 0x31c1e885d303d2 0xe4c2a881c30146)))) (q (q (q (w 0x1534294854f04da 0x49428d801d0a96 0x3b44221810900ea 0xf42063c43d07e6) (w 0x2c2409c81e10ba6 0x31c359413989b2 0x1364019813907a6 0x10f428b83f30886)) (q (w 0x9b42a58393073e 0x14a42a78bcb17de 0x134c0ce8ed1033e 0x1644092801d0a9a) (w 0x1c62063c125003a 0x11d476c41398696 0x21ec6d08125003a 0x106c444419d818e))) (q (q (w 0x39441cf8a5e833f 0x49400e8475033a 0x31c3ad887b1b42 0x1954641839c833b) (w 0x9b62e181250a52 0x3aa452f85610e9d 0x3684092801d04da 0x31c761875b10f6)) (q (w 0x740ce8eb90b22 0x31c6ad8ecf024a 0x17c432a8780833b 0x14a452f88891d52) (w 0x1d6c43d8475024a 0x9b6063801d1b42 0x179c11f82431c35 0x2d2419b85790652))))) (q (q (q (w 0x33cc32a8195037e 0x4942948ea9193a 0x1d6c43d888d08ea 0x368435e8389003a) (w 0x3242c1423f818e 0x8fc6f287770506 0x9b41c4839f0886 0x7423a88bd111a)) (q (w 0x3b3c3ad887b1b42 0x215211fc0c71796 0xb3418c83411b3e 0x1e1c3cf8ada84db) (w 0x15e4121886b03fe 0x17c42f5822704da 0x1e4c54e87950cfe 0x1f3c3e88a990d62))) (q (w 0xf2c465866f0fb6 0x297c75485590caa 0x36840928529003a 0x170c3ad812b10f6) (w 0x136c0c71d72 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,1835103),(22,11677712430),(33,1013422079767593006),(34,76473450448213247966970050),(35,3468235611326772355086),(37,4868313157844931288909540452597894),(39,4239536166933935209913535662506119),(54,16616688715103144019930474951534026758),(55,13651113095330943262770),(56,47193029763942231168648880212066566154),(57,1135020363647705166),(60,986399379740115086),(62,100949106390483070995275783),(78,114363102011527),(89,932352336927637648),(93,1666400589322010674),(95,82215848109282772222312456),(96,109415461452963107158966287),(99,14698135647),(103,995415928333394062),(121,3166841946425577600608726120151796729356886022),(123,126034796609695310135140377),(128,9335133493863080427692),(131,134700644655253),(140,68917073748282960456048834),(146,14765244511),(149,119857371406390),(155,1013396787307986972),(156,14020088508102268911645),(159,123615100178952994481725446),(168,117570471193471488694116358),(174,1825580289944514897476308764278790),(191,8670996659068152176843),(196,990912328102273181),(201,1085481323139809415),(206,15704768607),(207,8892357585753039544520),(226,139104060407989),(230,80273610948643),(235,873790146729820294),(236,873792345753075846),(237,873796743799586950),(238,124804368777350),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(249,107214464712872),(258,10846928735012546469894),(259,10847144907794660253702),(261,1085491220020134095),(262,11275657350),(267,3416427),(278,255036806729867552987176779793),(282,10994520702001000833034),(283,2150183021712667094620374800023562),(284,10994736881380184383498),(287,132506923024479),(292,837765199746654346),(293,1053937981860438154),(294,1053944578930204810),(295,1053944579064422538),(304,1032476148866230692937556271121),(305,1053939631262097546),(306,9335137998015013798062),(310,4868360205006848585044549052457055),(324,792729753094307879),(326,792729752825872427),(332,120410080493715),(334,32989308600346),(343,2271877479334687806636249575604240),(348,5132029044302060292531397067882630),(349,139104060408025),(353,170157800717126471842226497721177003540511),(357,2028404386284037923462673126735878),(361,11289668611578937106450),(362,11289920815357093109778),(364,12483723443),(365,12081062034),(371,130307833077937),(372,15385107008019447037972),(379,130305953980587),(387,1515672),(388,21475221521),(392,7505387856700126030729720984199195),(414,960671695881713977011655163933),(415,117570471175457090184601610),(422,2515266397298923014271456770277404),(427,139104395952333),(429,138551150198940),(430,4243233078744483151910),(432,21476286524),(437,80273610948675),(447,14794739153262386675778),(450,508936997818458150),(461,1468216364308684806),(462,14020088509202183315548),(467,113263121064070),(477,2271889873848535090615370251567138),(479,7416487435122425118868),(482,1139543212648243401),(483,132506990485680),(484,72846525446943617962418370),(486,134706013634740),(490,2028466290842674116885172300431366),(493,3187027),(495,2974031),(498,12175256455500821782538),(499,12175328513094859710474),(500,62128917299288),(503,1139539913509396685),(507,8117553796213143863435),(508,1053962173398221003),(509,981897982156300426),(510,1053955576194228362),(511,1053962173263995018),(516,68727194976316),(522,1139531666568093899),(524,76472970819353783857455298),(531,78618302996522),(534,517946946456313878),(561,279805582408141229216474734598),(565,76473229087284363116740802),(566,8412670175645416308881),(569,232760536037143348928926007322),(574,72846451628440476129558735),(578,2515266406971510306941989988876316),(580,120410080764051),(586,1522266157712302098),(587,1522279351851835410),(590,990912328840241299),(592,119860996235410),(602,21475860539),(605,7859263338288086687922),(607,68725986779167),(631,1026940025743884441),(634,11843372707404541722672),(635,8412728726838417309849),(636,132505111232617),(637,30226650790620134361333778),(639,68727262249020),(640,121506236194840),(641,9335137992516986142927),(647,57491443542417847953778846112267059206),(658,990912328102002771),(669,123315045737123898500644930),(670,123314123386407213708361757),(672,534848736662707607055363031176),(676,508960090515767375),(681,1139531116543705242),(682,8412710713539151020189),(684,9298240006267967611082),(687,8412728729037172129949),(691,9335079443521531822237),(692,307042983687456028022492430370),(693,76473265980763713637466300),(696,3579082731499056414746),(697,193520556695625),(698,6510051359),(700,981886983952130106),(702,14462679751585358790686),(704,8892357580805304344770),(709,871585958027251676400140951646),(710,14698438810),(717,194620672491619),(718,194621209395299),(719,1058460275534192779),(729,500916249433730844048614312445708524388418),(731,129207784038539),(743,13282160193960348811304),(745,16108036264),(746,15638003880),(748,8458074324795659913752771180585042),(749,8670996659068152185039),(766,309520375071023889232731373602),(768,2535581007851665260734022372622370),(769,14905473674646081077292),(770,6973711486325084610614),(771,13429788193594314162220),(777,563012083009585169),(780,2821362809797123792596808027866002994331402335),(781,1135039063399416012),(782,1080994218401956012),(783,1135037413930541228),(784,9298240006267967209642),(786,4612122917624927969328),(801,139102985633880),(814,1062978718233125003),(815,716158662817660982),(817,7626493054561326145319271622123554),(819,16913440948),(820,42041703726902669503478370498405171344),(822,25233760344),(841,3539038),(842,14351864145614343323654),(843,1058466323049865370),(844,14499438098204019736582),(845,206715971444761),(846,932341891634348167),(847,14315123789751604543522),(848,2621617),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,8633918497494601515146),(853,8412728727938801459403),(854,1058466323049431179),(855,3514655),(856,3547451),(858,9298244509318241714379),(861,1582191371073917348503010435743750),(862,132505044336841),(863,3481873),(867,8892375592454631850127),(869,3514649),(870,3547417),(871,51680335159311),(872,131953073455153),(873,3416349),(874,3514653),(875,9298240005718412034128),(876,264947581558443103175456276494),(877,11585073224686030372890),(879,37783175123059703584325706),(880,3547423),(881,14499591230488700059682),(882,12212194965348715659298),(883,2515266397298923009767857142906908),(884,14499591248083033849922),(885,3187043),(886,990912328437547147),(887,3186983),(890,3350823),(891,3186987),(893,986391685037965469),(895,3187015),(896,131951059410991),(898,1914089222441615402),(899,423364206314962958),(900,62569364541482774636650513),(901,76473450479740094625972418),(902,3186995),(905,3350835),(906,3219787),(907,51681006321693),(909,8412728724089973891266),(910,113812541005919),(912,3547447),(913,1139534413400612981),(914,102816283836459),(915,76169226528751006384357530),(916,1396172513025081391),(918,8634121175970641477738),(919,8389566518),(920,80273610948709),(926,62129386946608),(927,14647165200672710262850),(928,2028448957264014187361744988487686),(929,3285329),(930,3318099),(931,14942313105852063088706),(932,711649014735487006),(933,15052993570294320398402),(934,80273610948710),(935,8634058125577939419337),(936,2621629),(937,1837511533753065478),(938,80273610948722),(939,13577366650333239574576),(940,1080944184179867760),(942,9335079442422489530507),(944,481935193277063182),(945,3514703),(947,1058448728716075162),(948,702641815480746012),(949,3449191),(951,1053922586415644778),(955,1139543212648317098),(956,226515570262104),(957,3514715),(959,111838108835827811588194388),(961,15637995687),(964,3514721),(965,1139526716819398811),(967,9298244509316631060680),(969,3383655),(970,1711436585595797564),(971,114363102093451),(972,2213875027614258929690),(977,68917073748282960992862402),(978,463901001410535446),(979,1026942225236975816),(980,936862535503962271),(986,33067857343278268256500813882572209388418291269666),(987,9298244509316631068872),(989,202876875669608),(990,1058448728715903115),(991,7785480286),(993,114363102478537),(994,120410617782426),(995,120407194755214),(997,1058470171944280203),(998,1026919683100868776),(1001,1080963428250878096),(1002,8043708259925653831730),(1006,21475319837),(1007,481935743771099215),(1009,76170591758937147002568764),(1010,1085489020191482032),(1013,8855364980473217138780),(1014,3383667),(1015,563013732344250460),(1016,3440734),(1017,3473502),(1018,132505715417264),(1019,259998541189180248672323338274),(1024,8633923006042299809964),(1042,684627416971264024),(1060,1053958323832209555),(1076,29058629680),(1077,981880386882363438),(1091,1008908581313675322),(1092,1085497267870892232),(1094,1026944424662892738),(1096,87421308977176),(1098,282270278373146871828672757766),(1099,1612345298024587305),(1101,1338782651207984607975840436797446),(1103,8633913992245169840270),(1105,8412728729038447247554),(1107,123615100291544634567647238),(1108,11585073225236054728730),(1110,8670987639222433071242),(1112,8634058125577939419334),(1114,9298244509318241714380),(1116,13208332681419164295238),(1118,1085496717980852429),(1120,14315123789751940145186),(1122,122407096840658888262115334),(1123,981897980142149678),(1124,981897978128883728),(1125,68917073725758914401157277),(1126,13429788193594314203180),(1162,12685041810),(1195,9335061411529963667552),(1221,138554571997272),(1222,13429788191944845393964),(1223,21475319861),(1224,196819561537603),(1225,196819561537571),(1226,1026942225639678146),(1227,113813011112078),(1228,1612398074985767010),(1229,13577587343757813801040),(1230,3383583),(1231,1445707159513022486),(1232,932356186829086879),(1233,123152886472800),(1234,11142315338119445266446),(1235,139100838338653),(1236,1080987066072694873),(1237,1288079525166702614),(1238,103366643605651),(1239,1630397080533745738),(1240,3547457),(1241,3547184),(1242,3449209),(1243,3088705),(1245,21475762193),(1246,8264979067335235330075),(1247,1085491219147604166),(1248,3383599),(1249,522470889397911640),(1250,4169428084752600211473),(1251,1657386792259280913),(1252,1396179110094872614),(1253,3506270),(1254,51679127093270),(1255,51679127060494),(1256,3383390),(1257,7785398360),(1258,27649237009),(1259,53332622901328),(1261,3383611),(1262,1080943082252017745),(1263,2028448957264014187371642338213922),(1264,3481959),(1265,711652310518538270),(1266,9335151511563212128460),(1267,6899884008966661201934),(1268,26391433527310),(1269,96218677321870),(1272,15839617219),(1273,125908712800351),(1274,96218677174414),(1275,8043708237934213775455),(1276,8892357587952331268290),(1277,1058448728514674830),(1278,11142297321521979711530),(1279,119860592631862),(1280,206715770167384),(1281,21475762223),(1282,13651108582383788974135),(1283,8855419025868775497821),(1284,3948013091778682150929),(1285,26391433527334),(1286,1080949679992578107),(1287,113813011087375),(1288,1441271737995706427),(1289,981897978665754648),(1290,932341891634348191),(1291,1288079525166702606),(1292,1666430276136091730),(1293,3375152),(1294,15089999657227509891106),(1295,4612194984014522048529),(1296,508966138500808752),(1297,8892375595203142484102),(1298,1062978716488294539),(1299,28411527860067136033734670),(1300,10551974489564368805902),(1301,1139544861244612796),(1302,8670956116773820547207),(1303,481918149437308975),(1304,68723436568618),(1305,1139543212648366288),(1306,7490080713748104462364),(1307,648548036309671951),(1308,1139543212648317130),(1309,5866708683518101602350),(1310,14832771167),(1311,3481935),(1312,3449143),(1313,1135002771461660718),(1314,4612194984015260000273),(1315,14905419600110645796898),(1316,3383643),(1317,2892123),(1318,986403780672577695),(1319,2312442300355490579888528234397714),(1320,707150362641645626),(1321,981864992377716826),(1322,1134987379708313724),(1323,1008886590141939808),(1324,837749804301860922),(1325,68727195025496),(1326,193520556769360),(1327,9335079445721964413122),(1328,1139531116141191322),(1329,6510313560),(1330,3481903),(1331,423388948615282714),(1332,13355924648406880313355),(1333,113813010702478),(1334,851283146058317978),(1335,878304192523108507),(1337,70730278001252019864174786),(1338,14765744323),(1339,102816485294234),(1340,13651108586233153658962),(1341,3383607),(1342,1711436585663037499),(1343,7785349180),(1344,2629943),(1345,30239791300630),(1347,16980418780),(1349,21475860509),(1350,1693529398732095592),(1351,7584071727),(1352,6308724784),(1353,80273610948662),(1354,932332544376094859),(1355,3800452647788931833870),(1356,3547439),(1357,9335079443522806939842),(1358,3416445),(1359,32438948700186),(1360,932341340804694166),(1361,932341891634380959),(1362,13356005721448725102666),(1363,14315123807345938333762),(1364,16980418748),(1365,53332622934096),(1366,986391133402873998),(1367,104576031414278396255133725),(1368,842260551895662682),(1369,1058448728581857446),(1370,76171219020335037466517712),(1371,130303873360014),(1372,103366643630131),(1373,1139534415481421978),(1374,3383631),(1375,2892111),(1376,3416411),(1377,134702725243050),(1378,98967590600758),(1379,10551960980964509982742),(1380,1139540463198052540),(1381,131946764484656),(1382,990912328639307915),(1383,138548934582331),(1384,68725785362461),(1385,102265051201597),(1386,102265051299901),(1387,1135002774078464046),(1388,1135035759427665981),(1389,1612350795918393382),(1390,1288079523287638030),(1391,927821796849270862),(1392,103915594293390),(1393,8633787858466026315806),(1395,8634085096041432768608),(1396,1139531663749259406),(1397,129207784136843),(1398,12765709902292852490266),(1400,8265123215508995563547),(1401,842269899086766219),(1403,132506990280872),(1404,3481969),(1405,1135030266030686301),(1406,1139539913106604205),(1407,1135039063399211180),(1408,1080987070167130256),(1409,517946396431851542),(1410,3383659),(1411,1139540462862295197),(1412,8412661165696778182803),(1413,1058466322848465038),(1414,16443408563),(1415,1139539913106481325),(1416,94905289007684416478355482),(1417,463901001343180814),(1418,76171182131347188388020378),(1419,118760544583763),(1420,118757322809415),(1421,990912328639144083),(1422,792729753027223687),(1423,3449203),(1424,7969930299079226622057),(1425,103366643843242),(1426,76472970792326687528386754),(1427,115462009700441),(1430,423381797762678801),(1431,3039553),(1432,114363101986951),(1434,13577312604388730871887),(1435,1134993975368638494),(1436,13208332681418425950255),(1437,1139544862318485724),(1438,14497112214),(1439,139102986346675),(1440,139104395690157),(1441,175938840789109),(1442,1135028614817284268),(1443,2069053383298060412922936460328966),(1444,68727262117948),(1445,68727262117917),(1446,517946396431851546),(1447,990912328639144095),(1448,423388396711567382),(1449,3407966),(1450,563003286044213277),(1451,76472970792326687863947406),(1452,1058449279075868826),(1453,113813010628743),(1454,1396172513025056790),(1455,68725987041368),(1458,1085463729074946190),(1459,3481963),(1460,96218677100678),(1461,423370803921633306),(1462,120960977551507),(1464,6980091992),(1465,62129319952472),(1466,1135037413930401964),(1467,846779546699251858),(1469,563013732344332380),(1470,986402131606552718),(1471,8633913992795529773222),(1472,517946946456313882),(1474,51680737902614),(1475,1058466322915647623),(1476,4612194984016132948048),(1477,3416435),(1478,1950088878576943126),(1479,936862532081139847),(1480,1585329197751697487),(1481,2028404384168011861222355525255174),(1482,2170465435547780508135207559380998),(1483,130307229155533),(1484,206715904262229),(1485,94012271190042),(1486,1612350795918622790),(1488,986403778591932555),(1489,1441290430901878830),(1490,87421510336535),(1491,1859783),(1492,8633913992245169733770),(1493,842271548018737298),(1494,68723436503066),(1495,76473265962754263198695580),(1496,94904624852840169098043423),(1497,936862535235526815),(1498,1058448728581857422),(1499,12765561280205473407007),(1500,9335137998014477091017),(1501,1914091971287842864),(1502,3088444),(1503,121502545199184),(1505,121510598279222),(1506,1288072926217846801),(1507,770096),(1508,68727262085179),(1509,227),(1510,1135039063399309484),(1511,1053937981860438159),(1512,123616539322239865447612450),(1513,62129319903279),(1514,132506990542936),(1515,70730204160228680669446282),(1516,68727262085149),(1517,120960977158227),(1518,70730278001252020065517762),(1519,8855491110951476633678),(1520,132506990485703),(1521,770108),(1522,132505111232621),(1523,132502963167313),(1524,563013181447208989),(1525,1630361895557636173),(1526,247606446115881703097323814922),(1527,76171182131347190535807180),(1528,76472970796835235964665951),(1529,7158129430352400441490),(1530,102815746965650),(1531,68725785452592),(1532,12765709898993713274909),(1533,277331515939597768003812868140),(1534,517249969260297448407461202620828797698114),(1535,120960977158219),(1536,1139543212648267957),(1537,139104060408020),(1538,103366642786331),(1539,1062978719844114637),(1540,7383693401798483610300883088785451),(1541,70730204160225930347012234),(1542,34458075586179676921987090),(1543,1085496717980950733),(1545,842260551895662646),(1546,71032730812578761746538634),(1547,61479147849322818512665291973406031938),(1548,522480785271013458),(1549,76171182131347189529133243),(1550,932341891634348177),(1551,15637733510),(1552,1139534415480660029),(1553,103366643761299),(1554,123709353738286),(1555,1085497266528559277),(1556,76472970792326687394119834),(1557,117269494126185788209430562),(1558,1139534415481471184),(1559,132506990280785),(1560,10551960978765486702617),(1561,130306826453197),(1562,8412701700842472407194),(1563,986391685037899935),(1564,21475860533),(1565,43433863667734),(1566,1103511116020621519),(1567,1630433368712503394),(1568,16443138194),(1569,13651153627726985224245),(1570,132506990272685),(1571,9335115471769533120691),(1572,896344759033901351275193958474),(1573,1135011021960085660),(1574,30226244894692669781499910),(1575,15089945614031377539106),(1576,873796744135131270),(1577,68916852324294334302339214),(1578,8633913992244431536262),(1580,3367548648892260790728930442054176270729756678),(1581,102816082509963),(1582,7158124910807975280774),(1583,113812541137055),(1584,114363102257291),(1585,11142297321521979711502),(1586,62265952296756033513513011),(1587,1053941280395296874),(1588,1860096054423994406),(1589,1058470171944542378),(1590,1693476612979171424),(1591,2089335797133173826439968242941962),(1592,13651113095330943262802),(1593,11031603344631304355874),(1594,72543814313632103021019278),(1595,1878064824006098994),(1596,1396179110363324454),(1597,29922832695026112912244742),(1599,11585325457051824382007),(1600,15369633904),(1602,206716575572072),(1603,9298244509316563935374),(1604,1135026966690177119),(1605,129207784546474),(1606,8892344068353730928655),(1608,12765628834750780792858),(1609,1008892086827352125),(1610,1135030261869445181),(1611,7600896314770914394139),(1612,8855274911783164182555),(1613,1085496717980688557),(1614,623989789920938291659305222299),(1615,12322934001327489499150),(1616,1441238752647159838),(1617,163425616307353245215308726278),(1618,98967590600818),(1620,8412526042313250930856),(1621,8707709930654252056605),(1622,7158183480145401471146),(1623,14832787611),(1624,16443482292),(1625,139104060145844),(1626,231454983200871),(1628,9298244509318241452204),(1629,842260551761551502),(1630,7158151948349799022735),(1631,986399381686542483),(1632,102816753819818),(1633,1139513522142945450),(1634,986391134476787871),(1635,139104395583661),(1636,1139539913509036205),(1637,96217939001479),(1638,842269349196808334),(1639,1080977169931051089),(1640,9335151511563211866284),(1641,1008892088639234076),(1642,86447494243346119557873678),(1643,72846340947976033335263408),(1644,8265123232005697019962),(1645,1139543212648366256),(1646,12322906976431257542726),(1647,827014676003563426205791600654),(1648,8634062630277010899082),(1649,109412078534791),(1650,138552290484302),(1651,1053911040134094957),(1652,138548129734672),(1653,114857251004273410274328636),(1654,63229100056630),(1655,1139542662825058485),(1656,1058470170803527855),(1657,1135028616763613340),(1658,96768768532615),(1659,1085496717980590253),(1660,1657386792527913008),(1661,1657386792527913007),(1662,12064621012759039246370),(1663,14832836705),(1664,72846193360509896266252482),(1665,1139544862318485692),(1666,8892326058356624605360),(1667,990912328639144093),(1668,4243233078744483184682),(1669,9298140884736309698590),(1670,1058466322915647630),(1671,1080981022584717456),(1672,96768768655499),(1673,792729752825061391),(1674,128104850071694),(1675,87421510377614),(1676,8634058125027780444298),(1677,842269899086880907),(1678,58639839069350577686372486),(1679,1080977166776803382),(1680,927828388281180175),(1681,76473450407667105881620661),(1682,13356040359),(1683,8634067138824709456076),(1684,8707921672962785788108),(1685,1080994218401956011),(1686,128657693171867),(1687,76473597954592049942847644),(1688,9297996768449997275194),(1689,87421509361679),(1690,13208386729564038815782),(1691,71032804604059206437519502),(1692,18777556488058129388781529378379333666),(1693,9298086833846011830353),(1694,7600761199081552486428),(1695,9298244509314483323048),(1696,16175112368),(1697,138546787524713),(1698,936862535235526801),(1699,8707921672960638042284),(1700,1085481323139948679),(1701,8265069165717538734161),(1702,7651336297),(1703,128650444619881),(1704,4624869764775942602002249773301894),(1705,13355924648408021327914),(1706,117111814414470),(1708,8043492070650799120522),(1709,119857371463775),(1710,16913309813),(1711,1135006073687965813),(1712,1062978719843836079),(1713,1026919682631073959),(1714,927820695726858321),(1715,138554572185712),(1716,950362888018804883),(1717,65893947393870761792094364),(1718,206715971575911),(1719,8670843516337842946223),(1720,1135039063264878779),(1721,1085463728873414798),(1722,18777373921608059924081185396179214370),(1723,1657454966879428712),(1724,9298240006267967250602),(1726,120410617364555),(1727,114363102224523),(1728,66195846802871445708161179),(1729,1396179110363324438),(1730,1139513522210095258),(1731,175930249445405),(1732,846779546028318867),(1733,1026919682631098536),(1734,113254932537383),(1735,981870484633411611),(1736,86446239585475346231975950),(1737,981847947866824794),(1738,8265123242997524987979),(1739,927820695726317583),(1740,67707889381477186628796509),(1741,98967590600806),(1742,70729023428980979902242951),(1743,711654509138894875),(1744,119860593147999),(1745,6862891406993494630427),(1746,86441664356074460052430873),(1747,175929444237359),(1748,873792346222944394),(1749,792729753027199111),(1750,122408351372412926619615298),(1751,747805852612901954708832616486),(1752,1139531116342124698),(1753,10847144907794660253719),(1754,8670956117324985655441),(1755,1914089222441812010),(1756,932341891634380939),(1757,1058466873409659027),(1758,1085487920612253835),(1759,16616688732437931716369072554770653190),(1760,1085497267669303441),(1761,1139539912234213546),(1762,916177787546131378790954582034),(1763,96217401974833),(1764,10671562847),(1765,96216797290539),(1766,96768768655375),(1767,792729753093464079),(1768,1085495067035623600),(1769,122406174417886809864421391),(1770,9335137990316754706608),(1771,15637733519),(1772,68917073743777711762563266),(1773,10884029392041627942946),(1774,1139543212648267893),(1775,9335115471767922368667),(1776,436900847009005597),(1777,100948885029553636389298190),(1778,1139543212648169648),(1779,3039280),(1781,1085495068646301872),(1782,581900735574761486513669161099),(1783,1085497266528444561),(1784,139104060121269),(1785,27649777711),(1786,936862535235256395),(1787,113652235435006656753975369),(1788,10551947481162623344671),(1789,72846377841457033391915177),(1790,138548935041052),(1791,932356183070220359),(1792,21475172369),(1793,927827293534535741),(1794,14955417426364607916704153666395979791),(1795,932341341542989959),(1796,6308618257),(1797,8043708236831950323793),(1798,9298140900131283918875),(1799,62128715694127),(1800,9298140877039728304144),(1801,1135039057962598461),(1802,8855419025868774957083),(1803,13466420430076284846086),(1804,1053962165746786371),(1806,1932094270001618958),(1807,436900847008981018),(1808,981871590655615111),(1809,2535548817784198423396314847182882),(1810,837719562094108699),(1811,14462490561363849658374),(1812,1441254145810104433),(1813,8264983604474263158880),(1814,1080962878159519856),(1815,539769061058762446553242501160),(1816,594245071879327059109264850984),(1817,936862535504150543),(1818,104576031436796394391986205),(1819,1026919682966642856),(1820,1049464069583937707),(1821,7018293135022669957784852675117087),(1822,108203104088588605979025455),(1823,1693485413769838650),(1824,8855491099955487432747),(1825,1135039055009661016),(1826,7600896314764337471503),(1827,9298240005716868702286),(1828,106393072869272050417254492),(1829,1134990677303369817),(1830,837753100084912186),(1831,71032730817082911062605962),(1832,8892384605701536342214),(1833,8043618171433854951451),(1834,13651725653608265285682),(1835,86446239585475346231975958),(1836,4612208498113751269468),(1837,581900130890490747562029564038),(1838,76169927396920719559073873),(1839,8855139796093801996316),(1840,5387070839946763657315),(1841,8634085101539662078048),(1842,76171182140359338062487722),(1843,981870487519322139),(1844,76171182131326297667141807),(1845,122407908650548009959440401),(1846,2129908049421764597128621059309602),(1847,59485062437019639940388342522091995207),(1850,289712729499793042214287368198),(1851,9298212923639857995875),(1852,8633913992243559088167),(1853,1612398075589746786),(1854,5111761502371808633840335143911558),(1855,1360149213027319846),(1856,990912328437588107),(1857,9298240006266692165771),(1858,76171182131347190535807123),(1859,7637740263871517638790),(1860,626466576730749234180510990490),(1861,6899798441129537486876),(1862,12684369951),(1863,29059063855),(1864,1441283832623792187),(1865,29058523153),(1866,203417369329699),(1867,175925820284971),(1868,72846193301955953345216706),(1869,8043721780623295242378),(1870,109412029908202684592807978),(1871,70125999567891541779857544),(1874,68727194976285),(1875,1135002774078685230),(1876,1135026963469008991),(1877,119860592689247),(1878,1080983771161690207),(1879,981897978934190108),(1880,76473266012298258220015771),(1882,9297996768450601451612),(1884,1080983767940464735),(1885,62129319837744),(1886,76472970778814789000380511),(1888,29058621469),(1890,14832836703),(1893,13651540937845836177511),(1894,13873086529708101525584),(1895,119857371562079),(1896,13960339651),(1897,1135009371148566616),(1900,623994626214566608678711591119),(1901,9297996768450601443420),(1902,623980418458160753677737967708),(1903,16175112400),(1904,9335137982620106244191),(1905,128106930692230),(1906,981886979724140602),(1907,981897980947456058),(1908,1135026966690234463),(1909,120960977428627),(1912,8043428996612488831055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577981 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c58a82430da1 0x2d2419b89b10af2 0x19540df866f0fb6 0x14a47548cf3193a) (w 0x13c41c48387024a 0x2c5a1e5c0c7003a 0xb346c1864f0212 0x35aa20dc0c70256)) (q (w 0x134e12185eb0d0e 0x3a3c435841b0af2 0x1f6c3e787210fda 0x170c0638ecf0cde) (w 0x106e092801d0aca 0x7fc63c8a7b1be5 0x15ee0638eb90256 0x313c317840d0c65))) (q (q (w 0x13ac3b9877506fe 0x264450081c3025a 0x1e6c3e087db1326 0x4942b283a90afe) (w 0x106c32c86570b52 0x3ae421e85c30796 0x13c42bd886b0146 0x9b41cf8443003a)) (q (w 0x2f2c6ad819d047e 0x70e0638da11d9e 0x28c0e189b11c51 0x110c2bc857b10d6) (w 0xf2c2b28da1073e 0x356c75c85c304da 0x3b3c5e5819d047e 0x70e092801d018e)))) (q (q (q (w 0x1e6c2dd86450709 0x3ae409581ff1d1e 0x134c435412b818e 0x159420d81c30256) (w 0x13c41cf843d0796 0x3684092801d04da 0x3ae42e18bcb1d9e 0x31c6ad819d047e)) (q (w 0x31e092801d0b22 0x25ec42e8ea512f9 0x359c7098a7e824b 0x4ae00e80c70366) (w 0x4ac50089b71c51 0x7406381b90366 0x5e40e1ced3033b 0x8fe00e80c70366))) (q (q (w 0x9b615684571d75 0x23bc47088eb100a 0xe1600e80c70372 0x26144308b4d120d) (w 0xf2e00e80c70366 0x25ec42e8b4d1205 0x106e00e80c70366 0x134e7748c8917b1)) (q (w 0x24007801313ed 0x15ee30a8bd48af3 0x1ce422b82ad1775 0x29fc1b18ce519d2) (w 0x3b7c1e48bd48b07 0x11aa1e4c4db003a 0x8fa235c4ed150e 0xe3c6198bf11112))))) (q (q (q (q (w 0x148453a84db1a4e 0xf240e1423f8996 0x7406381b309b6 0x14840bc823f08d6) (w 0x7406384cb14ea 0x170c1568a208387 0x15ec15d8ead0be2 0x3abc464888d09a6)) (q (w 0x70c4f985791d56 0x136c06381b30372 0x2f6442d41c3803a 0x253211fc9751aba) (w 0x386448642bb8aee 0xaee15d893c8793 0x70e00e858f0385 0xd2c53f8ce70b05))) (q (q (w 0x15ee00e80c70372 0x2e6431886591a71 0x2be42e685cb0ce2 0x1cdc39c873d136a) (w 0x250c15689bb08ae 0x22ec4978973103a 0x4ac2bd89891306 0x18be00e80c70372)) (q (w 0x17cc2cd877f1301 0x2a9c27f86eb07b6 0x18d62d2866b0b86 0x339c32a8d650c59) (w 0x248c31a46b38cde 0x26ec22b84f48c6b 0x214c3fd885f055a 0x2d2227ac86110ca)))) (q (q (q (w 0x72381c34b1aba 0x271c67447198b2a 0x160c27f866b19ca 0x160e00e80c70372) (w 0x216a38cc1c30e31 0x2c0a381c9750e06 0x29643b48a930212 0x2cf4496858d1562)) (q (w 0xe4c004800f0026 0x154427e80c70e06 0x1c64294854d0a96 0x722a6c1c3003a) (w 0x70c2a6873b985a 0x1d6e16280f68a9b 0x244444e89510c02 0x138427485390b9a))) (q (q (w 0x322426986830cde 0x26d439a8a9d0696 0x3ba44ff8a8b0e6e 0xd2c6448b488c03) (w 0x1c64294855f1d5e 0x27cc2bc8ebd1dd2 0x70e00e81c30a9a 0x1536477872912f1)) (q (w 0x216c4098a451901 0x1c664a4896912ea 0x359c4c08a4512a1 0x1ca66fe865519d2) (w 0x21742f985c316f5 0x2d241a58e1310be 0x80c2dd47298e52 0x166439984630f26)))))) (q (q (q (q (q (w 0x261c4be89bb1a86 0x25cc4798983103a 0x3b6428087291312 0x6e40d9841d0a52) (w 0x1dce00e80c7036e 0x70c3c0c4cd1ca1 0x207436f881a8f0f 0x1ea44dd83d3102e)) (q (w 0x2f4c3ed8ea71362 0x4943c3812b1402 0x6e43b9859509b6 0x70c063801d0366) (w 0x6cc0dc8718824b 0x49609280c7003a 0x1d43998c69087d 0x23540ff8b130612))) (q (q (w 0x105447780c70f52 0x25fc40c89790b32 0x7406381b9130a 0x1d1c13081de882b) (w 0x172c2e68b990cb2 0x22ac40a897b11a2 0x19b4339885d123e 0x1cdc4da86711402)) (q (w 0x98636883670e6a 0x3174550817118a9 0x2ecc63083a5099e 0x133e76880c70162) (w 0x9844bb8bd311a5 0x10047708415099e 0x136c44681b30372 0x31c00e8a5f1d7a)))) (q (q (q (w 0x98609281c31da2 0x118c10181131505 0x6e441c8813055a 0x1684063801d036e) (w 0x10562cc840191d2 0x25c4770896512da 0x1074092826112d2 0x1ca2092c1c31da2)) (q (w 0x21844c3894f0a72 0xe942f38b6884c3 0x31c0588bb30f52 0x1b7e1a58cea88c7) (w 0x1d40d681711215 0x7fc589812718f2 0x31c4c4897d14aa 0x19fc36f8dfc8e33))) (q (q (w 0x1cd453d8a9d0e32 0x1fea36fc3090e66 0x1dce674881d1696 0xe943c3c12909b1) (w 0x1cbc33f479b818e 0x2a743cd86df11e6 0x118c02183090e6a 0x22241c985f1096e)) (q (w 0x3af43b9859f033e 0x6cc0dc81c31da2 0x742ca8529018e 0x2b3c485419f824a) (w 0x80c6fe85fd01e6 0x26443378cf90b46 0x2be45ce8adb1326 0x1ce43c986d3136a))))) (q (q (q (q (w 0x13a439987350e6e 0x67471485c3055a 0x6e43b9841b0796 0x3ce00e80c70366) (w 0x3cc479872f1d69 0x3ac17d8d8b041e 0x90c0d6835b027a 0x31741ca84d7047a)) (q (w 0x3b440588bb316d2 0x6dc18381b30b3e 0x2172079c01d018e 0x252c0cec97b17d2) (w 0x17ac113827903fe 0x2f2c36f87190be2 0xd9c3998a7b1382 0x23c45f4884c85f7))) (q (q (w 0x10c17d88f311c6 0x130c26080f30da2 0x1e9c209879b0726 0x167c3b9819f0ab2) (w 0x14040dc81b30a52 0x742ca80c7036e 0x3b4475e81251796 0x27f446740f38386)) (q (w 0xd644e082270486 0xab434587330bd6 0x204c716856d1376 0x16bc4748edf12ca) (w 0x16c40f7838f0722 0x2f2c07981f103d6 0x742ca81b30372 0x70a079c125018e)))) (q (q (q (w 0x31a0cfc01d0bb6 0x204a17dc01d0372 0x1f6c4d882fb1376 0x3b7c71689651402) (w 0x67c0f881eb03de 0x3ce09280f309b6 0x228a092c1e31cf9 0x165429485510e06)) (q (w 0x70c768801d0e76 0x6a421f419f81e6 0x31c28f85230992 0x3b4400e86ab0f46) (w 0x3ce0cf80f30386 0x100415e864112d9 0x10744b484cf0b32 0x16b44b281ef03d6))) (q (q (w 0x11ac00e80c70372 0x3b144b881b3047e 0x740cf84db01e6 0x3ce0e18ed1018e) (w 0x1e1a0cfc72f11e5 0x31c25089f70746 0x70e00e84f10712 0x2c4c2df85991b2d)) (q (w 0x15dc4a8423f83fe 0x108447c42fb9282 0x1b40ef80c30456 0x308c008807505ba) (w 0x89c15a82930d46 0x7d40e7820300ba 0x177c2f088c70b4a 0x8fc2dc85bf112e))))))) (q (q (q (q (q (q (w 0x1ce43c98b050d7e 0x17c434383670e66 0x288c5f0829504d6 0xe2c1c483950782) (w 0xbec2cc88c913fe 0x17606880051d56 0x27fc63282cd1dc9 0x1f2476088fa8187)) (q (w 0x30c3ea86510aee 0x3752061ceaf049a 0x30c19683270506 0x3bc0d680b7198e) (w 0x17426c848d01da 0x31c0e18005024e 0x3abc679801d09e2 0xbec2cc85290792))) (q (q (w 0xa4a02ec2bb1d56 0x231c0fa8227014a 0x2c1411f85bf0bc2 0x17c41b387330f26) (w 0xf045118be1052a 0x27fc1c480c7072a 0x3aac17d85991192 0xa7c3d240c38006)) (q (w 0x2c0c7738c5b118e 0x30c26c8109034e 0xaec02e800b0942 0x3abc4ff83891772) (w 0x33cc75582fb1192 0x31c2ca81b90366 0x17600e80f309e2 0x16642fb889703bd)))) (q (q (q (w 0x17c47358d290576 0x33e449b84e10cb2 0x264c4c88a010cde 0x1e4c4da8af91de2) (w 0x1ccc39b87391d76 0x3ab44dd82ad0b86 0x3aac5e582fb00ba 0x6dc50981b91192)) (q (w 0x3cc4ff8387018e 0xd4c6c5405d803a 0x1ddc2e883271b0a 0x30e1c58a3304ca) (w 0x144c4f38e671205 0x23520e1c94b11a2 0x1a52135c8ef1626 0x97c0a680bd0082))) (q (q (w 0x279c4c685131096 0x2a9c6a387b30afa 0x17c42d38e6b0dd2 0x264c4c8845d09c2) (w 0x170c75d8a0119f2 0x66400e857f04d6 0x1e4c52485d7018e 0x2be439b89b50e66)) (q (w 0x1061b387390d7e 0x1044028c631005 0x1ccc4e08a490386 0x1b44025836703ce) (w 0x128407780d10186 0x136433a8bcb091a 0x2b40d581a919e6 0x6cc0dc83d300ea))))) (q (q (q (q (w 0x10f422185290a02 0xe7c2ca8bb31162 0xea41c4838709e2 0x31c0db805d083a) (w 0x1a0a020c0f3003a 0x12e4c38e131ace 0x1764c28b03120d 0xd2c05ec6551691)) (q (w 0x21744bd897d0187 0xd4e52188d68387 0x19bc1a987a5033d 0xd6e1b38737136a) (w 0x236456b83531691 0x1ac4fa835b053e 0x69c0d58edd0a4e 0x424093812909aa))) (q (q (w 0x6cc0dc87730386 0x3b721adc01d018e 0x14a40d980a50156 0x67a1c7c01d018e) (w 0x2e8a0cfc3531626 0x19bc3ed89b10612 0x33c03a838f033e 0xd6c26c849f0a32)) (q (w 0x14a40e181b90ee6 0x67e00e80c70366 0x13c41c085c10782 0x2e8476e4353803a) (w 0x13540d381ab13ea 0x31c0d981270252 0xe8c0eb435b803a 0x6b426c8177113e)))) (q (q (q (w 0x31c55687c7019e 0x33e00e84f10702 0xe3c0ebc49f19c1 0xd6c06781a9014a) (w 0x33e06385290702 0x33e42e189c71c8d 0x1cd454e87730096 0x1b441b3873915f2)) (q (w 0xd4c55a81c3019e 0x6e40d9873b0716 0x13c42ca8529018e 0x33e0798041003a) (w 0x13540d386ad1db9 0x31c0d981270252 0xe8c26c4353803a 0x5cc0d4851918ba))) (q (q (w 0x742788381018e 0x19fc1a58dfc86b7 0x4bc0c643c98d0a 0x44c0fd806d017e) (w 0x2fe581833518f2 0x2fc48582d70659 0x25cc47988651312 0x1afc1e488bb125e)) (q (w 0xb7453d86d3153a 0x4439987350e72 0x179c14a82b506ce 0xf045f08a230be2) (w 0x34424f84d90a4e 0x6b41c780750156 0xe043e58cf706b6 0x1404278838b0712)))))) (q (q (q (q (q (w 0x6e429481b70ee6 0x2fe00e80c70366 0x5e40bb851b1159 0xac590819e871f) (w 0x6b42db80b70746 0xd4c5e581b9071e 0x165429480c7019e 0x10400e84f10e76)) (q (w 0x3aea015c0f30702 0x9b46b3419f855a 0x3314194438f99ca 0x31c5a48eb5065e) (w 0x250c13689868793 0x2fc1ad838f0792 0x6e43b9802b0f96 0xd4c0d981c31796))) (q (q (w 0x165429480c7019e 0x10400e84f10e76 0x492015c0f30702 0x145c2ca40bf83ba) (w 0x10f422181ab09b2 0x742788041018e 0xae079802b073e 0x13fa020cc510359)) (q (w 0x153446a40cf8696 0x213458888da81e7 0x79c692412591da 0xaa0e1cba9049a) (w 0x111c0cf426d947a 0x111c30943538056 0x244460b435b8056 0x169c2fc85390fda)))) (q (q (q (w 0x2d2c39984e909c2 0x3abc54584d3019e 0xbec063801d0366 0xbec2cc8c891dd2) (w 0x10066e480c68793 0x1ccc3b887ed1b89 0xd8c488889d0d4a 0x434089814f0296)) (q (w 0xb345818b4d066a 0x49c09489f68843 0x126c26c443f818e 0x10fc1d389f708bb) (w 0xa4c1738dde88c7 0xf411f88c70522 0x31c1ca8ce3006e 0x9b44ff82bb0056))) (q (q (w 0x2fcc463423f9192 0x89c1b7832d172a 0x17c431c85e10bbe 0x16a432c82c1059e) (w 0x12e432586510d12 0x225c11f84d9091a 0x3b9c3c98b050fda 0x3ab44fc84a30842)) (q (w 0x3abc0dc88c906a6 0x15e420c80c70366 0x284c00e802b13e6 0xaec2cc826d0802) (w 0x5c00289ff05f6 0x36ac3328ca8847f 0xa540558cc70d1a 0xd8c1b388c7065e))))) (q (q (q (q (w 0x118c11f87330612 0xd4c75689f9087e 0x106406381b91192 0xac4f985790792) (w 0x9b42008a13003a 0x1e9211fc2bb1d56 0x231c14f8b131a66 0x3b9c11f817518b6)) (q (w 0x3ab44fc84a30842 0x6e475788c906a6 0x16642008a130366 0x31c00e82fb1d56) (w 0x15e44f982bb0056 0xd4c755423f93fe 0x1204464847f1d5a 0x8fe00e802b047e))) (q (q (w 0x98215dc35312ed 0x7411f847708ea 0x1ca46a142618056 0x9843b982ad0e7a) (w 0x8fc23b8475088e 0xaea1e4c02b003a 0xab439e8d4306b6 0x1fea15dc02b088e)) (q (w 0xaec406881d0a72 0x31c0d982610792 0xac00e823f08ee 0x136c36b888c84c3) (w 0x7423a8469088e 0x166421042bb8056 0x25e443089070793 0x11d44c288ef12fe)))) (q (q (q (w 0x31c0d9802b047e 0x53c20d4421803a 0x6cc4a5885d1206 0x108221fc01d018e) (w 0x201a231c43f0b86 0x205c40d87fb0792 0x10fc231873d055a 0xac11f8477088e)) (q (w 0x108400e80c70366 0x23ac1a988048793 0x8fc23b84210792 0x2d321e4c02b003a) (w 0x5d43ac4421829e 0x1c942f2446382e2 0x31c403785090582 0x11ae2cc8b050fda))) (q (q (w 0x30941978d1d1541 0x11ac399830906c6 0x12e41e4879b08c6 0x2a1c2c9871b0946) (w 0x164413089e50ca6 0x20644bf898508d2 0x20fc4bc894f08ee 0x8fc23a80c7036e)) (q (w 0x31a240c02b003a 0x1d6c0ef44b78e3a 0x17d43478747065e 0x2be431885f10bee) (w 0x247c45585cb0b9a 0x21744bd896312ee 0x2b2c39e87350e72 0x111c15689bb06a6)))))))) (q (q (q (q (q (q (q (w 0x377c23544c38056 0x1f3c2f880b1051e 0x19bc31682950da2 0x20542e18ebb0f76) (w 0x130c40b881b101a 0x194c23b8447018e 0x8fc234847513ca 0x6cc1e4801d0056)) (q (w 0x1c6c2518481018e 0x16441308a87096e 0x98611f801d0056 0x98441d819f0ff1) (w 0x31c0db84b70902 0x7411f8477088e 0x9045b4419f8056 0x740d980c6847f))) (q (q (w 0xf2624c8bdc84c3 0x14a42a88b4b10b5 0x2cbc545446b803a 0x25e44308d6718e2) (w 0x12644fc897f130a 0x6cc53a8bdd091a 0xac063801d0b22 0x152c1e44481833e)) (q (w 0x1204498898713f2 0xf260cf802b003a 0x2f742468de718e1 0x35744b2829508d6) (w 0x25d44b68d4112e2 0xac1e4891d12d2 0x287c48443c9833e 0x18d2235c81b1302)))) (q (q (q (w 0x172c2ff85f30a8a 0x1acc2bd85830f2a 0x13d41a5819f09fa 0x7406381b90366) (w 0xac223846b0c46 0x1cd454e87330fda 0x1ce457c8737136a 0x6e40d984f51516)) (q (w 0x11ae311801d018e 0x120661b89150659 0x104424f83fd00d6 0x11ac0bc85230a42) (w 0xac063801d0b22 0x3da235c3c9033e 0x1d2c35382c50686 0x19ac31885f70bea))) (q (q (w 0x1ce439e8af90b9a 0x13a415684e10e6a 0x210c40e862f1376 0x6cc0db81b910ca) (w 0xac22380c7003a 0x24bc45d89830c46 0xf24479898912e6 0x106430c40f788d6)) (q (w 0x29d45438bdd0932 0xac00e80f70a9e 0x12dc45140f7833e 0xf26015801d08de) (w 0x1e6c740849d0eb1 0x24a41c9888d0932 0x11bc23a8469018e 0x11ae1e4802b003a))))) (q (q (q (q (w 0x29543b7835b0029 0x11ac23b82bb0f36 0xe4c24e84991d02 0x74237846914ea) (w 0x67c07b83c90056 0x69c26c42bb818e 0x148421a82bb17e2 0x29d41c984990a3e)) (q (w 0x11a40cf80c70792 0xac00e80f708de 0x329420a8964833f 0x7ac0f7896912da) (w 0x107423a819f03e2 0x3de015801d01ee 0x151c3f684fb0175 0x1ccc08684e90b4e))) (q (q (w 0x2c0c26980cf1d6a 0x32247748eaf1516 0x3b9c4ff82fb059a 0x284c063801d0366) (w 0x13a40898740833f 0x35c0a585450a8e 0x12c095886100ba 0x22cc493896b0796)) (q (w 0x2a7400e80c70366 0x12e19b83630e6a 0x17c44bd8c7f0bd5 0x111c02585831d9a) (w 0x31c0dc80f70056 0x26d439989db003a 0xd8c39c8af90e6e 0x12e1c28bcb066e)))) (q (q (q (w 0x106c40d892b0459 0x13fc021872f1152 0x17ac01e85f10526 0x7441138395074e) (w 0x6a40d38bad09b2 0x27e424c8521027a 0x2f2c025847f08f6 0xcdc1b1873313b6)) (q (w 0x9b40cf80f714ea 0xac2c980c70372 0x4c4062404b803a 0x2fec18182a504be) (w 0x1dfc2cd8ecd0b6a 0x2a9c33786eb07b6 0x1fb44da86bf081e 0x13fc27084e914f6))) (q (q (w 0x1ccc39b87391a62 0xd2c54586550812 0x23d4403884f1212 0x111c02588db11fe) (w 0x13f407b85d70056 0x31c0dc81b3033e 0xe3c2cd404b803a 0x1e44327865113f2)) (q (w 0x1a943f6848d0932 0x4f40a587330a42 0x2d341b1810d0226 0x262419a82cd085a) (w 0x24bc40e88651216 0x6e402588f31176 0xac063801d0366 0x67c07b8a750bae)))))) (q (q (q (q (q (w 0x52c352404b84da 0x4340898a9f0e96 0x216c27084e9081e 0x2f245a484ff085a) (w 0x1684063801d0366 0xb3419b8919114a 0x240402ec97111d2 0x12e02589751aba)) (q (w 0x1fb409e8bdb0175 0xd8c40f8733153e 0x31c00e83370366 0x20ac4208829059a) (w 0x9b40cf804b1086 0x34a42cb877e8097 0xdfc3f6847b0eda 0x103c3998ead1222))) (q (q (w 0x17c42d386010a72 0x2d2c54584e109d2 0x6cc75784d3019e 0x3dc01580c7003a) (w 0x284c64482fb1dd2 0xcb412381d8819f 0x2342095c0f7122a 0x9ec40188d506a6)) (q (w 0x1b441b387331382 0x2ab4113824300ea 0x27e45e584d5162a 0x31c0bc858d0056) (w 0x4c624c80f7003a 0x7c40f782db0e4d 0x5e40d981b90262 0x148424f801d018e)))) (q (q (q (w 0x33c13680c702f2 0xf2c477404b8096 0xd9c39c8af90c62 0x2da42f686d10be2) (w 0x60c0d4806707ea 0x11d407b8447027a 0x31c0d9802b08ee 0x14e476d40cf803a)) (q (w 0x294c3aa8a550ed2 0x2b2c3d2843e8263 0x6b402186d10212 0x3dc22380a71d06) (w 0x11bc23b847508d2 0x74063802b0096 0x6cc02580cf0262 0x20e2067c01d018e))) (q (q (w 0x25d46ae890100ba 0x17a40f68afe80bb 0x136426384350cce 0x60c0d380e301da) (w 0x6cc2c8847501ee 0x740158593018e 0x67e05681ac8263 0x10e40d6422d8252)) (q (w 0x49c24d84d90577 0x12c063822d019e 0x33e00e802b0b26 0x12c0678aeb0261) (w 0x1741c940cf81ee 0x11a425b8bcb019e 0xac00e804b08de 0x2a4c210876880bb))))) (q (q (q (q (w 0x33e5298a590eaa 0x3dc02e8bcb17dd 0x74025847508d2 0x49c22e405d8056) (w 0x35e45da4131818e 0x6744be42fb8486 0x111c56581ff1296 0x1b4423780430366)) (q (w 0x11a460d843705f6 0x11d407b805d1796 0x31c015804b08ee 0x13c0f1419d803a) (w 0x18840b881a703ce 0x67413c8227162a 0x1b441b387331382 0x10dc1fa82fb0086))) (q (q (w 0x11dc2348bcb1836 0x7423a8d7108de 0x17407b804b0056 0x16ac61a404f818e) (w 0x13c0bc83f117de 0x11a423a846f00ba 0xac063801d0096 0x31c00e81b701ee)) (q (w 0x13e3048d288097 0x3aac1a98ead08f6 0x3dc025802b1796 0x7406381b91192) (w 0x69c26a852080bb 0x12c00e854f018e 0xf346638358833b 0x2cec600860904ca)))) (q (q (q (w 0x201a13cc0f70096 0x89c1568d4d0db6 0x2be42f786310c5a 0x1ccc39c851d13b6) (w 0x111c09e83cb1c52 0x9e40dc80f70056 0x742a780c70366 0x19a407b42fb8096)) (q (w 0x25e21adc01d0096 0x2be4318881904d6 0x32f436883670e72 0x127c0d6807506b6) (w 0x17c430884d905f6 0xe142438c03077a 0x106422382791a1e 0xfbc0dc81b30056))) (q (q (w 0x29d40ce80c71796 0x12c07b854f150e 0x12020cec05d003a 0x126424f8c030bce) (w 0x6740bc85230a42 0x1742a780f7018e 0x353202ec04b003a 0x2be471f862d0db6)) (q (w 0x1cdc39c89db136a 0x111c1e58e290e66 0xac02e847708ea 0x67600e80c70366) (w 0x2014477835311d5 0x7402e847708ea 0x17c40ce426b8056 0x17bc2f48653044e))))))) (q (q (q (q (q (q (w 0x4c40718435098e 0x4f457581830936 0x31c0d9871b1796 0x2a1c015841904d6) (w 0x12c136805d01ee 0x34bc2f540e3803a 0x3dc02586890d1e 0xfd409880ce833b)) (q (w 0x1740d9871b086a 0x3dc5438419018e 0x9b400e804b0056 0x31c0d58a6a819f) (w 0x29c12441ab80ba 0x17bc0d581ad1542 0x8b40ce8611019e 0x6cc38d8bcb01c6))) (q (q (w 0x3dc1368a870056 0x74063805d0096 0x3dc758804a819f 0x118c62e899a81c7) (w 0x11dc23a84470e9a 0x5c4015801d00ba 0x4bc41f419d818e 0xb1403680c5030e)) (q (w 0x25e407987a5059e 0x25ac40c8861130a 0x1b4431888b3124e 0x1c10789eb0086) (w 0x2be435f819d002e 0x1cd439c8a7b0da6 0xcbc1a883630e66 0x10d426c84b90d1a)))) (q (q (q (w 0x11dc23a84470bde 0x9ac0d9871b08de 0x4f458784010832 0x11a40d381a915d6) (w 0x17c40638a870056 0x1740258bcb01c6 0x762021c0f7003a 0x38c02185e716b6)) (q (w 0x31c57581a902e2 0x10e02e80f71796 0x17bc09584350261 0x3dc5e5802b0652) (w 0x1b6063805d045a 0x76409382bb0261 0x10c116806d048e 0x31c20c871b019e))) (q (q (w 0x9b4543805d0056 0x12dc00e804b01ee 0xa44516404380ba 0x7a40f2803d057e) (w 0x28ac0d483591616 0x2a1c0bc871b187a 0x148c57e8a751d02 0xfc42a7826116da)) (q (w 0x17423a84770086 0x31c01580f70096 0x32444a9401d803a 0x2f8a015c9831286) (w 0x20440e4043803a 0x53c1a084728097 0x6c4403405d803a 0xd8c088899e80db))))) (q (q (q (q (w 0x745fb40c5803a 0x740ff8706818f 0x38e20b87e4819f 0x2efa07bc1fb0605) (w 0x74555412b803a 0x4c60df881c825f 0x32420c3ce6312b9 0x20c00a419d9582)) (q (w 0x25146fc88768357 0x98600e89d08493 0x2202135c609078d 0xc52136c87308a6) (w 0x13c452f42799b3e 0xbee00e85868577 0x250a1a0c01d1521 0x7470743539c06))) (q (q (w 0x20540ff880486b7 0x59c0ec8bf2870b 0x7436c438f82d6 0xf2615a8daa877b) (w 0x17821e5c2270655 0xf364a1893d17be 0x332a0c3c18712c1 0x9040ec43db82c6)) (q (w 0xa541978cac87df 0x74547440186c6 0x25e40ff88ee8813 0x105e172834c882b) (w 0x2f1a20cc01d0fe1 0x10041b3441b803a 0x10b600e87ea8803 0x299a21cc2610f09)))) (q (q (q (w 0x15ac444443f803a 0x373a22ecaa90c12 0xd9c0d28303052a 0x744d886e10e42) (w 0x11ae00e89c288d3 0x6920d0c01d0341 0x740d141a5803a 0x11be00e85108347)) (q (w 0x1622240c01d0a19 0x7428a4487803a 0x10be00e842e896f 0x10aa218c01d0861) (w 0x74219442b803a 0x130e00e89ce8867 0x296a263c01d15a1 0x7456344c9803a))) (q (q (w 0x134e00e8b84899f 0x1efa274c01d13a5 0x7434944f5803a 0x140600e8b5289f7) (w 0x1fca284c01d1395 0x745b5450d803a 0x144e00e89cc8a23 0xb203ec01d00f9)) (q (w 0x744eb402d803a 0x145e00e8b888a2b 0x30621aec01d06b9 0x744e24519803a) (w 0x151e00e87168a8b 0x337a2a6c01d1861 0x743f74559803a 0x15de00e8d908adb)))))) (q (q (q (q (q (w 0x3692239c01d08e5 0x741614579803a 0x15ee00e8de08587 0x2a5a2bec01d1a11) (w 0x743674583803a 0x162600e8e1e8b0f 0x39222c9c01d1659 0x74023459f803a)) (q (w 0x168600e8b72808f 0x262a2d5c01d144d 0x7472145ad803a 0x172e00e8e588b6f) (w 0x378a2e6c01d0fc5 0x7472b45db803a 0x162e00e858a8bfb 0x2d522ffc01d16e1))) (q (q (w 0x742ec4601803a 0x184600e8e088bb3 0xfa22a4c01d0a91 0x745a843e9803a) (w 0x7600e86428c27 0x142230cce1d0a11 0xa3c01646218ef6 0x17629c805c8c5f)) (q (w 0x1632239c14f08e5 0xd4106463594de 0x375c1474643851e 0x26ac6d146678516) (w 0x2040d246698342 0x137c272874a8d27 0x1ace0dc881a8d5b 0x14c435fc1bb10c5)))) (q (q (q (w 0x51435f46cf92be 0x112429684868d7f 0x26241a588628da3 0x1b66156881a8daf) (w 0x1a9236dc1430345 0x37c3a046df8216 0x34c3a044a7894e 0x185c61344b18962)) (q (w 0x1c1e55f84868e07 0x68238bc6af0341 0x34e085813301a6 0x13ea38cc43d1281) (w 0x5d43de471d8dc2 0x1c9e54e85008e4b 0xd02394c9b109f5 0x8bc288472f852a))) (q (q (w 0x1ce619783408e6f 0x3a6a39dc4db0039 0x292c237475b8822 0x381c05481da8edb) (w 0x1e1e5eb84448ee7 0x323c9c24316d1 0x1e5612089eb199a 0x1e6e2f5860d1629)) (q (w 0xb2179c2f30d19 0x385c303479f856a 0x1e9620983fa8f47 0x8340178d2507a1) (w 0x1d9437081a287a3 0x340038d508ecb 0x3411e8b64801b 0x1e9e6608b22847b))))) (q (q (q (q (w 0x241a321c6430515 0xb3448347ad864a 0x1ef63bd8c908f77 0x1e8e119822b0f45) (w 0xb22b0c56106ad 0xa9435347bf93f6 0x153c5dc8a5e8f83 0x1d963b2842e8f93)) (q (w 0x147c61483d3027a 0x3c00980148fa3 0x1654223842e8fab 0xef436e8529147e) (w 0x68a1dec3dd0346 0x166447846dd80fe 0x16f42dc81ff0faf 0x1f8e14a841a8fb7))) (q (q (w 0x12761c98a9b0939 0x215a3f2c447025d 0x10a3f3c8fd0fba 0x19a447d47e9865e) (w 0x2bc406245fd8bfa 0x15aa062c8e5106a 0x34a2334c60913e2 0x121a3f5c5e90822)) (q (w 0x90c20047ed8a52 0x19e434589428fdf 0x1fc619785f10ca6 0x18c22e9c21f0ba5) (w 0xab420d47f3855a 0x1c5e38b871e9007 0x204e28486af0345 0x31dc280484b8122)))) (q (q (q (w 0x21ae51f850c90b7 0xb243dc4790c7d 0x2296184889f8fde 0xbea382c7050a19) (w 0x2d9c28648c78a5e 0x13fe2f984fe9193 0x233e197865319a1 0xb6a468c9e10a19)) (q (w 0x119424348d381de 0xb7c06c8a4e91ab 0x1c841b182ff0606 0x13ec15582a71362) (w 0xb7c52748d98836 0x24463298d6c9203 0x24661a88ac30d15 0x17fa48ec2430eed))) (q (q (w 0xeea497c51517ce 0x1f8c32043bb842a 0xcbc14f83409273 0x259605084429293) (w 0x4fa382c3dd0e09 0x25d60d181a5022e 0x282a4c5c7291515 0xf7425b498d83fe)) (q (w 0x1c9e39386849323 0x22fa4cdc4130879 0xa54113822f17e6 0x1ac419a8547062e) (w 0x23b446f88db09f6 0x112c3a54547827a 0xa0c221444b889e 0x113e1cf826b08e2))))))))) (q (q (q (q (q (q (q (q (w 0x2a4a4cfc88d0415 0x26ae094812718b6 0x2a824dbcc131542 0x122c3d449b98252) (w 0x183c2f38609132e 0x139c31288f30d1e 0x63c0d788e51052 0x60c0d981910362)) (q (w 0x26e4002800311c6 0x236c14882951c0e 0x1e620c7c0b113f6 0x594426848b866a) (w 0x89c14a88db031e 0x4f4703829113f6 0x121a0c7c0b11372 0x4f447285310eda))) (q (q (w 0x1114471844707a6 0x26e40b1884d1616 0x2c40c7803d1766 0x7b45708b228c1f) (w 0x3343078475057e 0x2ecc1048243176a 0x183e058818f007a 0x239441484e70a29)) (q (w 0x183c0c181b3035e 0xf45d98b0b088e 0x26e40028003031e 0x150c097418f8162) (w 0x367417381c48c1f 0x2ea41048ae9158a 0x287c47746258006 0x23940dc8475100a)))) (q (q (q (w 0x213431288f30c1e 0x1e1c28d844702ca 0x2ea401e84451766 0x2c44dc800311b6) (w 0x302a312c18f11da 0x18940bc876d874a 0x63e00189b9031e 0x2a52312c0b116d1)) (q (w 0x18940e1806709ae 0x70e0c789b70162 0x9345d481e70419 0x70c222806b041b) (w 0x2da40c789b70162 0x18920e1c18f0162 0x15ec4714625831e 0x2a4c32f884d02e6))) (q (q (w 0x63c0e18625048a 0x23bc156848a8af7 0x23940dc8475100a 0x4f432f884d0af6) (w 0x189411389b711b6 0x2a82245c447031e 0x914549848b024e 0x122e0c781c30c4a)) (q (w 0x2eba2bdc1271525 0x17423988f3065e 0x2394471884d0a62 0x57c2bd8aa080bb) (w 0x89c4db88db00ba 0x34340c782451526 0x11042f383ed07a6 0x70c31280b10916))))) (q (q (q (q (w 0xfb619a829c80bb 0x6cc426857b829e 0x122c68688e300ba 0x236c0e18625044e) (w 0x176058818f136e 0x63e0a78b9b16d1 0x70e47188db066a 0x1f1c0e18c131a2d)) (q (w 0x27d403580788387 0x238a245c177035a 0x70c549848b031e 0x316a0c7c8db066a) (w 0x70c549818f1826 0x63c09481ac831f 0x69e42681a70387 0x236c19a82ad0681))) (q (q (w 0x30041ac868e8917 0x2ba424588ef0c12 0xa721acc84d0a9e 0xd6447980c71b96) (w 0x236c0c183350a8e 0x4f40c780050006 0x6e4402884d0386 0x178c2f88caa8307)) (q (w 0xf745248b051922 0x122e3fb866e86b3 0x14d429b868d0ca6 0xb7444588dd0a52) (w 0x18963eb85e48a8f 0x23b411383dd1192 0x197e4758bb5051e 0x18dc52f858f07a1)))) (q (q (q (w 0xd4448c868d05ce 0x23a456282bf1586 0x3a7c52f42e791be 0xac457485d30b22) (w 0xa0446f88e905ce 0x3244434877c85cf 0xb9c47985390696 0x3052173c29511da)) (q (w 0xf432f82e71796 0xc4708209005e 0x1ef2173c8e3027a 0x18941a387ab0a8e) (w 0x1f3c39983dd06d2 0x32ac0ce436986b2 0xe5466e85f10ebe 0x23bc01f84570c62))) (q (q (w 0xda471b82b5043a 0x1ee46c388f311d6 0xa5447683590e66 0xa444fd8227063e) (w 0x5e447182e70526 0x69c0dc88050306 0x23a40c781c3027a 0x60e426805d11c2)) (q (w 0x238a0c7c7290fb9 0x89c66285991aa6 0x1ccc452840111da 0x237c286826116ce) (w 0x17447088eb11e2 0x27c402818f11b6 0x31a0c1c84d0306 0x6cc0c140c7855a)))))) (q (q (q (q (q (w 0x6760c7884c8307 0x23b40d3c6211921 0x5e44718c150a62 0x60c472818f11b6) (w 0xc02e88e11796 0x2ac09481ad027a 0x87622a85148387 0x6c4414880509ce)) (q (w 0x70c42682e7835e 0x174470818311ca 0x60c17388e48387 0x2d3a173c05d11c2) (w 0x14a429888e3093e 0x238c60a855886b3 0x2af42ed83d30532 0x20141ac84870f0a))) (q (q (w 0x6b403a8a3b013e 0x304c62d89ab1526 0xb9c426818f11b6 0x23841378bcb0386) (w 0x1760c188e500ba 0x6412b82e31725 0xd9c06981330426 0x1c9a069c1a5026a)) (q (w 0x19542b64183866e 0x84e23f88a28387 0xa660b3816b0eb1 0xd8a171ccef0201) (w 0x23242f240d381a6 0x21545db884e85cf 0x284447d4359908a 0xd640a2846e86d3)))) (q (q (q (w 0x14044d88ac106d2 0x564483435989f6 0x91c5d54369929e 0x2e3427d43d18e4a) (w 0x151e5c5850088ff 0x29f22c7c2c105fd 0xa8450545d38caa 0x79c30b8af68c4b)) (q (w 0x197e16685108c2f 0x1c966c18a810969 0x23c2393c7290969 0x1c7450b4729867e) (w 0xc54198869e8e3b 0xb2c269819b067e 0x2542165c4fb0d62 0xbfa18ac13d17fe))) (q (q (w 0x206a3afc2111d2e 0xfc46f6477d8382 0x5ec4248ce08f33 0x44447847a98016) (w 0x6262ad81888f57 0x28ca024c0490275 0x27ea10fcde5043e 0x866121828f0432)) (q (w 0x1ef61aa81630651 0x10ca032c0650eb5 0x2654682475b8122 0x212615887cc8faf) (w 0x1d5a434cae712b1 0x1bc4a647578542 0x232625c84a0914b 0x257248ccd0b10ed))))) (q (q (q (q (w 0x106a4cacccf1a96 0xd2c3fd49ab8e02 0x26e601e8786936f 0x111215fc639057d) (w 0x110a4e0c37506ee 0x2612208c4450822 0xc7c6c049c38812 0x271e0f68cc2938b)) (q (w 0xd5a4e5cdfb19ad 0x223468043578aae 0x271c30e49cd8a9e 0xe945be461d9a56) (w 0x126461449cf815e 0x4ec0e349d18712 0x275e4d681ac93a7 0x1bea4ecca030059))) (q (q (w 0x5d474546fb86aa 0xfde56683f693cf 0x27423ebcd410fad 0x3b7c55a49d18722) (w 0x222676f888893db 0x3a222b5caa90ad5 0x11d423e49ef86ea 0x360f9800c88fb)) (q (w 0xeea0f9c1d1046d 0x187430d42378b4a 0x129e1b884a68777 0xf4230dc1750f29) (w 0x7443d143d18016 0x1e5654d87d08c3b 0x186a3ccc00f0f31 0x90c3cd461b814a)))) (q (q (q (w 0xd660cc83588f37 0x201a3d1c0af1b55 0x2a8c01647d1836a 0x14c010889493e7) (w 0x27de14a8dcc93eb 0x27324ffc11505a9 0x99c57b49cd8932 0x12dc3248d529403)) (q (w 0x284e2c38ada9423 0x287e29b85350e8d 0x298a025c04b1109 0x18ea510c5151cba) (w 0x182c3f5863f1c72 0x1a6c421460b9916 0x161c20d463b92c2 0x24cc0ac88f8944f))) (q (q (w 0x5644c84a2d90e6 0x15dc72981a29323 0x1400580b48aef 0x256c0c387049477) (w 0x4ba51ec945126a 0x12946064a4388aa 0x31b44ae40df81be 0x182e305804e894b)) (q (w 0x208444085450ff9 0x10ba2a2c87710fa 0x1ff21efc5df07be 0x24fa522c881055a) (w 0x3c2525c8810122 0xd2c485411f823e 0x8da527cacf109e 0xad442442378fee))))))) (q (q (q (q (q (q (w 0x1dce3b982929093 0x262252dc4751afd 0xc5c18c8337059a 0x34e02980d2862f) (w 0x14ea533c453120d 0x29be17d8a5d089a 0x9e6422833504f1 0x1a9c07d82590319)) (q (w 0x3ee1bf874b0d86 0x2ecc15e82691681 0x63623a821f1bca 0x10ba12cc0030f0d) (w 0x367c427426987ba 0x29c66c788fb028a 0x20bc41f87ef13b1 0x29f619a885293b3))) (q (q (w 0x1fca53fce2511c5 0x3a3c016445788ae 0x39bc2dc47f389f6 0xbce17a82f29503) (w 0x145469e85311c15 0xddc2f742f594c6 0x1fbc541c24306f6 0x100c20685de950b)) (q (w 0x24142cc8902881b 0x2a2667688ec950f 0xa4c5b4803d04b1 0x8bc4fe42598162) (w 0x2a461da84b0951f 0xaf254bcbcb0bdd 0x8e210fcde5043e 0x301c02742bd8dfa)))) (q (q (q (w 0xe643a04a9f8c12 0x124c2478d5300b2 0x3244219840d0756 0xf7413487df0b32) (w 0x1dec2868b67147e 0x113409747418a12 0x26662e089989547 0x25f2554c7e30521)) (q (w 0x1b941f24aab8be6 0x9762d3840704ba 0x25744ad88691891 0x25f41a5885c87cb) (w 0x2ad64d5802c8dcb 0x25e255ec3e9107d 0x14bc0e14abf9406 0x2b1e0198b8e9587))) (q (q (w 0x8fa1fac3f50cb9 0x178a11fc0030152 0x7a43e9465d883e 0x70440187fa8fa7) (w 0x1f3c6b6885c9597 0x17aa566c65504c2 0x9045364acf9cca 0x205a30dcd1d0c36)) (q (w 0x354c4574a6d855a 0x24d2568c1d103aa 0x199a0d3c95b034e 0x1ec0a84a019402) (w 0x178203dc1a50342 0x1b6256bc1d103aa 0x263c6df46d9837e 0x2b964c5886295c3))))) (q (q (q (q (w 0x39a2573c9890366 0x2ba61218acf1af2 0x2bbe05580a50ea9 0x393a578c4e71081) (w 0x2d9c0604af58f32 0x235a060c50d0986 0xecc11b4af78812 0x17fc1728257095e)) (q (w 0x102c021841b09d2 0x22dc21c82fb14ba 0x210457b84e71256 0x14ac226874a846f) (w 0x1b443568a630a2a 0x106a21cc5090f12 0x184446b4af98536 0x6fc5724afd9036))) (q (q (w 0x106c14a8de51312 0x2bf411b895f0906 0x1aca4e1c8d71386 0x235c27d89b10612) (w 0x10a359c23712be 0x50434a88c10686 0x42c08781bf10c6 0x24461d89b30346)) (q (w 0x220c749881b0dc2 0x22dc495896f0d66 0x210411b895f09f6 0x9cc0604ae591ae) (w 0x21ec2f887ab0986 0x102420d8985052a 0x206c572894108ee 0x13ec35988831d26)))) (q (q (q (w 0x8dc4af89c31302 0x1df2060c8d71082 0x26cc06088d7053e 0x6ec060423789f6) (w 0x144c06d84b688ef 0x1ace284877b02a6 0x1b3e06082370d9d 0x235c4bd84f90fb5)) (q (w 0x110c6868981072a 0x1afc23744f988f2 0xa5427c89510d9e 0x30422083d30836) (w 0x10643b585090ef6 0x13e657b898508f2 0x22dc1a187291181 0x15d446b896f1256))) (q (q (w 0x257c0dd88630282 0x130c27d89b30182 0x8dc27c80750346 0x1c227cc5090d5e) (w 0x291c35b80f90686 0x1a8c34a874b0a7a 0xeac0138449027e 0xa5c048875b085e)) (q (w 0x3ea038c14101ae 0x30e41a58683095a 0x9fc2ee85be81f3 0x3ec0ff88f081f7) (w 0x2a6c135898112f6 0x112420f80f91312 0x14a4531812f1546 0x254403883d30a46)))))) (q (q (q (q (q (w 0x35c23b8863028a 0x68c14a829b027a 0x25040488c3b1366 0x299454e873309f2) (w 0x1b5435787630ed6 0x1434280826109f6 0x24ac45b85090832 0x235c496897112de)) (q (w 0x30411b895f025a 0x1c657b89850172 0xf4c2948707085d 0x147a05cc5270a42) (w 0x26741e987850fda 0x2e409e81a30eca 0x3e6308881a8173 0x2d02038c8d700e2))) (q (q (w 0x30207dc21f0e06 0x3e40388883036a 0x200c40d407191ae 0x25bc45b86628183) (w 0x358207cc33106ce 0x3e44848d6f1aee 0xcbc038892d0b86 0x144c187830081f3)) (q (w 0x4b627d87210222 0x1c449689710c35 0x87e33e8340827f 0xce01c803313f5) (w 0x220c09e81090a25 0x1a4c441423782ea 0x36e468d881b1282 0xeae038824115e6)))) (q (q (q (w 0x424160830511e1 0x1ce4191447783ea 0x130c03a829308ee 0xeac14a813f1106) (w 0x142427d86af0e42 0x8dc03882410212 0x1c43f48d1c827f 0x24b409f875501ce)) (q (w 0x6944fa81a081cf 0x371c20d413f9256 0x2622073c0e700e2 0x37ba11bc9090e4e) (w 0x114c30743238be2 0x11de13586688757 0xf1c256c56b0c7d 0x147e11d89c689f3))) (q (q (w 0x2364088813f0601 0xd0c0dc888311e2 0x1b644208863066a 0x2904357881b0382) (w 0x106c20c8509055a 0x1e1a09fc96f116e 0x25ea2eec44500d6 0x1b7c356461b95b6)) (q (w 0x17c448886888cc7 0x10644da8d4d0c5a 0x4bc29482610f72 0x353428b469392f6) (w 0x145e4c086931312 0x35bc0ef833b1211 0x189c340832f04ae 0x24b44b788b7042a))))) (q (q (q (q (w 0x87c318433b80e2 0x87e4c482610f72 0x1f8410f866b0675 0x36b428b851504c2) (w 0x26244b7812f1256 0x18b433e8042843f 0x4bc13087b9043e 0x87e28a84e31312)) (q (w 0x25bc49585b312f5 0x19d42eb82610f72 0x145409784ab09c6 0x242210fc517043e) (w 0x1c449687ef096a 0x145e13087330677 0x88426285410eed 0x88c5128c031796))) (q (q (w 0x9ac59d8af10baa 0x145c4c48cdb0c12 0x145426d8071125a 0x87c4c2812f0a52) (w 0x88e2e08a8c8443 0x16d42028e6d05fd 0xbfa262c5e10bc6 0x32b40fa8909061a)) (q (w 0x19bc26282270516 0xcbc12b868d0ca6 0x24ac45b841b06c6 0x29044da8071125a) (w 0x2d9c13087330832 0x18f42f885290a1a 0x1ccc20c89b50446 0x4bc255852904c2)))) (q (q (q (w 0x87c4c282211302 0x87e4bd88f10a2a 0xbfa110ca1d0085 0x3dc0fd84b513fe) (w 0x25bc45b8c390442 0x98439984191482 0x1c44441897b11e2 0x21046d6853b035e)) (q (w 0x183c43184e709c6 0x25bc495821f1312 0x87e3f1812f0a2a 0x110c0fa83950c35) (w 0x250440d80a3183a 0x111c038845308ca 0x12ae14386428447 0x110c113865d1281))) (q (q (w 0x25ec2de84ab051e 0x2d9c038821b0f06 0x170431f85f10a1a 0x1dac11189850c82) (w 0x12ae10f84470832 0x111c1ca841f0e31 0x16f44bd441f87a6 0x89c2f1841f098b)) (q (w 0x2d9c03884ab0516 0x260431f85f10a1a 0x261432085c11bca 0x111c20c876b0446) (w 0x12ae20d8295043e 0xec426e82e513bd 0xd8c2ff866f04ae 0x9843998419136a)))))))) (q (q (q (q (q (q (w 0x89c2f184030a2f 0x12ac0fa82110516 0x19042f889810b82 0x88c4c2863f1bca) (w 0x1c44b7892b116e 0x14345b384190ed6 0x106c14a821f088e 0x25046a2881a8447)) (q (w 0x111c038845308ca 0x12d41ee815c8807 0xcec08b89811516 0x23c402d892b116e) (w 0x10cc06881a30986 0x27c4a087551106 0x1c405180950136 0x143451f82610e66))) (q (q (w 0x88c4c485090d5e 0x1374531409580ea 0x116c0ef8dad0e8e 0x30e470082a508c2) (w 0x131204dc2610e66 0xd8c12b82af042a 0x9bc04a829103ea 0x188c14a84190ed6)) (q (w 0x9843998c3900e2 0x88c4c4809b1036 0x24ac4b7821f0836 0x1546514095916e) (w 0x19e460285e30346 0xbfc1818117022a 0x85410888830cde 0xcbc12b82af0362)))) (q (q (q (w 0x12d41b188631212 0x22dc19d89811516 0x1c4137896f1256 0x2d9c20c8a41136a) (w 0x30e428486af0a1a 0x23c440d82610e66 0x188c04d8095083e 0x87c4b7892b116e)) (q (w 0x25611189890836 0x178c4c08ae9046d 0xa3c1e98ba7044e 0x250440d80a30882) (w 0x114c23286290806 0xa541118095130a 0x14345b380710836 0x110a04ac21f088e))) (q (q (w 0x379210fc2910f06 0x2bc222422388ee 0x190211bc3f1074a 0x307c363421f843e) (w 0x2acc5da8cf1006a 0x10c18784d2806b 0x157c36b428f8a26 0x257c496897114be)) (q (w 0x3044c2430f812a 0x24241978c048183 0x15342bc836309a6 0x220c43188410222) (w 0x257c0dc81bf0382 0x1b841308733012a 0x32fc4a8440389f6 0x9a456a8aef07fa))))) (q (q (q (q (w 0x161c0d982911a22 0x164c181888303ea 0x260404a895f00e2 0x14243b184fb0e42) (w 0x10c197841b1282 0x3314382895087fb 0x2b2420085f1044e 0x220c0d98ae715aa)) (q (w 0x10c19783fd0222 0x257c038892d1082 0x9843998981012a 0xc5421743fd9282) (w 0x220c0408bc515ba 0xff40de81b710c6 0x11d44fc847b1282 0x1644201881b0182))) (q (q (w 0x13ec28486e10ec6 0x24b44b884470fc6 0x2f92060c09512be 0xc3c4c4868506c2) (w 0x24b44b8852914be 0x1de2187c09512be 0x1f84187859509b6 0x257c06082610e66)) (q (w 0x1f8409c430f812a 0x297c431898904c2 0x25c42ca88cb0a52 0x260404a895f125a) (w 0x30618789850182 0x4442a680d30349 0x6e40e088831082 0x1b2437082ad1036)))) (q (q (q (w 0x98427d841b0e66 0x24ac45b80c109b6 0x261404a895f12de 0x4fc02140c1861e) (w 0x1282069c09512be 0x13642a78caf1ad2 0x1fd407383c11a02 0xa541978ad50c82)) (q (w 0x26144fc841b0086 0x257c060838901a6 0x39e4b8892d012a 0x39c2b284f10b29) (w 0xe24069898513f2 0x24b404a895f0182 0x280469f40e792e2 0x22d42e8841b052a))) (q (q (w 0x34c4c289f901ce 0x257c038892d12e2 0x3041c48387012a 0x340422187c880e3) (w 0x28cc1e282830782 0x2561c48de50eee 0x1f3c021833b01f1 0x25ec13087330f72)) (q (w 0x2622060c0711796 0xa54197833b0446 0x98420d80430e66 0x3044c2807112e2) (w 0x30631b866680e3 0x2222038c07111e1 0x148a069c3870c2a 0xf4c18840e78a9e)))))) (q (q (q (w 0x36c42ad848d0a46 0xb24248865081f3 0x1ebc3d886950e7e 0x85431386070ad2) (w 0xebc02b802304b6 0x2a6469a827f1416 0x2e2c28689e109f6 0x166417384070a02)) (q (w 0xb2632a84fe827f 0x170c187c4db0bfd 0x11218ac83b107e 0x20bc276831513f2) (w 0x136c27440459072 0xcee32a8070862b 0x1160228843062a 0x207c2af87e3078d))) (q (w 0x19fc34185f10696 0x210c41788390a52 0x35c1f0815c86c3 0x2f142c9842f04d2) (w 0x6140d988210102 0x13ec370882d1046 0x1d7c50d147e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,8412526041763293757582),(8,1026919682631073939),(10,657604719695413264),(14,16980344920),(21,856730678146176996341057290266),(22,1425454),(25,1058448728514551943),(26,72846451619423379055313071),(32,58639506901844915670564998),(33,60),(34,123709621993496),(35,247725469376651278),(36,65289410679054060817121415),(37,9297870661063897899023),(39,76473450479738995181469900),(46,11745353782),(50,119860794843279),(54,837756952401887248),(55,13651113095330943262770),(56,114),(57,1135020363647705166),(60,986399379740115086),(61,963203791195364248658964037649),(62,12322888955985366491143),(74,42041724009313180107943578230047916207),(77,309515236545868612610791063569),(78,114363102011527),(89,932352336927637648),(92,66196436693305054948745230),(93,1666400589322010674),(94,68727195009084),(95,76171182131329593450250374),(96,1085497817961980074),(97,68727195009053),(98,67707889381480482344501279),(99,68727060520977),(103,463901001343385614),(105,139104395854029),(111,34458075608697675058839579),(113,132505983885488),(115,1139534415481356442),(121,1396247837558046770),(123,1396172513025007638),(124,503678055741790088286143465109240276279323),(125,9335137998013805740176),(128,9335133493863080427692),(131,134700644655253),(140,68917073748282960456048834),(143,7748434236364347834515),(146,777497073694557694128294322202),(149,14831853648),(150,274752016553861145),(151,6510313552),(152,1135030811692597264),(155,1013396787307986972),(156,14020088508102268911645),(159,1382802750310584181911351040286974821047517218),(168,117570471193471488694116358),(174,1825580289944514897476308764278790),(191,8670996659068152176843),(193,68726725247035),(195,9298240005718076661856),(196,1139531115805499549),(198,626470506330017338879122858128),(199,483357),(201,1085481323139809415),(206,10469466166),(207,932332544376094855),(208,157232243359766),(209,157232243359758),(210,157232243326990),(211,70730425516595134570651674),(213,44131105699797614385815567),(225,68727195140188),(226,139104060407989),(230,80273610948643),(235,8634062628074497925258),(236,873792345753075846),(237,873796743799586950),(238,124804368777350),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(249,262473513392659557448776220682),(258,10846928735012546469894),(259,10847144907794660253702),(261,1085491220020134095),(262,70729023424475179238113414),(265,72846193360510446223368386),(267,3416427),(268,1058448728514699406),(270,53332220174353),(271,8892267506061763010702),(272,1842040973782482978),(273,9335137998015148032176),(278,113810125045895),(282,10994520702001000833034),(283,1058466322848276615),(284,10994736881380184383498),(286,596758131740044746872449204366),(287,113812004266123),(292,708169410360627974136431861807),(293,1053937981860438154),(294,1053944578930204810),(295,1053944579064422538),(300,8634058125026035843231),(302,2211005499581924213504224828604426),(304,413),(305,1053939631262097546),(306,9335137998015013798062),(308,12322906976431257542670),(309,1139543212648112304),(310,8855364983771751915550),(316,94906506713487256041439262),(324,792729753094307879),(326,792729752825872427),(327,32439284260886),(332,8855279414832968810608),(334,32989308600346),(343,2271877479334687806636249575604240),(348,5132029044302060292531397067882630),(349,9335079445721964552386),(350,14905446625006609326090),(351,8744698040578771058832),(353,20771215838525594552040946039781605407),(356,563013182924087356),(357,136123914096138964260731154650329780404230),(361,11289668611578937106450),(362,11289920815357093109778),(364,12483723443),(365,12081062034),(369,9335133493863080468652),(371,58830449360938),(372,15385107008019447037972),(377,139102986379445),(378,8043708243432174264408),(379,130305953980587),(381,193520556802136),(387,1515672),(388,21475221521),(391,1777768),(392,7505387856700126030729720984199195),(394,1777780),(395,11585690217834980130842),(401,1085481871150817389),(413,1024117),(414,960671695881713977011655163933),(415,117570471175457090184601610),(416,491568),(422,2515266397298923014271456770277404),(425,1135020366264647741),(427,139104395944141),(428,8043618171436137005087),(429,7583793199),(430,517972787932479526),(432,940910601075868805511739506712),(436,8855419042361449373723),(437,80273610948675),(447,14794739153262386675778),(450,79167991635984),(455,58639802126322834567553158),(461,1468216364308684806),(462,14020088509202183315548),(467,113263121064070),(469,563012082338488349),(471,37387722096124645897941296240132235270),(477,1080994218401956027),(478,557138303620693416452764680206),(479,7416487435122425118868),(483,132506990485680),(484,1085463728806281351),(485,846779546229489707),(486,896344759624742151614636867626),(488,1058448727440834699),(490,2028466290842674116885172300431366),(493,842269348257308807),(495,32644945174223510810738702),(498,896344759624742161511382515786),(499,12175328513094859710474),(500,7584096344),(502,32438411829274),(503,7158178969948368552070),(506,1062978718568669323),(507,990912328639283339),(508,1053962173398221003),(509,981897982156300426),(511,1053962173263995018),(512,1441258545937244330),(516,925743),(518,1630361895557537869),(520,113813212414094),(522,131948911910951),(523,2515308499047396165929477815418908),(524,420),(525,48),(528,517963988886544413),(531,78618302996522),(533,1504246261309063238),(534,1080977170467922012),(535,1504246261309063182),(536,1504246261309030414),(537,1504245711217672206),(540,123314123386406114666496025),(543,50583642456090),(549,123314603015258981840576578),(551,76473450479728548679901355),(555,1657386792527716369),(558,9335137998013269033148),(561,8855279415932480438384),(564,15975668591229441138710),(565,63778184724568),(566,8412670175645416308881),(567,1558296054712582170),(569,27808651491857247890653213),(574,8892389114799862808783),(575,30239925518358),(576,1558296054712647754),(578,2515266406971510306941989988876316),(579,193520556802128),(580,120410080764051),(581,7626473244195081538018886587613218),(586,1522266157712302098),(587,1522279351851835410),(590,626466576730713201534865498259),(592,119860996235410),(594,1693485416319975520),(595,2028471242300489109506482273075206),(598,76473450484228299546919088),(600,16617236399593237087901235419493253126),(602,21475860539),(603,1558295504352788506),(605,7859263338288086687922),(607,68725986779167),(609,2080555022),(611,8389001245),(612,8389550168),(615,1288061931101593622),(617,3691397142),(628,950360),(631,1026940025743884441),(634,950376),(635,8412728726838417309849),(636,9335137998562622144688),(637,432),(640,416),(641,9335137992516986142927),(644,428),(646,424),(647,57491443542417847953778846112267059206),(648,32438948806682),(649,2080587798),(650,6510280784),(651,2109618216107070640650051245113378),(652,63779392733266),(655,139100771705005),(658,990912328102002771),(669,123315045737123898500644930),(670,123314123386407213708361757),(674,8855446048568736088094),(675,371),(676,62128917250127),(678,1288059732078313497),(681,1139531116543705242),(682,8412710713539151020189),(684,100953939941839588544659470),(687,8412728729037172129949),(688,139104395993293),(691,9335079443521531822237),(692,307042983687456028022492430370),(693,9335115465721481019580),(694,68727262249052),(696,3579082731499056414746),(697,193520556695625),(698,6510051359),(699,10552519497145680912398),(701,50031738830877),(702,517972787932512298),(704,8892357580805304344770),(705,463901001410535438),(707,3288653839),(708,53332421484570),(709,106394770266998495654314081),(710,14698438810),(711,170436315242534),(713,43432789852177),(717,194620672491619),(718,194621209395299),(719,12987435652987310841948),(720,7584145496),(725,1771099123350428139534),(726,16913399896),(729,500916249433730844048614312445708524388418),(731,138554572144728),(741,563013732679901276),(742,9298167939323382202428),(743,13282160193960348811304),(745,1711436585595928635),(746,15638003880),(748,1032479775976032704315389599826),(749,12322861933837510909966),(750,8634058125027579355278),(766,10552519497145680912406),(767,852056),(768,68725987016733),(769,14905473674646081077292),(770,6973711486325084610614),(773,626470506330030860124707995828),(775,68725986951197),(776,385041),(777,50031738740758),(779,139104395591853),(780,50029859676174),(782,20605305834445075151186452002658992134),(783,1135037413930541228),(784,347),(786,62125561430054),(791,96768432914478),(794,986395533261389980),(797,13873086573691184054388),(801,96768768688296),(815,517946396431958042),(817,136129065463146919049809389030130734678022),(819,128104917229738),(820,76473450479740094089068732),(822,25233760344),(842,14351864145614343323654),(843,1058466323049865370),(844,14499438098204019736582),(845,206715971444761),(846,932341891634348167),(847,14315123789751604543522),(848,2621617),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,8633918497494601515146),(853,8412728727938801459403),(855,3514655),(856,3547451),(857,50032745373715),(858,9298244509318241714379),(861,1582191371073917348503010435743750),(862,132505044336841),(869,3514649),(870,3547417),(872,1585320401255915597),(873,3416349),(877,1288061931101593614),(878,1288055334031802385),(880,3547423),(881,14499591230488700059682),(882,138548934918205),(883,2515266397298923009767857142906908),(884,14499591248083033849922),(885,3187043),(886,990912328437547147),(887,3186983),(890,3350823),(891,3186987),(893,1139531114798792861),(895,3187015),(896,131951059410991),(898,486447589735653418),(900,62569364541482774636650513),(901,76473450479740094625972418),(902,3186995),(905,3350835),(906,3219787),(907,170976138706966),(909,8412728724089973891266),(910,50031738740750),(912,3547447),(913,1139534413400612981),(914,563013179299782678),(915,1024059),(918,8634121175970641477738),(919,1450044),(920,80273610948709),(923,481917599077490714),(925,16980345049),(926,62129386946608),(927,14647165200672710262850),(928,19109822912281631034617071769791774734),(929,3285329),(930,3318099),(931,14942313105852063088706),(932,711649014735487006),(933,15052993570294320398402),(934,80273610948710),(935,8634058125577939419337),(936,2621629),(937,1837511533753065478),(939,13577366650333239574575),(940,1080944184179867760),(942,9335079442422489530507),(943,96725502816238651771805737),(944,481935193277063182),(945,3514703),(947,1058448728716075162),(948,702641815480746012),(949,3449191),(950,70730204160213284889378951),(951,1053922586415644778),(953,62569069307998211073687698),(955,1139543212648317098),(957,3514715),(959,111838108835827811588194388),(960,8892384605702140330191),(963,8634058125027579117706),(964,3514721),(965,1139526716819398811),(967,9298244509316631060680),(969,1058448728514478214),(970,42041460298368810253537258489445081102),(971,114363102093451),(972,8670996659618042208395),(973,76170997623352613364146330),(975,132503030800430),(977,932341891634372743),(978,995415378242396298),(979,103366643884202),(980,8634062628076712738963),(982,8855283929978474725434),(986,33067857343278268256500813882572209388418291269666),(987,9298244509316631068872),(989,8855274888140710928435),(990,1139513521471742109),(991,1058448727910498350),(992,123616354638624696366809105),(993,114363102478537),(994,120410617782426),(995,120407194755214),(996,626470506330030859575153508546),(997,1058470171944280203),(998,1026919683100868776),(1000,837756952133451792),(1001,131953543487632),(1002,107212048482320),(1003,1085489020795371696),(1006,21475319837),(1007,481935743771099215),(1009,177),(1010,14026547292),(1011,1441275038544396384),(1012,189),(1013,8707921672962785812686),(1016,927805851984052285),(1017,1425521),(1018,132505715417264),(1019,259998541189180248672323338274),(1024,8633923006042299809964),(1025,925713),(1033,2080587790),(1042,684627416971264024),(1060,8892357563211104788655),(1061,43433863667738),(1069,63779392602162),(1076,1053965465825337440),(1077,335),(1085,1085497266461343889),(1091,1008908581313675322),(1092,132506990543048),(1094,1026944424662892738),(1096,87421308977176),(1098,282270278373146871828672757766),(1099,1612345298024587305),(1101,1338782651207984607975840436797446),(1103,1441281086395473966),(1105,8412728729038447247554),(1106,916146359274931756155043266610),(1107,123615100291544634567647238),(1108,11585073225236054728730),(1110,8670987639222433071242),(1112,8634058125577939419334),(1116,13208332681419164295238),(1118,1085496717980852429),(1120,14315123789751940145186),(1122,122407096840658888262115334),(1123,1585335794821455960),(1124,134704805863570),(1126,13429788193594314203180),(1127,9335133493862006169661),(1128,359),(1129,14161445043),(1130,1585329197751697425),(1152,2312442301262406305528384630046738),(1162,12685041810),(1164,9298167939323516395550),(1166,9335137998015013806255),(1175,132502963101784),(1180,16175136976),(1188,12683960337),(1195,9335061411529963667552),(1202,936862535235395729),(1210,1012721392766761445256419581966),(1221,1024029),(1222,463901001410535466),(1223,21475319861),(1224,104576031409769848825667615),(1225,196819561537571),(1226,1080987069696835665),(1227,113813011112078),(1228,1612416773058781282),(1229,995409880751382726),(1230,3383583),(1231,72846193360509895662207170),(1232,932356186829086879),(1233,123152886472800),(1234,11142315338119445266446),(1235,139100838338653),(1236,1080987066072694873),(1237,16107307055),(1238,103366643605651),(1239,1630397080533745738),(1240,3547457),(1241,3547184),(1242,3449209),(1243,702640715096104976),(1244,70730204160208885702017159),(1245,21475762193),(1246,8264979067335235330075),(1247,1085491219147604166),(1248,13893132430),(1250,66195846811884692344004763),(1251,139100771688618),(1252,1396179110094872614),(1253,596756016009261034817843495081),(1254,626470506071762928445131686082),(1255,986402131606364295),(1256,1139531116543754394),(1257,554662426383223026768455827592),(1258,27649237009),(1259,6936818032266620067982),(1260,11806997200289848819736),(1261,3383611),(1262,1080943082252017745),(1264,3481959),(1265,711652310518538270),(1266,9335151511563212128460),(1267,842260551895662620),(1268,26391433527310),(1269,96218677321870),(1270,9298244509318241820880),(1271,76472970792327787375550618),(1272,15839617219),(1273,932341891298746414),(1275,96218407903247),(1276,8892357587952331268290),(1278,11142297321521979711530),(1281,21475762223),(1282,13651108582383788974135),(1283,8855419025868775497821),(1284,3948013091778682150929),(1285,26391433527334),(1286,1080949679992578107),(1287,113813011087375),(1288,60154584807748857885839356254906302490),(1289,13208377720163478675471),(1290,932341891634348191),(1291,1288079525166702606),(1292,1666430276136091730),(1293,3375152),(1294,15089999657227509891106),(1295,122407429003680743806222365),(1296,9298086840444423774296),(1297,8892375595203142484102),(1299,319503),(1300,10551974489564368805902),(1301,1139544861244612796),(1302,8043708259925788049435),(1303,481918149437308975),(1304,68723436568618),(1306,7490080713748104462364),(1307,648548036309671951),(1308,1139543212648317130),(1309,927828394523099279),(1310,623994323983093688972834766890),(1311,3481935),(1312,3449143),(1313,53332488609809),(1314,1080950781651591198),(1315,14905419600110645796898),(1316,3383643),(1317,8855364983772758269967),(1318,986403780672577695),(1319,138550948626493),(1320,707150362641645626),(1321,981864992377716826),(1322,1134987379708313724),(1323,1008886590141939808),(1324,837749804301860922),(1325,1085491219147350155),(1326,193520556769360),(1327,9335079445721964413122),(1328,1139531116141191322),(1329,6510313560),(1330,3481903),(1331,8855274878243026100282),(1332,13355924648406880313355),(1333,113813010702478),(1334,1053921485226065969),(1335,1010265462141132823407404638274),(1336,8043618172539943247899),(1337,70730278001252019864174786),(1338,14765744323),(1339,102816485294234),(1340,13651108586233153658962),(1341,3383607),(1342,927827290380279867),(1343,981886976972283931),(1344,7261360160768999016160686343028808),(1345,129205704024239),(1346,175937632559279),(1347,1053944575104409658),(1348,128650578780214),(1349,21475860509),(1351,91277847448039477437923375),(1352,136128400686889749762659555718424179056646),(1353,80273610948662),(1354,932332544376094859),(1355,15772237994),(1356,3547439),(1357,9335079443522806939842),(1358,3416445),(1359,76473450479738995382894798),(1360,932341340804694166),(1362,13356005721448725102666),(1363,14315123807345938333762),(1364,11745411214),(1365,1134969235820077158),(1366,986391133402873998),(1367,104576031414278396255133725),(1368,842260551895662682),(1370,16107552912),(1371,130303873360014),(1372,103366643630131),(1373,1139534415481421978),(1374,1080947479962910744),(1375,175937967407151),(1376,3416411),(1377,563013182588461147),(1378,98967590600758),(1379,114363102060679),(1381,1013395688333910044),(1382,702630269064978460),(1383,9298240006267967348906),(1384,1630431714076123171),(1385,102265051201597),(1387,199018853261347),(1388,1135035759427665981),(1389,1612350795918393382),(1390,1288079523287638030),(1391,927821796849270862),(1392,53171148235782918548197830368667328518),(1393,8633787858466026315806),(1396,9298240006267967332527),(1397,129207784136843),(1398,12765709902292852490266),(1402,71032804635591001771557038),(1404,385065),(1405,1135030266030686301),(1408,1080987070167130256),(1411,1139540462862295197),(1412,8412661165696778182803),(1414,16443408563),(1420,118757322809415),(1421,990912328639144083),(1422,792729753027223687),(1423,3449203),(1425,103366643843242),(1426,76472970792326687528386754),(1427,115462009700441),(1432,114363101986951),(1434,13577312604388730871887),(1435,1134993975368638494),(1436,13208332681418425950255),(1437,1139544862318485724),(1438,14497112214),(1439,139102986346675),(1440,139104395690157),(1441,175938840789109),(1442,1135028614817284268),(1443,2069053383298060412922936460328966),(1446,517946396431851546),(1447,990912328639144095),(1451,76472970792326687863947406),(1452,1058449279075868826),(1453,113813010628743),(1454,1396172513025056790),(1455,68725987041368),(1459,3481963),(1460,96218677100678),(1462,120960977551507),(1466,1135037413930401964),(1467,846779546699251858),(1471,8633913992795529773222),(1472,517946946456313882),(1475,1058466322915647623),(1477,3416435),(1480,1585329197751697487),(1482,2170465435547780508135207559380998),(1483,130307229155533),(1484,206715904262229),(1486,1612350795918622790),(1490,87421510336535),(1492,8633913992245169733770),(1496,94904624852840169098043423),(1497,936862535235526815),(1498,1058448728581857422),(1499,12765561280205473407007),(1500,9335137998014477091017),(1502,3088444),(1505,121510598279222),(1506,1288072926217846801),(1509,227),(1510,1135039063399309484),(1511,1053937981860438159),(1512,123616539322239865447612450),(1520,132506990485703),(1525,1630361895557636173),(1526,247606446115881703097323814922),(1530,102815746965650),(1532,12765709898993713274909),(1534,517249969260297448407461202620828797698114),(1536,1139543212648267957),(1537,139104060408020),(1540,7383693401798483610300883088785451),(1543,1085496717980950733),(1545,842260551895662646),(1546,71032730812578761746538634),(1550,932341891634348177),(1552,1139534415480660029),(1553,103366643761299),(1557,117269494126185788209430562),(1559,132506990280785),(1561,130306826453197),(1564,21475860533),(1567,1630433368712503394),(1568,16443138194),(1569,13651153627726985224245),(1570,132506990272685),(1571,9335115471769533120691),(1573,1135011021960085660),(1574,30226244894692669781499910),(1575,15089945614031377539106),(1576,873796744135131270),(1577,68916852324294334302339214),(1580,3367548648892260790728930442054176270729756678),(1581,102816082509963),(1583,113812541137055),(1584,114363102257291),(1587,1053941280395296874),(1589,1058470171944542378),(1591,2089335797133173826439968242941962),(1592,13651113095330943262802),(1593,11031603344631304355874),(1594,72543814313632103021019278),(1596,1396179110363324454),(1597,29922832695026112912244742),(1602,206716575572072),(1603,9298244509316563935374),(1605,129207784546474),(1606,8892344068353730928655),(1608,12765628834750780792858),(1609,1008892086827352125),(1610,1135030261869445181),(1611,7600896314770914394139),(1612,8855274911783164182555),(1613,1085496717980688557),(1615,12322934001327489499150),(1616,1441238752647159838),(1617,163425616307353245215308726278),(1622,7158183480145401471146),(1623,14832787611),(1624,16443482292),(1625,139104060145844),(1626,231454983200871),(1628,9298244509318241452204),(1629,842260551761551502),(1631,986399381686542483),(1634,986391134476787871),(1635,139104395583661),(1636,1139539913509036205),(1637,96217939001479),(1638,842269349196808334),(1640,9335151511563211866284),(1641,1008892088639234076),(1642,86447494243346119557873678),(1643,72846340947976033335263408),(1644,8265123232005697019962),(1645,1139543212648366256),(1646,12322906976431257542726),(1648,8634062630277010899082),(1656,1058470170803527855),(1658,96768768532615),(1659,1085496717980590253),(1661,1657386792527913007),(1662,12064621012759039246370),(1663,14832836705),(1664,72846193360509896266252482),(1665,1139544862318485692),(1667,990912328639144093),(1669,9298140884736309698590),(1670,1058466322915647630),(1673,792729752825061391),(1674,128104850071694),(1675,87421510377614),(1676,8634058125027780444298),(1679,1080977166776803382),(1680,927828388281180175),(1681,76473450407667105881620661),(1682,13356040359),(1683,8634067138824709456076),(1686,128657693171867),(1689,87421509361679),(1690,13208386729564038815782),(1691,71032804604059206437519502),(1693,9298086833846011830353),(1694,7600761199081552486428),(1695,9298244509314483323048),(1696,16175112368),(1698,936862535235526801),(1700,1085481323139948679),(1703,128650444619881),(1705,13355924648408021327914),(1706,117111814414470),(1708,8043492070650799120522),(1711,1135006073687965813),(1712,1062978719843836079),(1713,1026919682631073959),(1715,138554572185712),(1718,206715971575911),(1719,8670843516337842946223),(1721,1085463728873414798),(1722,18777373921608059924081185396179214370),(1726,120410617364555),(1727,114363102224523),(1728,66195846802871445708161179),(1729,1396179110363324438),(1732,846779546028318867),(1733,1026919682631098536),(1734,113254932537383),(1737,981847947866824794),(1738,8265123242997524987979),(1740,67707889381477186628796509),(1741,98967590600806),(1747,175929444237359),(1748,873792346222944394),(1749,792729753027199111),(1750,122408351372412926619615298),(1751,747805852612901954708832616486),(1752,1139531116342124698),(1753,10847144907794660253719),(1754,8670956117324985655441),(1755,1914089222441812010),(1757,1058466873409659027),(1758,1085487920612253835),(1760,1085497267669303441),(1761,1139539912234213546),(1768,1085495067035623600),(1769,122406174417886809864421391),(1772,68917073743777711762563266),(1773,10884029392041627942946),(1774,1139543212648267893),(1778,1139543212648169648),(1781,1085495068646301872),(1784,139104060121269),(1786,936862535235256395),(1787,113652235435006656753975369),(1791,932356183070220359),(1792,21475172369),(1794,14955417426364607916704153666395979791),(1798,9298140900131283918875),(1800,9298140877039728304144),(1801,1135039057962598461),(1802,8855419025868774957083),(1808,981871590655615111),(1809,2535548817784198423396314847182882),(1811,14462490561363849658374),(1813,8264983604474263158880),(1814,1080962878159519856),(1815,539769061058762446553242501160),(1816,594245071879327059109264850984),(1817,936862535504150543),(1818,104576031436796394391986205),(1821,7018293135022669957784852675117087),(1822,108203104088588605979025455),(1823,1693485413769838650),(1824,8855491099955487432747),(1826,7600896314764337471503),(1827,9298240005716868702286),(1829,1134990677303369817),(1830,837753100084912186),(1832,8892384605701536342214),(1834,13651725653608265285682),(1837,581900130890490747562029564038),(1839,8855139796093801996316),(1840,5387070839946763657315),(1850,289712729499793042214287368198),(1851,9298212923639857995875),(1852,8633913992243559088167),(1853,1612398075589746786),(1855,1360149213027319846),(1858,76171182131347190535807123),(1859,7637740263871517638790),(1862,12684369951),(1864,1441283832623792187),(1866,203417369329699),(1868,72846193301955953345216706),(1870,109412029908202684592807978),(1885,62129319837744),(1893,13651540937845836177511),(1896,13960339651),(1905,128106930692230),(1909,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577981 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f41d78a8b103d 0x20c422384830ff2 0x28fc1b0820b0b2a 0x98428689b10fc2) (w 0xcec185804509f6 0x1f6421883b107a 0xcbc2ca86391959 0x1f842b686810a52)) (q (w 0x358432a82610be2 0x20bc1218bcb00e2 0x2a5a1b0c843008a 0x33c217822707a6) (w 0x111c24187f90106 0x20e423e85951062 0x20e2868a3f008a 0x18fc10984750fd5))) (q (q (w 0x17ac11389fd052a 0x20c294867f0be2 0x13ec1308a990fc2 0x210c41788391796) (w 0xcec1b088271052 0x1f641d807d1086 0x1f441587271085 0x20e4358cdc80fb)) (q (w 0xe8c1e087e31445 0x20e40228d0114be 0x1f7a109c07d105e 0x18444134361891a) (w 0x224441587f918b6 0x208409e814f0372 0x13643108aaf08de 0x20f41ee821306c2)))) (q (q (q (w 0x297c29488311772 0x159440f854f1066 0x20bc41c80451a02 0x5142d5421380fa) (w 0x89c14a88271042 0x25403a80c9031a 0x110c30485eb04d6 0x207c109839f1ca2)) (q (w 0x297c2a785651066 0x20e403e89f91a02 0x2565e58045105e 0x17c440f8b071055) (w 0xef41ef814502b2 0x13c41e859907ba 0xe345e580711066 0x2084040883b088e))) (q (q (w 0x20c42ca84830ff2 0x1f404a855d0416 0x12643ca418d808a 0x20e44108081031a) (w 0x20c42238389105e 0x165424187f90416 0x11403e80950aba 0x30041e4823c831b)) (q (w 0x29cc0d4882504ca 0x27441fb849d169e 0x2f2c41788390932 0x1574105838d0712) (w 0x634022807d012a 0xcd41a18bec8427 0x10c17382a900aa 0x20dc20d87610c22))))) (q (q (q (q (w 0x165424187f9088e 0x16640c681b3103e 0x20f41ee80711076 0x20c41c68bcb009e) (w 0x1f404a855d0416 0x1161098833008a 0x20fc0dc88030ff1 0x1c8c6b6404f808a)) (q (w 0xcdc3e7881f1086 0x2e04130832f066a 0xcbc627836480fb 0x147c2758cd10eea) (w 0x38f42dc802d075a 0x20dc411883d0b32 0x27842d085c30afe 0x194c27d89b10a1a))) (q (q (w 0x195442186570cb2 0x20a420c89b51ada 0x1c4022883f1076 0x11427d89b113b2) (w 0x10c6108842812b 0x56425a8d6d1066 0x98403e87330f9e 0x1c441d80951056)) (q (w 0x2084022883f1052 0x57c0ec4045809e 0x14b4553404f82c2 0x8bc161407d8a56) (w 0x201404088e0812b 0x3ae0758c4082c3 0x63616782c51729 0x132022c1110089)))) (q (q (q (w 0x136409d83bf0062 0x13669983048063 0x4ee1c386150959 0x243a109c4750881) (w 0x8f61ba8377137e 0x1362161c54f14e9 0x1e045cb43618212 0xe3603a8b68870f)) (q (w 0x20a1d7c72109f5 0x1be41cc873f1172 0xf7417382351946 0x106a11ac4190ed6) (w 0x353c4bf43bd948a 0x241c5ce89028783 0x6ae0d58ade878b 0xf7e4388091121d))) (q (q (w 0x139c27489a714c5 0xff6506890687ef 0x256c6ca8621096d 0x100e0bc813d128a) (w 0x4bc1a984531c25 0xd4e57d8a3d0086 0x2aa220fc0030ed9 0xf7450844618156)) (q (w 0x14dc29a87f688cb 0x24ec48688531a6a 0x178223bc1d308ca 0xab41548beb0ad2) (w 0x252c406834b0b32 0x95c0e9847710aa 0x17841eb856888f7 0x166415682a90bca)))))) (q (q (q (q (q (w 0x252c499880d0696 0x122a1ebc25710aa 0x123c323893b07b2 0x10fc232846f06e2) (w 0x9843e7847b07ae 0x2d9c4f085090ef6 0x119612b81d30a1a 0x223426c84bb0941)) (q (w 0x2b64633897f0276 0xc7c232896914da 0x10c113823b0502 0x7d409e84010836) (w 0xb0403882610e66 0x6e418382ff058a 0xf6c0048005036e 0x82401e81f50252))) (q (q (w 0x17420c8a4108c2 0x332c0bc841f00e2 0xe4425d8d628277 0xecc71743918942) (w 0xbec28a84770816 0x14243bd82610f0a 0x100c2868b6713c2 0x17fc5cc8647042a)) (q (w 0xe4426c84db0ce2 0x95c23281b5060e 0x8ec18f841b0086 0x4f40048401044e) (w 0x9843e787330412 0x4ec17f82c50582 0x4a41ed803d083e 0x5e420c8a41000a)))) (q (q (q (w 0x17423081f51996 0x15cc287439180e2 0x253442f893d0a62 0x74c1c8896712b6) (w 0x5c20f813b05fe 0x11840fa813d07b6 0x14243bd82610f0a 0x1c402e84191482)) (q (w 0xafa09dcccb02f2 0x35845d98ab7019a 0x82409d8bb5182a 0xc5e58461007a) (w 0x4ee0558ccb02f2 0xf9215fce4b12c1 0x1fa419243919b2a 0x100e09d8b6887b7))) (q (q (w 0x1d3434685290e81 0x100c03a807101d6 0xc74021834b14aa 0x73455889e707b6) (w 0x1dbc56f873106d6 0x7740bc8e87182a 0x3ae09d817102ea 0x89c0388e6105cd)) (q (w 0x2b7c1ee80eb06d7 0x3a1c60a876f1562 0x5c40ba81dd02f2 0xdac5fa40eb8276) (w 0x3a1c56f80eb07ba 0x33145fa436b8276 0x3ac09d836b14a6 0x1dbc1218bf486d7))))) (q (q (q (q (w 0xdae075813b06d6 0xf6e1b587e91845 0x1f5c264801d1305 0x3b8c6e8440389b6) (w 0x25fc20184d9074e 0x984399836714da 0x27c55080130276 0x3ac09381ad0506)) (q (w 0xf6e1ed824306d6 0x3bc201c7e9064d 0x3ac1b583db083f 0x1fc42f043db80e2) (w 0xf5c10385991aa6 0xd3434f81850dde 0x19b427484c90cb2 0x14345b382610f9e))) (q (q (w 0x81e10881cf04ae 0xc1c0d781b706a5 0x288c3e68101044a 0xe9c1c4838b0786) (w 0x9410384db09b2 0xb0416b830105fe 0xc9c6c48227050e 0x106c1978401052a)) (q (w 0xc2c1378ce10086 0x1c409d809f0026 0x29041308733035a 0xdac0938aa10832) (w 0x107c1ed85d701d6 0x107a103c0eb06d6 0xc3c26c422581d6 0x3ac550813b1dc6)))) (q (q (q (w 0x49c10382250b82 0x3ac62d805d06d6 0x2941228b6881d7 0xebc18140a58006) (w 0x81e16684d28277 0x89628685991b6d 0x1782122c93b127a 0x14345b387051b26)) (q (w 0x24141ae8902850f 0xd4e2e18d34860f 0x24144818e3d11b5 0xe2e22f8d7486d7) (w 0x241c47e854911f1 0x81e10388ee875f 0x13621e1c2cd0e6d 0x33fc47243d7995e))) (q (q (w 0xaee46f88e90576 0xaec47986011785 0x132215dc84d09b6 0x7447943db89b6) (w 0xaee15d84db07b6 0x1cea20fc54911dd 0xaec1ed88f30aca 0xccc5e8841a88c3)) (q (w 0x195c32c80430e96 0x22fc02e886c88cb 0x6fc4dd880480bb 0x11de47782610e66) (w 0xe5c4e883d511c5 0x2f142178431027a 0x43c08586af0ec6 0x58425184c30a12))))))) (q (q (q (q (q (q (w 0x82c680844711c2 0x222c47385650b2a 0x6cc43688df11d2 0x11ee41481bf100a) (w 0xe5c25a83d502b9 0x128c217843100b6 0x2f142ca8d01088e 0x42c39986af0ec6)) (q (w 0x130c1308509021e 0x239c10588e102c2 0x237c47488dd1116 0x576414880510da) (w 0x1c741eaccf111b5 0x10c620e80810ab2 0x21b421886bd11c1 0xfe2218c5090ec6))) (q (q (w 0x2edc46d8b590e9e 0x8d21fcc8e307a6 0x10342ef88e10bf6 0x2d644768a890d7a) (w 0x120446d8157091e 0x239c5db86b308de 0x14243bd88eb11ba 0x8d645f850d16ce)) (q (w 0xf7438e83d511d9 0x8d435e88e102c2 0x1dec45f83f90862 0x2f2c43685090c22) (w 0x6440ca88e3100a 0x157c2b185510b22 0x11ec479815d0a52 0x61446f88e9037a)))) (q (q (q (w 0x6fc47584610366 0x4ba0aec07108ee 0x19dc09741618a5e 0x8d63f48b408323) (w 0x153c54d8487122d 0x108448243d58a52 0x190a1fcc94d10be 0x19ba0f3c1e70476)) (q (w 0x291c20d4421977a 0x225c0c682fe8863 0x38f42d281ff0b32 0x354c2df836d0732) (w 0x13ec390859903fe 0x14345b384190ed6 0xc046d982fe831b 0x238c38e886c88ef))) (q (q (w 0x119420b447b91b6 0x13a410a82570766 0x1ccc1b383630bfe 0x98428a8b5f0a5a) (w 0x239c26d88e314c6 0xaec0c288dd1116 0x121220bc46111ca 0xf6c5cc85ff0766)) (q (w 0xaec0c288dd11ce 0x14542058419136a 0x136c23088e514c6 0x2a4a15dc41709fa) (w 0x321edc16902da 0xbb416c44179a2a 0x238420f88e485db 0x25b43f18d40883f))))) (q (q (q (q (w 0x357c20c89b51ada 0x7c40f781eb1b36 0x7be65a841883d7 0x1a2a0f8c0eb0059) (w 0x26c42d785b10ea2 0x8920f5c1eb09f6 0x172433744618be6 0x154468344658442)) (q (w 0x122e1c5812e88fb 0xc0a248c409120d 0x3844243449d870a 0x172c44244ab901e) (w 0x177414944ad9a16 0x126438d84428527 0x220225dc1eb06f2 0xa8c54744c58812))) (q (q (w 0x203c4ac88fd12ba 0x4bc54c88e512b6 0x8bc06742a389f6 0x1dbc0ff835c89d7) (w 0xe4a276ca930e9a 0x7ac52f439383d6 0x13be0f584ee89e3 0x1d7227fc1eb16ad)) (q (w 0x7ac584450f83d6 0x14d60f5888c8a3f 0x13da29bc1eb13f1 0x7ac00844f783d6) (w 0x1e0f580068023 0x15522a0c1eb0e15 0x7ac2b3455183d6 0x15660f58c528aab)))) (q (q (q (w 0x2c922afc1eb0f99 0x7ac680456383d6 0x4660f581188acf 0x335a2bcc1eb0b01) (w 0x7ac6c5457f83d6 0x16460f58e988b03 0x1aaa2d5c1eb13dd 0x7ac0bf45af83d6)) (q (w 0x16c60f588a282ff 0x19a2006c1eb0019 0x7ac3e445bd83d6 0x11b60f5846c8c03) (w 0x272a303c1eb0f31 0x7ac4e6461583d6 0x18860f588488c37 0x182a31bc1eb1a6d))) (q (q (w 0x7ac6ec460b83d6 0x19760f58af48c87 0xf52111c1eb0445 0x7ac4cf43d583d6) (w 0x7ae0f584168cd3 0x28bc34a83390679 0xf0c166814b028e 0x4d20a3c1f703fa)) (q (w 0x52e20581331522 0xd8c14a832f0445 0x3774210433986ce 0x9ac2e0832f0aaa) (w 0x9ae304863d0446 0x151c1b883731409 0xdc6435842a867b 0x24e220bc33d00e1)))))) (q (q (q (q (q (w 0x23d41218d610182 0x23d2060cbcb082e 0xdc4486433d867a 0xdb46b08639006a) (w 0xcf42238bcb06de 0x16fa01ac0710182 0xd446181ff11a2 0xd648f837306da)) (q (w 0x16e42e087e30c79 0x17c41b684190ed6 0xdcc2868b670bbe 0xdbc48f80351246) (w 0x10643b58b9c806b 0xd4493837306da 0x69201ac8dd123e 0x26c4370836713ee))) (q (q (w 0xcf619980428183 0xdb604381570345 0x20d443b81110a25 0x16e458c865086df) (w 0xdce224848686e3 0x26609480990359 0xfc422284d109fd 0xe4c24c8562882f)) (q (w 0x13fe59f82da8843 0x8646668a770019 0x146c34745478486 0x27623c809c8c73) (w 0x122a336c4e714c5 0xd34298848b806a 0x1a9a33bc2a70556 0x10c57c829705be)))) (q (q (q (w 0xd420d843909a6 0x19f6204893e8cf3 0xd404780890d29 0x89c18687ac8d07) (w 0x2304341827f061b 0x106c16080d905be 0x23bc20a830305fe 0x19f4204896b1166)) (q (w 0x143453284191482 0xc3233ec043065e 0x2572186c2c1065e 0x253c0dc846f140e) (w 0x14c0d883fd155a 0x33c00f869500ae 0x2ad44bc80a1061a 0x42406c85011582))) (q (q (w 0xb7c46084150606 0x10c20c8a4101e6 0x23bc137841b12d6 0x68a186c0351166) (w 0xcfc6e9827f00b2 0x2304523830d098a 0x3cc18180d905be 0x106c5208a650d5e)) (q (w 0x106428685090086 0x22cc4b5826f082a 0x1a9a079c03511de 0xc3601a843915f2) (w 0xc2262c5c71bed 0x2a7c6004683891a 0x1aae0dc88068d27 0x300a123c2470eed))))) (q (q (q (q (w 0x6d44ca46ad85ee 0xdb419f807c8d6f 0x145453186af089a 0x20a35fc0350a12) (w 0xd42c2807d075a 0x1616349860a8107 0xc02305c2b50c81 0x1a8c30146938e2e)) (q (w 0x7c203805704be 0x11bc0c5868501b6 0x1b4c54e81a117f2 0x1ccc39a899d1492) (w 0x10a0c5c0350a72 0x5a40bd825f87fa 0x25744d4846a82d3 0x14e66d8898688d7))) (q (q (w 0x173a301c727130d 0xbec4ae46c78f42 0x2202367c4db0a6a 0x1d441f87c70222) (w 0xe541d38433077e 0x14a418086cf09b2 0x1f14293852107a6 0x5a449f8013000a)) (q (w 0x1e143b18a4111de 0xbac13085090832 0x314407282c105b2 0x3bc002800b0026) (w 0xbb43458e5481cb 0x149c1e985df0be2 0x14042cc8b671716 0x1c416089790a1a)))) (q (q (q (w 0x5a4072869712fe 0x2aec0e440e581de 0x27ac051819506be 0x6567168aa11646) (w 0x1544235839f0a3d 0x4c061886108fa 0x14a40b487c500e2 0x30e4c38d671636)) (q (w 0x2c6c0ca831b0d16 0x1f1434b83bb05ae 0x140058c5102d2 0x65600980ef01ca) (w 0x65411d89c70185 0xb2061c0ef01ca 0xb2061c0c301e6 0x19f43998195950a))) (q (q (w 0x5a40058ce104c2 0xbae07280ef0186 0x30e06182d71961 0x220464c80950a71) (w 0xd4483896b1166 0x36c45188986812b 0x2692176c169093e 0xbb44308147009a)) (q (w 0x23bc16683c3012a 0x143420c8a651482 0x25ac459802d1c82 0x127c34b897f00e2) (w 0x13601a890702d2 0x4245d481f508fd 0x1a5c0058aa10162 0xb340268169093e)))))))) (q (q (q (q (q (q (q (w 0x261a04ac071120e 0x4244838db10e4a 0x51e0b4849f00e2 0xb62176c1110e49) (w 0x20fa072c0e505e2 0x51c07880ff05da 0x254440890700e2 0x127c6d8898701ca)) (q (w 0xe3436d40f182d2 0x142428886af044e 0x32644308907059a 0x1404a888101e2) (w 0x136477804d00e2 0x30c02681690805 0x13624f804d1636 0xbac77584c11619))) (q (q (w 0x2563f48169064e 0x16644bf40c381ca 0x20fc088820681cb 0x97a078c8ef1102) (w 0x5a4078811f01fe 0x30c0388095120e 0x6bc12f40c3893e 0x872078c0c3012a)) (q (w 0x6cc40c895d1352 0x1f74430893f0362 0x134130873301e2 0x2560618095120e) (w 0x98440c89d50059 0x281c09740c3836a 0x6bc0db895d132a 0x2540618aa1036a)))) (q (q (q (w 0x57c12f40c3823a 0x30e00280c308c6 0x3c613087331d21 0x2a8401681b11355) (w 0x285207fc0f102be 0xc241b3802d052a 0x21840fa81b11032 0x1ccc08487dd0606)) (q (w 0x23bc27d872104c2 0x1f0421c40ff81fe 0x257420d8e01131e 0x1ccc0d881b31032) (w 0x20fc4b588b304c2 0x24fc04a894f0186 0x3c6078803501fe 0x11241a183471c61))) (q (q (w 0x2be402184df09ca 0x21845038a63025e 0x1449f80b70362 0x254061883f0016) (w 0xb40938171035a 0x30e078890701d6 0x257406180a11355 0xb40938171035a)) (q (w 0x30e078890701d6 0x2a6419783cb04fd 0x7c2075c4fb0086 0x3c448381b91356) (w 0x184401640c38186 0x3fe3f48ab881e3 0xb34349411d89a6 0x47208fc90706d2))))) (q (q (q (q (w 0x6f4022811f02ce 0x30c440807111de 0x3854289411d812a 0x2540618881023a) (w 0x51c0e08044828f 0x18620afc0c31102 0x24fc0af88190102 0x25408e8861129e)) (q (w 0x1e4a0afc0c31102 0x3c430c825f00ea 0x22040028095129e 0x3c608e88610186) (w 0x1e1c1ca8a2706b9 0x3c44bf861900ea 0x474430894f1032 0x2c0af8979012a))) (q (q (w 0x1140e080c31102 0x2560618881028e 0x354a078c98511de 0x2e5208ec3dd1812) (w 0xd40004147806a 0x57e01a86a28003 0x16ca0b4c0350d49 0xd42424207806a)) (q (w 0xb6601a873e84bf 0x1d1a175c03506fd 0xd455342ed806a 0xdfe01a874a85e3) (w 0x1a521c6c0350dd1 0xd434c43bf806a 0x100e01a88c48797 0x328a231c035114d)))) (q (q (q (w 0xd4637446b806a 0x121601a87f688ff 0x316226fc0351b59 0xd429d44e5806a) (w 0x14ee01a8dd28a73 0x54219fc035067d 0xd429e4151806a 0x154601a8bfc8a7b)) (q (w 0x38122d9c0351129 0xd430e4695806a 0x12c601a84b08c3b 0x25d2165c0350595) (w 0xd42254699806a 0x1a8e01a8a1e8897 0xe2a352c0350d75 0xd4537438b806a))) (q (q (w 0x1b3e01a87408d77 0x2b8221cc0350871 0xd444d46d3806a 0x1ee01a807a8dab) (w 0x4fa28bc0350a2d 0xd404d413f806a 0x1b5e01a8e228137 0x198a03ec03500f9)) (q (w 0xd40a54663806a 0xb420a813a806b 0xd24242413b91de 0x105605487588297) (w 0x186a36cc19914e1 0x33243cd461b8586 0x1ba60a1829c8dbf 0x1be600783f30ab1)))))) (q (q (q (q (q (w 0x2a4001806716d1 0x2a41f9800f0ab2 0x16c408c87c28153 0x1bb61f9800f0dda) (w 0x10f42238bf50545 0x18c04b800b0b22 0x3c5e586070932 0x1bb41f985230a52)) (q (w 0x1344054802d0df2 0x2a5a04bc3f30a4e 0x19e04b806707e6 0x21dc422860f1109) (w 0xe141ae88148547 0x1abc15186dd102e 0x1c424c85630a12 0x11041ca84470af2))) (q (q (w 0x36f42228213132e 0x5b409e83f3001e 0x19c04b817700c2 0x23ca1f9c0a9005a) (w 0x5b409e81250a1e 0x5f427d86b100c2 0x2a40168067012e 0x17143a9835c80c3)) (q (w 0x223c1b581ff02d2 0x4961e189071206 0x4944828b4d10bd 0x68c00f8061022a) (w 0x106428986af0ed6 0x14420e80710a12 0x2a4016816d027a 0x25c0be806707e6)))) (q (q (q (w 0x21bc1e1807080c3 0xc12092c86d10fe 0x184092416d859e 0x4f4054802d00ce) (w 0x18604b817702fa 0x7740308dbb1cb5 0xbc2033cb6d00c2 0xc045cc82cf077e)) (q (w 0x177c12a846a812f 0x34d2054c3dd1aa6 0xf84534412591a2 0x3d416382e882ef) (w 0xe3437183310cc2 0x3d610286f10796 0x220408681af107d 0xcc434f833f077e))) (q (q (w 0x22cc4b5890707fa 0xb1e02a81f2821b 0x1c84119875f0595 0x13ec32f871d0e66) (w 0x22cc4b5841b04c2 0x45c4a7833d12fe 0x47e4838369023e 0xed400c852d0961)) (q (w 0x4d409982fb14ba 0x14c38f86cb0f12 0x44402383010d26 0x640ab803485d3) (w 0x68451482fb14ba 0x1b2c3578789026a 0x191c2b840198222 0xbac16a81570a5a))))) (q (q (q (q (w 0x1b04361870d077e 0x6c06a84b301fa 0xb8409a81330772 0xecc04b85b28037) (w 0x29740ab80210a5a 0x1e340d08a2905f6 0x6c36486cd133a 0x1a6c339830305c2)) (q (w 0xba400c87d90e3e 0x1a7a00cc4e70222 0xfc4033401b877e 0x195427a4035970e) (w 0x25e456824e80cf 0x1f9206ac23d1251 0x114c05c40fd8a52 0x4ce09f82248173))) (q (q (w 0x1704313863d1251 0x89409282671416 0x89c3b7824b04c6 0x1d3454981ff03b2) (w 0x95c1864135805a 0x14bc2b686850cb6 0x9843f08731039a 0x6e452b81b5104a)) (q (w 0xf7c0d58a4d14a6 0x282c03a89c115be 0xde451c8a55019e 0x17a42f8802d03fe) (w 0xb209fc37703ba 0x1d6401681ff0c4a 0x89c5498135027e 0x7641bb80970e9a)))) (q (q (q (w 0x6aa04bc07103ba 0x4f42c641358372 0x1abc3a4813f8346 0x243c62f823d8a12) (w 0x642127c1d9012e 0x26fc2ec8a57185e 0xb9c494850b0a0e 0x68c2cc822508c2)) (q (w 0x2a0c11d876f16ea 0x93c529871d11ee 0x295428485010d5e 0xe0c1bb8375044e) (w 0x1d340388c5f0e92 0x25c0ec890f0506 0xc9c2858a188323 0x166409e835505ce))) (q (q (w 0x2b743b781a30ed2 0x23dc3578b1f1506 0x294c38e85090832 0x1c462f8749044e) (w 0x76404b890f0e9a 0x243c62f823d0322 0xdd4222809703b2 0x283c0ec890f06ee)) (q (w 0x7641bb8375121e 0x46e21c811a8323 0xcd448b81bf0ed1 0xf2c0b486c50236) (w 0x197c288829d05a2 0x90c52c81590c26 0x14345b38e9d124a 0x76439881cd044e))))))) (q (q (q (q (q (q (w 0x294c3a68191012e 0x764040880900e2 0x46e0c8808d010e 0x209211ec4db1679) (w 0x80c0d781690872 0x6cc52b8ba5060a 0x14c0ad814f0ed2 0x2a4c32f82cd027a)) (q (w 0x3a74492824314b2 0x143420c8b671482 0x89c08d887100e2 0x1d340c88731039a) (w 0x76404b8a5300ea 0x29544c5876880a7 0x46e1bc82c308fa 0x178a0a7c5f10449))) (q (q (w 0x111c21189290646 0x29d429483d51722 0x1e245b3898b1262 0xe0411385090a1a) (w 0x46c52b876f0ed2 0x25c04088091506 0x7640c880530e92 0x46c528858c8237)) (q (w 0x764029830b09fa 0xa7419b8a548237 0x29d431a813d0ab6 0x89c0ec80530b1a) (w 0x8f208dc11b14b2 0xfb43b4415b8212 0x89c2c6813d02ca 0x46c11eca4d14b2)))) (q (q (q (w 0x764029837706f2 0xddc1bc823c80a7 0x156c31a411b83b2 0x4f40d1423d94ea) (w 0x1424357813e849f 0x76408d874900a6 0xb9c2cc80708237 0x6443a683dd044e)) (q (w 0x25c0ec8a830ede 0x1d2204bc11b14a6 0x6c4404413f942e 0x27c43ac85f108ae) (w 0x98e1bb81dd1472 0x295451882cd1525 0x4fc2bd876904c6 0x2d9c0388e9d124a))) (q (q (w 0x98428686af0f72 0x89c04b8a590a12 0x294c029874d0322 0x23ba029c1d90236) (w 0x16d432640978f76 0x14bc600890a827f 0xf8c0b442638a52 0x11bc00f849306fe)) (q (w 0x1864289843f0b12 0x516284877b028a 0x72133c0570d49 0x1014097401d8a52) (w 0x14243b18449085e 0xb4c16f836285ab 0x2341cc843285c3 0xeb41df807c85d3))))) (q (q (q (q (w 0x141c215842f0046 0x389a03ec36d02a6 0x137417842eb8796 0x1abc1b6833f0d7e) (w 0x84415742fb8a12 0x106c17f83310666 0x2b34430430d86c6 0x7d4182432390ca)) (q (w 0xe065d4802c867b 0x1c021c1ca4f1701 0x13621c6c2950c7e 0xece093849b074e) (w 0xb204ac0950eb1 0xadc01643b58146 0x1a428e83fe8773 0x184c36882fa8797))) (q (q (w 0x118a1eac2610f0a 0x1a344c143e3811a 0xfb629486530caa 0x1dfc63c85b50b35) (w 0x1e4429e852d069a 0x77c353874505da 0x19342da897687e7 0x1b5c1f982c505fe)) (q (w 0x22bc1f6866f042a 0x2e2c13087cf12ce 0x138c27d87210a02 0x85612b832f09ba) (w 0x19bc2e0862b0e59 0x25da1f6c447052a 0x1c8417f86450b76 0x19ac20c876b09f6)))) (q (q (q (w 0xabc0ff897687e7 0xfcc108851708b6 0xfb433586590916 0x10c12b8215025e) (w 0x259c45784dd06ce 0x85613087cf0e66 0x86010802306b9 0xfb602c805b05cd)) (q (w 0xb211dc23b0059 0x7453142198432 0xfce200802c803b 0xb2200c5470059) (w 0x26f44a2442b99e2 0xddc02985ee887f 0xfa444044578026 0x124e294852488c7))) (q (q (w 0x14520f3c2b103cd 0x73c13f42b188be 0x376c23b445f83a2 0x12c639388848937) (w 0x12ce097842308dd 0xbea273ca4f0085 0x1b4447f88db0ae6 0x259a17dc5090f12)) (q (w 0x13d63d785a3023a 0x2582283c2cd0619 0xdfa285c8fd096a 0x143e0218a1d09ba) (w 0xefa17dc2fb11f9 0x23b417883dd0d66 0x1424357836d11ce 0xf5419f84f48a2f)))))) (q (q (q (q (q (w 0x12cc29585730a2e 0xdb456887890da2 0x1abc0d1808d0a26 0x1f7442644f58a12) (w 0x13ec4d883388a2f 0x84411982ca8a4b 0x197c63c81170666 0x184c38e8b810836)) (q (w 0x23e4516893d11c2 0x1c840cc89371132 0x12d44a1454789f6 0x1324485456d91f2) (w 0x15ee4cd88b08ae3 0x2ce76884790165 0x1afa2c6c33f0d3d 0x286a1eac3d509c6))) (q (q (w 0xfa447e4591855a 0xf561ea86128b8b 0x121a20ac0af0829 0x126a29fc4490a7e) (w 0x106c19983310556 0x1766166840906c6 0xaac043808d0595 0x181e20d84c3054e)) (q (w 0x300a312c40901e5 0x114c097462b8c12 0x18d647c88fd120e 0x23cc45d89730a0d) (w 0x14f41a18c4e8a0f 0x16942d38b348c8b 0xdfc26e86ba8cb7 0xcfa29fc53f0ae6)))) (q (q (q (w 0xbc436d84cf010e 0x45c0d244cf84be 0x73c73f88b28cc3 0x130c1f185128ce7) (w 0x1a4e527836287c7 0x23ec47c8e3b11f9 0x69e0d389448d37 0x13d235dc2870489)) (q (w 0x238c47288e114fe 0x14043bd821711b6 0x19d45e585850a12 0xcd437446bf8c46) (w 0x36c409e829c8d83 0x2cec34784b9065e 0x1b04426855b0c56 0x18243bb822711b6))) (q (q (w 0x1a3214ec6bf1796 0x123432586531d1a 0x2a240ce855b1a4e 0x106458f88db11ca) (w 0x67635f8357053a 0x74442a885907a9 0x22a432f818f14fa 0x1ccc36c869b0fce)) (q (w 0x1ac4284877b04c2 0x944373429d89f6 0xd8c74e889709a6 0x240c54382fb0836) (w 0x23fc44788f9120a 0x1dac130873311f6 0x61428082170832 0x56427a429d853a))))) (q (q (q (q (w 0x133a17dc5090ef6 0x195c0408a4305aa 0x252c452830d0ae6 0x1ccc17d889d128e) (w 0x142435782610f0a 0xb3420c8b1f1482 0xf562a3893285ab 0x252c4a6809109d5)) (q (w 0xc3216ac2fb05aa 0x22844aa8249178a 0xb341ea82d5087e 0x1abc1308733053a) (w 0x85c20c8a410a12 0xdca16ac1990a02 0x77c35382ed0a7a 0xb7c32642fb8686))) (q (q (w 0xbec1b9c34d0cb2 0x7444b825709ba 0x2a1c20d83630ae6 0x223c47c88fd1206) (w 0x1e14399867511fe 0x106458f876b04c2 0x5dc08a801a8973 0xcc419981fb0406)) (q (w 0xd8c17f8599051e 0x217442f884710b2 0x106452082610e66 0x193a267c18f059a) (w 0x1ccc693848d1686 0x13ae20c8b1f04c2 0x13ac2ad84cf10a5 0xd5c25c82cd031e)))) (q (q (q (w 0x1494280821705aa 0x6763118675033a 0x23ec36c8cd908dd 0x40c34184808973) (w 0x346d482631be2 0xad415b82831056 0x12e40c2826b0032 0x236c19c87331492)) (q (w 0x23ec47f888f11fa 0x9941fa8cf70eee 0x18244f8854107a6 0x2f2c51c83f1117a) (w 0xcd42394019833a 0x7ac66d41038a62 0x2b1444482b500ca 0x18243158c010712))) (q (q (w 0x7ae5e58a3919ee 0x1ddc0f5844f0aa9 0x28e41f8860913e2 0x238c081884d1796) (w 0x1ddc113826511ca 0x2f2c51c83f107a6 0x276c39983388207 0x22220f5c6d90632)) (q (w 0x18ac26c8389086a 0x12dc0848529091a 0x1abc3bd81a1176e 0x89c0ac83190e56) (w 0x27c42a083d30eee 0x2f2c51c88bd0c12 0x5446154263859a 0xc4c16e81fb0406))))))))) (q (q (q (q (q (q (q (q (w 0x276c00682ff0632 0x1ccc15a828314f6 0x251c4a5833904d6 0xb340f58263113a) (w 0x89c1f880190206 0x1ddc67b8a3913e2 0x6745e5860904ca 0x33640a2884e8033)) (q (w 0x23ec47e888f11fe 0x40c0c283728207 0x95c49784dd09c6 0x106c44b8363052a) (w 0x223c47f867511b6 0x2a1c481890511fa 0x2c7c3b584fb1362 0x1082081c0190832))) (q (q (w 0x7ae1e981458d7a 0xcbc27c85f10bbe 0xd5c20d8363052a 0x14044d882170206) (w 0x23dc4828a8709f6 0x1872081c019033a 0x7c17385df0d66 0x103c131c6130e3a)) (q (w 0xbc2132c5df176e 0x38042e382050dde 0x128c1ae85b91412 0x11e42bc8395101e) (w 0xf4c1ec8441088a 0x7c3b5821704ca 0x14043bd89b100ea 0x13ec38e86130832)))) (q (q (q (w 0x245c4aa89590a12 0x188c434894512b6 0x16e42828a78840b 0x111c1ca812f0a2a) (w 0x98c1e98441088a 0x16243b58b1f042e 0x11ec03a84190a02 0x238c53f88ed1512)) (q (w 0x19d40cc820511d6 0x40c00c819d0c46 0x98e146802c840b 0x1c745d8865f00ea) (w 0x13ec35882cd02b2 0x1664335837084cb 0x854132894b114a 0xbfc49781f509b6))) (q (q (w 0x1dac58f82950212 0x106420d828f1482 0x40c1028019059a 0xb2c70086a484d7) (w 0x45411582330e66 0x197c1e182610042 0x25544ac871d0c26 0x251421f895b1142)) (q (w 0x67420e820504d6 0xc42102c1030032 0xaec54484d9091a 0x110c03a81a50212) (w 0x4f44e885790b56 0x106458f85090d5e 0x2b141e483da834b 0x156c60181c513a2))))) (q (q (q (q (w 0xb462287dd109a 0xb9c2ef822f0be2 0x6940d180751512 0x142435782610e66) (w 0x7ac4768199047a 0x6960cc823d06ae 0x177c2f1823318f5 0x4542f8814507a6)) (q (w 0x9410884f9042a 0xcc4199801d051e 0xd8c17f8295065e 0x85c0d282cd0836) (w 0x106428087331482 0x66411e835704c2 0x67400c8103040a 0x50c07c8856828b))) (q (q (w 0xa2401640f9827a 0xf0c63c824d052a 0x1d447282350836 0x2c7c10b80f90346) (w 0x106428086af1482 0x514434895b0a12 0x64081820500c2 0x196433b4019833a)) (q (w 0x106c1b18e3f09ba 0x1ccc3e781038b8a 0x23f448388fb04c2 0x19d40a1c8ff111e) (w 0x114c10341458032 0x23bc5c8857309ba 0x23ac47088e7083e 0x1ee43c280190cea)))) (q (q (q (w 0x196c34f419d84c2 0x664516836902a2 0x68c689865e834b 0x73c0128211034a) (w 0xa3c198833303ea 0x106c1b182ff052a 0x674166867d005a 0x9843dc87330032)) (q (w 0x106452085090d5e 0x9443af81f2833b 0x129432f841b0cb2 0x24d4124836d11ca) (w 0x6744a2843f12aa 0x1f3c39980190332 0x290428486af04c2 0x1314540419d8832))) (q (q (w 0x144429586490c8e 0x15c02a8bb7096e 0x14243bd82610f9e 0xf9a0d2c4190ed6) (w 0x24c35986b90e2a 0x7c0d284090d4a 0x1c7430985890b22 0x238c53f88ef0b86)) (q (w 0x98447588e71116 0x5444a3869e8127 0x9d4131415982b2 0x5640d1865f00ea) (w 0x7d40e780250422 0xa5414783310666 0xb3420d836305fe 0x1abc13087330126)))))) (q (q (q (q (q (w 0x107420c8a410a12 0xa9c15582c6804b 0x106c32f84090cb2 0x257438e88e5094a) (w 0x944a2843f12aa 0x6413087cf033a 0x81a012c1450bae 0x24e3dc84dd09c6)) (q (w 0x23fc13086350a92 0x19d448388f908a6 0x51648180190bae 0x18b440384471b69) (w 0x17c413087b90b22 0x51432e83f10bd2 0x2f2c48389030b86 0x4320a2c019004a))) (q (q (w 0x45c0fd8bc502aa 0xa3c63c830d0666 0x19f4477809706c6 0x24fc459896b12f2) (w 0x142435782610e66 0x2d1a04bc4191482 0xa9c15581170662 0x106c303836305fe)) (q (w 0x258c45588eb059a 0x290413087331276 0x137410341558832 0x114c2a48b910ae6) (w 0xe2c10341a58cb6 0xcc426e84e30916 0x24dc20d836307d2 0x5542e18993034a)))) (q (q (q (w 0x175c33a80970812 0x1ee43c287330032 0x51420c876b04c2 0x10545ad8758812f) (w 0x7ae1f88061009a 0x197c051813d0c6d 0x397a0f9c8eb102a 0x343401a80a30ab6)) (q (w 0x7cc2e1862d088e 0x89c36081eb0b22 0xfc42f485ef0be2 0x9843dc80970cba) (w 0x66411e8bcb028a 0x18b204bc019004a 0x1a4462785f10896 0x194c32c8657065e))) (q (q (w 0x129420d83630ab6 0x255445089350fce 0x257401289590b86 0x1f3c3dc87330032) (w 0xd20a2c09704c2 0x1b0422388570ab6 0x17bc2f882270c5a 0x1ee40a283f10bd2)) (q (w 0x25644ae82610b86 0x645e5809711fa 0xa7446d4025804a 0x23ba01ac0250cea) (w 0x9400c867505aa 0x3d419f83e2812f 0x2fac1cc82f106fe 0xa9c15581770b72))))) (q (q (q (q (w 0x13742e18599039e 0x2e440aa83530836 0x67404b865b0a92 0x19f41ea8573006a) (w 0x1dac13087b90f0a 0x9428082170832 0x40c47d40358032 0x1ccc47f888f120e)) (q (w 0x23ba04bc2610f9e 0x1acc3524103823e 0x1e1c222805107a6 0x1fcc03a841d04de) (w 0x11ec5ce8021072a 0x23ac44588e31512 0x10643b5819911da 0x98401a81030b22))) (q (q (w 0x1a9208fc019004a 0x56432f81a30466 0x73c08b8115042a 0xa9c15583e90662) (w 0x10241b182ff0602 0x164408f82cd0836 0xd420e80970206 0x1abc13087330cea)) (q (w 0x9420c8a410a12 0x123c17840358032 0xe5c5f586b3077e 0x69c6ca81771322) (w 0x2514284877b126a 0x25e4aa88a112b6 0x17dc19882d108fd 0x33ec1ad8bb1010a)))) (q (q (q (w 0x40c149802c8207 0xa403a81f5012e 0x2e7438e8353072a 0x23f44aa895912ba) (w 0x21a44a2843f12b6 0x1dac13087b9006a 0x85c27d86b10832 0xd600c80250a02)) (q (w 0x137415382fb04bd 0x2fac20d8363112e 0x18d446d83af0ae6 0x241c4818a8711f2) (w 0x1ccc47f888f120a 0x10643b582610f0a 0x45c199810c812f 0xa3c021889702ee))) (q (q (w 0x25e44bf88ef0b32 0x85c20c876b127e 0xa407a41038a02 0x5dc5f582a70556) (w 0x114c5c8873d173a 0x239c54483530ae6 0x9843c288ed11c2 0x1dac2e18993042e)) (q (w 0x16641b840f58832 0x42426d8215023f 0xb34180814587d2 0x40c0aa85c301ea) (w 0x290433a867d012e 0x85c20c8b1f0ed6 0x13f400c80250a02 0x33f41cd4097806a))))))) (q (q (q (q (q (q (w 0x138c01482a705ca 0x225c20d83631c7e 0x236c2e283c506a6 0x24144838903150e) (w 0x1f3c39988ff111e 0x3d620c876b04c2 0x258c45585d911d5 0x2904130873312f2)) (q (w 0x2bc73c41038832 0x23bc3ac802d18f2 0x1064520804d01e6 0x2fac626404d80c2) (w 0x145409784a309c6 0x55620e844708da 0xb9c198808504b9 0x35143f9415983f2))) (q (q (w 0x2e741ca802902aa 0x239c4028a8906a6 0x1644280821711da 0x10643b5810304c2) (w 0xb340a2828e8053 0x40c02685c30052 0x1dac04b841d01ea 0x640128419163e)) (q (w 0xa60cc8035047a 0x18cc2f282950519 0x10242128429005a 0x1d413087b9126a) (w 0x8bc0ac835a809b 0xe0413087b919f6 0x1d4026841d00c2 0xd4c4d181a303ea)))) (q (q (q (w 0x25644ae80f9173a 0x21a44ad88fd1142 0x85c01a84fd0052 0x1404357876b163e) (w 0x6401285090832 0x1954232853e8033 0x223c485890311f2 0x9843e7878511fe)) (q (w 0x5445e240258032 0x8440ff82af0d3e 0xbfc19883330406 0x25cc45d82cd06c6) (w 0x106c25a897d11e6 0x1ccc31180250ada 0x290428486af04c2 0x1ccc28580190832))) (q (q (w 0x1542012c01904c2 0x5845af84dd09c6 0xa613087e10a5e 0x19bc0e185c90dad) (w 0x15c42f884e306c6 0xa447d83f10bd2 0x223c48589030caa 0x1ccc2eb8bcb11fe)) (q (w 0x163201ac2610f9e 0xcc419980550ebe 0x106c4798363062e 0x25cc45d8cd50c26) (w 0x1ccc0cc89531c1a 0x290428486af04c2 0x13627d86b10832 0x25e1308733096a))))) (q (q (q (q (w 0xcc408b81510d3d 0x360c18b8e01054a 0x22ec479850706c6 0x17c411385d312e6) (w 0x9bc2f485ef0836 0xd404b865d07e2 0x9843f087331796 0x13ec35884191482)) (q (w 0x6413087330a16 0x19a012c0250c46 0x242c48180358b86 0x8dc05f4067920e) (w 0x134742865d00c2 0x1e143dc81a51286 0x25f4498898704c2 0x1c9c03385d71796))) (q (q (w 0x13600c802500ce 0x25644ae803512c1 0x9600c8025009a 0x4bc2fc809b08cd) (w 0x137c29f841b0386 0x1c3c38887130e86 0x1214206812e806b 0x19bc1a486d709ba)) (q (w 0xb4c1b188970ae2 0x131432680e1006a 0x1dac58f82171872 0x188c4d887890f9e) (w 0x146413084190a02 0x19c27d86550a12 0x24144858903150e 0x125201ac8ff111e)))) (q (q (q (w 0x12a435382650ee2 0xcc419981f5022a 0xa5426986510c9a 0xb341b18c79112e) (w 0x1dac58f88f30836 0x166420c89b10e42 0x25cc45d898309f6 0x64012803512fa)) (q (w 0x640128035097e 0x4242468b26804b 0xb34269865107d2 0x16645ce839511e6) (w 0x1dac4be8983130e 0x258201ac419163e 0x94026c8fd0e4e 0x96c2f040198032))) (q (q (w 0x84409240258456 0x57c03b81a280cf 0x1ec087810b0da6 0x1de0ef869f055e) (w 0x4c203dc2a90261 0x106c03d80770c22 0xcc419981bd1086 0x25cc4858623149e)) (q (w 0x1abc13087331176 0x360a03dc0430a12 0x149403d4097808a 0x13dc2b340bf8032) (w 0x4f41ab854f0aa6 0x6f40408bc50aee 0x13c41cf857a81eb 0x34c27b820b0a06)))))) (q (q (q (q (q (w 0x3d447c80f988ea 0x142435781c1100e 0x296c126414591ee 0xabc2c98469192e) (w 0x236c44b80450a9a 0x188c0cc884f0686 0x1dac28486af09f6 0x20ac44788ff0832)) (q (w 0x546137841b04ae 0x1141a682df09a5 0x5440c288db112e 0x23fc20c876b198e) (w 0x95c5438903111e 0x51619781450836 0xd5c2a7861b1a4d 0x664722857702a3))) (q (q (w 0x494138822482ab 0x37ac43d85c10be2 0x6fc0aa4159852a 0xb4308880702b2) (w 0x1424357841b028a 0x640218903120a 0x3e44294145817e 0x21440e087fb01ea)) (q (w 0x172403340f5837a 0x211c42c881f00ee 0x25c0ae885f10ba 0x1abc13087330c46) (w 0x106c20c8a410a12 0x142435780f504de 0x166411787b480cf 0x2174423885901eb)))) (q (q (q (w 0x204407a40f990be 0x6fc40b88150ffe 0xb414f829b01f2 0xcc4199841b00ce) (w 0x188c00c832f066a 0x5142808217017e 0x19e00c807b0086 0x42c1ac844b04cd)) (q (w 0x14a4415862d021e 0x6fc2f885fd0aee 0x1a2c515868d0382 0x196432b88070d4e) (w 0x200c15382ab0ca6 0xcbc248841b1c7e 0x1abc13087cf0f72 0x223c47f80190a12))) (q (q (w 0x240c03389070b86 0x6fc40a407b8086 0x25e442e80bf9006 0x1724380807681eb) (w 0x6fc459896b107e 0x1a343298d6d0cde 0x25c07a884d0aca 0x1abc13087cf0e66)) (q (w 0xcbc20c8a410a12 0x106c1998331066a 0x6f456583fc80ef 0x19c021833500ee) (w 0x4c203bc07b0032 0x10c4c38a4f1006 0x19e03380770032 0x1de20685f50c59))))) (q (q (q (q (w 0x2040e18405085d 0x201c22388f90be2 0x6fc3208deb0c7a 0xa5427085c1090a) (w 0x13243378a4f0692 0x19d441580430836 0x14243b187cf0032 0x9843998c390caa)) (q (w 0x1ee481888f00ce 0x1ec04bc1bd09cd 0x12d403380190cea 0x6603382610e66) (w 0x195448181ef120d 0x6603380190e4e 0x233426e82ed0f65 0x4bc531840d0762))) (q (q (w 0x1ee29582d880cf 0x1c207ac2910059 0x7ec17f40198032 0x42e2bc844281f3) (w 0x14243bd85310965 0x20ec0e08814821f 0x5a43b8413192b2 0x13c43214145892e)) (q (w 0x12dc299814482ab 0x21c1ee8c910d66 0x1abc0d1801f0ef6 0x84a0a2c5130a12) (w 0x56623a8c870f1e 0x3de07b89010601 0xcfc2d980f90d3d 0x55c0a980f7022e)))) (q (q (q (w 0x30e429d843081ef 0xd9207cc2610e66 0x37434a4153948e 0x4ba06ec4d30986) (w 0x24e13085490126 0x55e1be840b040d 0xd9a0aecbc5101d 0x299c47c41998556)) (q (w 0x70e0468660833b 0x260a06ec0dd0a25 0x30cc34441eb8e4e 0x1944329848d13ca) (w 0x7ce2cc81ef8c9a 0x194432684a90929 0x14bc19d85ca83f3 0x7ee4a5897d12f2))) (q (q (w 0x80c261802315b5 0x8e20c876b022e 0x55e22c8157025d 0x87a102c4e30561) (w 0xbaa051c4790146 0xb140a342078cc6 0x130c182808b059e 0xaf2115c4191482)) (q (w 0x160c02c825102be 0x45408b819b019e 0x9843dc81568337 0x68c02d8c9e82af) (w 0x3c22b422f810e 0x195401442338012 0x10b435b812e8053 0x9b448c812e846f)))))))) (q (q (q (q (q (w 0x14ac1028a80847b 0x24fc2cc85c30a5a 0x1dac49d89371266 0x1cc03742498832) (w 0x2c420b406f9276 0xb9a039cbcb0cba 0x2c7c328848d1afa 0x874429425b8832)) (q (w 0x167a10ec7fb19a6 0x288410e8e4b0a86 0x31e409f866e843b 0xdc209fc2cd0caa) (w 0x2b8c1668d830212 0x2c7c3b584fb0e42 0xb340f7425d8832 0x90e121802c84c7))) (q (q (w 0xb2057c0af0059 0x2ac01642098412 0x2de13780b68157 0x92a132c28b0059) (w 0x904016424b84de 0x27e04f802c8483 0xb2133c2850059 0xa0c01640b18162)) (q (w 0x9b6159802c84d7 0xb2140c2810059 0x27ac01642839342 0xa26630802c850b) (w 0xb2145cc1d0059 0x317c016428d98b6 0xa46656802c851f 0xb2149cc150059)))) (q (q (q (w 0x35cc016429d9542 0xaae67a802c854b 0xb2157cd150059 0x360401642b19b56) (w 0xad61378bce8567 0xb215bc26f0571 0xe3c01642b98f96 0xb1e13786a8857b)) (q (w 0xb2165c6670059 0x2d64016400d801a 0xb563b3802c85a3 0x200216cc6df0059) (w 0x358401642eb84de 0xbee48e802c85e3 0x1ea2186cd6f0059 0xf24016431184de))) (q (q (w 0xc664e2802c862f 0xb21abc9cf0059 0x1dcc01643598f46 0xda6310802c86b7) (w 0x3ea1b8cb1d0059 0x96401640fb84de 0x8fe11f802c84b3 0xb21b9cae90059)) (q (w 0xcc016437d8d3a 0xe2e541802c8067 0xb210fc21f0059 0x79c016438f87de) (w 0x296052802c83cf 0xb21cbce870059 0x30401643af96fe 0xec63c9802c8183))))) (q (q (q (q (w 0x4ea1e1c60b0059 0x834016413b84de 0x2ce13780b2841b 0xb2051c0a30059) (w 0xdec119402d9a8a 0xa9c17281de8467 0x19bc1b1815705da 0x137427183670332)) (q (w 0x9842d087330f9e 0x22042e1887910ce 0x6443b887d0cea 0x21ba0abc5250bae) (w 0x55e00c81570962 0x7d40ff80b101e9 0x40c390829505fe 0x50c16684fb0836))) (q (q (w 0x55c039867502ae 0x7d414a80f480e7 0x1c8463c81438836 0x24c47c426f89f6) (w 0x23f44818907033a 0x24c405419d91fe 0x35b415685a9101e 0x27c0ec89950186)) (q (w 0x8cc13782650156 0x106c08180a5052a 0x1f3c33a85d70cfa 0x1c8417f81f504c2) (w 0x175c0ce82cd09f6 0x1494039867502ae 0x16443e88e4c80e7 0x240c47e82610b42)))) (q (q (q (w 0x1cc0384093920e 0x2c4137807080e7 0x180a04fc1570126 0x55c04f80930812) (w 0x6944be409f80e6 0x1ee44c389611286 0x10c13083370f0a 0x55c2eb809f0126)) (q (w 0x179c31e409f80e6 0xf410482830baa 0x42414e804f1a92 0x27cc07a81f50606) (w 0x10c14a8721149e 0x27c039841b09f6 0x13e0ab80b1051e 0xe543c8859d1671))) (q (q (w 0xcc422186a718f2 0xa5c14d87210ed6 0x106402184790142 0x7fc40e841b09f6) (w 0x22ec4b9897d0c22 0x6c452740a59216 0x1c9c30888070086 0x55c2eb804f014a)) (q (w 0x1b2027c09f00e6 0x293c29f82210552 0x106c13080430f0a 0x223c47f890b11f2) (w 0xdb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(6,810742502202130478),(8,98967590600851),(10,657604719695413264),(12,1523743),(13,247603725516224686323537100806),(14,16979337304),(16,517972787932028935),(17,508963386432937991),(18,13355924648405873598509),(20,37783175118555553999888475),(21,856730678146176996341057290266),(22,936862535235280942),(24,534853572365972554773314044048),(25,1058448726903808046),(26,76171182126787508835196987),(32,58639506901844915670564998),(33,60),(34,1013393482733314071),(35,247725469376651278),(36,65289410679054060817121415),(37,9297870661063897899023),(38,138553499009120),(39,1058469071627436087),(41,94018043199622),(46,3624255518),(48,14698537099),(50,119860794843279),(51,60150082105389812032593164778420797484),(54,9298086856938104823866),(55,111834936401171100612542514),(56,114),(57,1139539913374908471),(59,111234531356220838533414989),(60,986399379740115086),(61,119989577382466984753070152),(62,3724613747799689189566023328769629919654436891),(65,960673812940915499691307376719),(73,1080987068354781242),(74,72543850833281343355224119),(75,138553566118041),(76,87421510361223),(77,37782621648665600984367121),(78,132505043869831),(79,1080993118219092023),(81,1085481321462112302),(84,60149737269758787654810196241998233606),(87,113809051148334),(88,113810124955694),(89,1085481322737287215),(91,7600707155339020124207),(92,66196436765371994835509262),(93,1666400589322010674),(94,68727195009084),(95,123705595142246),(96,1950149901203791894),(97,131952066846832),(98,67707889381480482344501279),(99,68727060520977),(103,463901001343385614),(105,139104395854029),(106,123708145270862),(110,222853085496375867631634448406),(111,34458075608697675058839579),(113,132505983885488),(114,8855491060922825105507),(115,1139534415481356442),(117,6899884008966594019342),(120,131956496031856),(121,131955287785519),(122,96768164479022),(123,28317865505975512652939739713689745756922346463259),(124,37782621423459779884498959),(125,9335137998013805494319),(126,14832771169),(127,12550619187),(128,9335133493863080427692),(129,131949113688123),(131,134700644655253),(133,8892285520461749043342),(134,39880612679050762345827399152898752518),(135,3579078221298399395855),(140,8302030249097497796802),(141,986382336437338246),(142,7383693401798483610300884095459404),(143,7505377983706775189522187048247346),(146,517972787999858726),(149,14831853648),(150,274752016553861145),(151,6510313552),(152,56081535664144),(153,20605366676720917908702815054700265506),(154,557135283224853493967632064527),(155,1013396787307986972),(156,14020088508102268911645),(157,131948911910934),(159,931042746618464658804976345143),(161,9529835559),(162,309519468155217188429186195482),(163,264949393471234821048244518918),(165,309516747924517576079019769890),(167,1067416340786896938),(168,9335137997465191145678),(169,122113314147677672334286882),(170,76472860098352546236137666),(171,129207650173086),(172,9298244509317771944078),(173,13086957591),(174,86446460892362136071954458),(175,1823976541990764550),(176,68725987041360),(180,1841990940500246534),(182,11437499269896189689875),(187,13355924648407215857675),(191,1058469622054510795),(193,68726725247035),(195,9298240005718076661856),(196,1139531115805499549),(197,436943330585811472800078864689168600219663),(198,34760565381073157317124143),(199,483357),(200,770195809891303502),(201,1085481323139809415),(202,175937632559150),(204,21475762217),(205,2150190451166623591223145204506647),(207,932332544376094855),(208,157232243359766),(209,157232243359758),(210,911230258961467465012020518991),(211,70730425570698803507068954),(213,62265066808017147323080719),(225,1288072927828500487),(226,139104060407989),(230,80273610948643),(235,8634062628074497925258),(236,873792345753075846),(237,873796743799586950),(238,124804368777350),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(243,132503701921838),(245,138554169442363),(247,7505118023555179703296150748282930),(248,12550660142),(249,61481926848964032129402066930538176562),(252,111838108831314865574789138),(253,9298239996914131845217),(258,7584096329),(259,136129065463146915423031930185143363387398),(261,1085491220020134095),(262,70729023406444837541560366),(265,1085491219147604110),(266,8633594198733844324407),(267,3416427),(268,1058448728111824942),(270,871585958248612607484216082529),(271,8892267506061762740270),(272,1842040973782482978),(273,1139543212648005808),(274,517973337956999210),(277,19109822904840388723010964683852341270),(278,113810125045895),(279,100955857984391787460157451),(281,1925315),(282,16980517037),(283,8855446074957484531804),(284,10994736881380184383498),(285,102815948431406),(286,623994323614131779300588527646),(287,113812003971118),(288,102815813951534),(289,129205167022126),(290,8634004031248475471914),(291,9335137998015013806219),(292,594277112914728060397466394702),(293,1053936882281431087),(294,1053944578930204810),(295,157240564899854),(300,8634058125025700208686),(301,66194370739048437453832234),(302,4746618685108275257828208875593758),(303,307039356319764441765379637276),(304,413),(305,61481926848964032129402066929933836343),(307,97317987409966),(308,12322906976431257542670),(309,97318255845422),(310,97318121644078),(316,94906506713487256041439262),(320,97318256042030),(321,932356186828955694),(322,93469830922286),(323,8043298389475321307178),(324,114363101962286),(325,932341891030196270),(326,102814673100846),(328,7158183480145401430062),(329,71032730812578761746235438),(332,8855279414832968810608),(334,932332544376094766),(337,9298167906338033238046),(338,1085460978416599086),(341,96767157788718),(343,128104447197230),(344,792726452680319022),(345,66195846802871445372493870),(346,1053936882281472047),(347,5132029044302060202455005937057839),(348,1058470171943985198),(349,14563565622),(350,58639802126312938828513326),(351,1135030261601239129),(353,139103322202307),(355,8633918497493259206703),(356,563013182924087356),(357,128104917188654),(360,1058449279075696686),(361,11289668611578937106450),(362,1058448728715903022),(364,8670987630975223283758),(365,12081062034),(368,11807294340549549907986),(369,9335133493863080468652),(371,58830449360938),(372,12322888955435275247623),(373,8633923006042299793455),(376,1062978719843835950),(377,139102986379445),(378,8043708243432174264408),(379,130305953980587),(381,9335137998015013806126),(387,8633913959253377761318),(388,21475221521),(390,8670843516337842946094),(391,1777768),(392,8634062628076712517679),(394,1777780),(395,1085460428459401262),(396,66195846811884692343840814),(401,1135039057962623004),(412,175938840961259),(413,1024117),(414,1396207697397170198),(415,14351814606019314769930),(416,491568),(422,2515266397298923014271456770277404),(425,13208386732862775025702),(427,986402131606036526),(428,932341891231440942),(429,62569069307995462026018862),(430,517972787932479526),(432,118761350283287),(436,1085466478256726062),(437,108207494769468566795665455),(438,1288079526508879883),(439,8264852997332330274842),(440,792726452881645614),(441,9298240006267967332398),(446,932341891030114350),(447,1837523629186318408),(448,8633913987295756763182),(449,76169189527141825707958298),(450,79167991635984),(451,596758736424455115552935502029),(453,129205704024110),(454,1062963870932803631),(455,7158178967747667476526),(456,60152678570769512752397334941371555936),(457,116561924391106),(459,7637668199130117226542),(461,1468216364308684806),(462,14020088509202183315548),(467,113263121064070),(469,563012082338488349),(471,8633913992795328397358),(472,1058448726299820078),(473,65289853500016860775735430),(474,113809185431598),(476,132503030603822),(477,1080994218401956027),(478,131951999713310),(479,1751918947952836614),(480,131957099675753),(481,1085495067505139758),(483,132506990485680),(485,1053958324973297819),(486,896344759624742151614636867626),(488,1058448727440834699),(491,995414278193504406),(495,927848736225615887),(498,896344759624742161511382515786),(500,7584096344),(502,58830448975883),(505,1441258545937203246),(507,139100838174745),(508,70730204065627244401082423),(509,981897982156300426),(511,1053962173263995018),(512,1058448727105191982),(513,14942272545964605792262),(516,925743),(518,1630361895557537869),(520,113813212414094),(524,420),(525,48),(531,78618302996522),(533,1058470170803527726),(534,1080977170467922012),(535,1504246261309063182),(537,1504245711217672206),(540,15052993577442152669209),(558,9335137998013269033148),(559,166029410197518),(560,4612203994514123972650),(561,1080950778497794078),(565,17531121683048928624328710),(567,1558296054712582170),(571,93702598165046504173453352),(574,1013430326775996573),(575,255045873156951779398740230154),(578,31738103172507353634668578),(579,193520556802128),(580,120410080764051),(585,986399379404070995),(589,51509653890049695051188111275354030114),(590,11437629874285987414032),(592,119860996235410),(594,1693485416319975520),(595,2028471242300489109506482273075206),(597,106394770294026689950908432),(598,623987672086694262817761796126),(600,138549068783646),(602,21475860539),(605,8302021237500062253198),(609,2080555022),(610,13873563895874768879689),(611,8389001245),(612,8389550168),(626,411077715827796721407849408258558233034758),(628,950360),(630,70727547518295753483665455),(631,119310703411353),(632,1139534415615557826),(636,9335137998562622144688),(637,432),(639,139102986330258),(640,416),(643,6491138672159793417661009602396176),(644,428),(646,424),(647,309515236545904646906911719458),(649,2080587798),(650,6510280784),(651,175932329910326),(652,63779392733266),(655,945868085222645907),(658,16980517099),(666,123709622419650),(667,1085491219483205826),(668,15053106169082507141192),(669,14942074387581001416719),(670,15052993577442286829597),(671,15054128499942016950351),(674,8855446048568736088094),(676,62128917250127),(684,8080606260471344087182),(687,98968060395688),(688,139104395993293),(689,9335038905077705801922),(691,8892344074404938547394),(692,307042983687456028022492430370),(693,9335115465721481019580),(697,193520556695625),(698,6510051359),(700,1085484072456282306),(702,517972787932512298),(703,8892375602350840627376),(704,98967590625448),(705,463901001410535438),(706,9335137998015014060238),(707,3288653839),(709,106394770266998495654314081),(710,2028377149487147582856308617043978),(711,170436315242534),(712,27649777681),(717,194620672491619),(720,7584145496),(725,9335038906177552965786),(726,16913399896),(727,1013430327245922507),(728,1013431426891710658),(731,138554572144728),(734,9335137998013873062076),(742,9298167939323382202428),(743,13282160193960348811304),(749,12322861933837510909966),(750,8634058125027579355278),(767,852056),(768,76473450479738445626982594),(769,138554572144699),(770,6973711486325084610614),(771,279804674938837614119545462806),(775,68725986951197),(776,385041),(778,72846082621489861283414185),(779,139104395591853),(780,50029859676174),(783,1135037413930541228),(786,16107823151),(791,96768432914478),(795,8670956116774357254286),(796,9335115471219240435867),(797,13873086573691184054388),(802,2292159902540378378306198247325725),(813,1657386792058101839),(815,517946396431958042),(820,8892344074404334502082),(822,6510313497),(825,1360219032015683619),(828,2028481148238765635688335702958102),(830,16107814959),(841,175938773401756),(843,1058466323049865370),(844,123623216840922668260892686),(847,14315123789751604543522),(848,2621617),(849,14942313110800872046621),(851,15089887040847405711394),(853,1013412181410529296),(854,9335043409777113260203),(855,3514655),(856,3547451),(857,50032745373715),(858,9298244509318241714379),(861,70730204155676696490369066),(862,132505044336841),(867,15053047625036465766440),(871,2332742054721878788405404268511246),(872,1585320401255915597),(874,143617366974359995321851920390),(875,309515236545922659105659748386),(878,1288055334031802385),(880,3547423),(882,138548934918205),(885,3187043),(890,3350823),(891,3186987),(893,1139531114798792861),(895,3187015),(896,131951059410991),(898,486447589735653418),(900,62569364541482774636650513),(902,3186995),(912,3547447),(915,1024059),(919,1450044),(920,80273610948709),(930,3318099),(932,711649014735487006),(934,80273610948710),(936,2621629),(939,13577366650333239574575),(940,1080944184179867760),(945,3514703),(949,3449191),(951,1053922586415644778),(955,1139543212648317098),(957,3514715),(960,8892384605702140330191),(963,8634058125027579117706),(964,3514721),(965,1139526716819398811),(971,114363102093451),(975,132503030800430),(978,995415378242396298),(979,103366643884202),(987,9298244509316631068872),(990,1139513521471742109),(991,1058448727910498350),(1001,131953543487632),(1002,107212048482320),(1003,1085489020795371696),(1006,21475319837),(1007,481935743771099215),(1009,177),(1011,1441275038544396384),(1012,189),(1018,132505715417264),(1025,925713),(1033,2080587790),(1061,43433863667738),(1069,63779392602162),(1076,1053965465825337440),(1085,1085497266461343889),(1091,1008908581313675322),(1092,132506990543048),(1099,1612345298024587305),(1103,1441281086395473966),(1112,8634058125577939419334),(1118,1085496717980852429),(1120,14315123789751940145186),(1123,1585335794821455960),(1124,134704805863570),(1127,9335133493862006169661),(1129,14161445043),(1130,1585329197751697425),(1162,12685041810),(1164,9298167939323516395550),(1175,132502963101784),(1188,12683960337),(1195,9335061411529963667552),(1202,936862535235395729),(1221,1024029),(1222,463901001410535466),(1228,1612416773058781282),(1233,123152886472800),(1236,1080987066072694873),(1237,16107307055),(1238,103366643605651),(1239,1630397080533745738),(1240,3547457),(1241,3547184),(1243,702640715096104976),(1244,70730204160208885702017159),(1251,139100771688618),(1252,1396179110094872614),(1256,1139531116543754394),(1257,554662426383223026768455827592),(1259,6936818032266620067982),(1262,1080943082252017745),(1264,3481959),(1265,711652310518538270),(1267,842260551895662620),(1268,26391433527310),(1270,9298244509318241820880),(1273,932341891298746414),(1278,11142297321521979711530),(1281,21475762223),(1283,8855419025868775497821),(1289,13208377720163478675471),(1294,15089999657227509891106),(1296,9298086840444423774296),(1306,7490080713748104462364),(1307,648548036309671951),(1308,1139543212648317130),(1309,927828394523099279),(1311,3481935),(1312,3449143),(1315,14905419600110645796898),(1317,8855364983772758269967),(1318,986403780672577695),(1319,138550948626493),(1322,1134987379708313724),(1328,1139531116141191322),(1329,6510313560),(1330,3481903),(1333,113813010702478),(1334,1053921485226065969),(1338,14765744323),(1339,102816485294234),(1347,1053944575104409658),(1348,128650578780214),(1349,21475860509),(1353,80273610948662),(1354,932332544376094859),(1356,3547439),(1358,3416445),(1362,13356005721448725102666),(1365,1134969235820077158),(1368,842260551895662682),(1373,1139534415481421978),(1374,1080947479962910744),(1375,175937967407151),(1377,563013182588461147),(1379,114363102060679),(1383,9298240006267967348906),(1384,1630431714076123171),(1385,102265051201597),(1387,199018853261347),(1391,927821796849270862),(1393,8633787858466026315806),(1397,129207784136843),(1398,12765709902292852490266),(1405,1135030266030686301),(1408,1080987070167130256),(1421,990912328639144083),(1423,3449203),(1425,103366643843242),(1432,114363101986951),(1435,1134993975368638494),(1436,13208332681418425950255),(1438,14497112214),(1439,139102986346675),(1440,139104395690157),(1442,1135028614817284268),(1454,1396172513025056790),(1455,68725987041368),(1459,3481963),(1466,1135037413930401964),(1467,846779546699251858),(1472,517946946456313882),(1480,1585329197751697487),(1483,130307229155533),(1486,1612350795918622790),(1506,1288072926217846801),(1509,227),(1510,1135039063399309484),(1520,132506990485703),(1525,1630361895557636173),(1530,102815746965650),(1537,139104060408020),(1543,1085496717980950733),(1545,842260551895662646),(1553,103366643761299),(1564,21475860533),(1567,1630433368712503394),(1568,16443138194),(1569,13651153627726985224245),(1571,9335115471769533120691),(1573,1135011021960085660),(1576,873796744135131270),(1589,1058470171944542378),(1592,13651113095330943262802),(1593,11031603344631304355874),(1594,72543814313632103021019278),(1596,1396179110363324454),(1597,29922832695026112912244742),(1602,206716575572072),(1605,129207784546474),(1606,8892344068353730928655),(1608,12765628834750780792858),(1609,1008892086827352125),(1610,1135030261869445181),(1613,1085496717980688557),(1616,1441238752647159838),(1625,139104060145844),(1628,9298244509318241452204),(1629,842260551761551502),(1631,986399381686542483),(1640,9335151511563211866284),(1641,1008892088639234076),(1648,8634062630277010899082),(1665,1139544862318485692),(1667,990912328639144093),(1669,9298140884736309698590),(1670,1058466322915647630),(1675,87421510377614),(1676,8634058125027780444298),(1679,1080977166776803382),(1680,927828388281180175),(1681,76473450407667105881620661),(1682,13356040359),(1686,128657693171867),(1690,13208386729564038815782),(1693,9298086833846011830353),(1694,7600761199081552486428),(1695,9298244509314483323048),(1700,1085481323139948679),(1706,117111814414470),(1708,8043492070650799120522),(1715,138554572185712),(1718,206715971575911),(1727,114363102224523),(1729,1396179110363324438),(1734,113254932537383),(1738,8265123242997524987979),(1740,67707889381477186628796509),(1741,98967590600806),(1747,175929444237359),(1748,873792346222944394),(1751,747805852612901954708832616486),(1752,1139531116342124698),(1760,1085497267669303441),(1761,1139539912234213546),(1778,1139543212648169648),(1781,1085495068646301872),(1786,936862535235256395),(1791,932356183070220359),(1792,21475172369),(1800,9298140877039728304144),(1808,981871590655615111),(1813,8264983604474263158880),(1816,594245071879327059109264850984),(1817,936862535504150543),(1818,104576031436796394391986205),(1822,108203104088588605979025455),(1827,9298240005716868702286),(1829,1134990677303369817),(1830,837753100084912186),(1832,8892384605701536342214),(1834,13651725653608265285682),(1850,289712729499793042214287368198),(1851,9298212923639857995875),(1853,1612398075589746786),(1855,1360149213027319846),(1866,203417369329699),(1870,109412029908202684592807978),(1885,62129319837744),(1893,13651540937845836177511),(1896,13960339651),(1905,128106930692230),(1909,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577981 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115428a81af057d 0x1c8413087330a0e 0x10c527807109f6 0x1b404f86231286) (w 0x1c9c0ab8073009e 0x55c039804f00da 0xcdc0d8881c813f 0x27c3088043149e)) (q (w 0x13c039815700da 0x4da026c073009a 0x149402183bd066a 0x64437804d0962) (w 0x1b615686aa809f 0x106c3998339120e 0x1ce027804d04c2 0xab404fc1b90ff5))) (q (q (w 0x106c3ee81b310c2 0x1ccc039804f009a 0x984399833904c2 0x10c0d98a4e80e7) (w 0x1cc027804d014b 0x16a42d1864c809b 0x1ce1dc80a2809f 0x2214421812d06c5)) (q (w 0x21da051c2610e66 0x1b420d40ab88c6 0x8440e7849a80db 0x106c63c83330662) (w 0x13c27d87210086 0x4b61668419163e 0x3ea0abc47912c9 0xa720cec4750372)))) (q (q (q (w 0x170c12e417382e6 0x21bc055888109b6 0x2ae026801910fa 0x7cc51a40938126) (w 0xa0c56983350a36 0x4f40b2803d1702 0x4240b9829d072e 0x1841c081f5060a)) (q (w 0x2c7c27d872109fa 0x1074166804d0832 0x135c14e41738162 0x89c2ee865f027a) (w 0x134058817304b2 0x24f40d2897682e7 0x1ee43c2895b12fe 0x2c7c13141a584c2))) (q (q (w 0x8dc3f341f38832 0x16640f985290ab6 0x98439981a50206 0x2ac04981730cea) (w 0xcc400d41f3809a 0x73c10180db054e 0x31e46c1841b0086 0xb3402784fb0e42)) (q (w 0x1ccc0cc8419163e 0x8460bb820984c2 0x106458f86510492 0x16642808217059a) (w 0x9471842498206 0x24fc44b86590ae6 0x8dc5f582490836 0x85c3b582610f0a))))) (q (q (q (q (w 0x193432884a90a02 0x106458f81030b32 0x84449a4237859a 0x1664328823712ba) (w 0x106458f81a50206 0x7cc1668501042e 0x2ac026867502e6 0x5941c141f38126)) (q (w 0x42419e4165827a 0x2c4030829d0702 0xf4c2494237809a 0x4fc08142498ca2) (w 0x1c8413087cf006a 0x13420c8b1f09f6 0x60a01ac09303e6 0x258443483e50492))) (q (q (w 0x2c7c0b28035030e 0x13428082170832 0x7cc04982cd0156 0x65c3e98104827f) (w 0x17c07a8b0118ea 0x7d4093828900d6 0x42401d8305041a 0x293c14e81af0362)) (q (w 0x197c189813d065e 0x2c412c82270bba 0x13427d86b10e42 0x7cc04982cd0156) (w 0xd41c8405f827e 0x7cc09f805f03d6 0x13428082170126 0x1b400c886e806b)))) (q (q (q (w 0x21fa02fc907006a 0x1b60b9804d0032 0x1b4049c5990259 0x29b40dd804480db) (w 0x63c20d860710be 0x13c049887f127a 0x75420c8b1f059a 0x3944bc40ab809a)) (q (w 0x24c3ee885e8163 0x1b405880ab0366 0x984399854f03de 0xd40268419163e) (w 0x28a036c05f059a 0x6459b40938e4e 0xd404b80928147 0x8da049c05f00da))) (q (q (w 0x13ec390809302ca 0x25e036805f059a 0x2052051c0a30c99 0x250a055c97d018e) (w 0x194428082170422 0xb3420c8b1f0b32 0x6e40f580ab0e4e 0x1b404b8093006a)) (q (w 0x1b4301805f009a 0x6fc13c406d80be 0x5cc00c83bd10ea 0x1b401a84fb0d62) (w 0x28a049c05f059a 0x106458f812d0b32 0x13404982cd03d6 0xd404980a500be)))))) (q (q (q (q (q (w 0xfe40df8a6c8127 0x134130873306ce 0xeb40bb839a812f 0x2e742d082090406) (w 0x1dac34f86ff06a6 0x6640278501042e 0x166432882610e66 0xcc41668419163e)) (q (w 0x3a7444c40a38666 0x10a055c1d1113a 0x85c08180ab0146 0x17c04980970a02) (w 0x43201ac03500da 0xbfc0bb8d830406 0x2c4012889706c6 0x25e44bf841b127e))) (q (q (w 0x1c841308733006a 0x85c20c876b09f6 0x17c166804d0a02 0x170c48340258126) (w 0x10643b5890306d6 0x31e201ac025009a 0x1c8401a810303fe 0x19ca012c02509f6)) (q (w 0x94038403583a2 0x102c2578484804b 0xdfc22d812e80bf 0x213c70086a70a7a) (w 0x6d40d782c5100e 0x393426e84e305fe 0x95c1d7892f03ea 0x10c3998721052a)))) (q (q (q (w 0x8d413084fb0836 0x23fc447804d004a 0x1b647e801910de 0x53422886a31921) (w 0x5441f088fb085e 0x18bc4f9807511f2 0x44c1df8051049a 0x1a7c0ef81b71056)) (q (w 0x6e440382a9069a 0xbfc18182cf058a 0xa5412b83af03ea 0x10c39087630ef6) (w 0x19d427d85090836 0x23fc4478025046a 0x64437804d120a 0xa541d7405180da))) (q (q (w 0x13417f841b03ea 0xb3427d8721046a 0x146038802500a2 0x211400e81bb13c5) (w 0x21bc18487dd0ffa 0x6402882610e66 0x1ff2036c01910ee 0x1b418487dd026e)) (q (w 0x6443782610e66 0x7fc4e4406d80a2 0x223c47f8903069a 0x31e40d883848127) (w 0x184403686750126 0xa5c27d87210086 0x614028841b0536 0x51c03382248127))))) (q (q (q (q (w 0x1a9c2e380270a7a 0xdac18380d9058a 0x23fc4828a87109e 0x31e418182ff111e) (w 0x188c0268ad303fe 0x13ec3908043004a 0x140410b84190ed6 0x1f9c20d829b052e)) (q (w 0x98439986750126 0x1b2012c07100a2 0x27a026c0250d56 0x1b402687dd0366) (w 0x9413087330c22 0x19ec274402580a2 0x293c0d78e4d110e 0x242c130873306c6))) (q (q (w 0x6443788fd004a 0x21bc0d98692809b 0x984399804d0032 0x64258404d804a) (w 0x298a028c04d004a 0x18ec2ff851500be 0x293c19881af1c96 0x25844be83630666)) (q (w 0x9843e787331176 0x12d4028804d004a 0x13602682610e66 0x13402880250149) (w 0x13650e86c6804b 0x146012801900b9 0x26aa02ec40911dd 0x94436405f8372)))) (q (q (q (w 0x184440240198032 0x236c28b80250362 0x1441308733004a 0x1ad422040198032) (w 0x23cc0b088e2804b 0x1b6185801880a3 0x645fa824f0e91 0x984399889e8127)) (q (w 0x2f2c21540978032 0x334204fc01907e2 0x2cfc08040a39882 0x641aa86fb0ab6) (w 0x27742be8816814b 0x111c21e802d07a6 0x300c294812f11aa 0x29844e883bb0b56))) (q (q (w 0x2ae00c82610f0a 0x11141dd851b1805 0x19941d280af06ae 0x5ec66881010236) (w 0x64120823b063e 0x101c1a18568818f 0xd8c072c34705ce 0x25fc0588897044a)) (q (w 0x23bc459897910c2 0x14344f082610e66 0x16e403b8e748207 0x268c43484a50046) (w 0x21dc4ac895512b6 0xea408180ab11ca 0x31c53089d10726 0x9843e787b9014a))))))) (q (q (q (q (q (q (w 0x19d42868b6713c2 0x25c113841d0476 0x1a6429e40778032 0x96a055cb910852) (w 0x3fe00c859901fe 0xd8c2b986451721 0x258c42e893b0836 0x33842468e9501fe)) (q (w 0x2c7c13087850e66 0x13bc02440ff8832 0x14a42ab842d1b52 0xf4c2468c030ac6) (w 0x894173864b0be2 0x89c20c8b1f0b32 0x8bc153858c820b 0x24ec20d81990a26))) (q (q (w 0x23ac43e88ab12c6 0x199408382dd020a 0x3344080811b0ca6 0x4f418f817b05c6) (w 0x1b84130873301fe 0x40c2868a3f09f6 0x6433a8227014a 0x12944678362814b)) (q (w 0x98405287cf0e66 0x311a052c675034a 0x1bec2ad8db105ee 0x640b783550312) (w 0x25c03b80a481ff 0x1de00c82410476 0x296130873307e5 0x1de03b81058032)))) (q (q (q (w 0x111424480af0235 0xb9c5ce83d3072a 0x89c28689e10b32 0x3212083c0190482) (w 0x9843e789830782 0x81436b839c821b 0x25644be819906c6 0x1ccc08388ab12c6)) (q (w 0x38c2083c2610fc2 0x30e444b83490bf2 0xd8c26e84e3044a 0x25e44ae89870162) (w 0x43408388ef0b6e 0x14344f082610e66 0x22ec0554107844e 0x2e742d388f3110a))) (q (q (w 0x89423083cd05ce 0x1b8413087850b32 0x14345b389e109f6 0xeac49d40ab840a) (w 0x1a62055c0ab12fa 0x14fc30782e70846 0x24fc44089870162 0x2ac47788b312d6)) (q (w 0x13ec37082610f0a 0x37417e825a8157 0x250c4be859906a6 0x278427e88f3110a) (w 0x1b5a06ec06d0a1a 0xe7416489630332 0x1ccc10280dd08c2 0x146206ec2610fc2))))) (q (q (q (q (w 0x3a5406e80b11ace 0xc8c0b78ce1091a 0x43420c8b1f0156 0x61c11240dd8032) (w 0x43406e811392b2 0x641138241020e 0x6403b8097014a 0xa344698ce080ef)) (q (w 0x25e00c8a77065a 0x25f2052c4611109 0x44c4ad40dd8b32 0x44e16b8018820f) (w 0x62096c3510031 0x90c00c4137869e 0x5360be8018827f 0x620b2c17b0031))) (q (q (w 0x5e400c416f82de 0x5d60ba801882e7 0x620bbc3210031 0x5ac00c4179863a) (w 0x58e0b1801882d7 0x620b8c1710031 0xc9400c416782ce 0x5f6194801882f7)) (q (w 0x620c1c32b0031 0xd5400c4185864e 0x6261968018830f 0xb4a0c7c06d0471) (w 0x8ec00c419780da 0x6de1208018835f 0x620dfc31b0031 0x2ac400c41eb863e)))) (q (q (q (w 0x7ce609801883df 0x62101c6050031 0x308c00c42099636 0x8461468018841b) (w 0x62117c06d08d5 0x32ec00c42378522 0x8ee5bb80188473 0x62120c2930031)) (q (w 0x341c00c42438f7e 0x9364d680188493 0x36ba127ccbf0031 0xacc00c425980da) (w 0x98e036834c84bb 0x62132c9570031 0xadc00c426f9c56 0xa0e4f3801884f3))) (q (q (w 0x62144c2bd0031 0xb1c00c428d87e6 0xa463d38018851f 0x62149cb230031) (w 0xb5400c429d85a2 0xace16c8018855b 0x6215bc7bd0031 0xa6400c42bd85d6)) (q (w 0xb1e17880188533 0x62164c2fb0031 0x86400c42cd861a 0xb4618880188433) (w 0x62169c3d10031 0x3bac00c42d58776 0xb66526801885af 0x62175c3190031)))))) (q (q (q (q (q (w 0x2fd400c42ed93ae 0xbde64d801885e3 0x6217dc9c70031 0x8fc00c4195832a) (w 0xc1603686d4847f 0x62183c3730031 0x29dc00c40338066 0xc361c580188617)) (q (w 0x62188c38f0031 0x11f400c41e783ce 0x7c60f880188627 0x6218cc4890031) (w 0x100400c431b8762 0x91e1238018863b 0x2a200cc0eb0031 0x1b417040a980da))) (q (q (w 0x66e036819a81d7 0x32036c06d01ed 0x2a24328400d850a 0x36608a80d901b6) (w 0xdc203bc07700e1 0x1d440be40db84da 0x61207bc2610e66 0x3f429042858fd2)) (q (w 0x3f61d284990886 0x192a170c79f06b1 0xc7e54488f30caa 0xa8c26d83610a25) (w 0x110c24c84470a2a 0x2bc1ab83a50726 0xc8603b80af0326 0xc84191cc950085)))) (q (q (q (w 0xb840c980071a46 0x1e03b81e7015e 0x1a3417982f913a5 0x1fd407a83d7005e) (w 0x7ac69183a30556 0x5bc0db81650236 0xee40e4402f80ee 0x21f4638887e8393)) (q (w 0x1a3424681a30ca6 0xbc1eb84d900ea 0xe8c0e482ab0fea 0x2c7c27d86e11a46) (w 0x6dc0b2811b0832 0x4fc09e81eb02de 0x89443f402f80ee 0x17c403a81a310fa))) (q (q (w 0xbc2c08cb3062e 0x1b84113807703ce 0x6dc0b2811b09f6 0xbe09f813d03d6) (w 0x21f459b8ecb10fd 0xdc26d81a309b2 0xac41558a2100ea 0x13ec370879f01b6)) (q (w 0x34fa01bc419163e 0x79c01780370fc6 0x59408d800700ee 0x4f40f5816f036e) (w 0x225c0724007827e 0x10c42b82251516 0x2564450895b10d2 0x1ccc4f0800711ca))))) (q (q (q (q (w 0xa140b782610a1a 0x4fc11380770c46 0x10d410f400780e2 0xda43eb84d90876) (w 0x44c127820919c2 0x1dc1888c5101de 0x1c0df8177036e 0x3f41c9402f827e)) (q (w 0x2bc0c9855907d6 0x1dc0038177005e 0x256c434825a806f 0x135402481c681b7) (w 0x8ec07f8d230996 0x338416d82ef037e 0x4fc0bb81b7000a 0x195473b897c8093))) (q (q (w 0x216c58f86510092 0xdc670848d0832 0x89c03b802f01b6 0x5dc16081b7027e) (w 0xbaa003c071000e 0x5ec0c4832f0e5e 0x3bc5a28208805f 0xde14e82f10616)) (q (w 0x136c3c280310439 0x24d2024ca2104c2 0x124370887702ba 0x1e7c01982ef09f6) (w 0x76c16d82910772 0x5940bc825d0a3a 0xbc01b813d02de 0x2f2c16482b90bde)))) (q (q (q (w 0x27c003807703ce 0xb2c21b83c2805f 0xda4008800d0a4e 0x25c185818901de) (w 0x972006c1e705e2 0x1c03b800d0fc6 0x2af40624007805e 0x136c15d8545008e)) (q (w 0x234c07484d90a3e 0xcbc0c382c10876 0xc2c1788075076a 0xc7414e82ad0bde) (w 0x365e5813f1916 0x402017c7510309 0xa140df80338226 0x1c00681af006f))) (q (q (w 0x26e41be40478622 0x8440238049815e 0xc42006c007001a 0x32019c1af0066) (w 0x612006c1050fc6 0x2f2c12087e90066 0xce003800d0422 0x6bc01980050145)) (q (w 0x2f2c12087e9030a 0x3dc003800d0422 0xd4c17f88ea801b 0x38441ce881c8067) (w 0x157c0898310808f 0xa2c3c3826d074a 0xcc0fa8047076a 0x6141608e550b22)))))))) (q (q (q (q (q (q (q (w 0x26c40868363065e 0x9843f084fb0e42 0x106458f850d13c2 0x41c0db81af000e) (w 0x2f2c0068307044e 0x1374206814a808f 0x261c0b082c50cde 0x359c72a85b70162)) (q (w 0x22cc4bc894f11de 0x14345b382610f9e 0x4341b18419163e 0x23ca03bc4fb1362) (w 0x25f204fc8eb08c2 0x103c2f9825f1d3a 0x2e44102828709ba 0x3954027806f0a92))) (q (q (w 0x14345b382610f0a 0x98a027c419163e 0x74c2f985f70332 0xd8c03b804f05be) (w 0x169c27d89b10156 0x11c027c10d0d76 0x341838227020e 0x1c407b80071796)) (q (w 0x6641728c7a801b 0x10c011836d0d66 0x1b844d8895911ca 0x196c49b404789f6) (w 0x14668f805080df 0x34946b6828b1029 0x40466881e90ca6 0xc446ac80ed09b2)))) (q (q (q (w 0xa5426d80490512 0x6bc11f841b07d2 0x9842c887cf03d6 0xa5402440ab827e) (w 0x2ac081841b0532 0x19d409f8227047e 0x1e1a055c00d000e 0x7ec03a85991cf6)) (q (w 0x278427d86e10346 0x2cdc25640b18a1a 0x31411f80b0818b 0x1c055810d00ee) (w 0x1c409f800d027a 0xf4066802c80ef 0xa4c1ad81e50fa6 0x1fa4166817b041a))) (q (q (w 0x99c4dc402d847e 0xa4c11b835b03ca 0x8fc3f4817b041a 0xb603b8007005a) (w 0x23ac4718e9d11c1 0x194c2948690807b 0x189c314866f025e 0x1de2f882610f9e)) (q (w 0x25e44a78e9d127d 0x2ac03b841a8157 0x13c33a81a50d76 0x34113813f03d6) (w 0xb4003850d16ce 0x2c6575824080ef 0x1fa410680a302f5 0x2f2c058807705f6))))) (q (q (q (q (w 0x1de003800d005a 0x8bc128825306c9 0x68c08b805501b2 0x8f4028804f0a26) (w 0x1b8458f80b100ee 0x2f2c27d84191362 0xb4006813d000e 0x13fc0bd402d80e2)) (q (w 0x141d2826507ae 0x370c18d821909de 0x284c20d404f827e 0x1d40278787072a) (w 0x1b844f081090346 0x13ec286836f0a26 0x21dc472813d000e 0x1292027c23f12b2))) (q (q (w 0x258413087cf0676 0xb44ae800d009e 0xa9c02380a8809f 0x2d9c1b3836d094a) (w 0x1acc4d886e10f9e 0x13ec130850d0046 0x2574472895b1b2a 0x8e49a894512b2)) (q (w 0x16ec03a81f50485 0x143437089e10346 0x8c058859709f6 0x25744d18959027a) (w 0x340168877009e 0x844120400d800e 0x2b4403e40238162 0x1b8422985491722)))) (q (q (q (w 0x1d8c130878509f6 0x1bc2868b670a12 0x912016c2610f72 0x2f2c01140479c8e) (w 0x13ec4d881948047 0x89c0a784f8809f 0x15d414a828d065e 0x253427d841b1362)) (q (w 0xb1423b40519296 0xaa41bf86f50d4e 0x178c4b1881507b2 0x13e42f8822515ae) (w 0x95c271821509ba 0x1c845b38295065e 0x143420d8575003a 0x100c0d1405589f6))) (q (q (w 0xbfc37981170b0e 0x1c8437084770602 0x144039805480df 0x4ba02ac105044e) (w 0x2224223856b0406 0x17942f883d30d7a 0x1de2868b670bc2 0x26c403b82270519)) (q (w 0x23b44718a8909f6 0x30fc27c405580aa 0x2d9c1978295051a 0x1434021841b1362) (w 0x21f443f8ae309f6 0x34027800700aa 0x894038405580e2 0xa3427c82270be2)))))) (q (q (q (q (q (w 0x106c19789b1052a 0x25644ad804309f6 0x156006804f00aa 0x28742628539025d) (w 0x166432a8e010136 0x254c406841b06c6 0x22744a3894b129a 0x9843e784fb1362)) (q (w 0x98a03bc50d13c2 0x195417286191176 0x83c33780750b52 0x32e469f85c1055e) (w 0x106c1b1829504ae 0x1f3c27d89b100fb 0x79c039807704c2 0x225c262850e80ef))) (q (q (w 0x2b8c463867f0bf2 0x21d46858885166e 0x219c43c887d10fe 0x1e143e787e113c2) (w 0x34130850d00ee 0x1de003804f00aa 0x26c461c8e010d4d 0x17ec27184dd06fe)) (q (w 0x2d7c0b0845b09f6 0x238c47988051586 0x1dc44588e711da 0x13c02a800d00e6) (w 0x612039c071000e 0x195432680778582 0x124038826f10d2 0x106c1978c93052a)))) (q (q (q (w 0x2c7c4b0823f0086 0x1c02a80730832 0x85400e4055809e 0x89c27c85f10d76) (w 0x26c42ba828d065e 0x61c11b407389f6 0xf471a8227109a 0x14403988ed11c2)) (q (w 0x2d9c284877b001a 0x13c02a80070a1a 0x1ec03340518fc6 0x177c08e82550f62) (w 0x3a742b983dd0da2 0x21fc43a887315c6 0x2d9c028887910fa 0x1c130850d0f0a))) (q (q (w 0x13c02a800d0c46 0x2872028c0710cea 0xd8c2cc853f112e 0x251c4a5894d12a6) (w 0x26c44718933113a 0x2784130878509f6 0x79c03e40678a1a 0x9843e784fb1362)) (q (w 0x225c110406780ce 0x22144398ae30a7e 0x21b4433887910fa 0x9843c2800d00ce) (w 0x1c028850d13c2 0x146038804f00aa 0x25841a2806d0289 0x3a7438285f109f2))))) (q (q (q (q (w 0xdb414a8257045e 0x1c845b3841b0386 0x143419786b30dc2 0x256c0218d9509f6) (w 0x25544508945126a 0x144472887712b2 0x13c02a800d000e 0x5ac0b381e4800f)) (q (w 0x944cc8442801b 0x166417480a8804b 0x1f8c024404f87ba 0x1462988c908093) (w 0x2212003c1f1000d 0x93419780bd0986 0x110c26c80750212 0x14a408c85b1073e))) (q (q (w 0xc6416b8abb0b5e 0x3dc1888007093e 0x12ec08c852080ab 0x15405783a50886) (w 0x75c1884055800e 0x9b430a4067827e 0x2d455d854b179a 0xacc24f82d70022)) (q (w 0xc2c18e8c8b058e 0x844033809705e2 0x4602a8bcb000e 0x19e2a786ad0a45) (w 0xb0412d80bb01b9 0x4341b1832f030a 0x19c1308733044e 0x2c7c24680070932)))) (q (q (q (w 0xbc409f8ce10832 0x4400280550422 0x9ac140803e80db 0x187c4f683c7079e) (w 0x1b429b85670b62 0x6bc26a84cb09a2 0x4fc670849900ce 0x4400282f10422)) (q (w 0x46038800700aa 0xfe343817f0b29 0xc1c1b482cb1bd5 0xb1c1858065007e) (w 0xc74156829d0bde 0x8e5e5813f0046 0x1c0d78011006e 0x22c41cf84f0807f))) (q (q (w 0x15623a85610cd2 0xc4405783a50bb9 0x440118055007e 0x355430a403f800e) (w 0x31442c0836909b2 0x14d4142811301de 0x8c18880370ac2 0xde0db81af000e)) (q (w 0x19614289150145 0x21fc08480390181 0xe8c25086bb09b2 0x1a2c278855d0be2) (w 0xa1448a8c4109fe 0x1403285610a6a 0x8c01f84fb006e 0x6bc11380070022))))))) (q (q (q (q (q (q (w 0x21f4052887e806f 0x254c230894c8073 0x2fc372403f9296 0x50c28689e106a6) (w 0x9843998363000e 0x170c08f4065821a 0x73c2d6806f09b6 0x43404f80330836)) (q (w 0x44c6288581041e 0xe401f82850582 0x6bc113831101e2 0x13ec3908037036e) (w 0x106458f850d13c2 0xce00880070046 0x1c00880230092 0xe1c5ba4049836e))) (q (q (w 0x11d40ac826b0c7e 0x1c00880230092 0x2aaa024c037035e 0x86c07a40679d3a) (w 0x2e5a036ccb91a7e 0x120c6e087b7061e 0x1b42e085d11476 0x1a840038cb91a7e)) (q (w 0xdc0d783110066 0x8c02482610e66 0x253a019c011000e 0x19c055403f807e) (w 0x11c01f810d0d76 0x8c2868b67044e 0x21cc74e8874807f 0xba033c87d10fe)))) (q (q (q (w 0xa5469f81e905b6 0xcc002803f0836 0xdc02482610e66 0x1c0088023035e) (w 0x31a008c07101ee 0x27c4774023827e 0x12ec26c402f91da 0x42402284f3074a)) (q (w 0xe444040338a26 0x8c0178033006f 0x1c0b28311015e 0x4fc1138011027a) (w 0x346426681548047 0xce0db813f0f0e 0x1d41da81a30779 0x334408086650066))) (q (q (w 0x7ac0d7813d000e 0x4fc28486af0022 0x19404a40338046 0x68c03a8787074a) (w 0x1abc0db813d000e 0x89c09f802f0a12 0x440118033006e 0x2cc2011c13f044e)) (q (w 0x38c3db4033815e 0x5641cf820b04d6 0x59402a8e510f02 0x8c23a80330622) (w 0x8e008813f000e 0x194c16a8315172d 0xce2a78cd10d1e 0x206440b84611029))))) (q (q (q (q (w 0x11401cc1c10096 0x1abc0d18513178a 0xbc02380370a12 0x1f8c03640338066) (w 0x142435781a300ea 0xb141f0801a806f 0xb9c44b85fb01c2 0x2b8c11285190c9a)) (q (w 0x21fc4428b3710e6 0x219c43c887d10da 0x5c0198151006e 0x4f400381650622) (w 0x440f581af044e 0x106458f850d13c2 0x232200bc13f0046 0xf4476403381da))) (q (q (w 0xcc0f48030807b 0xb8c08081c105f2 0xe2019c4f319a2 0x68c0198047178a) (w 0x11408485090d5e 0x19c09e8513007a 0x15fa019c50d16ce 0x3b8c1d383890fc6)) (q (w 0x6042b080ed0a3e 0xcc0de80371c42 0x19c289803d008a 0x8c2868b67002e) (w 0x4fc0d781b703d6 0x4409e8007044e 0x1c41308733051a 0x466508884800f)))) (q (q (q (w 0x1a00bc32f00ed 0x7c289400783e2 0x7e28486af0346 0x8e0b2814d0e99) (w 0xce0b2814d03c9 0xde4b08c930b99 0x19f201cc409000d 0xfe003803901e6)) (q (w 0x11e261819b0345 0x962024c2c10305 0x38cc439404b98e6 0x18243f48cb280ab) (w 0x173c3374065807e 0x31ec271879d0cb2 0x4c402d801d067e 0x36408885e10bc6))) (q (q (w 0x32cc26181a30be2 0xcbc14b827504e2 0xc241b1841b12ee 0x73c0ff81fd03ee) (w 0x1f3c39985090d5e 0x2c7c2868b6704c2 0x14ea00ec0070832 0x291c02dc2ff059e)) (q (w 0x2262033c8af12ce 0x16941e98133088a 0xd7409282e7072a 0x1d404880670b32) (w 0x143453280cf13fa 0x19e20c8a411392 0xa6c09285a5028d 0x160c02380d9022e)))))) (q (q (q (q (q (w 0x2c7c28486af0986 0x74420c8a411392 0x1be139841a80db 0x9fa033c06700da) (w 0x291c08b81470a76 0x106c1078303059e 0x258c4bb8d9b05fe 0x744e480671156)) (q (w 0x299433a8623046a 0x1c20c8a410a1a 0x17c43a88cb2803b 0x1b61308733044a) (w 0x1932039c2711365 0x432c870f01d6 0x130c06c8027028e 0x2c7c130873304e6))) (q (q (w 0x23b4118888b0832 0x1cc2dd85c90b7e 0x278454484fb11ce 0x1b44d988eb0a1a) (w 0x13ec00e88eb11da 0x89c0244001800e 0x7fc03682ff065e 0x21f4436887f0086)) (q (w 0x19420c8a410002 0x230200ec007007e 0x27241818085067e 0x22ec4b9841b008e) (w 0x106452085090d5e 0x117c023404983fe 0x143453285090d5e 0xd8c00b82fe808f)))) (q (q (q (w 0x1ccc20c8a4103fe 0xc0a00bc00704c2 0x272420d88c1067e 0x106452089371132) (w 0x132032c0850122 0x1324337804d876e 0x366c32a8363041e 0x5c455896312fa)) (q (w 0x188c13087330f9e 0x2f2c01f82f7003a 0x19bc0268670802f 0x13639987cf06c6) (w 0x63a036c5b50cdd 0x1934036827f00b2 0x230437b870d032e 0x68c4d980d7052e))) (q (q (w 0x239c44585d70986 0x1f3c28486af09f6 0x2c7c2868a6504c2 0xf4c35940598832) (w 0x18dc23c88e30882 0x16403a8d2101f2 0x184439988051872 0x166479865504c2)) (q (w 0x222c47388eb10da 0x7401f8007002e 0x8a42c6822a802f 0xd7444b81330462) (w 0x22ec4b989830b32 0x7fc4e4850d13c2 0x77a036c4191482 0x38f40af88970b4a))))) (q (q (q (q (w 0x45c11882290b32 0x117c067804701b2 0x14344f08a650986 0x29040ff89c9163e) (w 0x1694337407b8832 0x9843e780d901f2 0x1ec32a8419163e 0x1b418182ff03a6)) (q (w 0x1b60ff84191482 0x195420d829b0099 0x1b4455896312fa 0x1ee00382610c46) (w 0x842fd80570035 0x6e067822505ce 0x51c010c0270605 0x19344e482cf0036))) (q (q (w 0x2b8c0ff88971672 0x21f459b887f110a 0x278403d886710f2 0x106458f8a410a1a) (w 0x103c253401b800e 0xc1416f80bd0d02 0x9c1ae405781c2 0x68c1f680570402)) (q (w 0x1f8428486af0986 0x131420c8b1f0c9a 0x9843e7850d13c2 0xb7c29c80bc80af) (w 0x564182816911ca 0x1d404580851a42 0x193426280e100ae 0x23cc544865511da)))) (q (q (q (w 0x239c475886d063e 0x278458f801b1116 0x98428684190f9e 0x7401f8007002e) (w 0x323423c84aa802f 0x1c31b8443088e 0x89c185401d80ea 0x1f6204897880f7)) (q (w 0xe542238df505cd 0xd4c5ce8ebb04ee 0x24603a850d13c2 0x45417e840303f1) (w 0x7f413a84c30346 0x2c7c28486af0e8a 0xcfc0b640958832 0x25413f80850a76))) (q (q (w 0x143420c8a651482 0x291c46086eb0b36 0x5c16e80070836 0x21f44b188ab0bae) (w 0x5b203dc01700f6 0x740324095822a 0x25463d85bf072a 0x1fc20d829b052e)) (q (w 0xb74023808b010a 0x7fc2eb803f002e 0x14344f085090f12 0x1c03d84191482) (w 0x11e42f38440803b 0x4dc03b406590f6 0x5c00e801105fe 0x2904130873303fe))))))))) (q (q (q (q (q (q (q (w 0x76003807b0832 0x88c11382951319 0x1ec00e812d0eee 0xfc00b8bcb000e) (w 0x1de37e8258803b 0x239c4458059007d 0x1c00e88eb10da 0x34845f0810a80b3)) (q (w 0x199413d845d00ea 0x88c6818227052a 0x16409687770c12 0x1c00e850d14ca) (w 0x7601f80171796 0x20ec0a081bb10b9 0x130c0d18111067e 0x16645585090d5e))) (q (q (w 0x205402c827500b5 0x106c3088a471182 0xb74455896310fa 0x1c20c8a41002e) (w 0x7400d803e80b3 0x89c2c781828037 0x7fc20c8a41131a 0x9c0a3405b825a)) (q (w 0xbfc1818133059e 0x219c43c887f06ba 0x19d402d829b00ce 0xb7402c81ff0036) (w 0x7420c8a41002e 0x36423f401b800e 0x9f426182310452 0x2c7c2868a6513d2)))) (q (q (q (w 0x26bc18540598832 0x28dc23c844107a6 0x14345b380751a42 0x15a02dc8ed10da) (w 0x23cc02d831f0caa 0x239c4458419163e 0x23b4544886d11d6 0x1794039835c80af)) (q (w 0x110422183d3072a 0x1d46908a3708f2 0x2d9c27d82dd00b2 0x21b447588e70a1a) (w 0x16fa02cc8ed1512 0xfb40af847f004e 0x1abc26181a301b2 0x2c7c28689e10a12))) (q (q (w 0x4cc2df405b8832 0x291c02d827504e6 0x15c33a8059052e 0x23ac4368a8911da) (w 0x278400d888b11ce 0x1c01f801d0a1a 0xa4a00bc01705ba 0x4f4409401b959e)) (q (w 0x62c0a9401d802e 0x34442e86e50a76 0x252c04e874d001a 0x1fc40a84791a1a) (w 0x175c16e801d00ea 0x22ac5e58aeb0c46 0x212c49d897d12c6 0x3600b813d000e))))) (q (q (q (q (w 0x83c13086550099 0x258c4be800d1b36 0x2f2c17b86231156 0x1ffc40880f8801b) (w 0x168c07c401d80fe 0x110c1ca8b3903aa 0x1d4024801d08f2 0x14344f085d7008e)) (q (w 0x760038513022a 0x250c49b889901f1 0x11c2898115003a 0x4f4003884b001a) (w 0x2462006c5d7002e 0x21d423785290cd2 0x4f42f78c6b07a6 0x765e588bd002e))) (q (q (w 0xa7c03a80650ff9 0x89c4c680cf052a 0x7643e8007003a 0x17bc1fd816f0021) (w 0x2bac06782271916 0x9843998bcb002e 0x21f4284877b003a 0x57a008c00d000e)) (q (w 0x106c52382ff059e 0x21cc0088089011e 0x1dec52089c9003a 0x21f40ff85090832) (w 0x1c006886710f2 0x14a433488e4801b 0x238c1e9846f15da 0x68c03a8d0d0882)))) (q (q (q (w 0x1abc3bd88bd08f2 0x184428488e1100a 0x3443688f31096 0x5c09e8bcb000e) (w 0xd241508076801b 0xd402180f30a76 0x143453285d70092 0x1abc0d18513022a)) (q (w 0x1c0ff813d0a12 0xa840cc84e48023 0x24dc44c89c91b4e 0x1f40ff80111496) (w 0x144c00f81a3022a 0x1abc00b813d1096 0x299413087330a12 0x3420c8a410a1a))) (q (q (w 0xd240254011800e 0x27246d382a10332 0x21f4442888103fe 0x175c008886710f2) (w 0x143453282610e66 0x1c00684191482 0x36003800d00ba 0x15e45f084270885)) (q (w 0x1e9426082950726 0x1a2c111851b0826 0x28e411381eb0d1e 0x1c3bb8609048e) (w 0x3431280119796 0x63a00ec017000e 0x1bf473f8da704a6 0x363452588990a76)))))) (q (q (q (q (q (w 0x4540d18085003a 0x144c357873314ca 0x4428482610a1a 0x5c09e80071096) (w 0x18e200ec00d0bae 0x1ddc3048a3903d6 0xce4440401f8b0a 0x7413087331406)) (q (w 0x23ba00ec00d000e 0x5c00680110072 0x3e44be400d803a 0x68c00388ab12c6) (w 0x1b409e85090d5e 0x2c7c09e851301b2 0x5c003800d0832 0x19341678146803b))) (q (q (w 0x310c0678655112e 0x14344f08419163e 0xffc12482a2806b 0x11d40348d2d0796) (w 0x8401a4039888e 0xd7420c88791482 0xe4221402183fe 0x179201cc4450822)) (q (w 0xe4439842900de 0x2b8c5b3802100ea 0xd741ca850d110a 0x8643e81ff10fe) (w 0xf4c214844700a9 0xa8455287570b06 0xd741ca80211102 0x21fc571888503fe)))) (q (q (q (w 0x1ee400b801d10fa 0x342868b6704c2 0x59c42e401d800e 0x252c3a6846f0a62) (w 0x11043cb802307a6 0x4c455f8479013a 0x4f4003893b102a 0x8e099835c8043)) (q (w 0x840ff867500cd 0x212c0d1811100ea 0x1ccc09e85130dba 0x1dec27d86e104c2) (w 0x8a010c0070a12 0x57a01cc1ff00de 0xbfc18182cf004e 0x272401c827d148e))) (q (q (w 0x8c427d87211532 0x8e0ff835d0046 0x21f4433887910fe 0x5c00e86750042) (w 0x24200ec00d000e 0xe8401940218542 0x110409683ff1a46 0x43cb80d30886)) (q (w 0x2a2401088ef08f2 0x1b7440288ed11d6 0x68c03a884b11c2 0x13ec3708017027a) (w 0x74436800d000e 0xf4c6ff85be8003 0x2a9413b82730c62 0x1ee4477802f0be6))))) (q (q (q (q (w 0x85c20c876b04c2 0x23b44758a890a02 0x92010c8f300ea 0x1d4000802108f2) (w 0x212c0d1880511c2 0x2a2443688eb0dba 0x1064370876b003a 0x5c006813d09f6)) (q (w 0x7641784001800e 0x1c05b8040801b 0xbb41138426802f 0x86197801d82fa) (w 0xbc416d81ed0495 0x9e0028025851e 0x1c05b8d170019 0xa3a017c00105a6))) (q (q (w 0xd0200bc007002e 0x76c0c140218042 0x6d44d440338322 0xfe33e80068073) (w 0x2c0da80b70471 0x424204813a8083 0xa8400e4047952a 0xcbc02380330186)) (q (w 0x107400080070086 0x401f822d007e 0x26ac01c8a62807f 0x58c204895d140e) (w 0x4003803f02e6 0x1ac03180788073 0xfe00082f1001a 0x22ac4a586791075)))) (q (q (q (w 0x3634181404992c6 0x12c5ae80488097 0x85c27d8721007a 0xd2c69e40498a02) (w 0x1a142f8838c8097 0x111c69e834b098e 0x9843f08afb025e 0x4169800c809b)) (q (w 0xafc5458cd280ab 0x162c0d88afb14c6 0x13ec4d885090f12 0x424091804880af) (w 0x341138063035a 0x154000800705e2 0x6c4649400d807e 0xc241b18023101e))) (q (q (w 0x2554472895912b6 0x4003800d1142 0x3602a84fb1362 0x15bc1c484bd0765) (w 0x379402b82d7181e 0x92c197820c807f 0xb4402b86170086 0x32c0648bcb007e)) (q (w 0x10400580b70362 0x256c0c68944807f 0x25641918de505a2 0x32401f893511ca) (w 0x6b405b81b10196 0x1c006800b024e 0xe12006c0390002 0x2a6401fc27f053e))))))) (q (q (q (q (q (q (w 0x6b403a84fb13d2 0x89c00381290132 0x16000800505e2 0xfc4f4400d801a) (w 0x4bc05e8d3a807f 0x12624f86968083 0x16f202cc7e90499 0x3ec1b18471065e)) (q (w 0x26c402c81ad0142 0x3402a800709f6 0xbfa02cc0010072 0x61414f82c1070a) (w 0x26c41b1832f003a 0x238a02dc4fb0e42 0x239c47288f30052 0x49c0d680a100b6))) (q (q (w 0x1242eb8623000e 0x401c800d00aa 0x61c2de402980b2 0x12418484aa8093) (w 0x142427d87891362 0x2b1c0ab84470396 0x67c31b81210076 0x1c0148d49015a)) (q (w 0xa601c800d0002 0xad454a806b14d5 0xcbc5a0817d0496 0x35fc178403b86c6) (w 0x6b41ca812709da 0x4050847902ae 0x16c4024049800e 0x1840128021053e)))) (q (q (q (w 0x19b202cc0070002 0x184440787f91c22 0xec02480590246 0x1c00084fb1362) (w 0x16600680290072 0x20141c2858f0031 0x7427d8721053e 0x1d40128363065e)) (q (w 0x12402c8a95035a 0x400384fb1362 0x360148039001a 0x1c00a89490065) (w 0x340018026802b 0x1dba001c0070052 0x29543bd801f1922 0x7746cc898b0a12))) (q (q (w 0x4f40f7828315be 0x5cc0b8816302ea 0x1040258d3a801b 0xdc2438057036a) (w 0x14243c4801115f6 0xe4001817302c6 0x208c01140198002 0x7641b883d1076)) (q (w 0x2134471805111d9 0xfda00fc8e511c2 0x19d400e8043065e 0x7a41778030803b) (w 0xaf414982910f16 0xd8c17a832f09b6 0x26c40b1801d036a 0x92c094817309f6))))) (q (q (q (q (w 0x8c4ac401d82ea 0x74450895512b6 0x7c0068675046a 0x5cc0b185090ef6) (w 0x6d402b400d827a 0x2bec01581a7009a 0x58c284877b001a 0x1c00c813d02e6)) (q (w 0x3600080030072 0x8c52a80110edd 0x78c0e68d9b1316 0xa0c39881e103ca) (w 0x5d401c800703e6 0x66000800302e2 0x4457d8487006d 0x14241ff84470f12))) (q (q (w 0xe9420884450886 0x58c0ba8019015a 0x34000800302e6 0x18c17840038072) (w 0x6e4017400d804a 0xa008c0030002 0x8200cc0010372 0x1c0ce801d8e02)) (q (w 0x7e00080030372 0x17ac00d860d1895 0x6e18581890526 0x7c00d8227007d) (w 0x6e400384fb1532 0x6b403a80031796 0x4402a8001024e 0x4600080030366)))) (q (q (q (w 0x85c01e83090939 0x13ec28089b10e42 0x89c035810901ce 0x6e400682f1035a) (w 0x1c008800104f2 0x26dc40e400d8006 0x6400dc6110086 0x40d9800d000e)) (q (w 0x6400b400d8006 0x44000800d0016 0x6e401d89aa8017 0x11a006c4fb1362) (w 0x54053800d02b2 0x6e420e8011000e 0x3600080030016 0x26c40dc803b0039))) (q (q (w 0x1c0d9801b09f6 0xc00581b90022 0x16002800d0002 0x7640f2835f02f5) (w 0x58c0ba81db03c6 0x2e000800502e2 0x71465981eb0bd9 0x1584304860107f6)) (q (w 0x5cc0ba80071356 0xc00c8001000a 0x460b1801a801b 0x140038019001a) (w 0x14a427f400d8002 0xcbc6488235057a 0x10c40b880b101a 0x14243bd89ab0c22)))))) (q (q (q (q (q (w 0x340b98171027a 0x40028019000e 0x1400380190022 0x67402f400d8002) (w 0x40068003000e 0x1c00c89aa8023 0x6a41ff8212800f 0x5cc0ba80030ac2)) (q (w 0x1c0068001000a 0x2b459840058022 0x11d400280010016 0x1c40068003000e) (w 0x2001c0090003 0xdd4000400586f2 0x260078000800f 0x2005c0130001))) (q (q (w 0x224c000400d86ee 0x4648d8000801f 0x24001800b00a5 0x1405c89168027) (w 0x10243ac40158002 0x240058003002f 0x6e11980008033 0x114c00a82691225)) (q (w 0x29d200ac001122e 0x7600089170256 0x1acc041833f040d 0x4bc368802d0342) (w 0x7448983dd0a92 0x1e2400a8087011a 0x114c28486af0ec6 0x21c43ac890f122e)))) (q (q (q (w 0x3c00c830d124a 0xc00480010022 0x14a409c40158016 0xb0c53a88511262) (w 0x418689250626 0x13cc59e401d800a 0x42618109008a 0x1acc0278070803f)) (q (w 0x85c284876310e2 0xc3449283dd0a02 0x244c00f80870002 0x21c42808a9d003a) (w 0x6400a88df0002 0x44908759121e 0x5600180090016 0x5600a801903e1))) (q (q (w 0x24a00cc2a50fa9 0x4c00585090d5e 0x6200ec0030012 0x5448780750102) (w 0x6600980030002 0x7e00083df0039 0x21c400f80190039 0x37c53140198002)) (q (w 0x366436787df08de 0x11343bd81b11242 0x176c3ea82690892 0x244c1ee85090ec6) (w 0x6c492801905b2 0x3c0088917121e 0x400580030012 0x24c200ec00d000a))))) (q (q (q (q (w 0x5a200fcd99056e 0x214421c810f0292 0x243c0da81b1105e 0x245c00c82d91226) (w 0x140008011001e 0x6ac044808f001a 0xc004890f003a 0x15a200ec0010016)) (q (w 0x172401a85df081a 0x188c69a85991392 0x10643b584fb0e42 0xe641348501042e) (w 0xb6448983dd0866 0x7fc48785090ec6 0x2a4c49080cf0452 0x5400d89250032))) (q (q (w 0x240008011001e 0x3400280030016 0x6400e813500e2 0x7c400580030012) (w 0x4620e800f8032 0x5c00780b30001 0x56001800b0012 0x244c0b0801f025d)) (q (w 0x24009891705b2 0x14000800b0006 0x111c7684005801a 0x54000800f000a) (w 0x6e438487d4800b 0x3400280d5002a 0x440008007001e 0x160f880038006)))) (q (q (w 0x340038445001d 0x3c003843c8013 0x21c40004007801a 0x1d40044005800a) (w 0x3c00183b48017 0x111c00340038012 0xc4048000800f 0x14540ad84c28007)) (q (w 0x2c0028001122e 0x3540004005800e 0xc40180050022 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h55 h59 h60 h61 h80 h95 h96 h107 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2577981 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3899,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z936,Z1905,Z2768⟩,⟨⟨Z309,Z3977,Z309,Z309⟩,Z1156,Z2055,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z492,Z4058,Z492,Z492⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2278,Z3536⟩,⟨⟨Z666,(R Z4159 u121 121),Z666,Z666⟩,(R u98 Z1730 98),Z2436,Z3752⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3919,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),Z1960,Z2805⟩,⟨⟨Z335,Z3999,Z335,Z335⟩,(R u32 Z1191 32),(R Z2115 u121 121),Z3324⟩,⟨⟨Z543,(R Z4092 u115 115),Z543,Z543⟩,Z1490,(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨(R (R Z747 u16 16) u31 31),Z1779,Z2541,Z3800⟩⟩,⟨⟨⟨Z146,(R Z3937 u121 121),Z146,Z146⟩,Z1063,(R (R Z2008 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z376,Z4018,Z376,Z376⟩,Z1235,(R u98 Z2160 98),Z3412⟩,⟨⟨Z620,(R Z4111 u121 121),Z620,Z620⟩,Z1510,Z2344,Z3632⟩,⟨(R u80 Z821 80),(R u98 Z1828 98),Z2647,Z3832⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3957,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1100,Z2029,(R u60 Z2981 60)⟩,⟨⟨(R u1 Z426 1),(R Z4038 u91 91),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),(R u60 Z2239 60),Z3467⟩,⟨⟨Z646,Z4140,Z646,Z646⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2369,Z3684⟩,⟨(R u82 Z901 82),Z1868,(R (R Z2722 u55 55) u61 61),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3905,(R u65 Z27 65),(R u65 Z27 65)⟩,Z949,(R u34 Z1912 34),Z2781⟩,⟨⟨Z316,Z3982,Z316,Z316⟩,(R Z1176 u95 95),Z2061,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z512,(R Z4062 u121 121),Z512,Z512⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2287,Z3543⟩,⟨⟨(R Z694 u16 16),(R Z4166 u121 121),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u98 Z1736 98),(R (R Z2459 u16 16) u64 64),Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3923 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,Z1971,Z2875⟩,⟨⟨Z342,Z4004,Z342,Z342⟩,(R u32 Z1199 32),(R u34 Z2125 34),Z3331⟩,⟨⟨(R u107 Z556 107),Z4096,(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R Z1497 u95 95) u125 125),Z2329,Z3594⟩,⟨(R u80 Z752 80),Z1799,(R u34 (R u18 Z2561 18) 34),Z3806⟩⟩,⟨⟨⟨Z176,Z3942,Z176,Z176⟩,Z1070,Z2013,Z2932⟩,⟨⟨(R u80 Z387 80),Z4024,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1245,(R u107 Z2198 107),Z3432⟩,⟨⟨Z625,Z4126,Z625,Z625⟩,(R u32 Z1515 32),Z2354,Z3639⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 Z1838 98),(R u60 Z2656 60),Z3841⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3962,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),Z2039,(R (R Z3015 u121 121) u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z4043 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1311 u28 28),(R u60 Z2243 60),Z3493⟩,⟨⟨Z651,Z4144,Z651,Z651⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2375,Z3692⟩,⟨(R u82 Z907 82),Z1877,(R (R Z2747 u119 119) u125 125),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z971 18),(R u98 Z1932 98),Z2788⟩,⟨⟨Z320,Z3986,Z320,Z320⟩,(R (R Z1180 u95 95) u119 119),Z2074,(R Z3228 u125 125)⟩,⟨⟨Z518,Z4083,Z518,Z518⟩,Z1464,(R Z2300 u61 61),Z3560⟩,⟨(R u80 Z701 80),(R u98 Z1742 98),(R u80 Z2476 80),Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3928,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R Z1983 u55 55),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z346,Z4008,Z346,Z346⟩,Z1212,(R u34 Z2135 34),Z3339⟩,⟨⟨Z574,Z4102,Z574,Z574⟩,(R u32 Z1501 32),Z2333,Z3613⟩,⟨(R u80 Z805 80),(R u34 Z1810 34),(R u98 (R u82 Z2587 82) 98),Z3813⟩⟩,⟨⟨⟨Z194,Z3948,Z194,Z194⟩,(R u18 Z1077 18),Z2018,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z406,(R Z4028 u115 115),Z406,Z406⟩,Z1254,(R u123 (R u107 Z2210 107) 123),Z3451⟩,⟨⟨Z630,(R Z4130 u121 121),Z630,Z630⟩,Z1533,Z2359,Z3647⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,Z2692,Z3859⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3968,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1130,Z2043,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z455,(R (R Z4047 u91 91) u121 121),Z455,Z455⟩,(R u82 Z1323 82),(R u107 Z2254 107),Z3500⟩,⟨⟨Z656,(R Z4148 u121 121),Z656,Z656⟩,(R u34 (R u1 Z1668 1) 34),(R u63 Z2385 63),Z3706⟩,⟨(R u82 Z914 82),Z1892,Z2753,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3914,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z997 82),(R u98 Z1943 98),Z2799⟩,⟨⟨Z331,Z3993,Z331,Z331⟩,Z1185,(R u107 Z2091 107),Z3319⟩,⟨⟨(R Z534 u43 43),Z4088,(R Z534 u43 43),(R Z534 u43 43)⟩,(R (R Z1473 u31 31) u61 61),Z2309,Z3574⟩,⟨Z724,Z1765,Z2499,Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1048,Z1991,Z2901⟩,⟨⟨Z353,(R Z4012 u121 121),Z353,Z353⟩,Z1224,(R u98 Z2151 98),Z3384⟩,⟨⟨(R u80 Z596 80),Z4107,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1506,Z2339,Z3617⟩,⟨(R u80 Z812 80),(R u34 Z1815 34),(R (R Z2615 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3953,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),Z2025,(R u60 Z2969 60)⟩,⟨⟨(R u1 Z420 1),Z4033,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1283 u91 91) u121 121),(R (R u107 Z2218 107) u111 111),Z3462⟩,⟨⟨Z634,(R Z4135 u115 115),Z634,Z634⟩,(R Z1547 u96 96),Z2364,Z3663⟩,⟨(R u82 (R u65 Z862 65) 82),Z1860,Z2706,Z3863⟩⟩,⟨⟨⟨Z303,Z3973,Z303,Z303⟩,(R (R Z1151 u31 31) u55 55),Z2047,Z3195⟩,⟨⟨Z478,Z4053,Z478,Z478⟩,(R u82 Z1334 82),Z2267,Z3521⟩,⟨⟨Z660,(R Z4154 u115 115),Z660,Z660⟩,(R u98 (R u65 Z1694 65) 98),(R u63 Z2398 63),Z3735⟩,⟨Z924,Z1899,Z2761,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3900,(R u65 Z24 65),(R u65 Z24 65)⟩,Z937,(R u34 Z1906 34),Z2776⟩,⟨⟨Z310,(R Z3978 u121 121),Z310,Z310⟩,Z1158,Z2057,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z497,(R Z4059 u115 115),Z497,Z497⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2280,Z3538⟩,⟨⟨Z669,Z4161,Z669,Z669⟩,(R u98 Z1731 98),Z2437,Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3920,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),Z1962,Z2859⟩,⟨⟨Z336,Z4000,Z336,Z336⟩,Z1192,Z2117,Z3325⟩,⟨⟨(R u107 Z545 107),Z4093,(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1494 u95 95),(R (R Z2326 u111 111) u125 125),Z3589⟩,⟨(R (R Z748 u16 16) u31 31),(R u107 Z1781 107),(R u34 (R u18 Z2551 18) 34),Z3801⟩⟩,⟨⟨⟨Z159,Z3939,Z159,Z159⟩,Z1064,(R (R Z2009 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨⟨(R Z377 u16 16),Z4020,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1236,(R u98 Z2161 98),Z3417⟩,⟨⟨Z621,Z4113,Z621,Z621⟩,(R u32 Z1512 32),Z2345,Z3633⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1829 98),(R u60 Z2652 60),Z3833⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3958 u121 121),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),Z2030,Z2990⟩,⟨⟨(R u65 Z437 65),(R Z4040 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1305 18),(R u60 Z2240 60),Z3488⟩,⟨⟨Z647,(R Z4141 u115 115),Z647,Z647⟩,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2370,Z3686⟩,⟨(R u82 Z902 82),Z1872,(R (R Z2724 u55 55) u61 61),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3906,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z965 u91 91) u115 115),(R u34 Z1916 34),Z2782⟩,⟨⟨Z317,(R Z3983 u91 91),Z317,Z317⟩,(R (R Z1177 u95 95) u119 119),Z2063,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z513,Z4064,Z513,Z513⟩,Z1447,Z2294,Z3546⟩,⟨(R Z695 u16 16),(R u98 Z1737 98),(R (R Z2460 u16 16) u64 64),Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3924,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,(R Z1979 u55 55),Z2878⟩,⟨⟨Z343,(R Z4005 u115 115),Z343,Z343⟩,(R u32 Z1200 32),(R u34 Z2128 34),Z3333⟩,⟨⟨(R Z559 u91 91),(R Z4097 u121 121),(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1498 u125 125),Z2330,Z3595⟩,⟨(R u80 Z755 80),(R u34 Z1800 34),(R u98 (R u82 Z2577 82) 98),Z3808⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3943,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1072,Z2014,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u80 Z388 80),Z4025,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1247,(R u123 (R u107 Z2199 107) 123),Z3437⟩,⟨⟨Z626,(R Z4127 u115 115),Z626,Z626⟩,(R u32 Z1516 32),Z2356,Z3641⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1839 98),(R u60 Z2664 60),Z3849⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3963,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),Z2040,(R u60 Z3085 60)⟩,⟨⟨(R u65 Z449 65),(R (R Z4044 u91 91) u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),(R Z2245 u43 43),Z3495⟩,⟨⟨Z652,Z4145,Z652,Z652⟩,Z1659,Z2377,Z3697⟩,⟨(R u82 Z909 82),Z1880,(R (R Z2748 u119 119) u125 125),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z982 18),(R u98 Z1936 98),Z2789⟩,⟨⟨Z323,Z3990,Z323,Z323⟩,(R (R Z1181 u95 95) u119 119),Z2083,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z520,Z4084,Z520,Z520⟩,(R (R Z1469 u31 31) u61 61),(R Z2301 u61 61),Z3561⟩,⟨(R u80 Z710 80),(R u98 (R Z1745 u66 66) 98),(R u80 Z2479 80),Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3930,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,(R Z1984 u55 55),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z347,Z4009,Z347,Z347⟩,Z1214,(R u34 Z2137 34),Z3341⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4104,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u32 Z1502 32),Z2335,Z3614⟩,⟨(R u80 Z807 80),(R u34 Z1811 34),Z2597,Z3816⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3949,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),Z2019,Z2965⟩,⟨⟨(R u1 Z411 1),Z4029,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1256,(R u107 Z2211 107),Z3452⟩,⟨⟨Z631,Z4132,Z631,Z631⟩,Z1535,Z2361,Z3651⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R (R Z2695 u115 115) u124 124),Z3860⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3969,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1132,Z2044,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z460,(R Z4049 u91 91),Z460,Z460⟩,(R u82 Z1325 82),(R u107 Z2256 107),Z3505⟩,⟨⟨Z657,Z4151,Z657,Z657⟩,(R u34 (R u1 Z1669 1) 34),(R u63 Z2390 63),Z3729⟩,⟨(R u82 (R Z916 u66 66) 82),Z1893,Z2755,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3915 u121 121),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1000 82),(R u98 Z1948 98),Z2800⟩,⟨⟨Z332,Z3994,Z332,Z332⟩,(R u32 Z1187 32),(R u107 Z2094 107),Z3320⟩,⟨⟨(R Z536 u43 43),Z4089,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1478,Z2311,Z3575⟩,⟨Z735,(R Z1768 u43 43),Z2511,Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3934 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1051,Z1997,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z356,Z4015,Z356,Z356⟩,Z1227,(R u98 Z2152 98),Z3385⟩,⟨⟨Z615,(R Z4108 u115 115),Z615,Z615⟩,Z1507,Z2341,Z3618⟩,⟨(R u80 Z814 80),Z1824,(R (R Z2616 u55 55) u59 59),Z3828⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3954,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z2026,Z2972⟩,⟨⟨(R u1 Z421 1),(R Z4034 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1285 u91 91) u121 121),Z2223,Z3463⟩,⟨⟨Z637,Z4136,Z637,Z637⟩,(R Z1549 u96 96),Z2365,Z3665⟩,⟨(R u82 (R u65 Z864 65) 82),Z1862,Z2707,Z3864⟩⟩,⟨⟨⟨Z305,Z3974,Z305,Z305⟩,(R (R Z1153 u31 31) u55 55),Z2051,Z3196⟩,⟨⟨(R Z483 u2 2),Z4055,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1337,(R Z2275 u124 124),Z3522⟩,⟨⟨Z663,(R (R Z4155 u115 115) u121 121),Z663,Z663⟩,(R u98 (R u65 Z1695 65) 98),(R u63 Z2402 63),Z3739⟩,⟨Z926,Z1900,Z2762,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3901 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,(R u34 Z1910 34),Z2778⟩,⟨⟨Z314,Z3980,Z314,Z314⟩,Z1161,Z2059,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4060,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1367 u31 31) u59 59),Z2281,Z3539⟩,⟨⟨Z671,(R Z4162 u121 121),Z671,Z671⟩,(R u98 Z1732 98),Z2446,Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3921,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,Z1965,Z2871⟩,⟨⟨Z340,Z4002,Z340,Z340⟩,(R u32 Z1196 32),(R u34 Z2119 34),Z3327⟩,⟨⟨(R u107 Z547 107),Z4094,(R u107 Z547 107),(R u107 Z547 107)⟩,(R (R Z1495 u95 95) u125 125),(R Z2327 u125 125),Z3591⟩,⟨(R (R Z749 u16 16) u31 31),(R u107 Z1790 107),(R u34 (R u18 Z2557 18) 34),Z3803⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3940,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1065,(R (R Z2010 u111 111) u119 119),Z2921⟩,⟨⟨(R Z379 u16 16),Z4021,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1239,(R u98 Z2163 98),Z3424⟩,⟨⟨Z622,Z4124,Z622,Z622⟩,(R u32 Z1513 32),Z2348,Z3635⟩,⟨(R u80 Z825 80),(R u98 Z1836 98),Z2653,Z3835⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3960,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1107 82),Z2031,Z3010⟩,⟨⟨(R u65 Z440 65),(R Z4041 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1306 18),Z2241,Z3489⟩,⟨⟨Z648,(R Z4142 u115 115),Z648,Z648⟩,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2371,Z3688⟩,⟨(R u82 Z903 82),Z1874,(R (R Z2726 u55 55) u61 61),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3908,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z967 u91 91) u115 115),(R u34 Z1917 34),Z2783⟩,⟨⟨Z318,(R Z3984 u91 91),Z318,Z318⟩,(R Z1178 u119 119),Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z515,Z4079,Z515,Z515⟩,Z1452,(R Z2297 u61 61),Z3553⟩,⟨(R Z697 u16 16),(R u98 Z1739 98),(R (R Z2461 u16 16) u64 64),Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3926,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R Z1981 u55 55),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z344,(R Z4006 u115 115),Z344,Z344⟩,(R u32 Z1202 32),(R u34 Z2131 34),Z3335⟩,⟨⟨Z565,(R Z4098 u121 121),Z565,Z565⟩,(R (R Z1499 u95 95) u125 125),Z2331,Z3596⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1801 34),(R u98 (R u82 Z2583 82) 98),Z3809⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3944 u91 91),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1074,Z2016,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u80 Z399 80),Z4026,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1248,(R u123 (R u107 Z2204 107) 123),Z3439⟩,⟨⟨Z627,Z4128,Z627,Z627⟩,Z1525,Z2357,Z3642⟩,⟨Z830,(R u98 Z1840 98),(R u60 Z2665 60),Z3854⟩⟩,⟨⟨⟨Z249,(R Z3964 u91 91),Z249,Z249⟩,(R u82 Z1120 82),Z2041,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z4045 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),(R u107 Z2250 107),Z3496⟩,⟨⟨Z653,Z4146,Z653,Z653⟩,(R u34 (R u1 Z1663 1) 34),Z2380,Z3703⟩,⟨(R u82 Z910 82),Z1881,(R (R Z2750 u119 119) u125 125),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3912 u115 115),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z983 18),(R u98 Z1937 98),Z2793⟩,⟨⟨Z329,Z3991,Z329,Z329⟩,Z1182,(R Z2086 u43 43),Z3317⟩,⟨⟨Z524,Z4085,Z524,Z524⟩,(R (R Z1470 u31 31) u61 61),(R Z2302 u61 61),Z3564⟩,⟨(R u80 Z713 80),Z1746,(R (R Z2482 u111 111) u128 128),Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3931,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1044,Z1985,(R Z2885 u64 64)⟩,⟨⟨Z348,Z4010,Z348,Z348⟩,Z1215,(R u98 Z2145 98),Z3359⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4105,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R u32 Z1503 32),Z2336,Z3615⟩,⟨(R u80 Z808 80),(R u34 Z1812 34),Z2598,Z3817⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3951,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),Z2020,(R u60 Z2966 60)⟩,⟨⟨(R u1 Z414 1),Z4030,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1260,(R u123 (R u107 Z2212 107) 123),Z3456⟩,⟨⟨Z632,Z4133,Z632,Z632⟩,Z1536,Z2362,Z3654⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,(R (R Z2697 u115 115) u124 124),Z3861⟩⟩,⟨⟨⟨Z300,Z3971,Z300,Z300⟩,Z1135,Z2045,Z3177⟩,⟨⟨Z469,Z4051,Z469,Z469⟩,(R u82 Z1329 82),(R u107 Z2258 107),Z3506⟩,⟨⟨Z658,Z4152,Z658,Z658⟩,(R u98 (R u65 Z1689 65) 98),(R u63 Z2392 63),Z3732⟩,⟨Z917,Z1894,Z2756,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3917,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1008 82),Z1958,Z2802⟩,⟨⟨Z333,Z3997,Z333,Z333⟩,Z1188,Z2097,Z3321⟩,⟨⟨Z539,Z4090,Z539,Z539⟩,Z1479,Z2320,Z3577⟩,⟨Z737,(R Z1770 u43 43),Z2513,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R (R Z2005 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z374 u16 16),Z4016,(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1229 u96 96),(R u98 Z2154 98),Z3392⟩,⟨⟨Z618,Z4109,Z618,Z618⟩,Z1508,Z2342,Z3619⟩,⟨(R u80 Z816 80),(R u98 Z1826 98),(R (R Z2619 u55 55) u59 59),Z3829⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3955 u115 115),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),Z2027,(R u60 Z2977 60)⟩,⟨⟨(R u1 Z423 1),(R Z4036 u91 91),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,(R u60 Z2235 60),Z3464⟩,⟨⟨Z643,Z4137,Z643,Z643⟩,(R Z1550 u96 96),Z2367,Z3680⟩,⟨(R u82 (R u65 Z866 65) 82),Z1866,Z2719,Z3866⟩⟩,⟨⟨⟨Z307,(R Z3975 u115 115),Z307,Z307⟩,(R (R Z1154 u31 31) u55 55),Z2052,Z3197⟩,⟨⟨(R Z484 u2 2),Z4056,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1355,Z2276,Z3524⟩,⟨⟨Z664,(R Z4157 u115 115),Z664,Z664⟩,(R u34 Z1719 34),(R Z2404 u43 43),Z3741⟩,⟨Z934,Z1901,Z2763,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u34 Z1911 34),Z2779⟩,⟨⟨Z315,Z3981,Z315,Z315⟩,Z1167,Z2060,Z3223⟩,⟨⟨(R Z510 u66 66),Z4061,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),Z2285,Z3540⟩,⟨⟨(R Z692 u16 16),Z4164,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u98 Z1735 98),(R (R Z2458 u16 16) u64 64),Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3922,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,Z1969,Z2872⟩,⟨⟨Z341,Z4003,Z341,Z341⟩,(R u32 Z1197 32),(R u34 Z2122 34),Z3328⟩,⟨⟨(R u107 Z551 107),Z4095,(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3593⟩,⟨(R u80 Z751 80),(R Z1795 u115 115),(R u34 (R u18 Z2560 18) 34),Z3805⟩⟩,⟨⟨⟨Z174,Z3941,Z174,Z174⟩,Z1069,Z2011,Z2922⟩,⟨⟨(R u80 Z384 80),Z4022,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1241,Z2166,Z3427⟩,⟨⟨Z624,Z4125,Z624,Z624⟩,(R u32 Z1514 32),Z2349,Z3637⟩,⟨(R (R u80 Z826 80) u96 96),(R u98 Z1837 98),(R u60 Z2655 60),Z3837⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3961,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),Z2034,(R (R Z3013 u121 121) u124 124)⟩,⟨⟨(R u65 Z443 65),(R Z4042 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1308 18),(R u60 Z2242 60),Z3491⟩,⟨⟨Z650,Z4143,Z650,Z650⟩,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2374,Z3690⟩,⟨(R u82 Z906 82),Z1875,Z2736,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3909,(R u65 Z30 65),(R u65 Z30 65)⟩,Z970,(R u34 Z1922 34),Z2787⟩,⟨⟨Z319,Z3985,Z319,Z319⟩,(R (R Z1179 u95 95) u119 119),Z2070,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z517,Z4080,Z517,Z517⟩,Z1453,(R Z2299 u61 61),Z3559⟩,⟨(R u80 Z700 80),(R u98 Z1740 98),(R u80 Z2474 80),Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3927,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R Z1982 u55 55),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z345,Z4007,Z345,Z345⟩,Z1205,(R u34 Z2134 34),Z3337⟩,⟨⟨Z567,Z4101,Z567,Z567⟩,Z1500,Z2332,Z3602⟩,⟨(R u80 Z804 80),(R u34 Z1802 34),(R u98 (R u82 Z2586 82) 98),Z3810⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3945,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1075,Z2017,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z402,Z4027,Z402,Z402⟩,Z1251,(R u107 Z2205 107),Z3445⟩,⟨⟨Z628,Z4129,Z628,Z628⟩,Z1532,Z2358,Z3644⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),Z2670,Z3858⟩⟩,⟨⟨⟨Z261,Z3965,Z261,Z261⟩,Z1129,Z2042,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z452 65),(R Z4046 u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),(R u107 Z2253 107),Z3498⟩,⟨⟨Z654,(R Z4147 u121 121),Z654,Z654⟩,(R u34 (R u1 Z1666 1) 34),Z2381,Z3704⟩,⟨(R u82 Z912 82),Z1886,(R (R Z2752 u119 119) u125 125),Z3882⟩⟩⟩,⟨⟨⟨⟨Z88,Z3913,Z88,Z88⟩,(R u18 Z986 18),(R u98 Z1942 98),Z2794⟩,⟨⟨Z330,Z3992,Z330,Z330⟩,(R u32 Z1184 32),(R Z2088 u43 43),Z3318⟩,⟨⟨Z529,Z4086,Z529,Z529⟩,(R (R Z1471 u31 31) u61 61),Z2307,Z3572⟩,⟨Z722,Z1752,Z2488,Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3932,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1046,Z1988,Z2898⟩,⟨⟨Z349,(R Z4011 u121 121),Z349,Z349⟩,Z1218,(R u98 Z2148 98),Z3372⟩,⟨⟨(R u80 Z592 80),Z4106,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u32 Z1504 32),Z2338,Z3616⟩,⟨(R u80 Z810 80),(R u34 Z1813 34),Z2610,Z3823⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3952,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),Z2021,(R u60 Z2968 60)⟩,⟨⟨(R u1 Z417 1),(R Z4031 u121 121),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1267,(R u123 (R u107 Z2216 107) 123),Z3460⟩,⟨⟨Z633,Z4134,Z633,Z633⟩,Z1546,Z2363,Z3661⟩,⟨(R u82 (R u65 Z859 65) 82),Z1855,Z2700,Z3862⟩⟩,⟨⟨⟨Z302,Z3972,Z302,Z302⟩,Z1141,Z2046,Z3194⟩,⟨⟨Z471,Z4052,Z471,Z471⟩,(R u82 Z1332 82),Z2262,Z3517⟩,⟨⟨Z659,(R Z4153 u115 115),Z659,Z659⟩,(R u98 (R u65 Z1692 65) 98),(R u63 Z2396 63),Z3733⟩,⟨Z922,Z1898,Z2757,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3918,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),Z1959,Z2804⟩,⟨⟨Z334,Z3998,Z334,Z334⟩,(R u32 Z1190 32),(R u107 Z2103 107),Z3323⟩,⟨⟨(R u107 Z542 107),(R Z4091 u115 115),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1481,(R (R Z2323 u111 111) u125 125),Z3578⟩,⟨(R (R Z745 u16 16) u31 31),(R u107 Z1777 107),(R (R Z2538 u115 115) u121 121),Z3794⟩⟩,⟨⟨⟨Z139,Z3936,Z139,Z139⟩,Z1058,(R Z2006 u111 111),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z375 u16 16),(R Z4017 u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,(R Z1234 u96 96),(R u98 Z2157 98),Z3395⟩,⟨⟨Z619,Z4110,Z619,Z619⟩,Z1509,Z2343,Z3620⟩,⟨(R u80 Z818 80),(R u98 Z1827 98),(R (R Z2620 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3956,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1095 18),Z2028,(R u60 Z2978 60)⟩,⟨⟨(R u1 Z424 1),(R Z4037 u91 91),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1293 18),Z2236,Z3465⟩,⟨⟨Z645,(R Z4138 u121 121),Z645,Z645⟩,(R Z1552 u96 96),Z2368,Z3682⟩,⟨(R u18 (R Z900 u2 2) 18),Z1867,(R (R Z2721 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z308,Z3976,Z308,Z308⟩,(R (R Z1155 u31 31) u55 55),Z2054,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z486,Z4057,Z486,Z486⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2277,Z3528⟩,⟨⟨Z665,Z4158,Z665,Z665⟩,(R u34 (R Z1729 u2 2) 34),Z2435,Z3745⟩,⟨Z935,Z1903,Z2767,Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
