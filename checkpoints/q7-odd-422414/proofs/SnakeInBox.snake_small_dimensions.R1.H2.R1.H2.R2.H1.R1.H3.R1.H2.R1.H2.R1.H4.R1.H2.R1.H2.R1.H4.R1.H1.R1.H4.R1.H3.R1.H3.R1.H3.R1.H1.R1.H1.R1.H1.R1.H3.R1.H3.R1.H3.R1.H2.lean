import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2393250 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136350046027806) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540153895) (lf 127008023060679) (lf 13577380161132188991536)) (node (node (lf 43432789794823) (lf 136353267253326) (lf 43432789794823) (lf 43432789794823)) (lf 26941189349415) (lf 113813011087502) (lf 3350935)) (node (lf 1237015) (lf 93091568025198314593337364) (lf 972895731106496662) (lf 3342661)) (node (lf 10671579275) (lf 3422904347) (lf 860261) (lf 3408255))) (node (node (node (lf 10134610055) (lf 15436374118) (lf 10134610055) (lf 10134610055)) (lf 6715398561535624495238) (lf 14027399367) (lf 203417436569650)) (node (node (lf 113810124955783) (lf 131956831289446) (lf 113810124955783) (lf 113810124955783)) (lf 96218677297294) (lf 16174948557) (lf 3473695)) (node (lf 100615582834835) (lf 1396146674501730326) (lf 136903762043081) (lf 3244381)) (node (lf 52229017165851) (lf 4362575917) (lf 127558852821158) (lf 9664503824))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 15637881001) (lf 13893197963) (lf 13872528070710125199448)) (node (lf 114910844559497) (lf 91880723694654925561987088) (lf 6241820755) (lf 3440943)) (node (lf 7896026205551489900690) (lf 66524816023607) (lf 1728715) (lf 3391851)) (node (lf 18144022470673) (lf 11806492703664302850080) (lf 132506789404873) (lf 10201374744))) (node (node (node (lf 15944059559947) (lf 126456722931776) (lf 15944059559947) (lf 15944059559947)) (lf 3288703019) (lf 1695823) (lf 1711438234393477180)) (node (lf 10403111059) (lf 7084346957107568115856) (lf 48934106587159) (lf 3359035)) (node (lf 972878684850651272) (lf 106115288719529) (lf 6376054863) (lf 3375481)) (node (lf 1466531) (lf 1745101) (lf 1630361895557480490) (lf 10469851164)))) (node (node (node (node (lf 1204363) (lf 12215148598) (lf 1204363) (lf 1204363)) (lf 56628540137479) (lf 127007486173319) (lf 132507057856689)) (node (node (lf 96216999387275) (lf 14362165334) (lf 96216999387275) (lf 96216999387275)) (lf 11142049619144025096206) (lf 44535523123217) (lf 3514795)) (node (lf 30238650343447) (lf 16443154611) (lf 1777753) (lf 3342667)) (node (lf 103914386186389) (lf 172626681348122) (lf 1908965) (lf 3539327))) (node (node (node (lf 13355901063) (lf 16107462768) (lf 13355901063) (lf 13355901063)) (lf 3288670247) (lf 15638077641) (lf 991349)) (node (node (lf 7600770206283894702214) (lf 136355548954736) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 35737416622121) (lf 132505178546321) (lf 3195173)) (node (lf 118208171548823) (lf 100617327796375) (lf 14564368537) (lf 3514795)) (node (lf 52228882915343) (lf 106115557138589) (lf 1908841) (lf 131951059927056))) (node (node (node (lf 5033517067) (lf 113261912113206) (lf 5033517067) (lf 5033517067)) (lf 58827026571307) (lf 6241787981) (lf 136904835801273)) (node (lf 936845489248239752) (lf 132503030849709) (lf 14832804051) (lf 3178801)) (node (lf 1253401) (lf 35737953542169) (lf 120960373571738) (lf 3375473)) (node (lf 35736342749201) (lf 12953551032) (lf 136905372803273) (lf 131951596797976))) (node (node (node (lf 774704907479523466) (lf 14362001475) (lf 774704907479523466) (lf 774704907479523466)) (lf 7315267629) (lf 12322848423588720623686) (lf 1056881)) (node (lf 14161240211) (lf 3691421747) (lf 52232641470535) (lf 3522875)) (node (lf 2080612379) (lf 136901614297241) (lf 14832836817) (lf 3473785)) (node (lf 1417379) (lf 1630279) (lf 7315742765) (lf 10940039198)))) (node (node (node (node (lf 1105927) (lf 13825064995) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 1035941177416278150) (lf 132506990543024)) (node (node (lf 113809185431687) (lf 15436914790) (lf 113809185431687) (lf 113809185431687)) (lf 1360112928808026126) (lf 132505178595533) (lf 3375377)) (node (lf 30238650327059) (lf 12685058197) (lf 66526426882073) (lf 3490127)) (node (lf 846763051944411276) (lf 4362575901) (lf 57731273482279) (lf 9663963152))) (node (node (node (lf 22541666230281) (lf 105564793733166) (lf 22541666230281) (lf 22541666230281)) (lf 7046897705) (lf 15638012041) (lf 8121131093)) (node (lf 82208726765350394861289480) (lf 62125695688721) (lf 5839167571) (lf 3326245)) (node (lf 100615985488019) (lf 101167352037526) (lf 16711884953) (lf 3359079)) (node (lf 10551960966121102983182) (lf 1581121) (lf 66527500755017) (lf 10200834072))) (node (node (node (lf 13624254603) (lf 126456051843126) (lf 13624254603) (lf 13624254603)) (lf 58827026554891) (lf 15906480331) (lf 136904768684216)) (node (lf 5570224147) (lf 106114751783057) (lf 16443449557) (lf 3359031)) (node (lf 48929945346057) (lf 66524816023577) (lf 1567303803253391388) (lf 3482023)) (node (lf 35736342700049) (lf 614467) (lf 8855486620552901755048) (lf 10940022812))) (node (node (node (lf 17043571204103) (lf 16107044931) (lf 17043571204103) (lf 17043571204103)) (lf 15906218155) (lf 114912858300615) (lf 8657969217)) (node (lf 46731190542357) (lf 417811) (lf 12617996333166656897046) (lf 3440961)) (node (lf 2080595979) (lf 136902151184553) (lf 1769680) (lf 3375485)) (node (lf 1876137) (lf 47834057990151) (lf 132507057627309) (lf 10603749406)))) (node (node (node (node (lf 2617434119) (lf 1876003) (lf 2617434119) (lf 2617434119)) (lf 100617059360903) (lf 7047028807) (lf 7852548147)) (node (node (lf 96217938911371) (lf 16108003440) (lf 96217938911371) (lf 96217938911371)) (lf 792729753094504590) (lf 114912858284177) (lf 3277083)) (node (lf 47832447049751) (lf 31339772796967) (lf 136903762043093) (lf 3342675)) (node (lf 990895282651824268) (lf 4094009373) (lf 1612345848116068390) (lf 105562780467216))) (node (node (node (lf 900812294115631238) (lf 11677769774) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416589993) (lf 12175202411205714526218) (lf 2039929)) (node (lf 97316511015049) (lf 35737416572945) (lf 14295916691) (lf 3244331)) (node (lf 118208171532423) (lf 31339772813337) (lf 14832787611) (lf 3211625)) (node (lf 10671571086) (lf 35737953509409) (lf 108807456308923179341512744) (lf 105563317338136))) (node (node (node (lf 11476885643) (lf 113262583201856) (lf 11476885643) (lf 11476885643)) (lf 783720904639398026) (lf 14027432077) (lf 7315628093)) (node (lf 10134659219) (lf 132504104607917) (lf 16443416725) (lf 3506487)) (node (lf 828746454143238280) (lf 94300641436780481642561560) (lf 14832803997) (lf 3424627)) (node (lf 417827) (lf 11953940565911115726914) (lf 58830516477995) (lf 113260167282716))) (node (node (node (lf 43433863553039) (lf 15369617486) (lf 43433863553039) (lf 43433863553039)) (lf 12684992653) (lf 114363102478534) (lf 3227907)) (node (lf 117108525703317) (lf 1482805) (lf 119311441748119) (lf 3547567)) (node (lf 10671595675) (lf 9150449853405299277976) (lf 106993846205060452603936802) (lf 3473789)) (node (lf 1026919682631073954) (lf 98531217821732469624815622) (lf 62129722695761) (lf 15369224222))))) (node (node (node (node (node (lf 1138823) (lf 11677319203) (lf 1138823) (lf 1138823)) (lf 30239724199943) (lf 118210990497927) (lf 13577380161132188794928)) (node (node (lf 43433863667727) (lf 14362124374) (lf 43433863667727) (lf 43433863667727)) (lf 26941189349391) (lf 1712209) (lf 3416479)) (node (lf 17044108140563) (lf 12416622771) (lf 118761685926038) (lf 3211591)) (node (lf 711654513434574986) (lf 172627352502314) (lf 893029) (lf 3441023))) (node (node (node (lf 11208351879) (lf 868387) (lf 11208351879) (lf 11208351879)) (lf 8486285992611741450374) (lf 14564270279) (lf 203417436438578)) (node (node (lf 113811198697607) (lf 136354877866086) (lf 113811198697607) (lf 113811198697607)) (lf 1450033) (lf 14027432081) (lf 3490079)) (node (lf 118207768879251) (lf 1396146124410372118) (lf 119311441666201) (lf 3342685)) (node (lf 18144022421519) (lf 4362575901) (lf 1044962122311188646) (lf 15369109520))) (node (node (node (lf 2885804043) (lf 136351119769646) (lf 2885804043) (lf 2885804043)) (lf 15637749897) (lf 113263389532298) (lf 13872528070710125199416)) (node (lf 792713258540826760) (lf 91882494582086001678942224) (lf 6241853525) (lf 3457327)) (node (lf 7896026202252887867526) (lf 31339772715033) (lf 14161633435) (lf 3457387)) (node (lf 35736342749213) (lf 106115557171377) (lf 132506789404841) (lf 15369175064))) (node (node (node (lf 24740957921293) (lf 12885770304) (lf 24740957921293) (lf 24740957921293)) (lf 4094009387) (lf 52232238784587) (lf 1056863)) (node (lf 12013723795) (lf 8855234388183685070992) (lf 52232775721031) (lf 3391803)) (node (lf 1269787) (lf 106115288719513) (lf 6376054815) (lf 3408249)) (node (lf 1859747) (lf 1876173) (lf 1941613) (lf 131951865233436)))) (node (node (node (node (lf 1335435) (lf 12885426211) (lf 1335435) (lf 1335435)) (lf 88858040197222780681601030) (lf 127008023044231) (lf 132506789224625)) (node (node (lf 113809185431691) (lf 131955757547606) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899417126) (lf 62127843434513) (lf 3547567)) (node (lf 47830836387863) (lf 12685090997) (lf 66526426882133) (lf 3359055)) (node (lf 121506572230805) (lf 1548349) (lf 1941733) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 16643981347) (lf 13356032135) (lf 13356032135)) (lf 3825541159) (lf 14027399305) (lf 8121131061)) (node (lf 7600842263877932630150) (lf 26941189333009) (lf 16174948497) (lf 3227941)) (node (lf 100615582834823) (lf 828762948696850582) (lf 136903762026649) (lf 3162467)) (node (lf 52228882882575) (lf 106115557073053) (lf 66528037642343) (lf 136349106503696))) (node (node (node (lf 9597722763) (lf 117659958689846) (lf 9597722763) (lf 9597722763)) (lf 7181017131) (lf 7315628109) (lf 136905574121688)) (node (lf 1204243) (lf 106114751783081) (lf 16443416787) (lf 3211569)) (node (lf 31338296188951) (lf 66524816023605) (lf 1810525) (lf 3408241)) (node (lf 18143888220177) (lf 12953551024) (lf 136905372803241) (lf 136349643374616))) (node (node (node (lf 918828891648401546) (lf 1876035) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315365933) (lf 12322848423588720623630) (lf 1056833)) (node (lf 14161436819) (lf 434227) (lf 52232641470487) (lf 3350935)) (node (lf 1946378259) (lf 106115288703129) (lf 14765719760) (lf 3539321)) (node (lf 1482915) (lf 47834058006599) (lf 7584194637) (lf 95668115193886)))) (node (node (node (node (lf 1543626759) (lf 13825761358) (lf 1543626759) (lf 1543626759)) (lf 127005338443943) (lf 1035945575462789254) (lf 132506722107568)) (node (node (lf 96217938927759) (lf 868453) (lf 96217938927759) (lf 96217938927759)) (lf 97318524510375) (lf 114912858316945) (lf 3522833)) (node (lf 47830836371475) (lf 16443220149) (lf 66526426865689) (lf 3162451)) (node (lf 990878240020267148) (lf 532541) (lf 57731273252903) (lf 10939924496))) (node (node (node (lf 40133852274697) (lf 11677491246) (lf 40133852274697) (lf 40133852274697)) (lf 11879653543) (lf 1663051) (lf 8121131061)) (node (lf 82209907429036952849072140) (lf 35737416605713) (lf 5839151123) (lf 3162407)) (node (lf 118208171532435) (lf 100617260679318) (lf 9150562459341049888920) (lf 3408231)) (node (lf 10551960966121102950414) (lf 35738222010417) (lf 66527500754985) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 12214681654) (lf 10403045515) (lf 10403045515)) (lf 7181000715) (lf 13758980237) (lf 1121530463204868280)) (node (lf 3422773267) (lf 132504104607919) (lf 14564368533) (lf 3408183)) (node (lf 84628054252200188107210772) (lf 66524279021593) (lf 1810645) (lf 3539313)) (node (lf 1335331) (lf 680003) (lf 9150634525732254580904) (lf 95667980976156))) (node (node (node (lf 43431850270727) (lf 16643981379) (lf 43431850270727) (lf 43431850270727)) (lf 12685025453) (lf 114912858300559) (lf 3162371)) (node (lf 86321931657363) (lf 100617462112403) (lf 12617996333166656798742) (lf 3473729)) (node (lf 10404098780955983101962) (lf 136902151184537) (lf 14765719760) (lf 3391869)) (node (lf 1482925) (lf 56630151012359) (lf 131957302001836) (lf 113260301500446)))) (node (node (node (node (lf 4765048839) (lf 1335397) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 5973352521) (lf 7852417075)) (node (node (lf 113810124955787) (lf 16643981413) (lf 113810124955787) (lf 113810124955787)) (lf 96768768688294) (lf 16174948559) (lf 3359007)) (node (lf 47832446984199) (lf 31339772796951) (lf 14564384969) (lf 3359063)) (node (lf 1302559) (lf 499757) (lf 1612345298024710182) (lf 9664225296))) (node (node (node (lf 900812294652502150) (lf 15369355310) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879653513) (lf 13893214411) (lf 66528306077785)) (node (lf 114908697059465) (lf 62126769446953) (lf 14430134419) (lf 3309867)) (node (lf 118209782210711) (lf 66524279136309) (lf 1810635) (lf 3309929)) (node (lf 10671538318) (lf 11806492703664571351088) (lf 108807751456828358694338600) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 117660629778496) (lf 13624369291) (lf 13624369291)) (lf 95669055742114) (lf 15906611405) (lf 1711438234930479196)) (node (lf 10403094675) (lf 106114751733905) (lf 1761367) (lf 3522871)) (node (lf 972861642219094152) (lf 106115288719541) (lf 14832738461) (lf 3473779)) (node (lf 811043) (lf 1679561) (lf 1630362445917470794) (lf 117658213859356))) (node (node (node (lf 25840603750411) (lf 126457662455886) (lf 25840603750411) (lf 25840603750411)) (lf 15906349229) (lf 936862535504150670) (lf 3260675)) (node (lf 117110136316053) (lf 3825639475) (lf 119311441649815) (lf 3178821)) (node (lf 10537361555) (lf 4094058539) (lf 15302680738) (lf 3539325)) (node (lf 1368103) (lf 118211393167559) (lf 62129722695729) (lf 126454441230366))))) (node (node (node (node (node (lf 1204359) (lf 11678277678) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 127008023109831) (lf 13577380161131920359472)) (node (node (lf 81605370723237347941498886) (lf 15369683030) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 26941189316623) (lf 62127843434573) (lf 3449251)) (node (lf 47830433718291) (lf 12685058227) (lf 118761685827734) (lf 3342663)) (node (lf 1286173) (lf 172627352502298) (lf 958565) (lf 3473791))) (node (node (node (lf 13355835527) (lf 1335402) (lf 13355835527) (lf 13355835527)) (lf 8486322021408760414342) (lf 15638012103) (lf 203416228479026)) (node (node (lf 113811198828687) (lf 16107044970) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622125) (lf 16174948553) (lf 3522847)) (node (lf 87421443301511) (lf 101717107957927) (lf 136903762043033) (lf 3318163)) (node (lf 17044242358287) (lf 4094074909) (lf 127558852591782) (lf 126453501706256))) (node (node (node (lf 2885902347) (lf 105565330604086) (lf 2885902347) (lf 2885902347)) (lf 1400875) (lf 1679437) (lf 13872528070710125068344)) (node (lf 936828446616682632) (lf 106114751783085) (lf 7852499029) (lf 3506479)) (node (lf 7896026205551489900678) (lf 66524279136297) (lf 1728667) (lf 3244397)) (node (lf 18144022437905) (lf 106115490054320) (lf 136904835915977) (lf 126454038577176))) (node (node (node (lf 86321394720907) (lf 131954281152576) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 44535523106831) (lf 25636634718)) (node (lf 14161207443) (lf 8855301943827363070096) (lf 52232775720983) (lf 3440955)) (node (lf 17044376608787) (lf 136902151184567) (lf 6375989279) (lf 3424633)) (node (lf 10773348927599370633250) (lf 1876181) (lf 7584194667) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 1035945575865450695) (lf 132506990739664)) (node (node (lf 87420906365063) (lf 136353804124246) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899417102) (lf 62127843418129) (lf 3383707)) (node (lf 47830433718279) (lf 12416622741) (lf 66526426882121) (lf 3440975)) (node (lf 121506572181645) (lf 4362575925) (lf 2007269) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 16644333688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046766631) (lf 15638143177) (lf 958549)) (node (lf 7600842271574514024582) (lf 35737416622097) (lf 8855378520966094717072) (lf 3260709)) (node (lf 118207768879239) (lf 101167352135846) (lf 16711885001) (lf 3309923)) (node (lf 10551681742394114621454) (lf 105565801316524) (lf 62129454243913) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 12214640694) (lf 10403029131) (lf 10403029131)) (lf 3154468875) (lf 14027432139) (lf 136905574121656)) (node (lf 1812127763) (lf 97318524493969) (lf 14295916693) (lf 3244337)) (node (lf 48930482233367) (lf 66524279119897) (lf 6241820701) (lf 3441009)) (node (lf 35736342732825) (lf 12953518256) (lf 136904835670185) (lf 86871887822876))) (node (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 12322848423588720590862) (lf 8658034801)) (node (lf 7748434236364146507923) (lf 3691405331) (lf 47834326425623) (lf 3375425)) (node (lf 1946378251) (lf 136902151184565) (lf 1802456) (lf 3187075)) (node (lf 1417385) (lf 56630151028807) (lf 7584194605) (lf 100066161770526)))) (node (node (node (node (lf 2617368583) (lf 14362001443) (lf 2617368583) (lf 2617368583)) (lf 100616656707719) (lf 5436416071) (lf 1085497268139327664)) (node (node (lf 113810124972175) (lf 1876074) (lf 113810124972175) (lf 113810124972175)) (lf 97318524510351) (lf 14027448521) (lf 3211543)) (node (lf 47832446984211) (lf 16443154581) (lf 66526426767385) (lf 3277139)) (node (lf 990895282651873428) (lf 4094074909) (lf 1612345848116297798) (lf 95667175669776))) (node (node (node (lf 84122371432583) (lf 113261375242286) (lf 84122371432583) (lf 84122371432583)) (lf 12416524455) (lf 58829174317131) (lf 136905641074869)) (node (lf 82209907429036952849072136) (lf 62126769446957) (lf 12470386349580669698066) (lf 3211559)) (node (lf 118209782145171) (lf 1515577) (lf 14832787659) (lf 3424615)) (node (lf 10551960965571011592206) (lf 35738222010401) (lf 66528037642313) (lf 95667712540696))) (node (node (node (lf 11476787339) (lf 131953610063926) (lf 11476787339) (lf 11476787339)) (lf 90068884478223274941366282) (lf 14832771277) (lf 7852630109)) (node (lf 5570256915) (lf 132503030849681) (lf 16443482325) (lf 3424567)) (node (lf 84628054252200188107210760) (lf 94298575369917379513745432) (lf 1810637) (lf 3359091)) (node (lf 319523) (lf 811075) (lf 9150666052578913616040) (lf 100066027552796))) (node (node (node (lf 25840603766799) (lf 117661569302606) (lf 25840603766799) (lf 25840603766799)) (lf 11879686285) (lf 114912858267791) (lf 3187075)) (node (lf 99516339626131) (lf 100067639189666) (lf 12617996332616565440534) (lf 3506497)) (node (lf 87421711769747) (lf 7084382990303170461848) (lf 1859683) (lf 3416479)) (node (lf 1876141) (lf 56630687883271) (lf 130307430383788) (lf 117658348077086)))) (node (node (node (node (lf 9597689991) (lf 1876131) (lf 9597689991) (lf 9597689991)) (lf 127005338427527) (lf 7047094345) (lf 6644457523)) (node (node (lf 113811198697611) (lf 16644874360) (lf 113811198697611) (lf 113811198697611)) (lf 96768768688270) (lf 14027448465) (lf 3408159)) (node (lf 84023517546404981246148614) (lf 1396146674501828646) (lf 16711885015) (lf 3424599)) (node (lf 18144022454295) (lf 499741) (lf 128108608413863) (lf 113259361976336))) (node (node (node (lf 900812294652559497) (lf 126455514972206) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637815465) (lf 113813212455051) (lf 66528306077753)) (node (lf 114910844559503) (lf 62125695639569) (lf 117661972979858) (lf 3359023)) (node (lf 118209782145159) (lf 35737953558569) (lf 14832722075) (lf 3342697)) (node (lf 87421510402190) (lf 11806492703664571351072) (lf 108807751488355205353373736) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 12885729344) (lf 13624500363) (lf 13624500363)) (lf 94569476931722) (lf 14832738445) (lf 1711438234930479164)) (node (lf 12013707411) (lf 132504104607913) (lf 52232775721043) (lf 3178809)) (node (lf 972878684850667668) (lf 101717107974297) (lf 14832803997) (lf 3539315)) (node (lf 1368227) (lf 1745097) (lf 1630362445917470762) (lf 15369207836))) (node (node (node (lf 43432789794827) (lf 13825294414) (lf 43432789794827) (lf 43432789794827)) (lf 15906218125) (lf 114363102478478) (lf 3293443)) (node (lf 954862087250813074) (lf 4094107701) (lf 118211661586583) (lf 3227973)) (node (lf 10537361547) (lf 4094058523) (lf 1876069) (lf 3359103)) (node (lf 30239724216359) (lf 127007486189767) (lf 62129454063665) (lf 10604068894))))) (node (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 56628003266567) (lf 118211393151111) (lf 132507057856721)) (node (node (lf 87420906365067) (lf 126458199326806) (lf 87420906365067) (lf 87420906365067)) (lf 25841409253391) (lf 62127843434569) (lf 3482023)) (node (lf 17044108140551) (lf 12148170901) (lf 118211594469526) (lf 3244363)) (node (lf 51131384569883) (lf 172627352436762) (lf 1876195) (lf 3506559))) (node (node (node (lf 11208417415) (lf 16107044899) (lf 11208417415) (lf 11208417415)) (lf 8486322024707295297670) (lf 14564335817) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 16643981418) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 26941189365777) (lf 14027399313) (lf 3178789)) (node (lf 100615985504407) (lf 101717107859607) (lf 16711885013) (lf 3342687)) (node (lf 52228882915351) (lf 4094009373) (lf 127008761233574) (lf 9664544784))) (node (node (node (lf 5033385995) (lf 12214362166) (lf 5033385995) (lf 5033385995)) (lf 3154485291) (lf 6241755211) (lf 13872528070709319761976)) (node (lf 936845489248256140) (lf 97318524526737) (lf 14564368595) (lf 3522863)) (node (lf 7896026205551422750854) (lf 66524279136281) (lf 1663131) (lf 3285391)) (node (lf 35736342749209) (lf 106115490054320) (lf 136904835915945) (lf 10201415704))) (node (node (node (lf 112710479126669) (lf 136352327729216) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 52232104534087) (lf 1056889)) (node (lf 12013756563) (lf 1466419) (lf 48934106488855) (lf 3473723)) (node (lf 17044376608779) (lf 136901614297257) (lf 1576312102153994270) (lf 3449251)) (node (lf 1384611) (lf 125358554317000) (lf 7315742797) (lf 10603487262)))) (node (node (node (node (lf 89070240874630) (lf 1335363) (lf 89070240874630) (lf 89070240874630)) (lf 88859811120682653817520134) (lf 963883583378350214) (lf 132506990739632)) (node (node (lf 96216999387271) (lf 15435874405) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899384334) (lf 14027448525) (lf 3244303)) (node (lf 47832447000599) (lf 16443187381) (lf 48934106505241) (lf 3457359)) (node (lf 121508719730837) (lf 4362575917) (lf 1892455) (lf 86871082516496))) (node (node (node (lf 13745036271623) (lf 100067235512366) (lf 13745036271623) (lf 13745036271623)) (lf 3825606697) (lf 14564270217) (lf 958517)) (node (lf 1187857) (lf 62126769446959) (lf 1728595) (lf 3309861)) (node (lf 118209782161559) (lf 101167352135830) (lf 14564270233) (lf 3342691)) (node (lf 10551960966121102983190) (lf 103915929829532) (lf 62129454243881) (lf 86871619387416))) (node (node (node (lf 11476770955) (lf 15369420854) (lf 11476770955) (lf 11476770955)) (lf 7181033515) (lf 14832738507) (lf 136905573990584)) (node (lf 3422740499) (lf 132503030849705) (lf 14832836821) (lf 3391797)) (node (lf 31337759301641) (lf 66524816023593) (lf 6241755165) (lf 3457393)) (node (lf 35736342732817) (lf 581699) (lf 9150666052579048063144) (lf 10469269532))) (node (node (node (lf 17043571204107) (lf 868419) (lf 17043571204107) (lf 17043571204107)) (lf 12684992683) (lf 12322848423038629232654) (lf 8658034753)) (node (lf 29139004497941) (lf 450611) (lf 12617996333166656897094) (lf 3408193)) (node (lf 2080595987) (lf 106115288604825) (lf 1802448) (lf 3219847)) (node (lf 1482921) (lf 56630687948871) (lf 110016382146554406048989228) (lf 105563719991326)))) (node (node (node (node (lf 4764852231) (lf 14362632278) (lf 4764852231) (lf 4764852231)) (lf 127005875314855) (lf 5973286983) (lf 7852548179)) (node (node (lf 113811198713999) (lf 16107044965) (lf 113811198713999) (lf 113811198713999)) (lf 97318524477583) (lf 132505178595529) (lf 3490073)) (node (lf 30238650327047) (lf 1499191) (lf 14564384981) (lf 3293523)) (node (lf 990895282651873420) (lf 499765) (lf 1612345848116297766) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 117659421818926) (lf 110511187435657) (lf 110511187435657)) (lf 15637749927) (lf 58829174300683) (lf 134705476960436)) (node (lf 114908697059469) (lf 62125695672337) (lf 14430150867) (lf 3309863)) (node (lf 100615985488007) (lf 35737953558581) (lf 1810643) (lf 3457383)) (node (lf 10671571094) (lf 35738221944865) (lf 66528037642281) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 136351656640566) (lf 13624270987) (lf 13624270987)) (lf 96218878664843) (lf 15906513101) (lf 7852630077)) (node (lf 5570453523) (lf 106114751766673) (lf 14832803989) (lf 3473719)) (node (lf 101715094462601) (lf 94300641405253634983526424) (lf 1810589) (lf 3391859)) (node (lf 352291) (lf 630857) (lf 59930564976683) (lf 105563585773596))) (node (node (node (lf 43432789811215) (lf 13825253454) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 113813078204559) (lf 3195139)) (node (lf 99516339658901) (lf 98968060313746) (lf 119311441748167) (lf 3522881)) (node (lf 87421711769739) (lf 9150418326558640242840) (lf 7181492323) (lf 3441021)) (node (lf 1876149) (lf 98530627489893313900199942) (lf 1974385) (lf 10604027934)))) (node (node (node (node (lf 11208302727) (lf 15435874339) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 7047159881) (lf 203417436569682)) (node (node (lf 96217938911367) (lf 15435907174) (lf 96217938911367) (lf 96217938911367)) (lf 96768768655502) (lf 132505178595473) (lf 3440927)) (node (lf 87421443301523) (lf 1396146674501828630) (lf 14564384921) (lf 3490135)) (node (lf 18144022454287) (lf 4362575925) (lf 127558852821190) (lf 117657408552976))) (node (node (node (lf 1138699) (lf 11677810734) (lf 1138699) (lf 1138699)) (lf 12416524425) (lf 13758980235) (lf 66527500640313)) (node (lf 114908697043081) (lf 62126769446929) (lf 1744981) (lf 3408175)) (node (lf 7895918115861830975622) (lf 35737953558553) (lf 1810587) (lf 3359083)) (node (lf 18144022470681) (lf 11806492703664571285536) (lf 136905372803303) (lf 117657945423896))) (node (node (node (lf 7453250302387237781643) (lf 15369502784) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417261) (lf 8707854109071898132620) (lf 1711438234930348092)) (node (lf 14161191059) (lf 132504104607889) (lf 48934106587207) (lf 3211577)) (node (lf 972878684850667656) (lf 136901614297269) (lf 14832738461) (lf 3252619)) (node (lf 1400995) (lf 1876169) (lf 1630362445917274154) (lf 126454307012636))) (node (node (node (lf 25840603750407) (lf 131955220676686) (lf 25840603750407) (lf 25840603750407)) (lf 1433647) (lf 114363102445710) (lf 3326211)) (node (lf 954862087519248530) (lf 7852204085) (lf 118761685926086) (lf 3293509)) (node (lf 10671579283) (lf 4093992987) (lf 827491) (lf 3383707)) (node (lf 56628003282983) (lf 113812943986823) (lf 13577380161132188991568) (lf 131951999451166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ae15882bf1061 0x22ac3ca82af0f31 0xf3c1ea85949157 0x7540ed8596915b) (w 0x22c621383e6915f 0x22ce240842108f9 0xa3245ac8ab0c09 0x1dfc39848b780ea)) (q (w 0x1bb43bf869a9173 0x22ee3b386c08d37 0x1bda45ec77f0dd9 0x1a2437a46f78d16) (w 0x1d9237ac6a30782 0x230637888bf8ece 0x1d363b287670e99 0x1af2461c2bf0781))) (q (q (w 0x16ac32048c58efe 0x1a343be8664918f 0x232e3bf87609193 0x1d9634287650c89) (w 0x1d82466c77f0ef9 0x231c2ca88cf9172 0x1dfc37048d18b56 0x1cde343873691a7)) (q (w 0x235e3b488d58b36 0x1994466c8cd0ec1 0x1af645e86bc91b3 0xcba465c8cb0da1) (w 0x8dc2ea48db866a 0x237e010847e91bb 0x3a470c44d1161 0xfec20383e7087a)))) (q (q (q (w 0x23963bf874891c7 0x12641f348e78efa 0x10f41f344938926 0x126634586a4887b) (w 0x1d22474c2050515 0x23b614588eb918a 0x1e22477c7870cc9 0x1a9635286650d16)) (q (w 0x1a8636187510d41 0x6ea478c3910fc5 0x16ac45a48f3824a 0x23d6127828c916b) (w 0x18fc30248f78fd6 0x23ee24e847e91f3 0x174a47ec13b0379 0xeea47fc4250b3a))) (q (q (w 0xa2c35e89018726 0xe5c32e4903855e 0x183a482c6670c66 0x1412483c61308ae) (w 0x1cc2484c421084e 0x1a840d8473191ca 0x243646986ec9217 0x1832487c5bf0c1d)) (q (w 0x131c47049118936 0x1c843af86fc9227 0x168237ec55107b2 0x21842df87218436) (w 0x219c4328831108a 0xefc34d81b2922b 0x24662978570922f 0x6da48dc49b0ae1))))) (q (q (q (q (w 0x4a40dd491d8252 0x49c094884a923f 0x2940dc4921836e 0x249640b800e9247) (w 0x1c3a493c68d0ee1 0x14c4329470f8ea2 0x16242c6889d06e6 0x24ae16e83cc9253)) (q (w 0x1c42496c4a50ae1 0x24be36287118e52 0x1bba498c6850da9 0x3a499c7730eea) (w 0x1b8a49ac17b02fa 0x24e634e89378eea 0xeba49dc80d001d 0xf241e6893d84e6))) (q (q (w 0xf643408700927f 0x12541f349418d62 0x251620284789287 0x19924a1c5551285) (w 0x1a1c36147838f06 0x252619a8320928f 0x21644a5c48f07cd 0x158c43a494d90be)) (q (w 0x158c42d494f8fe6 0x15843fa49518fde 0x3a4a7c94f0aca 0x254e1f3881d903a) (w 0x25560bf8181001d 0x1b424abc561102e 0x230432249598efe 0x25764ac86ec92b7)))) (q (q (q (w 0x1a2436c495f8642 0x258e351832112c3 0x1a7c38ec7670e39 0x1c6a4b3c4f312cb) (w 0x1a7a38dc7610efe 0x202400749699262 0x1b0c3a887849013 0x562361c28f0cca)) (q (w 0x1b1a4b5c363024e 0x25b614786c78d16 0xf2a4b7c2570539 0xd044464971858a) (w 0xcca4b9c85b1096 0xbbc19149758436 0x25e63ba877292ef 0x193a344c6890d45))) (q (q (w 0x1dbc35446a38a4a 0x6f24bdc1e50dbe 0x154c1f3497d814a 0x260604d81b892ff) (w 0xa724c1c2c503f1 0x205c0fc4985814a 0x1bec1ec4817910a 0x79434086b0930f)) (q (w 0x1a0c3ab86228d03 0x262604c81b88d63 0x260a4c5c11f036d 0x12ec28149838596) (w 0x263e04d893a931b 0x26460ee81e10665 0x21624c9c0990379 0xb4c1e3498f931e)))))) (q (q (q (q (q (w 0x265e49b86d2932b 0xe124ccc323070a 0x5fc0db499b85de 0x1c2a4cfc131133b) (w 0x25a40d649a18efe 0x19ac3338866835b 0x268e202847e92d3 0x269644585bf110d)) (q (w 0x7e236ac8bb0da9 0x193c3288313047a 0xb641e548bb84e6 0x26a633487c8934f) (w 0x26ae0ee81e10659 0x18e429889291176 0x22ee1b183c9079a 0xc4426b818f01fd))) (q (q (w 0x1fac2b18836831f 0x11e402b80a69253 0x158c44249ad88fe 0x113c1f349af8ff2) (w 0xcb24d8c56f08f2 0x259c0d949b3860a 0x26de24789b0936b 0x15b40c7c0d9031d)) (q (w 0x260a4dcc16102be 0x260e4d5821b1366 0xc4406d818901fd 0x25ac4dc81b709a6) (w 0x25ae1b183c9024e 0x26ae41a85650fd5 0x1744d9c21b0541 0x27423f847d0826)))) (q (q (q (w 0xefc45e877c9373 0x22f61d1877d8cca 0xa6a4ddc3910fbd 0x126c164861104e2) (w 0x26fe2d58598937b 0x270640085651101 0x270e40085631119 0x181237ac6f50365)) (q (w 0x25ec1ab49c58e62 0x201400743579136 0x255c0bf898e900b 0x26464c8800e938f) (w 0x36c26b818b01fd 0x204e409800e8317 0x3fa4e4c5770ff9 0x7741114307860e))) (q (q (w 0x183c21485d28447 0x5a43ef49cb8c22 0x1ca43c349cd8ff6 0x1a9635281b28f0f) (w 0x273e2c4858d0c99 0x2746213842d0c25 0x18144e9c6870e9d 0x275e3bf873e93ab)) (q (w 0x1d3432349d98ec2 0x93c1c349db8bfe 0x7cc1bb49dd873a 0xab41e049df83da) (w 0x1d663b3875893c3 0x278e02780550185 0x180439fc8e50e7d 0x1dfe3bf875493cb))))) (q (q (q (q (w 0x184c30784570be9 0x17724f3c1f10482 0x18a432f473f8e7e 0x27ae203802c93d3) (w 0x24ce32f89330779 0x176c4f6c9d70ee1 0x27c63bf874893df 0x27ce3ab87750da5)) (q (w 0x188432f89270ea9 0x249e33182ef073a 0x191a4fac30b075d 0x4cc00749f78ec2) (w 0x162c2fa49f98272 0x17942d589da93f7 0x25e43b149db8cc6 0x27fe486838493fb))) (q (q (w 0x1b5418e4a01877a 0xa42502c2911407 0x93c50246d58daa 0x1db43394a0585de) (w 0x79400086a7140f 0x92612482511413 0x1d5a128c6291001 0x1dfc3b04a0b8eea)) (q (w 0x18844f9831e941b 0x1914272831e93e7 0x1a3434187610da6 0x139633187550eae) (w 0x137418f88cb0c89 0x198c272862309d6 0x13ae127829089cb 0x1cce3ab87750e65)))) (q (q (q (w 0xe23abc0b902b1 0x1af41df4a0f885e 0xab41c98a11851a 0x19cc0004a138cc6) (w 0x108420946738cea 0x1d963b287768ceb 0x1d2a50ac1790371 0xa423f474b92f2)) (q (w 0x2866313865c942f 0x18a450dc34709c9 0x287e3148622943b 0x11f2510c2ef0705) (w 0x110433ac4810cea 0x2896136825c9447 0x289e37187750d7d 0x1b44514c2ef063d))) (q (q (w 0x1b461de86ed0d1a 0x1f2a515c34713b5 0xe1a516c33f0682 0xebc1e3490d921a) (w 0x7b40f78a2f85ba 0x28ce12788429463 0x3a51ac49707cd 0xe2251bc02101c2)) (q (w 0x1a2c3744a3985de 0x1ba6102859a8d17 0x139251dc8d30ee1 0x1c2a272c2ef0c52) (w 0x1a1c379470b91ca 0x198c1c88a0091cb 0x1d3e472874e9403 0x1fba472c3470f7d))))))) (q (q (q (q (q (q (w 0x1b41464a3d8682 0x29061778624947f 0x290e02c80550371 0xd1c08481ad063d) (w 0x1d443a141ad85de 0x9bc139829c8ea3 0x291e119829c948b 0x1dd43a04a49844a)) (q (w 0x293626584bc9497 0xe0a527c49708fd 0x23ac1464a518d16 0x1bec3b6871291d7) (w 0x250a389c3d9096a 0x294e2b889438aa6 0x126c2b54a558ada 0x284052880494af))) (q (q (w 0x296e21780c894b3 0x180a461c6631185 0xab43d44a5d8546 0x9fc1578a5f9082) (w 0x297e4558a5e94c3 0x1522531c5e50cc1 0xf9c2a98a658972 0x271c4c78495091e)) (q (w 0x217c24084790142 0x216c2b0885912a2 0x11d40dc8950938f 0x216c2b08859138e) (w 0x299c263856a94cf 0x271c01589550a92 0x6da533c80d12a2 0x152453384bd01ca)))) (q (q (q (w 0x25444e3802b12aa 0x108c2b84a67901a 0x15541f3849514d3 0x216442f8a670aa6) (w 0x271e4e3885b0ac2 0x219a533c34710cd 0x14a429387b9143a 0x11c41fe856b07ce)) (q (w 0x158442c843b10be 0x28401381bc943b 0x287411b859e94d7 0x15ec29d82270442) (w 0x151c535885f101a 0x25442b08859138e 0x248c42d884505de 0x158442c89c70a8e))) (q (q (w 0x6da50ec95110b6 0x3c50e8a6d8262 0x271c220854714d6 0x216c4a8856110b2) (w 0x10ec1f349c7901a 0x145c535c51b143b 0xfec28b83e694df 0x12ec538c5070a06)) (q (w 0x217c220843b001e 0x110449d4a73901a 0x29ce4e38a73026a 0x140c53ac4230821) (w 0x25540db4a778a0e 0x29e62b287ef0276 0x29cc4e3880d10b2 0x146c1fd850494e7))))) (q (q (q (q (w 0x141c2638a6a94f7 0x9c4e3802b0a0a 0x6f2535c85f14e6 0x15943f785438a86) (w 0x29f4535885894fb 0x8c013802b0a0e 0x1204535c9c714e6 0x166a539c02b0046)) (q (w 0x1d0439a85e108ce 0x1afc36086830d0a 0x1a162bb824f0522 0x15943f785450379) (w 0xac2838a7310b2 0x1d064e38023004e 0x29e2539c5e50c05 0x29e63a089c7101a))) (q (q (w 0x120239ac7670e69 0x12544a64767880a 0x15542b54a7d90b2 0x12dc1fd84f707ce) (w 0x13dc2b54a7f88f2 0x29fe53e8a7e9503 0x2a0e42c885f096e 0xf9a542c3fb07cd)) (q (w 0xfec2a48a878aaa 0x2a2623e847900a6 0x145c545c5530ad5 0x2a3e2aa856e951b) (w 0x2a24007813514e2 0x154c2b64a89951a 0x2a2453e85171523 0x1d0453c88591506)))) (q (q (q (w 0x271c406885f14d6 0x29ae1ce87d68e83 0x9c1778999126a 0x15240b18a710202) (w 0x7ec406885f0aa6 0x29f43a08845138e 0x141a53cc48f08c2 0xf9a541c0270056)) (q (w 0x2a1423c4a89899e 0x2a1654685490aaa 0x17ca549c0a508f9 0x1554034845f120e) (w 0x2a3454283e7126a 0x11e404e809707f6 0x7b4119823708fa 0x203442f8227044a))) (q (q (w 0x271c53c89450e82 0x8c015847a80d3 0x2352034ca7900d2 0xc8c43086d70aee) (w 0x13fc08083e90802 0x271c0fd851b0a06 0xbbc4bf8741108a 0x25542a4855510c6)) (q (w 0x21642b287ef1506 0x271c406885f00d2 0x2162034c741108a 0xfec23c445f94f6) (w 0x2a1642c8a7d14f3 0x24ec50280991061 0x219c0368023068e 0x147c28e81bd0f72)))))) (q (q (q (q (q (w 0x21144e381fb09f2 0x15943f7856d0e82 0x218c29b85450976 0x2162502c9c700d2) (w 0x271c42f8a0514fe 0x2844c74a0580d2 0x12dc502498f90b2 0x6f2034c069138e)) (q (w 0x2a341f34a0582fe 0x217c23883fb0876 0x6f253fc069138e 0x2a36406802b12aa) (w 0x219a113ca49044d 0x292631386290c96 0x89c2008a9107cd 0x27e427d805d087e))) (q (q (w 0x21642b287ef151a 0x271c406885f14fe 0x89e01580690e82 0x11dc20883db0885) (w 0x15ba3a0c02b00ae 0x145c47083e7089e 0x12ec3a084010a06 0x3c2b287ef13f2)) (q (w 0x89c23b805710b2 0x271c406885f0056 0x145c50e422780d2 0x4cc3f7856510b2) (w 0x217c25d850709fe 0x3c1138069138e 0x203403480570e83 0x12ec28d84fe943b)))) (q (q (q (w 0x3c11389c7143a 0x2876406806900ae 0x11fa3a0c80d0e81 0x89c2b2885914fa) (w 0x146c2804a1d943a 0x28743f789f90976 0x2034007874107ba 0x13fa3a0c227138e)) (q (w 0x1a4113851b0a82 0x7cc1724a1d938e 0x12dc28b84fe94ff 0x271c42f843f07ce) (w 0x1a43a08a1d044e 0x244e48985048e83 0x1a44e3885f1506 0x11fc3a08027044e))) (q (q (w 0x89e3a08023044e 0x1a44e385431505 0x1fbc3a080270046 0x1a611388590aca) (w 0x1834308823d0ba5 0x145c28d83e6844f 0xd1c19888448a87 0x101c2834741866a)) (q (w 0x15940de87ee938f 0x10bc4f54a1d8a8e 0x238c1f3893b0a0a 0x203442f84b70976) (w 0x217c538843b0882 0x287442c843b00d2 0x27ae24d861091c7 0x254250ec52d07cd))))) (q (q (q (q (w 0x238e2a388e3037a 0x15ba546ca0d0c89 0x2a5647184730a76 0x158442d85410a0d) (w 0x211254bca9510b2 0x2a6617382ef0666 0x113c54dc44d0add 0x12ec2818543153b)) (q (w 0x217c54b8025001e 0x216c4718057101a 0x238e54a88590ac2 0x15dc34687550c3d) (w 0x169c32288610ec2 0x1d04431857b0c52 0x1a4406885f0cc6 0x219c3dc8509095e))) (q (q (w 0x141c282851f0a3a 0x255405084808eab 0x12e44c74a958a92 0x216423c848114fa) (w 0x25442b08859152a 0x238c406875510b6 0x2a7e2aa8542952f 0x21642a98a7d08f1)) (q (w 0x2a5c3aa885b0ac2 0xc3c31b475591c6 0x117a54bc64b0ca2 0x117e3f789510aca) (w 0x180414585910bb9 0x1a1c3a486bf0e86 0x1b8c373868d0d06 0xe742f283870dc2)))) (q (q (q (w 0x12f22c8c24f0cc6 0x2112341c4c709ee 0x219c0df8333035a 0x140c28f851d0f72) (w 0x25443eb80e901ce 0x255449a893b0fde 0x11f4036802500a6 0x1d544718069101a)) (q (w 0x2a641c241ad82c6 0x19143b0868d0dc2 0x219c3a08629073a 0x142428f851d0f72) (w 0x1a1e03486630a06 0x5e43eb81631502 0x216c3aa85650fde 0x1a360d688590ac2))) (q (q (w 0x1a34370c553150d 0x1fbc42d89550806 0x6b442c85650ac2 0x6b63aa880d10be) (w 0x117a346c5370a05 0x154c2aa83e7036e 0x6b62b781ad10be 0x191222fc8ab0b21)) (q (w 0x20c22c8c6290a22 0x15dc431445f88be 0x1d5423a81ba8dc7 0x1a1a3a1c859035a) (w 0x58c0bc87d70a8a 0x1a1e3a1856110b6 0x1a1c2a484f70ad9 0x238c3a1856110b6)))))))) (q (q (q (q (q (q (q (w 0x12dc53846878eaa 0x159442c8a7d091e 0x217c34387ef12a2 0x11544bf4687835a) (w 0x217c0d684210d0e 0x6040dc41ad8eaa 0x2a123a1c09b0d0f 0x11841fd84ff0a6a)) (q (w 0x15542a1855307ce 0x1b8c430475590be 0x238e4cb831e8dc7 0x29244318577124d) (w 0x21842ab87d70a96 0x14dc27f84250802 0x15943f7813b108a 0xf9c2a1875510b2))) (q (q (w 0x6b442f85530aaa 0x253421d847a8eab 0x13fc28d85170a86 0x28dc070893b0052) (w 0x249e42c880d10be 0x150c2b5847109fd 0x216449385490876 0x217c4fc87ef0aca)) (q (w 0x249e3aa81ad101a 0x10fc49ac5430ad9 0x249c3aa885f0a92 0x219422f8860929b) (w 0x120424e849b080a 0xa84431885908fa 0x14c3f787d70aca 0x16c0c0817d00b2)))) (q (q (q (w 0x1a4493894d02c6 0x13e43aa856c80d3 0x1942034c069035a 0x1d5619a845f8b52) (w 0x192c32782410ba1 0x253611e8650924f 0x265e33189ef0cc1 0x151c2b784730371)) (q (w 0x216c2b088590a76 0x6e2239c06912a2 0x6b40728545131e 0x1a442d856112a2) (w 0x2a540148954931f 0x29a423c49558a92 0x154c2aa8a7d07ce 0x2164239898f12aa))) (q (q (w 0x1a442d89510ac2 0x1a642f880d035a 0x12020d6c4951295 0x126c23c4473814a) (w 0xcbc11a8222901b 0x1ecc007494b8666 0x28e417788e28f67 0xf3418583ca91c7)) (q (w 0xb6c01d80c492a3 0x1bea4aac087018e 0x1bee1ec8001140e 0x263e17482ed1411) (w 0x16ac10289c50b2d 0x13242b649c58cc6 0x3a4fcc50313df 0x8e41bb41e783ce))))) (q (q (q (q (w 0xf9a503c3cb0792 0x163454b4a37894a 0x21c0dc4a398c96 0x15c422a856c9493) (w 0xf6c1f0853314d3 0x6e407081ba94e3 0x22142b0887894fb 0x204c2b089249503)) (q (w 0x25064a081e4950b 0x2a561e682730791 0x2a662b784270ad9 0x2222550c4c70979) (w 0x1e72551c87d0ac2 0x20da552c79f0ac2 0x21fa553c8350ac2 0x50a554c88b0ac2))) (q (q (w 0x108c2074aab81ca 0x141c2118502955b 0x20bc03a8796955f 0x158c08581ae905f) (w 0x2ace179832e9563 0x191255ac4a30add 0x18a4466c665119a 0x2ac449c8386956f)) (q (w 0x14742814ab982d2 0x19bc4ad83bc9577 0x17d622d85f492b7 0x184a55ec5e50bb5) (w 0x14a41f34abf8b7e 0x16a43094ac18a5e 0xf043238ac38546 0x149c50e4ac586a2)))) (q (q (q (w 0x28de2508a36943b 0x184c30682770be9 0x183c2f883e6958f 0x5a40d74ac993a2) (w 0x1e2c0e087ac9597 0x31c00e803a959b 0x10142834acf8192 0x291e52382a095a3)) (q (w 0x2b4e02d805308f9 0x1c7a11fc23f0071 0x259c0d7496192c2 0x8cc11149678232) (w 0x19943c3871e95ab 0x1e04332478789e6 0x1dcc3ba878095af 0x196c3c0c6650ee7))) (q (q (w 0x1c0638083d895b3 0x165256dc7710cb9 0x1c7a398c5ff0e62 0x4643c3471f8e52) (w 0x2b7634587888f0f 0x17fa56fc6650712 0x16ac570c8c70e9a 0x1b6a571c83d1082)) (q (w 0xc7c3c486db8df2 0x43c1a38ae58cca 0x1f4e1ce87d295cf 0x140a574c4830bfd) (w 0x11e2575c4ff0052 0x1972576c47d004a 0x12023b9c6650ee6 0xcd41e64aef8052)))))) (q (q (q (q (q (w 0x2bce24d8aec95e3 0x13fa57ac6db0645 0x13fa57bcaeb0822 0x2bb42094af98a12) (w 0x14744934afb88f2 0x2bfe28e856a95fb 0x88a580c8d9118d 0x2c0e196832f004e)) (q (w 0x1992582c119035d 0x16ac2ca48e791ce 0x2c26072832e960f 0x171c585c2170b41) (w 0x17fc3a5865a961b 0x1684015840e961f 0x10242d34b118b3e 0x167c46e85a69627))) (q (q (w 0x2c562df864a91bb 0x174258bc02308fd 0x189c32f4b19846e 0x2c76241856e9637) (w 0x14c4279810b0f69 0x1bfc1ec4b1f8a12 0x166c11685bc87b3 0x2b7433246ff8b2a)) (q (w 0x2c8608c831e95bb 0xe12500c1cd1401 0x133c2b84b2395ba 0x16a43204b258ade) (w 0x2ca620284fe964f 0x6c2595c1fb0b2d 0xd943274b2d80ee 0xc1e06e8306965f)))) (q (q (q (w 0x88217bc1e105ed 0x163431b422183ba 0x15ee0f1857a8c6f 0x96a12cc1df04b1) (w 0x77c12e425b83be 0x8960ee822484bb 0xbd247fc58911fd 0x16242e742f583c2)) (q (w 0x17462c485d08b9f 0x17ca2eac5890ba9 0x16242e945f38b16 0x297e1d88a5e8ba7) (w 0x289252cc09b14b1 0x75c12a4a2583be 0x231e33688c684ab 0xfe22dcc5810b71))) (q (q (w 0xf4421c43f9879e 0x16ee2c085ba8873 0x82a2dec5810b79 0x160c2f7420b83aa) (w 0x12d61e984b48bdf 0x832107c1d5041d 0xf3c1fb420d83aa 0x15e60ed857887ef)) (q (w 0x260a468c66d11a1 0x20ac1ab49838786 0x1d061a8874086af 0x240a598c55d0ad9) (w 0x75c12449038ce2 0x26de1ed89b68493 0x2c7a45ec66b1179 0x19f40004b1f8ac6))))) (q (q (q (q (w 0x19fe33f80008cfb 0x233bc6770001 0x19ec00046798cf2 0x19ee35381e48003) (w 0x792353c6a903c9 0x1ab40f246a98d56 0x79635781e48d57 0x159a180c6cf0601)) (q (w 0x1e2433245678e4e 0x19963c286648d5b 0x1a5a180c7750601 0x1be434946978e52) (w 0x1abe3b6872a8d27 0x19da359c76d0d65 0x1dbc35346778ede 0x19e63af86788d4f))) (q (q (w 0x2354c75f0d51 0x1d1c35540018e8e 0x1b3e39287168d57 0xf6233ec7250cf9) (w 0x1bac33f43d98e4a 0x7760ee800e8cff 0x3a0f5c1eb001d 0x74c00741e383c6)) (q (w 0x77e0ef800e83a7 0x3a0f0c1e1001d 0x203c00741e983d2 0x1be640d800e8dd7) (w 0x3a38bc7e9001d 0x20a400747259042 0x1ca63e8800e8e4f 0x3a395c82d001d)))) (q (q (q (w 0x1e4c0074747904a 0x1e00381f8801f 0x7e2005c00b03f1 0xf542bc400d801a) (w 0x161c2bd41f98afe 0x15ee11b88fe8af3 0x2c123afc66b1201 0x19b445a476d8ac6)) (q (w 0x1dd600189b88edf 0x1e1a3c2c1bf1571 0xf8c4db47878ac6 0x143428583d88f13) (w 0x1f461f484788f27 0x9dc0f685d30c25 0x203e11387e993f6 0x180432e83b30c85))) (q (q (w 0x23244e989790ec2 0xef240dc66515ae 0x106c4a048218722 0x20964fe88c68837) (w 0x16ce2d885b31281 0x252a3e9c7d30cbd 0x1bb2414c00501ca 0x239c301482d9192)) (q (w 0x23fe21d8afa916b 0x1834309827713f5 0xe861d0868084ef 0x24061f883eb0df5) (w 0x5dc0dc804b0325 0x26e61d583ca936f 0x3f24fec82d0781 0x64c0cb80d90622))))))) (q (q (q (q (q (q (w 0x157c55a4ab9836e 0x2cce3a5865c960b 0x2cd61e088c10c8d 0x236a59bc24b1281) (w 0x179445a48db85ce 0x2ce6119832c916b 0x6ba59dc40b0a0d 0xf2a59ec8ef0d12)) (q (w 0x2d061518b3f8716 0xfce03983f308d9 0x2bc25a1c3350791 0x20ec4bf4b458546) (w 0x2d1e080850492ff 0x2b8e31485e515c5 0x187a5a4c02303b9 0x2b8c4204b4b8c4e))) (q (q (w 0x2d3604681ba95c7 0x15dc46389d91579 0x12dc57b49d98c52 0xf3415180b4969f) (w 0x2ac25a8c335029e 0x4dc0dd4b53838a 0x2d5e4bf856c96ab 0x2d6603681010375)) (q (w 0x17b62f685eb1281 0x18f41e682a30c09 0x9cc1714b5b866a 0x191a5aec3cd0792) (w 0x19043a4876116b6 0x15e446e4b5b8ec2 0x2d861c583c896bf 0x13ca5b1c00d05ed)))) (q (q (q (w 0x2aa5acc46d16b2 0xc9c0db81bb0302 0x179c2f4894096cb 0xe2c41e865d0b62) (w 0x20c42d483c91622 0xd441a683530c82 0x23343b08771066a 0x200c41988391192)) (q (w 0x20125b3c8430c52 0x2cf2402c18102fe 0x20143f5810b038a 0x11c4204854902c6) (w 0x126c3ca8ae311ba 0x20fc2bc8b67093a 0x25fc25f856f0906 0x20dc26385091086))) (q (q (w 0x2d5c29487b50a2e 0x19723cac83b07ce 0xe4c4ad4b6792f2 0x20142a44b6986a2) (w 0x2b8c46e84710812 0x2a9c24d883f0af2 0x145c26384831252 0xf9c2b6856f0a12)) (q (w 0x1e54421897f1076 0x201647385fe8f2b 0x140a4bfc10b0d49 0x189c3274ae3895e) (w 0x1df25b5c65f066a 0x149c5ab4b6d8726 0x2d5e41d83e70f2a 0x19425b7c5270ad9))))) (q (q (q (q (w 0x3ac4144b7186ca 0x65c06d80fc9053 0x8ec1714b738332 0xd8c1e483cd04e6) (w 0x942834b7592d6 0x16a40fd85a096ef 0x2dee094850296f3 0x17ba5bec5e50cb5)) (q (w 0xb7c1e545ef8e8a 0x2dfe0fc86208e8b 0x18325c0c5790b3d 0x110a5c1c4250842) (w 0xea40054b8588a2 0x2e2616f83cc970f 0x176a59dc13d1675 0x1cf25c5c44b088e))) (q (q (w 0x18a45be4b8d8d02 0x169c21285a096fb 0x2e462058504971f 0xf025c9c40307cd) (w 0x39c1974b958dda 0x2e6651b856e972f 0x2e7641d8b9b87c2 0x1f4e2a585570fa5)) (q (w 0x15ac5cfc42d04ed 0x1e565ce8795094a 0x20c458e8a5d0795 0x179432e838b0726) (w 0x210c31487951082 0x19944e98ad712f2 0x2b5c4bc87d3107e 0x1d7a3cac8430c52)))) (q (q (q (w 0xeea3e9c2bb069e 0x18c42f6834f0576 0x18c6330865f0c66 0xf240af818f02c1) (w 0x12142f585fe831f 0x2e6428b856c8bd7 0xf6c2e082768c67 0x2b8e0808ae294bb)) (q (w 0x6d25cec4af0c45 0x15641f34ba180fa 0x1ae412a4ba38ab6 0x4e45c846b98d52) (w 0x2e9e2128a96974b 0xf1a5d4c373031d 0xac1104bab86ca 0xbda5d6c5a10b3e))) (q (q (w 0x2ebe19983310606 0x13d25d8c137043e 0xf9a089c4b30226 0x14641f34bb38b92) (w 0x17142cf45198a42 0x2e4609e8b90976b 0x2ede2cf84231621 0x2a5a5dcc3730799)) (q (w 0x16fc58a8bbb89aa 0x133c22a88b0977b 0xf742e48a969163 0x2f062e28a96977f) (w 0x6ca5e1c3730791 0xef25e2c0b502a2 0xe4c1df4bc78726 0x2f2e39d86fe9793)))))) (q (q (q (q (q (w 0x2f361ee8429152d 0x15b42aa8b570ae2 0x187a5e7c83b0f2a 0x167a5e8c7830eb2) (w 0x179441e85ff0b52 0x2d6442083e907de 0x14242b78483146e 0x23243a485271076)) (q (w 0x20fc477871f0e22 0x20f63ca851d106e 0x261c33981711741 0xfc41f584b10966) (w 0x1fac0858b1f09e2 0x200c4198839107a 0x1ed42aa84450a12 0x1c7c34485790a62))) (q (q (w 0x20dc41d8a1d11de 0x1e563ca8bcf0a3a 0x19423f5c3130c6d 0x2d5a401c5c706ce) (w 0x18da419c3dd07c2 0x184241cc5d103de 0x4240d7483d8906 0x1f4621987d0907f)) (q (w 0xf2258fc4050b3d 0x108c57d4b598fd6 0x18d43274ba188f2 0xb0c35386ca8c6b) (w 0x101c46f85048d97 0x2f3e313865291bf 0x1a025e9c05508f9 0x6ca5eac2b50576)))) (q (q (q (w 0xd941e44bd78232 0x2f6e2278a8897b3 0x18325eec42508f1 0x124451a4bdf88a2) (w 0x125c2e48276946b 0x125c53c4be187ce 0x2f9602d81b897c7 0xf2a3f4c4510fd1)) (q (w 0x2f7c13b4be784f6 0x1fa63f4822697bf 0x10ec2ca85a904ed 0x2fa623f847d07d2) (w 0x141c5f5c4770a91 0x2fbe05c803897db 0x2c4a5f8c2530bc1 0x10242d24bf3843e))) (q (q (w 0x3945944bf5843e 0x2b425fbc4050a0a 0x23725fcc0e901c2 0x2ed25fdc59f085a) (w 0x8cc1104bb587fa 0x256e314895a8443 0x108c5fec53b08f1 0x6b42aa8b5717ff)) (q (w 0x20ec3ca88351066 0x20d441981ad0ade 0x2ff2600c83b0f2a 0x20ec5df4bfd87fa) (w 0x6b460085709807 0x20ec3ca88351066 0x20d61fd84fe8f2b 0xf9a600c2e70659))))) (q (q (q (q (w 0x1a2c1c34c0589aa 0xf9c22d860c980f 0x302e17789989813 0x287429385551731) (w 0x19a433388411086 0x2872606c7951076 0x123c50e4c0f951e 0x19a460188409823)) (q (w 0xf9c3ca86671086 0x20ec2b585530aaa 0x2a4451b4c03981a 0x300c41d86691082) (w 0x1faa3cac795181a 0x193c1e487eb89aa 0x2a4604386869083 0x1934601c4d10c6d))) (q (q (w 0x304e189864c981b 0x6ea60ac3a71281 0x114c0354c17824e 0x9c07281dc88a7) (w 0x306e20385049833 0x215a60ec51f0a09 0xe743304c1f86a2 0x308e122829c9843)) (q (w 0x30962da85b70bd9 0x215a3a7c74f14e5 0x5c433f4c278c52 0xe7c1de4c2982de) (w 0xbfc32f4c2b8696 0x19ea616c39f077a 0x2f22617c2a50552 0xef2486c393121a)))) (q (q (q (w 0x792618c38d0692 0x2022152c2a50552 0xaa6427800d0016 0x882619c6290c3d) (w 0xaa2110c023052e 0x58c1c342a9800e 0x23e047829e986b 0x120261bc2d50539)) (q (w 0x8941504c39813a 0x133c5434c3b948e 0xa7c51282a0950f 0x26d608589b4987b) (w 0x11fa61fc2130b41 0x213c1544c41814a 0x310e24e856e8553 0xf22622c36f0799))) (q (q (w 0x31261d48c4786d6 0x2b02625c2d71371 0x2c145604c4d8aaa 0x31461d483c8989f) (w 0x314e1d583a90551 0x2cd615785ab1669 0x233e32388cf0b31 0x31560cb80db0331)) (q (w 0x3241218431159d 0x316611b822498af 0x1aa62dc2130535 0x31760c9819504f2) (w 0xf9a3b2c3350ec9 0x7ec1504c5f87fa 0x318e2bc85a698c3 0xe744ee8a3b14c5))))))))) (q (q (q (q (q (q (q (q (w 0x31960fd828e9477 0x18825ddcbbb0c95 0x20e44934c6785de 0x27c42ff4839952e) (w 0x1cce399861e93e3 0x1c1a632c6c718c9 0x30642824c698d52 0x283430f4c6b89fe)) (q (w 0xa042ee4a0d918e 0x1cdc3a886010b2e 0xa32636c66313a6 0x93c4754c6f8d8e) (w 0x31b43bc48eb94e6 0x31c6099899c8ef3 0xf02502c1331409 0x38c0f0495f92be))) (q (q (w 0x31d60138c3c98e7 0x30ec11281ed04b9 0x151c2394c77987a 0x31da63ccc3d0056) (w 0x30f263bcc3b00b2 0x11fa63dc2a100b2 0x17a432e49139226 0x31fe25d8a7698fb)) (q (w 0x2f22640c2631411 0x30f23a7c2bf0e9e 0x86c1984c838432 0x77c0ee82a0990b) (w 0x321a502ca05190f 0x257a63cc17f18f2 0xbbc18e495f867e 0x322e51383869913)))) (q (q (q (w 0xefa646c1390375 0x230a647c391039e 0x2845aa48c383a2 0x32462ba85e096ab) (w 0x289e1468a270705 0x1692649c133036d 0x4cc3d94c95885a 0x10142d34c978f7e)) (q (w 0x151c57789249933 0x6e40dd818102fe 0x8d417b832e95df 0x326e5d7822303de) (w 0x7fe10381ff1411 0x20e2103c5770c3d 0x2ccc3004c9d87f6 0x194432785a90c4e))) (q (q (w 0x32864e7889c993f 0x22e432885a90b2d 0x271615889c49947 0x2242652c6c70515) (w 0x329e2c38589163e 0x10143b3891315a1 0x1af635e828a9227 0x1412654c4330bc1)) (q (w 0x1a12655c42d084a 0x9453a4685840a 0x2eba53ac5070a06 0x32be64d8cad8046) (w 0x32c601180250b4d 0x32c2659c6290c85 0xab45e44cb58af2 0x5fc07281bc996f))))) (q (q (q (q (w 0x4dc09889249973 0x32f626484bc9977 0x222265fc4830c05 0x240a14cc1849e) (w 0x32ec0de4cc38006 0xe0c0fd8c00998b 0x3006363868b0516 0xcc4196813718e5)) (q (w 0xffe1ff8a4e998f 0x125c13b842508fd 0x293e2df85a0892f 0x332617483970705) (w 0x15ba665c1ad0ae1 0xff464a4ccd97b6 0x10262048c62992b 0x15b4667cc110add))) (q (q (w 0x334e212841299a3 0x104a66ac30505ed 0x5dc0dc44138846 0x1840318a0899af) (w 0x18e2bb862080c3 0x336603c80830f1d 0x33643f980750f39 0x336e4d5879499b3)) (q (w 0x11b266ec51d129d 0x122c3024cdf87de 0x338e04186a499c3 0x1f62672c11909e1) (w 0x1f8a673c7f302d2 0x1ab2674c7ff02d2 0x33ae1c98a5194a2 0x33b642c80830fdd)))) (q (q (q (w 0x33be16582c5000d 0x494678c09f0375 0x33d60bf898a99e7 0x1c0ef81dd0535) (w 0x14c5a44cf78016 0x33da5a4c29d0536 0x2c38b4cf7801a 0x1fe400687f9000e)) (q (w 0x2c006893a99f3 0x24ea67dc85f000e 0x115c4fd4cfd813e 0x140267fc60f0c26) (w 0x27c0f54d018976 0x26467e4d038132 0x34165c7840e99fb 0x341e19980e714d9))) (q (q (w 0x342643083ef10b5 0xa6a685c17f1275 0x318a686c239046a 0x27c0de4d059a0a) (w 0x29d659d8a749a1f 0x264259dc219175d 0x34460c0813b02fe 0xbda689c98d1321)) (q (w 0x12ec5684d1581d6 0x346668881b69a2f 0x145d84d1b8276 0x34762bc85a09763) (w 0x27c68fc2350449 0x324a690c29d0536 0x11640cc4c9382ea 0x3a691c55f0ade)))))) (q (q (q (q (q (w 0x349604f80930132 0xcca687c1391a1d 0x2344c84d278432 0x2142694c13b010e) (w 0x11740354d2b8aee 0x15c20c8c191032a 0x16245884d2d8a12 0x11642b74d2f87be)) (q (w 0x34ce14a83ca9a63 0x1ff269ac3710799 0x14242b64d378bca 0x191469dc54b1a73) (w 0x32c410e829e9a7b 0x128c25383e69a7f 0x84013829e9a83 0x193c2168b189a87))) (q (q (w 0x2c643284d458c9a 0x351431b84d107ba 0xbf4224841a9633 0x196c2ff8267045e) (w 0x99e33486010cba 0x97220dc4830ae1 0x34346a3c29f00aa 0x343611c823503da)) (q (w 0x29726a4c5ab0c01 0x15aa52ec3dd146e 0x292c2ee4d4b946e 0x31ca6a6c24f15ae) (w 0xcb4198809d0146 0x1ccc2ca4d4f853e 0x19a42f288048e67 0x90421685d4900b)))) (q (q (q (w 0x93c2ee4d518c92 0x24be497828e9aa7 0x250258ec54b1639 0x11f26aac0330062) (w 0xcb26abc49d012e 0x23543324d5986ca 0x24c25648d58aee 0x10a42ea4d5b814a)) (q (w 0x1ecc288872a9abb 0x358629b84fe9abf 0x27c09b82190059 0x358e1b083cc805b) (w 0x4c46834d658596 0x15b42148c049a0f 0x12b2602c57114d2 0x7726b3c3dd07c2))) (q (q (w 0x23f26b4c17f0302 0xc241964d6b8302 0x35be07485029adb 0x35c62aa843f0a91) (w 0x2bda6b9c4410a91 0x7726bac4ff084a 0x15414d4d778016 0xcb407182f69af3)) (q (w 0x10ac01c4d7b8662 0xeac1d48cf89afb 0x35e66bc829e9aff 0x36061ed8ac11259) (w 0x360e24d84ab19b1 0x33fa24bc3db092d 0x6fc41f4d858b96 0x13fc2128650907f))))) (q (q (q (q (w 0xb7416c82a89b0f 0x362e0b487d49b13 0x363616b82db0551 0x363e2b785170359) (w 0xb8a6c8c5430ae1 0x212a6c9ca371a82 0x36564278561153e 0x365e08f81251011)) (q (w 0x17d2028c05108a5 0x4ec65d44538b16 0x32ee0938d968beb 0x29ca5e4c66b1791) (w 0x199c4f44a738cd2 0x298e3348a629b2f 0x2d32672c56319c9 0x4f46934d99824a))) (q (q (w 0x2cb62b28b2c9a4f 0x44a5dfc3df177d 0x199c61541138ac6 0x2f5e2b18bd69857) (w 0x361a662c8fd1989 0xf843c445218a42 0x28ee3348a3a8f13 0x30123a7c6710e9d)) (q (w 0x273c6a24c058b12 0x29d60108a749a8b 0x2c026c2c1ed1b09 0xc4aa4b018cda) (w 0x2ade3338ab692ab 0x2c3a564c1f51591 0xf6c47f4b0f8cd2 0x24ce335893291ff)))) (q (q (q (w 0x30922f6c5830bd9 0x19ac6164c258b02 0x7fe0ea81fe985b 0x26d22d9c5810b65) (w 0x52c5a849b58ac6 0x2d463368b5a8297 0x327a40dc6671035 0x19bc5624b5b8cd2)) (q (w 0x5040028144958b 0x51633485ea8283 0x24322f5c66d16f9 0x19ac65b490d8cd6) (w 0x2db63358b6c96fb 0x2cd264fc66b19d5 0x19a44754b358ce2 0x19e4347808491d7))) (q (q (w 0x19e60108b76810b 0x60e00180050305 0xa72347c3a31265 0x5d40c84b7784de) (w 0x64600483a901ea 0x32de0a18cc318e9 0x165a675c21d1879 0x167462c4d878aee)) (q (w 0x6c1054d9b8056 0x35e4138825c9b3b 0x334c23c4d9f8536 0x368e50e8b2e9b43) (w 0x15c26d2c3db13f5 0x4c45594da7943a 0x103c2bc8b8e9b53 0x36b610d8dab98c6))))))) (q (q (q (q (q (q (w 0x35ec17b80050445 0x183a6d8c3051b5f 0xf326d9c5890b16 0x9bc1e54db586ca) (w 0x272a6dcc29b1b6f 0xcaa6ddc21b0422 0x36f6002802119aa 0x174a6a3cd470535)) (q (w 0x5d45364da59b4a 0x370610d8d449b7f 0xcc419680e319a9 0x370e0f78d7a81c7) (w 0x2d226e2cdc10661 0x2e3c2ea4dc780b2 0x37262bc85d58b42 0x1b7e35386df06a9))) (q (q (w 0x29b26e5cda90019 0x335a5cbc131172e 0x12b42b54dcd8132 0x373e1ee83e10992) (w 0x365a63fc13518fd 0x49c0db4dd18a96 0x375610b8d7a9ba7 0x2dfa6ebc1fb1b0d)) (q (w 0x2d25bfc67b0d5e 0x2e342dd407380e6 0x2e361198d7a8b77 0x25526ecc2e303de) (w 0x16fc3264955809a 0x377605083fe9bb7 0x377e663821903b9 0x37860988137190d)))) (q (q (q (w 0x6ea6f1c2f70655 0x27438b4de58126 0xbcc1964de78146 0x37ae1ce8d969bd3) (w 0x37226f6c0211879 0x343924dc98436 0xb2c1628cef0016 0x2c006872a99df)) (q (w 0xd946f7c89d000e 0x37c611c82c506b6 0xb926f9c137175d 0x4c40de4b0d961a) (w 0x37de04c86869beb 0x37e604c81810379 0x1684682860b1525 0x103401e802c9527))) (q (q (w 0x35e401080a8805b 0xe2c4ca403d853e 0x10c6218803a881b 0x2dc24cac53b14ad) (w 0x4bc1974b71981a 0x37ee2508614981b 0x33826fec55f0a85 0x18a444e4dff8b56)) (q (w 0x34314872a9c03 0x380e70080070016 0x1c005800d03c5 0x340ee4e058b0e) (w 0x2c1a704c00b1c0f 0x10a45ee4e0b8aee 0x16ac3214bdd8ba2 0x59c0b2867e9c1b))))) (q (q (q (q (w 0x1c04317868082cb 0x1d2e3a58a7282cf 0x274c5394e0f94c6 0x384e2458a729c23) (w 0x385601180210661 0x385e21484270ca1 0x149c51b85f10c21 0x4bc3d74e19943a)) (q (w 0x3876158878e9c37 0xcba6d2cda519fd 0x86c1964e1f826a 0x388e2888b009c43) (w 0x389633387811b2d 0x389e4e485ab0b2d 0x1fca714c2cb18b5 0x8ec0c74e2b87de))) (q (q (w 0x1902716c3cd0ada 0x199c2f68c250a1a 0x16ac3bc865c9c5f 0x1de62f286690c52) (w 0x2a4a718c3710c99 0x26cc14f8c3d00ba 0x2ec410d8d05014a 0x15c3d94a938af2)) (q (w 0x39423c847f11be 0x381246fc50509fe 0x38c63268e3106da 0x1edc3a9820512d9) (w 0x179453682b10c02 0x1f243d9878b0b56 0x1b405080950f6a 0x3104563853d0882)))) (q (q (q (w 0x1f0c3e28ba108fe 0x1f1c2b187af0cce 0x25b63df85610f7a 0xf9a719c7c31285) (w 0x2ff62a9855517fa 0x1f2a71ac7c31c66 0x2874211842d12da 0x154c1f38e350ae2)) (q (w 0x11e24b6c5550f86 0x237a71ac4ff0a6a 0xf9c4b683fb0a86 0x250c2aa87c30aa6) (w 0x150c27f48df8f86 0x108429b87bf0f86 0x1f0c2aa855307ce 0x15c446f87bd0ac2))) (q (q (w 0x1efc3e185550a86 0x237e46f87bd0ac2 0x25b626d8139192d 0x325e09881370f65) (w 0x1f0c005800d0f65 0x1d1a71bc7c3000e 0x2254006800b000e 0x3400381de9c73)) (q (w 0x2c00388129c77 0x212271ec879001a 0x2eb271fc87b040a 0x1b1c47a4e418b7e) (w 0x39166d98cf69c87 0x391e0fd82450535 0x392608c81090f7d 0x1aa725c24f10a5)))))) (q (q (q (q (q (w 0x6660cc8195009a 0xc011825d0539 0x1edc085884a9c9b 0x2c0074e4f9c92) (w 0x1c36498870c9ca3 0x2c00680070e49 0x10cc2ef4e539122 0x32943564e558bc6)) (q (w 0x390e72186ac994b 0x199272bc49f0c25 0x10c6404e598cd2 0x20fa72dc28f0516) (w 0x840db4e5d82d2 0x398615783be9cbf 0x398e19f81c70779 0x792176c2ed0645))) (q (q (w 0x39962c2822b05fe 0x1942733c93112ed 0x14c4602c64f180a 0x10ac05d80389cd3) (w 0x16342c4864a8177 0x298445588648b1b 0x39ae102889e94c3 0x39b614788f510a6)) (q (w 0x354a737c75f10c5 0x157c5604e718bca 0x39ce28f88850fb6 0x39d63e281c70ff5) (w 0xf2a4fec34113f9 0x35e46634e7785a2 0x39ee16b83ca9cf3 0x39f6334848b1169)))) (q (q (q (w 0x9da73fc0750361 0x28dc40683e7084a 0x1d43fa4425910a 0x3a0e46c86429d03) (w 0x1972742c5f5036d 0xe7c1d04e878c52 0xe863148b00873f 0x2c4a744c5e51d0d)) (q (w 0x541074b13843a 0x832745c28b051a 0xcec3404e8d8032 0x18f432e4e8f868a) (w 0x5d44c54e918c02 0x19ec3598e8a9d27 0x3a563148c669d17 0x32a2389c4c10e25))) (q (q (w 0x24c0dc4ca9848a 0x2c1c6ce85969d2f 0x24c4a74d9d8b56 0x22e43598d9c9d33) (w 0x37a46bd4d9d8cf6 0x3a6604b8e989bd3 0xa7274dc7510bb9 0x32c46824e9d813a)) (q (w 0x2d9e5b386ee9d3f 0x2922750c219053d 0x110460c4ea382ee 0x3a9e220847c9d4b) (w 0x5c43394ea98116 0x174425086109d57 0x19343278a1d0a5a 0x18a469e8d969d5b))))) (q (q (q (q (w 0x216c335888d12e6 0x3abe298864e9a7b 0x33fa2f7c6a90bdd 0x3962758c90f04e2) (w 0x1ab2759c5e51d36 0x27b432e4c07980e 0xf7421249ed8bba 0xe12212c49b15f6)) (q (w 0x23240d3ca29034e 0xe4c335895911a6 0x12742b84eb585de 0x3502627cc4f1d6f) (w 0x15c475cc56d0aba 0x1e7a75dcb051582 0x7243a74ebd9d6e 0x1d3e241849d0f3e))) (q (q (w 0x70c3cf8ebb0fb5 0xef43df8ebf8392 0x221475a86ed1cc6 0x12d275ac3930cd6) (w 0x1894355862d0e2a 0x282c125816f0c42 0x19ac56b8c9f1646 0x154c5f046ab8726)) (q (w 0x221424d8a5711fe 0x222c3a785708e2b 0x1aac4a785310e2a 0xcf419b833f0f7e) (w 0x221c2bb8eb512e6 0x1fd442d88151106 0xef275ac84b05de 0x2c8c57286ed033a)))) (q (q (q (w 0x152c52b4ec19192 0x18a44ad89330a12 0x256446981a69267 0x14c475e41a785de) (w 0xef469e87bf0392 0x1bb43b087711cc6 0x19ac760894f034e 0xbbc3fa885b0726)) (q (w 0x3adc4a741a79096 0x19743cf87711192 0x189c2f28b5b057e 0x14c4328864f134a) (w 0x1efc4428ebe96b7 0x163c5ad4d3d838e 0xcfc3df88891d6a 0x212c0d3833512e6))) (q (q (w 0x69e42d83930cd6 0x3382059c0610165 0x3a4c3ed4b5b857e 0x24940e881cf0f7e) (w 0x24c04f80990f3e 0x3ad667987be9cc7 0x249275ec54b0ad5 0x3afe04f809919ea)) (q (w 0x404760c1fb0645 0x4040b181b69d87 0x234c51483851d8b 0x19ac1de86ed12b2) (w 0x1efa763c2ef0726 0x25cc764c33f1cd2 0x212c42d8ec7066a 0xcfc75a89249d8f)))))))) (q (q (q (q (q (q (q (w 0x24c41508a2900b2 0xe144cc86e503f6 0x6e4080816301c2 0xbbc7638e630376) (w 0x212c42d8393034e 0x26661d58816834f 0x6c41c3806d1845 0xeac1b788169847)) (q (w 0xa7a731c3cb079a 0x31247314eb580da 0x3b1e24788fe9cc7 0x308a765c1fb0535) (w 0x2662611c4990d16 0x3b361e589511a6a 0x398c1e68a4513e9 0xb1440b4ecf8796))) (q (q (w 0x3b467318c490596 0x298a4ccc3a91331 0x274c3b88a73163a 0x5a41c286e711a6) (w 0x65258ecc490fb6 0x26642ab83c9061a 0x3b4e0b181690fb6 0xd1c313864d1119)) (q (w 0x28a432e85a9066a 0x274c49887710c02 0xe1437386e511a6 0x2c743df8e4f1da6) (w 0x222c40b86690bca 0xa8c16982cb058a 0x266258ec84b05de 0x3b561e583cd1a1a)))) (q (q (q (w 0x27d418e826f1d95 0x3b5e1e583cd066a 0x5a41c286e51262 0x2c7476a8ed98fb6) (w 0x2c76444884b05de 0x253c186848f0331 0x155c59e83c90ade 0x222c40b86691da6)) (q (w 0xb4c16582d1058a 0xe743ed838b0fea 0x1f6c7688e4f1daa 0x1fd40d38b1d073a) (w 0xe1c49c81b4963b 0x1efc62487da9da3 0x1e7c40b81c50382 0x3b4e16582d1058a))) (q (q (w 0x398c1e5838b1db1 0x6845724e638fea 0x24dc44683850cce 0x28a43ed86d31d9a) (w 0x398c3df8e4f037e 0xf341c5833505de 0x1fd458e8ed30796 0x6e20d0c1a71096)) (q (w 0x398e0b18b1d9d7e 0x2c72769c9d31cb1 0x314258eccf312ae 0x340c50a4ed586da) (w 0x2bba0c8c8170322 0x2c7443a8aef814a 0x1f6c731839d1646 0x2382731c6691892))))) (q (q (q (q (w 0x15bc2b685491ace 0x383c0728ed98a96 0x21d40bf848b036e 0x222c44280a51a06) (w 0x29f465b4edb8f3e 0xe744448edb0376 0xbbc73181910fb6 0xb44162888b102e)) (q (w 0x212c15182d30596 0x64a0c8c1a1034e 0x6dc03580d90aae 0x27c492817514e2) (w 0xdc46bc829f0126 0xf344cc83ab046a 0x3afc767406b8796 0x39476c8a6281b3))) (q (q (w 0x222c0b181b71112 0x2644878385124a 0x348404980a5013e 0x29144ef893712f2) (w 0xebc369826f04f6 0x364177806b1dae 0xf2c1e689510716 0x69c42588850322)) (q (w 0x35042b8406b8342 0x64608b867281b3 0x2c6a0d0c48f1581 0x2b042b641a78a96) (w 0x56400f8a0e9637 0x7e185831102ba 0x15aa611cc230d59 0x1acc33d4cb7835a)))) (q (q (q (w 0x2e763138b9c9cc7 0x2e6275fcd410ae5 0x14a46a04b6f96de 0x2c8a767c56d0ade) (w 0x14f40dc4ed785de 0xe6433d453d88fa 0x3b663368e0c8733 0x33fc32884d11591)) (q (w 0x221c44589a51bb6 0x2b261578b6c89a3 0x1c5250cc5e31431 0x395c2df88ff143a) (w 0x376e445879f0956 0xa3c76dc06d1429 0x166c20c85bc9dbb 0x1af43af45bd8b2e))) (q (q (w 0x3b8622d83e69dbf 0x114a771c61113a2 0x10bc30a80c904fa 0x2e642b88a87085a) (w 0x3263cf84ab164a 0x222c76f82a3055a 0x93c44282051206 0x234c51049039112)) (q (w 0x93c1c9875f0dda 0x2c947708b989443 0x1e7c52e84ab0c22 0xa8c15782ad1116) (w 0x222448188871442 0x20dc425888512e6 0x28da481c06b10b6 0xcd476449738aa6)))))) (q (q (q (q (q (w 0x117462b86149d93 0x15bc50e853108b6 0x222c3cf84ab0ae2 0x221415182af055a) (w 0x116c7648a2088b7 0x212c42d89031112 0xa22481c06b106e 0x7f418e42899406)) (q (w 0x6941914a03868a 0x269472b4a218522 0x5bc7554c579116 0x7f4755c67b1caf) (w 0x3324510839b0406 0x1b6c3638adf0706 0x2c9a510c6ad0d16 0x178c52b860d0a12))) (q (q (w 0x1dc46cb865d0a96 0xe0c37288d3117e 0x27ac4454b278936 0x22224f5c5e30bca) (w 0x4440c84cc991d6 0x3b262aa8a1c8323 0x3b8675b8edf99a2 0x2222772c55719a1)) (q (w 0x234c3b8865d13d6 0xbbc51383830546 0xac46644ee78cce 0x126c24e888b0f3e) (w 0x1f6c2ab856f0906 0x15ba664cee7073a 0x127475b87bf189a 0x1d4471879f068e)))) (q (q (q (w 0x253c66481ab0352 0x21a433386291442 0x1fd440a88851106 0x393c51441ab85de) (w 0x814268833506e6 0x24c414682910546 0x212c37386e5128e 0x1f6c2ab8b6e989b)) (q (w 0x11f2664c88502d2 0x1e7c24b8eb7199a 0x20c03a8d8310ea 0x33241c48c4d00da) (w 0xbbc3fa88851116 0xac451344979096 0x1f6c3cf839d00ea 0x28844a78ee51dc2))) (q (q (w 0x6ac44684970cd2 0x2054442888310d2 0x330442582ef0fea 0x6ae481806b106e) (w 0x205c24bc36d0791 0x289e16e82d91332 0xb7416c8e311759 0x178c44589a5121e)) (q (w 0x197c3308a630c4e 0x93c5284c4d910e 0x289e5138ecc94a3 0x6ec1e681011291) (w 0xa44145806d0546 0x6e403682889293 0xa260b1837f06fa 0x404660c179036d))))) (q (q (q (q (w 0x332636089310642 0x1b4c0dc89371869 0x93c148894900da 0x157c0d68da69293) (w 0xac45394c358aba 0x1284251888b0f3e 0x15b42b78a1d0906 0x274c3b88c4d0a96)) (q (w 0x20dc44286e711a6 0x15c42af8a1c989b 0x4040db4e318ade 0x266c76283229d9b) (w 0x1afc36089371262 0x1abe35781f89dc3 0x28dc322852911c9 0x15b42b7888b0a12))) (q (q (w 0x365c32e854b0bca 0x1b9446988bf0ee2 0xbbc442824f0706 0x18a442588890cce) (w 0x332476e48e5911a 0x28dc4454cc9840a 0x15c4340855d0b6e 0x7e4284872f0ada)) (q (w 0x3a543228643049e 0x24dc50587610712 0x322414486d312b2 0xbbc40a88851106) (w 0xa8c66483970736 0x2d0c1ce87db0796 0xa2633386290716 0x238c03681630371)))) (q (q (q (w 0x7e44a3824f11ea 0x40418f89f30dae 0x7f4340872f1982 0x1f6c1518cc90512) (w 0xe6c1cb8b430796 0x18a4472838b073a 0xbbc40a8883111a 0xbbc77042899096)) (q (w 0xe244a488888713 0x20dc42582050713 0x1b4e03589030356 0x22241278c4d0705) (w 0xa24369884b05de 0x1ac41b89030356 0x19a44d28d1c8daf 0x221c1c481fb0dae))) (q (q (w 0x20dc144884b0da6 0xe2603589030356 0x120c4448edb11d5 0xa8c5138e311116) (w 0xe2c1ce83cb0fb6 0x240c0d582890712 0x1ae0358837110a 0x7940fc862b0c41)) (q (w 0x1ec33e41ab8e5a 0x91c145407b80fe 0xe26255856e8513 0x1fd20d5c67d0355) (w 0x133c77146d39c9e 0x1cb6284856a8daf 0x184a471c2d91115 0x1a8414648e58936))))))) (q (q (q (q (q (q (w 0xd7c1b388168d43 0x1b341f982c29207 0x17a40f286a90cfa 0x2eca4a4c661185a) (w 0x256630886130be2 0x27ce3268a190c29 0x31ca50cc24f0705 0x32141968d791a86)) (q (w 0x18bc3554a278436 0x3aca355c3810cba 0xc2458c4bb38aee 0x36ec14d4c2d9a8a) (w 0x2c2e1208b0a989b 0x12a62e084a90c25 0x1b1c47a806d0375 0x2b5c52585e08b83))) (q (q (w 0x8446bd4cc98aee 0xc14185832c9a3b 0x389469d8b009a87 0xf641f685949d2b) (w 0x130443a81e50b66 0x2e2c30f89eb0bd2 0x18a471285770cba 0x1cd461583bd069e)) (q (w 0x1bb43b88a4b1416 0x232456b87830546 0x21a4443888916da 0xe4c33588151106) (w 0x289a30fc88d10b6 0x2f241de82a3066a 0x20b476dc3930cd6 0x1ac42d866b0c3e)))) (q (q (q (w 0x165420b86408c3f 0x2e2c2f485b30e26 0x197426080d705d6 0x22fc10380631b2e) (w 0x22e44eb877f12f2 0x15dc37686ef0de2 0x10cc2a5899681af 0x27ac560842514ae)) (q (w 0x253a212c8851d8e 0x1efc2128875163a 0x2f241de82a306a2 0x21a4314857701ae) (w 0xe4c33588151106 0x221c30f888d10b6 0xad46ce44259112 0x30ac5e487d30ee2))) (q (q (w 0x18a42bb80d70cba 0x2224212888b0bca 0x20544418869110e 0x216c1c9866b062e) (w 0x109641b806b111a 0x2a4c2848a57129d 0x17942d4888b0c82 0x365c32e87210a96)) (q (w 0x22fc44486290af2 0x3b6c37786f112f2 0x1ac41b861f084a 0x223442d83930cd6) (w 0x18442f18e86884b 0xab4445879f0956 0x2db43b882a3055e 0x216c1c9866b1192))))) (q (q (q (q (w 0x15ba30fc425111a 0xa8c06446f18aae 0x1de45e48b7d1116 0x220c434857701ae) (w 0xe4c3358815110a 0x22c509879e8193 0x2494220847d00da 0xcbc3df821f0242)) (q (w 0xcd41a882e7065a 0x19ac24d8933164e 0x35e035885b0726 0x3a1235ec6bd1791) (w 0x1af4156879f1492 0x2ec44ab8d0503f6 0x15e406b8875129e 0x22240648887049e))) (q (q (w 0x2234212861f0c52 0x2f22064c06b10b6 0x222c15785e516ce 0x109431488890192) (w 0x216c1c9866b111a 0x35e2f2888a8193 0x14b4608845115f5 0x189c756864f143a)) (q (w 0x27ac6a7865d0422 0x19ac4164425910a 0x2caa416c85b0c3f 0x18444f98d9f0b52) (w 0x1dc1f6846c9267 0x12fc3cf8b8b0dfa 0x120c51b84ab1292 0x220c43485f71266)))) (q (q (q (w 0xa8c0648815110a 0xe4c1de822f066a 0x292c47787111792 0x221c3c1873515ae) (w 0x222403588371db6 0x3aca1f6c85b0cd6 0xfb444585e50d56 0x23243b8842510ea)) (q (w 0xcd411788870aee 0x2f241de8edb0546 0x5bc0b88169105a 0xe4c33588151106) (w 0x20dc44480c910b6 0xa8c61143ed80d6 0xfb446486ed1792 0x20dc42d83930cd6))) (q (q (w 0x241c06b865c87db 0x19443268a1d0c4e 0x1dc439a85970b52 0x15dc46481fb0f06) (w 0xa8c19a88871cf2 0x20b45e483bd1db6 0x221441b83ed0fea 0x32442d83930cd6)) (q (w 0x353206bc88900d6 0x134430885770bc6 0x1e7c19a888b0956 0x2df41de82a3055e) (w 0xe4c335861f1792 0x35c44480c910b6 0x298c3a78ebc81af 0x3b1c50e87151116)))))) (q (q (q (q (q (w 0xfb64448393110a 0xa8c2b58d51144d 0x298c3a786010a96 0x16a44d285bf0bca) (w 0x274c1f6858f0e42 0x19ac37786f312f2 0x15e4444885b0726 0x7ec651442580d6)) (q (w 0x353c2bb8a1d0ee2 0xcd44438ec707da 0x2f241de8edb0546 0x22140cd894f084a) (w 0x222442d83930cd6 0x109603580c901ae 0x25f466281371445 0x69c2b544d1814a))) (q (q (w 0x12f46b841a78c9e 0x221450e85270c3f 0x194430581a68d57 0x240c6e58ddf0d56) (w 0x69e44282c9059e 0x275c55e846314e5 0x118e37989d30dda 0x1c5670c8a8b12b1)) (q (w 0x1d3e492844314c9 0xb43a7809912dd 0x28dc25584a10aa6 0x240c70c8bbf0e2a) (w 0x3614268888506d2 0x165c293845e805b 0x39e449981fb146e 0x222c0d3802d805a)))) (q (q (q (w 0x2214268887508c6 0x1bbc4bc86ed1172 0x1ac44488870aee 0x17d459d8924834f) (w 0x117e035817f0302 0x22e422f88850059 0x15dc37789790dda 0xb60358889110e)) (q (w 0x1e7c1228e990539 0x222c2f282bf0bba 0x69c2bb82a3005a 0x216c1c9866b110e) (w 0x1bb44eb845f1112 0x2ec45778d04805b 0x69e03585790436 0x2c62231c6ab1bbd))) (q (q (w 0x118c6d48dcb1c32 0xcd473c8211180a 0xb45e483bd0546 0x10943fa845f034e) (w 0x216c1c9866b110a 0xb606b806b0192 0xa8c1578c570f3d 0x6a42c788f51426)) (q (w 0x234c4bc838707da 0xe4c37686ef118a 0x253c3fa8889049e 0xa8c1578dda834f) (w 0x253c0d38bc916fa 0x1e42b341a7910a 0x2924178879f0cfe 0x544698cc50706))))) (q (q (q (q (w 0x1bb40b1806d0082 0x2f244868a110d7a 0x93c0d3819b08b6 0x222406b802d106e) (w 0x21a433583930192 0xb642d806b102a 0x15b2064c07b0549 0x69e25180d7943a)) (q (w 0x28720d4c9d71ce1 0x69c2b743ed8946 0x10960e887be834f 0x116e2ae8a371c61) (w 0x117e1278c8b11e9 0x69c29884250f3d 0x2462212c56d110a 0x73c3df879f1a82))) (q (q (w 0x15543ed83e7039a 0x118e44285570aa6 0x1f6a268ce110de5 0x24843cf81cf02f2) (w 0x34f43fa88851d9e 0x26dc2fa8cc08acf 0x14cc0e684d30fb6 0x15b421285670f7e)) (q (w 0x34f43fa83171532 0xb442d806b08c6 0x7bc00f832a805b 0x39ec40b401f860a) (w 0xb41ad83611332 0xb6c4cc442580d6 0xb421283c9079a 0x16fc1698b02884b)))) (q (q (q (w 0xd043ea446386ca 0xf3c1e984f48acf 0xa1414f87948d57 0xa16151806d03f6) (w 0x1ba235ec075122d 0xcdc33d46e987de 0x9ec139890e8de7 0x1d3e03b86a48e2b)) (q (w 0x1a92416c9311d81 0xab435e483780ea 0x1a7e416869e8d7b 0x1692416c0750f19) (w 0x1fac32745c78b8e 0x232437689e08fd7 0x28b460f87b690eb 0x28b453387b89207))) (q (q (w 0x393c08787ae920f 0x20c0d9490d89b6 0x84414f49178216 0xabc3be4921859a) (w 0x25260058e3a9267 0x1b0a0b2c1650e01 0x8cc5d646c3840a 0x1eac1a0879692af)) (q (w 0xefc1de82ad12b3 0x265e02e8b8492df 0x1e624d2c1dd0659 0xcc24ebc85900f2) (w 0x5a459e49e198ca 0x8144978cde93d7 0x338c6738b3c925f 0x1ab408089e093e7)))))))))) (q (q (q (q (q (w 0x160432049e18d4a 0x16fc3284a118b0a 0x1c0068e509427 0x156407c819294cb) (w 0x3de07b81588ab3 0x299e0be817b1025 0x229a4d2c1e11349 0x1a5408e4a339466)) (q (w 0x19bc15789fc823b 0x30bc359820e8d2b 0x2a4e61286049517 0x24ca36ac6d50645) (w 0x48438b49338ce2 0x133c26b815a95df 0x2c9e1f7859a963b 0x21fa595c0430cf9))) (q (q (w 0x64a5b3c87d0bca 0x159c3f24b7d9162 0xaa41a08dee8acf 0x1c0068728970b) (w 0x343934c058016 0x250260fc00b000e 0x2506413889710e2 0x234e46987711b2d)) (q (w 0xeb61d682790325 0x1bea1acc97b06b1 0x9ec307497b8962 0x308e13689488c1f) (w 0x21f262bc2051b0d 0x93c4534c658106 0x328e70e87fe9917 0x2004662c16913b9)))) (q (q (q (w 0x93c4524d3d8fca 0x7bc0f982e29a9b 0x367647587fe85c7 0x376e43f82b10f39) (w 0xac4708c1690f19 0x8f45b84e1999d2 0x20de41b879e9c3b 0xb6c71dc35b1bdd)) (q (w 0x39461e583c905ae 0x228260fc899183d 0x1a4c5e24e7987de 0x1e8c5324bc58932) (w 0x1ef46738ab094cb 0x3a1e03a81b29d0b 0x3a6616b82df183d 0x1e2a743c10b1d0d))) (q (q (w 0x2ac60d88ab100ea 0x39fe3cf8e7f0fe9 0x3872756c2db1a69 0x24aa70ec36103de) (w 0x2adc6f7492b86c2 0x27a64f4888c9d7b 0xcb4197821f027d 0x32845b14ec19606)) (q (w 0x3b7616b83c49db7 0xcc4283802b14ed 0x6bc0418ce69dc3 0xebc1e44ee38366) (w 0x3b761d58edc9dcf 0x3ba616c860f078d 0x3b741e483a91aed 0x3b765fd85049aef))))) (q (q (q (q (w 0x2e1a775c36516b9 0x34f44534b878756 0x3bb621985489a7b 0xf22777c17d0a91) (w 0x93c6524ef19a86 0x10146538edc9de7 0x3bd6671887e9dbb 0x35745948ea51289)) (q (w 0x10146538b1f17f6 0x22a2752c5d50b1e 0x228c4538a331766 0x3b762c78edc9767) (w 0x20a45d7802b1935 0x3be62818ef78a0a 0x168a6eac1ef1ba9 0x16242cf45a39aa2))) (q (q (w 0x3bf655b88a89df7 0x375277fc629118d 0x10142824f0186c2 0x2c0038e069e07) (w 0x27de46489f69c0f 0x8cc1e34f058b56 0x168a783c32d1606 0x16ac43d45a389f6)) (q (w 0xb742e18cfe9e13 0xeac60f45c383da 0x13ec5564f0b9892 0xc4c5ec4f0d8052) (w 0xa8c0fd8ef29e1f 0x4845594f119c72 0x2a4e54986029567 0xc1a56ecadd1a79)))) (q (q (q (w 0x3034281815d099a 0xa8c1e24307825e 0xac44738ce09e27 0x273c58c8d7a9e2b) (w 0x3c5e1828b029633 0x2c0a78cc02b0445 0x17946a44daf9b5e 0x18a78dc7a70f52)) (q (w 0x3c7645280638c52 0x3c7e4508e89113d 0x2b624d3c3ab134d 0x1d44f04f218bca) (w 0x3a0e3148e829e47 0x3012485c90b0519 0x7b45174c058fba 0x26060bb8980945f))) (q (q (w 0x269212cca4304b1 0x87c6634a439c2a 0x21c5f24e15934a 0x3c9609b8b4c97cb) (w 0x34a6694813b0375 0x6ec0298b971485 0x183c1e54a43836e 0x2fe44c8460f85b2)) (w 0x5fcc0530156 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,57128534202868601499861136),(22,14362869846),(30,62266173752288553118916752),(40,111611974123661),(48,16616688715103144019930474951534026758),(49,1666398389762056242),(52,12885680192),(53,14362787926),(57,673463562802440916150167601159),(61,122406174417886809864421391),(66,1582191371073917348503010435743750),(71,792729752825897095),(89,203543699298603833271004418297796624095009789440016390),(93,941344690694856838),(100,16616688747293212372292601788047179791),(107,136904500281548),(108,125358822817937),(113,103916198355110),(123,6789217056979600720008),(137,1540278906014392339),(142,118477903405421912725274630),(160,963870386419859607),(162,1657386792259280973),(165,673497714993779046120530518030),(178,16617053857906804222867422093791944710),(179,2373289537025348956958684753494050),(193,86871888846983),(197,121508115734677),(199,8154433764214355206280),(200,117570471175457090184601610),(204,66498447197157976588845200),(208,1026940026079535257),(211,136904500281489),(212,1860048775692435503),(213,33798574702658314345988824416918848561543785824262),(214,125358554357967),(233,80273610948643),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(252,194620672491619),(255,2089335797133173826439968242941962),(259,1666395640982986834),(261,10846928735012546469894),(262,10847144907794660253702),(263,10847144912192706764806),(272,100067437764751),(273,1035923583082487942),(274,1035927981128999046),(275,74962293209726508034818248),(287,900821639964467334),(292,2170465435547780508135207559380998),(296,136350046003230),(298,10994736874783114616842),(300,95669055742111),(301,11678351531),(302,11544125578),(307,4237642502641024136902981601790237691821367330),(315,132506722107596),(322,51680335159311),(324,1360113478899441702),(338,122105197422654854925770786),(340,819754099772031030),(369,1080963428250927248),(374,1396146123604934675),(378,12215287987),(379,12081062034),(384,126034796609696959604080660),(387,7969961814929762910361),(427,614054529363309102598229131288),(428,2434136759790973803798492227059736),(452,16175038609),(460,117269494126181939113377821),(463,15089887047995372142626),(464,544997684231782488),(470,66498004479808205233537172),(492,14942313105852063088706),(502,1121521666105155729),(505,100949106390483070995275783),(507,12027664488512367419398),(508,12027736550504451858438),(511,1085481323139809415),(516,127007485902983),(518,1085473625417834557),(521,1035947225669755014),(525,1769553),(530,117658281451606),(536,1049431082355728518),(540,1486230763086635018),(542,8412670174545636294795),(553,15906611372),(557,1121528813669032093),(559,3947873474142919671822),(561,616566985941803192001534238888),(569,932356186829086879),(585,1026937277300465809),(587,136902151209141),(588,3547423),(596,1085494517279621265),(602,1522263958689046546),(616,1445717609974202416),(626,544987787553079351),(629,1360145914492403726),(652,1121521666105204940),(656,1121514518809747640),(670,995409880751005838),(673,125358889951436),(684,959353042628714636),(691,9150404801458388541468),(700,227),(701,136355079839911),(710,16711983320),(712,13872528070708178649113),(721,594281042661970997432192123031),(729,2454431560583041301546289728946210),(732,13282160193960348811304),(733,2434149150677748454006948261855266),(734,891425031574052344718489354278),(736,15975596522643776733231),(737,132506654875817),(739,1121523314097201318),(743,1117024664621465768),(744,1080992019110232232),(745,1117020816129196200),(746,9150666051479267508390),(757,1711434386438447196),(758,279807395206457740615961870370),(759,2271899778577775211286597128749090),(761,16108069036),(762,824246153117778006),(775,132506721984685),(783,7896161339378968445067),(792,4237577170420579582050390828394424811882250274),(793,132506453770455),(794,1121515068766748853),(795,16443408564),(818,28455207006),(825,14351864145614343323654),(826,8486466158039661658246),(827,14499438098204019736582),(828,118211594018951),(829,14315123789751604543522),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,119311173214354),(834,32342566131855913591889934),(835,10671472779),(836,3514655),(837,3547451),(838,121510532145302),(839,4280058992004220321821),(841,3547409),(842,36574175430877293685628960),(843,3514649),(845,2629919),(847,1292624905967648790),(848,1292559484488859662),(849,1121530462063755417),(850,4722789838828884639758),(851,14499591230488700059682),(852,14647165183078376472610),(853,1540282755446235158),(854,28992077918),(855,213862125977699),(856,229255959691314),(857,3186983),(860,2150183021712667094620374800023562),(862,2596381181642057855470275188146193),(865,38689426680315922522431502),(867,3547439),(869,2271877479334687806636249575604240),(871,3318099),(872,38688024574644483491364886),(873,7896026205551489368087),(874,16624574905800796888285198),(875,8892357585753643548848),(877,3547447),(879,2028399433919380983149711151349784),(880,15302631624),(881,126456722907200),(884,108202661326189092844003375),(885,80273610948675),(888,1704093),(889,960671696029278924051612762146),(890,2596381181641910286021285139103758),(891,3547457),(892,80273610948709),(893,2028448957264014187361744988487686),(894,30226576963107594317611036),(895,7302553858654636807934968194465862),(896,15052993570294320398402),(901,3023183),(902,2744631),(903,3481935),(904,3514703),(905,247616118555595916341525626898),(906,1121528813870096557),(907,711649014735487006),(909,3088727),(910,3449175),(911,3514711),(912,1044962122311065775),(914,1035908187906162790),(915,1080944184179867760),(916,702641815480746012),(917,1116972981198831736),(918,14765654105),(920,316946806196426614562297086022),(921,4280113056093288677446),(922,3449191),(923,3481959),(927,1661887643309064234),(928,7084297404314104045593),(929,13892837515),(930,132504104698001),(931,80273610948714),(933,1715933587616432176),(934,3088753),(935,38689094571355955815170065),(936,3481963),(938,136903694032953),(939,55617118538808251510825103),(940,3449203),(943,175926222979120),(946,14057252220474607173720),(947,1040449725315760270),(950,10551929453568162258970),(951,911181903773496907051444265040),(953,576524531226361916),(954,64685206127272410331078795),(956,299615645609533296217682313263),(958,4722789856972772868128),(959,3383667),(960,25569525854),(961,28186771550),(962,3210003707894929006617),(963,4722762847470307696671),(964,13893214406),(969,122408203798455938494070850),(970,11677712430),(985,684627416971264024),(1000,114363101438023),(1001,1441218408795873321),(1012,74962293182703809416749256),(1013,1121517817747185848),(1025,1121523315305275561),(1026,508965588745044048),(1028,819735405792378934),(1030,132505044336838),(1031,74962293182703809416757448),(1033,927821796849270862),(1035,963869287847886934),(1037,36574286196933771651694657),(1038,125903880405126),(1040,11806492703664302719005),(1042,14056963983500848717912),(1044,1035943925054292115),(1046,5756032695184325312527),(1047,6715398548333900587023),(1049,117109666349102),(1050,972895731106570441),(1051,4340792220601866263133282334138390),(1052,75264487744119319828267208),(1054,132506990280785),(1055,86441664338046867269173273),(1056,1121517817747218616),(1082,38689094508318756245340177),(1109,864786795631353905),(1110,196819561537603),(1111,196819561537571),(1112,125359158403281),(1113,113813011112078),(1114,4722875448457719054384),(1115,11142049619144025038865),(1116,3383655),(1117,136902151168153),(1118,423374102322216989),(1119,3449209),(1120,3088705),(1121,96718234961208694821560337),(1122,3383599),(1123,13872496542763753201752),(1124,27717009502),(1125,3088695),(1126,4722911482202540408888),(1127,316949223900487379383126261798),(1128,36574286196931022469922886),(1129,173181202300988),(1130,4722848424660931493926),(1131,1697913690944749606),(1132,25301090398),(1133,100615380738099),(1134,74962256293719262832951494),(1135,121506236194840),(1136,1026940026280878283),(1137,7896075755594160406614),(1138,132506722099376),(1139,24764219486),(1140,11142297321521979711530),(1141,4169446089802174029838),(1142,1661854653933240358),(1143,28723642462),(1144,1080949679992610877),(1145,87421443227783),(1146,1360145914559586318),(1147,91280319559469721832374286),(1148,911162559004888571988586995760),(1149,113812742217870),(1150,968374535870169230),(1151,1035945575999725773),(1152,16617114724944771795730637837180223498),(1153,1116992773347090489),(1154,208915330334773),(1155,1116998270905163831),(1156,118211527385238),(1157,232747236229669978938445873166),(1158,6715326495140123959319),(1159,1121528814205984944),(1160,132506990739663),(1161,8523422700980246069390),(1162,559606930624056423382736355374),(1163,708130115438087740064599891993),(1164,13960290457),(1165,16175005903),(1166,118208171557017),(1167,118208171548814),(1168,824254950418817166),(1169,113811198828698),(1170,963850593868234838),(1171,75264635363109006095352008),(1172,963865988372881454),(1173,132504104657065),(1174,16175005897),(1175,2089320948200596116642836349575182),(1176,3449143),(1177,4169387534761486311456),(1178,125359091278028),(1179,3416379),(1180,2580767),(1181,864771402066083904),(1182,103915929870492),(1183,106115221586076),(1184,594245071879327059109264850984),(1185,125359158337743),(1186,1040449725382910154),(1187,3481903),(1188,1026919682631098536),(1189,8486326530506415587462),(1190,1121515066820534441),(1191,117661569892447),(1192,12953493680),(1193,7822338331537795268742),(1194,515043509754858295831762706571),(1195,70126220951324129169359015),(1196,9150404794861318774800),(1197,4464508418343074988064),(1198,2629943),(1199,316932297130984129881297854486),(1200,2810167),(1201,1292563883072208918),(1202,2810143),(1203,232759326963731764560974307354),(1204,16644571265),(1205,869295344068010120),(1206,7932816107608877383704),(1207,6490985146439458115534816635379744),(1208,106115489980589),(1209,132506453778641),(1210,1040432131183337622),(1211,170427993604118),(1212,3416445),(1213,16617114722467984875198678134427828230),(1214,932341340804694166),(1215,38689094607384752834158606),(1216,113810125070475),(1217,69823878667341090608521391),(1218,932341891634380959),(1219,14315123807345938333762),(1220,96217939001483),(1221,87421510426771),(1222,118761685434515),(1223,2028404385074964498368057458114566),(1224,824241204979908742),(1225,788217356300238987),(1226,132505648357579),(1227,130305953980587),(1228,7896075762190894997590),(1229,172627352543258),(1230,10671538323),(1231,12282224787),(1232,3383631),(1233,1040449725382910094),(1234,828762946549137542),(1235,132504104575133),(1236,131951596937240),(1237,927837191353917486),(1238,62871780463815627174445190),(1239,125908443971679),(1240,8412670175095660544198),(1241,1040432130981970062),(1242,26599578080260235488075790),(1243,990879339733221515),(1244,106114684657821),(1245,1035913683047817277),(1246,1085481321395232934),(1247,13208413754460270542886),(1248,1117005967889727583),(1249,1117010365936238687),(1250,2454451367624186462040841685164049),(1251,968389382498336903),(1252,86868331618334),(1253,74962293209726508034556072),(1254,1035914786183626779),(1255,16711983288),(1256,132505715417264),(1257,3481969),(1258,15680308985534809243696),(1259,7600923328665922953231),(1260,4464621031426389377098),(1261,299615645609533294567945273400),(1262,1414189110020775962),(1263,1116994424628682904),(1264,3732416491815380238939521087168526),(1265,792727552393306248),(1266,13392912720395093475376),(1267,1085469226834428073),(1268,114857103412291026710872124),(1269,4722789838828884697110),(1270,38689906358740824411832362),(1271,14497259731),(1272,13688060625574446301264),(1273,4178567614557488042317614990745622),(1274,103916265373852),(1275,4722911475605470642232),(1276,118761685950614),(1277,15906472108),(1278,38690090763108074094198816),(1279,176475643199514),(1280,28714386544806094010794009),(1281,11437526291494759424041),(1282,7932888169050602029190),(1283,9150454358654328406168),(1284,2028404384168011861222355525255174),(1285,3416435),(1286,36574286196931022469922898),(1287,977373487780929670),(1288,1693423836756484184),(1289,1121528813870317752),(1290,10671595662),(1291,936862532081139847),(1292,1414189110893363247),(1293,36574286115857430198239257),(1294,136904500256972),(1295,203417771982898),(1296,21269676406271695824545494682793426975),(1297,8486466158035635101830),(1298,11879669898),(1299,1040432681274704047),(1300,170428060852246),(1301,2454451368833296749100607679684633),(1302,1116976274834137143),(1303,8892199939423237120156),(1304,1085473625417785500),(1305,136351119769643),(1306,1085492868750647503),(1307,132506453704913),(1308,136904768684244),(1309,4169446096399176540186),(1310,7084261359569871495198),(1311,1360165705768886314),(1312,203416228479031),(1313,101167351980182),(1314,103915594293390),(1315,96218677321870),(1316,87421510361227),(1317,3416427),(1318,134704537428114),(1319,1121528813870399654),(1320,4722848419710847303727),(1321,125359158395087),(1322,15302590671),(1323,132505916866767),(1324,932332543839166510),(1325,8006823787225169404044),(1326,132506655162569),(1327,1080959577744744497),(1328,8855301942176215605295),(1329,1711429987989159996),(1330,810742502202146832),(1331,927827845304074318),(1332,1769677),(1333,105563585773629),(1334,100615985512595),(1335,1026940026482188491),(1336,136353804820632),(1337,1657386792460615728),(1338,7933045820878834753671),(1339,8486470663288824971398),(1340,968388282987135177),(1341,118211393167510),(1342,10671513742),(1343,8855301946026721869968),(1344,125908444364895),(1345,118211594215559),(1346,7896134285344537362527),(1347,125359158403272),(1348,1026942225639637192),(1349,138851822372180542020913183647253517320198),(1350,13688060629973029552184),(1351,1704141),(1352,10671497355),(1353,61147084254151042328268858461602054178),(1354,12953518253),(1355,1121523865866666196),(1356,1802441),(1357,14765629643),(1358,1679563),(1359,125359158403287),(1360,119311374639250),(1361,117661569466463),(1362,963883579619401744),(1363,963883581632667694),(1364,1080981572138434655),(1365,7896156823134823178374),(1366,977398780709625990),(1367,118211594494102),(1368,5801145523941118382703999138914330),(1369,828762948898070675),(1370,14765629585),(1371,66526762434616),(1372,66498742214450520209424524),(1373,136903627784342),(1374,1630365194696540234),(1375,1121528813870252208),(1376,125358889861273),(1377,132505110650929),(1378,7626978365443625745080110658355225),(1379,1085495068847743184),(1380,508958439301832736),(1381,10551960966121103007766),(1382,5756068777307792465944),(1383,62871522110316104501043340),(1384,1040449725517127830),(1385,114363102093451),(1386,1035925232752582790),(1387,27918336094),(1388,576524531226361948),(1389,1855553423006335036),(1390,74959230689866219717902383),(1391,576512432705716250),(1392,2596448045819939095722619451408464),(1393,118761684885527),(1394,4722789852024635015190),(1395,38690090763120168722120729),(1396,13577744960948678787176),(1397,118761685926023),(1398,114363102478471),(1399,55314186107630342338822174),(1400,12953452601),(1401,132505044336775),(1402,1950088878576943126),(1403,8486475169637500305608),(1404,118211594469465),(1405,8486466158589753508040),(1406,75264635363109006095343816),(1407,136903963369680),(1408,4464634545523806421080),(1409,8486331036855090659496),(1410,13758603409),(1411,13208413754460270772294),(1412,950360688727310483),(1413,1040455771153162409),(1414,5050914272351927793952714355212432),(1415,4280153591239116816464),(1416,8560329705974331457736),(1417,1040455772629491847),(1418,1121530463808970968),(1419,936862535235461255),(1420,9187559539074112348340),(1421,125359091187865),(1422,995412625906122888),(1423,1044962122311327951),(1424,11437373169657520209951),(1425,576512433376870426),(1426,1745104),(1427,13208332681419566997542),(1428,1040450275608510671),(1429,122406174399872410482499590),(1430,10551893412126692425745),(1431,1121530462130938039),(1432,14497259677),(1433,1661898639029403708),(1434,299615645461891771489036132384),(1435,17780452892580513814275791073520713762),(1436,828762948696940713),(1437,824254949143756935),(1438,4722789838828884672534),(1439,12953452605),(1440,12952510513),(1441,12953550905),(1442,12952477745),(1443,118761685827607),(1444,792729753094414482),(1445,203426093613138),(1446,87421241925767),(1447,8486475169637701632200),(1448,124526480408516941180502096),(1449,10551929440373620023313),(1450,113811735699591),(1451,918844286824349742),(1452,134704403062968),(1453,111225898279992691517825041),(1454,8855306451275415355536),(1455,9150666051479401988294),(1456,12953518141),(1457,1026919683100868776),(1458,510087215757025898990520107142),(1459,131955220652110),(1460,4464634531777360429081),(1461,114857140314786373384503353),(1462,51681408974880),(1463,136905372762332),(1464,9187523489936128270516),(1465,66498742345067553988214924),(1466,72542670444344602361274512),(1467,851277098341736590),(1468,127008760471591),(1469,972895731106177177),(1470,68916778546300497022845068),(1471,61479147827040502342054075154961858594),(1472,15571148998),(1473,132506990485703),(1474,74960116241692341310070841),(1475,8412584596254762442891),(1476,132504104665233),(1477,1630361895557636173),(1478,828762948831158441),(1479,127008761258150),(1480,1040450275608289415),(1481,8412683688093364576391),(1482,15200693613226860347424),(1483,101167351980179),(1484,132506453770452),(1485,132506453770445),(1486,203426094538802),(1487,1085486821168218313),(1488,8486479672687237652682),(1489,125359158263965),(1490,1040450275608092807),(1491,9187505488183881703623),(1492,9187473962985214648456),(1493,1121502422705299632),(1494,8560329705972183711912),(1495,100616455241874),(1496,127005875232903),(1497,9150666050926021640286),(1498,1121523315976560841),(1499,8560329705974532849870),(1500,136902151110809),(1501,1121523865866707160),(1502,9187564043226448634072),(1503,136905372664009),(1504,9187519005580102107337),(1505,136902151209113),(1506,71946372038738822158159953003133673486),(1507,1441222253865271328),(1508,175926222913568),(1509,8194979881215310306588647251050566),(1510,1121521666038046921),(1511,1121523865061097589),(1512,576524530555273298),(1513,936862535503929483),(1514,123616834470152191827386402),(1515,10551929453568162258958),(1516,136902151209143),(1517,1026942225639629000),(1518,8855486620551492485288),(1519,132506722107595),(1520,9187564041576107335884),(1521,1085485721589465289),(1522,111611101716619),(1523,130305081344173),(1524,108207753123015370616922210),(1525,8117513262166759915663),(1526,66498853124626031253307535),(1527,7379494858986439647366),(1528,1630361895557480459),(1529,1040455772629557383),(1530,1044962121035997319),(1531,1040450275608486035),(1532,4685768987975204993897372616614022),(1533,74962256293719262833090758),(1534,1040456873080914127),(1535,995414828620832969),(1536,130873009199294453656182826),(1537,16443449524),(1538,810742502202245148),(1539,576512433376804890),(1540,72846340947973834312122568),(1541,270246216762343446),(1542,968375087236792473),(1543,136904500256976),(1544,1121521666105155791),(1545,1121523863249158325),(1546,16617053857906804222989030829341294621),(1547,100615985504398),(1548,116009685147786),(1549,972895730904776839),(1550,118210788794518),(1551,1080962878159519856),(1552,1711438234393477149),(1553,1026919682966642856),(1554,299615645683329272013247643682),(1555,136351656615990),(1556,15089733908563597942790),(1557,1441218405574549536),(1558,75264487744119317680513191),(1559,117269494144196338226946082),(1560,11806492703664101392409),(1561,203417772114002),(1562,1121521666373574813),(1563,1085463728873414798),(1564,932356186829086859),(1565,8486322025257252274310),(1566,96218408665226),(1567,1044962122311000233),(1568,936862535235526815),(1569,14765645969),(1570,106114684625049),(1571,106115490029721),(1572,106115020071065),(1573,106114483200145),(1574,614091105974070521880817033386),(1575,1026934525031293073),(1576,106115221594269),(1577,7121294492848293650486),(1578,990895282651816076),(1579,13208350699117684908079),(1580,1049465169229701254),(1581,1040428282691272873),(1582,66498447057536491931697290),(1583,8523422699330979070151),(1584,96218677100583),(1585,15503769766),(1586,927799800508964879),(1587,203417436569655),(1588,12212194965348715659298),(1589,972895730300936330),(1590,8620303888645783627377463232553007),(1591,1950085030084952078),(1592,14429708435),(1593,98416425255046),(1594,788212957448323207),(1595,8486322025256245641350),(1596,7637740263872121651338),(1597,96218408771726),(1598,14020102020550418202669),(1599,8486470661088258187398),(1600,16616688737389691836617105506075492358),(1601,824254948606820487),(1602,1040432681274695830),(1603,788210208669253766),(1604,170428060852262),(1605,136347495292971),(1606,118208171458695),(1607,11806492703663765823505),(1608,1630427866859126826),(1609,118208171581587),(1610,1040450824827379878),(1611,6752224486891466080280),(1612,1040455773166624934),(1613,8486326528305781686406),(1614,5050914272049770234129337491775687),(1615,51681408991274),(1616,15369437304),(1617,8855148803289835233310),(1618,4722789847626051567654),(1619,125908511481958),(1620,1630414677014831202),(1621,128107534688406),(1622,824241204979949703),(1623,8486326528305781686415),(1624,127008760782983),(1625,1693423836756508728),(1626,15503319175),(1627,1026941675816779983),(1628,116009148244110),(1629,716156463526002742),(1630,121510397894802),(1631,13577744960948678787120),(1632,10671595670),(1633,963870386017198219),(1634,1414189110020792349),(1635,828762947891486858),(1636,4722848424660931526698),(1637,125358822817999),(1638,1026940026012393672),(1639,1121521666306547919),(1640,136904500281551),(1641,1049465171377447046),(1642,12685041810),(1643,87421711663243),(1644,927828394320977935),(1645,113261375897646),(1646,1121515618052587615),(1647,100949106390486919353589774),(1648,111225898279992691517685777),(1649,38689094571364202219560982),(1650,12617969311018801094687),(1651,927828395126538267),(1652,1080950782457413659),(1653,1040427730720604295),(1654,7600923336362504347663),(1655,69521647212432485109850214),(1656,96217938968711),(1657,96217938993287),(1658,10671562899),(1659,8412526042313250930856),(1660,810742502202261534),(1661,864790096045736000),(1662,7084337941660231131200),(1663,132506721845420),(1664,972895730300797075),(1665,815247750492995727),(1666,8523413693231168536710),(1667,100616455315603),(1668,8486466149785069477952),(1669,7084265881866633003072),(1670,12416573609),(1671,968370137823658119),(1672,968374535870177414),(1673,7969961814377792356486),(1674,14161445043),(1675,1040449725315334291),(1676,968374535870136454),(1677,118209782210694),(1678,828762948831142057),(1679,1035929631335964806),(1680,69520060742900351029821599),(1681,112712559599764),(1682,788217355763310608),(1683,968374537145409671),(1684,968374535870103697),(1685,1035927977034801206),(1686,1704025),(1687,1040457423172321486),(1688,14765629581),(1689,869298093920968847),(1690,136902151110825),(1691,86869002788894),(1692,1802329),(1693,761945),(1694,11585672257869074858031),(1695,1040455770549117063),(1696,125358554357905),(1697,103916131229862),(1698,9187577558973266985127),(1699,96768768704678),(1700,111225898316026438285582384),(1701,1085492869287575764),(1702,131948911910955),(1703,7637780809464317075622),(1704,131957033476281),(1705,1630362445917470767),(1706,16617053857904990317674203731435069449),(1707,113813010899089),(1708,1121502422369714342),(1709,72543260834744847966658703),(1710,1117024664621293736),(1711,74959009283906837427200087),(1712,121510532145350),(1713,106115154444457),(1714,106115154436265),(1715,1080981022584717456),(1716,91819892498566),(1717,968374535870070923),(1718,1103483076057931942),(1719,972895727415115923),(1720,115462479495307),(1721,990907380635222155),(1722,8597218685024632193230),(1723,4624867290104531573915252033724550),(1724,96768768655499),(1725,101167352152230),(1726,941344690761965702),(1727,7121294485151041167390),(1728,132506453614745),(1729,1085482419764977679),(1730,136905372336297),(1731,1612347497450889254),(1732,8892199938323725557814),(1733,819740897712529435),(1734,7121262966551994310710),(1735,1026941675883913423),(1736,125358755676364),(1737,68916594078870756385980584),(1738,8154438261760695328822),(1739,208915330203708),(1740,87421443252359),(1741,128106460790951),(1742,594258975374820855939447635982),(1743,130303940485286),(1744,70428415458710739180142726),(1745,9187577552374452461751),(1746,74962293214230104172232872),(1747,136904500183244),(1748,828762948898119827),(1749,1040449175492542598),(1750,8523359645636050149510),(1751,8486331036855224877224),(1752,69520208325863988520140968),(1753,16175112368),(1754,136902151168176),(1755,106114684657835),(1756,869291496851218598),(1757,614091105974070521880817033383),(1758,6973698022810101866631),(1759,100615985537171),(1760,75264635363083714307678375),(1761,101167352062118),(1762,75264635363083714307678358),(1763,792729752087707787),(1764,9150666051476381884584),(1765,68915560944106289157628051),(1766,96217939026059),(1767,8855410050012246818960),(1768,208922041327676),(1769,100615985512601),(1770,127005942538409),(1771,1612380483001057383),(1772,72542338402952925863575696),(1773,8855364976073895190575),(1774,1085481323139948679),(1775,6789226074074862731402),(1776,6752296548333794738314),(1777,6789226076824111595666),(1778,96217938968721),(1779,7637740263321761865758),(1780,101167352037523),(1781,208915330203677),(1782,788221204389511303),(1783,1116991675178483832),(1784,7121276479000144109688),(1785,824250001945411719),(1786,824246153319178382),(1787,11745353867),(1788,96217938968715),(1789,1085497268139303088),(1790,1026942225639727261),(1791,911162559004888579685101207569),(1792,16644874357),(1793,1116991675178483829),(1794,124806650757288),(1795,1026919682631073959),(1796,8412526040113757872262),(1797,13208413754460539248710),(1798,113643749955257346237980728),(1799,4169446096401391386672),(1800,702640708787593232),(1801,13577312603837296934929),(1802,8523224525001234464906),(1803,136903225057464),(1804,594258977182890006088891228187),(1805,7932924197298468274200),(1806,1121502422369706153),(1807,968375087236792467),(1808,1040432681274720431),(1809,36574286196931022201479193),(1810,66526762467388),(1811,108204690571634287585837086),(1812,1040437628540108969),(1813,7600770183740147687454),(1814,972883634733523097),(1815,511804786775567017320404041085301027045410),(1816,136904500183197),(1817,995410430506762264),(1818,8154433776310594166982),(1819,810742502202212376),(1820,98967590600810),(1821,74960522092586008640290936),(1822,927840490828922958),(1823,8486430115490425069607),(1824,75264524642109965081100456),(1825,4722848419710041972750),(1826,8892141388229699272872),(1827,96768767647783),(1828,963853886832238615),(1829,100059182391339),(1830,792729753228730503),(1831,963870386016215063),(1832,9150454358654395228280),(1833,1035926881885814886),(1834,1630433370859986986),(1835,14351864145615215878150),(1836,28455084126),(1837,3367548648892260790728930442054176270729756678),(1838,10551960978765486727193),(1839,87421510344839),(1840,96718788444595699669393440),(1841,10884029392041627942946),(1842,14905496164052754554914),(1843,231450888945686),(1844,16711614617),(1845,1035886192102858791),(1846,11142869348493644128270),(1847,1441257440988823600),(1848,1630365194696540207),(1849,995414824928854044),(1850,8486213926217247629345),(1851,106115489980561),(1852,8855473044873370263623),(1853,106115489964177),(1854,4169446097500835807249),(1855,5801299032739074844463298571927578),(1856,7895918079570966880271),(1857,576527279736995896),(1858,5801279225698889261445999438856223),(1859,708130115437943616630119669777),(1860,14020102023299600310332),(1861,411078048925814595148352666896638757109794),(1862,10847144907794660253719),(1863,123617129618052973334986786),(1864,7708226811946639649682388093968432),(1865,87421711753363),(1866,4464634545523806421052),(1867,96217939001489),(1868,7121253957702868148336),(1869,1914089222441812010),(1870,932341891634380939),(1871,8523413693231168536719),(1872,824255500577259655),(1873,87421711687819),(1874,614090803558139187881439461527),(1875,114363101986955),(1876,114363102011531),(1877,2028404384168011861222356397809670),(1878,136902151053457),(1879,136905573728409),(1880,9187564043776405405867),(1881,508965588342390826),(1882,96768768655375),(1883,14497210513),(1884,1026939476323311761),(1885,125354862911633),(1886,74960042418685045463777336),(1887,1026941675816779921),(1888,4340891272430838562644104739750034),(1889,1396207703839662130),(1890,10670530583),(1891,126458200187085),(1892,136904500289753),(1893,96768768688167),(1894,10671570967),(1895,125359090770065),(1896,28411970559400859276591118),(1897,24764096606),(1898,136902151151773),(1899,576512433376911386),(1900,13872496542763753201720),(1901,6789212565475876470904),(1902,74962256293718162583183510),(1903,136904500256975),(1904,69521167673662056447795350),(1905,5801279225698889000215227731795990),(1906,136904500175005),(1907,869295895233265820),(1908,1085495066498629805),(1909,75264487577461391785001104),(1910,120960373178443),(1911,990907380299702411),(1912,869295895434666150),(1913,4722848419710041972774),(1914,4868288374862345200125448921800726),(1915,69521204589670950715637910),(1916,8486475169635688104086),(1917,127008962789574),(1918,9150665986049466630200),(1919,1693419987928932440),(1920,127006546518185),(1921,1040450275608486038),(1922,38690090848697360352739384),(1923,69520355917831526730317998),(1924,8486430081957669707854),(1925,72542670471362901456396400),(1926,119310837670039),(1927,1121531010343166133),(1928,445711915456691504215961092143),(1929,106115490054193),(1930,38689795660254835544285201),(1931,69520208325863988654358696),(1932,1035937327380496551),(1933,911196409776455580584258174992),(1934,13651671544983607631922),(1935,114856808336443443342262332),(1936,4722888962556008579164),(1937,3732416491815380238939521087168529),(1938,100615985438855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2393250,get4 s2393250 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2393250 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c9e00282231a0d 0x30c063842b0075 0x1cac78287268077 0x2adc39540c38e4a) (w 0x6dc5fc81ba818f 0x32bc0dd4bf98276 0x3c9e09d8f271e53 0x3cae3d580791101)) (q (w 0x10c2796c09b0379 0x7405d42438486 0x10c60528de68177 0x25b2530c27f14c1) (w 0x49c64b496d8252 0x379e0ea8e64992f 0x3a62486c3171219 0xf7c52e4e6585b6))) (q (q (w 0x33be4488cee94bb 0x2d6a66fc56119bd 0x8c6de4b5b8ce2 0x38b61b78e2c9b7b) (w 0x3522231c5cb08c5 0x36cc4e54d498cda 0x2f361ef8bcc9397 0x373a2ddc5810b75)) (q (w 0x160c2f74dcf898e 0x7e185801e8bdf 0x245a389c3d30e25 0x158c4b349178ac2) (w 0x1af60e486bc92cf 0x263a70cce191945 0x1594671498f83b2 0x2dc61b28b7099c7)))) (q (q (q (w 0x30b23bcc5770ef1 0x7145e24c2d939e 0x2a4e3338a92978b 0x3602318c6710c61) (w 0x109c5e64d8187be 0x19be33789fc884f 0x1b5a45ac6691169 0x3bfc43d46d79b66)) (q (w 0x3c7445049fd90fe 0x16444454bcd9152 0x252274cc7c91152 0xb6c6b14eff84e2) (w 0xcbc68a8ee085b7 0x32bc1b08b969a2b 0x358e09d81bb1e4e 0x1972521c13b1485))) (q (q (w 0x25e42a68641184a 0x2b5c712834d117e 0x18a41ce8ab70f06 0x12c417585b29dc3) (w 0x2f4431085e70bd2 0x1d4431485771aa6 0x3c763c187590cca 0x1f243d48e870ffd)) (q (w 0x153c2a68c149d0f 0x17942f5834d0cba 0x1fc43fe87af0f9a 0x1d44bf4c158fce) (w 0x3cbe3c687ad12ff 0x17942f581870cb9 0x2ac40b48f2e830f 0x3a1c2da8c151e63))))) (q (q (q (q (w 0x18a446686410462 0x1d843b884991422 0x2c260ac8c90d5a 0x40c1a6835300c2) (w 0x2adc348814f020e 0x1d415888c9106e 0x1f6c3fa879f1116 0x1efc40a888310d2)) (q (w 0x25fc4464061982a 0x2c640087ab0f96 0x5a4558406180c2 0x1ebc3568499029f) (w 0x39fa1a9c5110f5a 0x1264083848d02ca 0xac43568837178a 0x222c289851500ea))) (q (q (w 0x21a43ed87f50f3e 0xd4c3df88151106 0x1fea030c0b100c2 0x1ff43f887e71e3a) (w 0x414086824882cb 0x33fc27982a3194a 0x167c77481fb07d2 0x15e43fe81650b42)) (q (w 0xcd450887830e3a 0x1d8432082310b52 0x23341a687f11192 0x18a424c8f310f5e) (w 0x1861a980610d5a 0x23bc34481691cfd 0x18603087db0fea 0x1e2a082ce2b0ff5)))) (q (q (q (w 0x53a0b2c7ab0a22 0x53e4778f2f0d12 0x1ff2124c10b1595 0xe7422f43539de6) (w 0x353415887a68a2b 0x239c6a44837849e 0x2e5c70a48838bca 0x25fe6ea8b5c91cf)) (q (w 0x28462b88b250a65 0x14cc26989b703cd 0x2222558c56d1532 0x220e443888b1106) (w 0xcac09b85571561 0x8cc1d78dbf05ee 0xf345ae827305c6 0xcae13f8b750792))) (q (q (w 0x2ac67128d3b156d 0x2f1615183cb0716 0x29ca46cc8d91d31 0x142428887c70836) (w 0x18a472c88cd13a6 0x23645d98bc51106 0xcd413f8b7504fe 0xc9c2ea432b8656)) (q (w 0x31a20dc361036e 0x106c0c080c79abe 0x25fc19a8bb116ea 0x604492488384fe) (w 0x2ec44cf841b1106 0xcac2bc827f12fe 0x6ec05c83cc8657 0x2e6093836312d6)))))) (q (q (q (q (q (w 0x31441d78ea311cd 0x3b8458087290e4a 0x357c0e986eb0c52 0x24943d9872b0e4e) (w 0xf341398a91133e 0xcac05c8f250792 0x205c28888cc8837 0x220e71b8e031bde)) (q (w 0x2a444cf80c71249 0x2e420d83351e4a 0x2e401c40c78656 0x36044b581bb003a) (w 0x6ea05cc92b024e 0x2aa195c1371b7a 0x126c29984d3136e 0x155c2b7856d1532))) (q (q (w 0x10b4563441b942a 0x7dc2b8856f1422 0x26de263854891b3 0x2dd60dc80570a91) (w 0x131c0f58c158302 0x25cc715c56d0a66 0xebc0fb88d9094a 0xcac13982df0836)) (q (w 0x2e413f83c9079a 0x10b4508441b933e 0x15b246cc5710c2a 0x154c2198e7f936e) (w 0x1cac51b846b0302 0x1c3c5588f2b1102 0x236424d84830cca 0x4dc5d88f289d0f)))) (q (q (q (w 0x3b842558e869dc3 0xf2c1c5827b11b2 0xd6c44181f505b2 0x2e44cf841b066a) (w 0x31e13f80c71256 0x1f2c40081c50161 0x7143d340b18f56 0x7143c6441b8f8e)) (q (w 0x3b862418a929d0f 0xe5c2b887bb0f62 0x2ac428485110a16 0xd844414ef3956e) (w 0x2b343d74f1d866a 0x1ffc0df87e2959b 0x38dc28888169e5f 0xd6c16b8f319d7a))) (q (q (w 0xb6c1e483cb066a 0x144c1cb8ee09e67 0x1efc40a88690ae2 0x2ac455b8ef30a12) (w 0xf2c19a82a31d32 0x23243b087490792 0xb8c5c64ee18162 0x9fc5c6c3cd16ba)) (q (w 0x3cd619a8ab09de7 0x2c4770838b1de6 0x1bac37e4ee1818e 0x2c00681850b6a) (w 0x3bce1d78c1f000e 0x1f9c3f88e2f0ffd 0x6fc37e47f18fea 0x3b8e08586ab1dc6))))) (q (q (q (q (w 0x3b8c3dd87b11849 0x3cde22585830b6a 0x20c23683eb1dc5 0x160c79b887f0f92) (w 0x2a4c4454ee38896 0x1fc4771881510d2 0x8c477982f90752 0x14cc32083e5097e)) (q (w 0x2a6462184830a12 0x160c225856f0ada 0x2ac4712865d0a96 0x1dc43b087490c52) (w 0x1c3c3c1871d1192 0xe2c47786890cca 0xf323f8c2730546 0x3ccc1c587f11e6a))) (q (q (w 0x1fc677082db018e 0x37ba40ac1bf1595 0x1f946258ab18752 0x394408588151dc7) (w 0x1fc444687cb1002 0x23bc3448ee105b6 0x9cc6ec47f1818e 0xd8c5c64dd9879a)) (q (w 0x39942f28e38971b 0x7dc7674e6584e6 0x365c32e854b1cca 0x39961c587710c52) (w 0x3504770cac10ae1 0x3bce76785530aaa 0x9fc5c682db1cc9 0xd8c1e683c91192)))) (q (q (q (w 0x3bcc5c64e658fe2 0x1fc413f8e65113a 0xd6c7988dee8fe3 0xf241e582d9066a) (w 0x72c0304b8d9256 0x1ebc3c78d7f0f9a 0x39963f8892b018e 0x3a1e56681bf1d0d)) (q (w 0x38e2030c0c700c2 0x155c2b78d8311ea 0x1841d48f318546 0x9cc49580c71cca) (w 0xb7c05887f105be 0x1fc45c68665128e 0x18473240b1818e 0x1eac0e2814e80c3))) (q (q (w 0x18444687cb1002 0x269c13d88d90956 0x2c44a883cd1e3a 0x1863f880c7171a) (w 0x2c62b685291731 0x5842948a871731 0xc4400f812b0072 0x36045c483af03ee)) (q (w 0xf2449583cd04e6 0x53e3f8806106c6 0x251c0a78c491e61 0xf241e682730cca) (w 0x1fc4495806106c6 0x346bb4061818e 0x1e1d78d7b000e 0x1b4063cd690371))))))) (q (q (q (q (q (q (w 0xa8c3328947051e 0x2c0c6a1821f03f6 0x9cc5ae8007060a 0xf3470e8bd9139e) (w 0x53e030827f06ca 0x11743c480ad0189 0x246d18d41156a 0x193412189cf1d82)) (q (w 0xd9432785271176 0x193410f859d029e 0xc141898d431606 0x273c13f8b5d000e) (w 0xf3470e8bd904e6 0x1932003c06106ca 0xd94182831308c6 0x2dc42df8dae815b))) (q (q (w 0xf3470e8007015a 0x9fc030836517b2 0x1862f28d48800f 0x2204062c48b19bd) (w 0x53e3d588a31e56 0x21a2121c48b11d5 0x296c567445d8d56 0x14443e344638ae2)) (q (w 0x1d3446346ab9112 0x15dc4f6474d9a92 0x222c44488870bca 0x15dc50647898c52) (w 0x21a610d85d48fe3 0x15dc2f2873f1a91 0x221a46cc7c50e7f 0x1cfe46c85110e7e)))) (q (q (q (w 0x3c7a46cc5110f91 0x42c4f548eb873a 0x22343e588010fca 0x28366f587ac93db) (w 0x1dc41d08e890d55 0x9243f146ab9192 0x1aac44587c90ffe 0x23bc3b886891e3e)) (q (w 0x1aae4f6838b1192 0x220a4f6cda51395 0xb14165833506b6 0x260c1ad83c89107) (w 0xb2c43485871c0a 0xd8c78e4a5b858a 0x15c42118c409713 0x338424189fd1422))) (q (q (w 0x1d843a485ab16a2 0x15342f485b2971b 0x365c32e86410a9e 0x21c43f188a50c52) (w 0x3c7c3b08b8d104e 0x37442b64b8d8ee2 0x72c3e64c418a12 0x2e343558acd038a)) (q (w 0x1dc478f8f1b1882 0xbe41c588c90e92 0xf2416882c5075e 0x1c3ca8a5b1106) (w 0x340c3434b8d8546 0x1aac4cf832b0e56 0x1f943e587ab0396 0xb1416883af171a))))) (q (q (q (q (w 0x1e5452d88830792 0x380c711432b800e 0x33bc71b8c1f1bde 0xf2419583a91332) (w 0x296c16282cb1106 0x2cf2195c0070f2a 0x1ffc67486ab8382 0xe861d087e30f52)) (q (w 0x220e2b88d7d02c1 0x1e943fd89cd0d55 0x220c28483a10fbe 0x7c080812b024e) (w 0xb4416583af0622 0xe861b183c9058a 0x3c2c6778e031d29 0xb1416583a10752))) (q (q (w 0xe2c003879514b6 0xe8619583630792 0x49c40081c113d5 0xea400f87e50202) (w 0xf241d08def0f56 0xb44162832b06c6 0x7e00387950596 0x1e044f485111419)) (q (w 0x2adc284856d0a96 0x356c522432b8716 0xe86538856f1532 0xe8440081bf0491) (w 0x1a244538a630a96 0x1f9446488ef0ee2 0xcac44688a90f96 0x1c3ca8b890756)))) (q (q (q (w 0xcd41e5838b12a2 0x7e00f83cd06c6 0x1e5416989511c89 0x9bc626432b9256) (w 0xb641e5879504f6 0x1c00f832b03ea 0x1f7c12487fa800f 0x2ac200fc8870f8a)) (q (w 0xf341e482cb058a 0x1aae1d589708743 0x33fc4f682371a8d 0x278403a87a68f03) (w 0x1e9479187fa92e3 0x120c6968b0093d3 0x27ae2d586050c52 0x27ac506cf2f0f91))) (q (q (w 0x2ac62ab856c93d7 0x1fec03a81870361 0x18ec44f87a50fbe 0x1dc43b08cb30b56) (w 0x18ee47786891192 0x1d45e88ae30d49 0x22843ff87a90aee 0x1eaa571c629114a)) (q (w 0x152c2b64b89838a 0x18460f4b8d9c4a 0xb2c1518cef1c72 0x1ffc71387fa80c3) (w 0x18616280609883 0x380c32185ab1ca5 0xfa45a34c4d983e 0x35ec1198dae968f)))))) (q (q (q (q (q (w 0x32cc0f78f169967 0x182677c3cd0792 0xb141658c1f1da6 0x23ae47587de80c3) (w 0x165c20c870507ed 0x23543a780711852 0x229445087a90aee 0x1a943c1873510e2)) (q (w 0x3a9c3a343f7967a 0x18142f28b670906 0x1c162d58d4919c2 0x1c144138a0d07ed) (w 0xa5c78d81011882 0x349c1978e1f03f6 0xc141d48d431e3e 0x1cd452183c90716))) (q (q (w 0x23243c187490ee2 0xb4415184db00c2 0x10e21fbc00719de 0x94c2d786a90e0e) (w 0x18042ed848d0496 0xbe475987490ea2 0x39642f288b51cfa 0x37bc3d585771192)) (q (w 0x226c45488a3114e 0xb4416283f71056 0xfde67782a30596 0x23ac5e687051e35) (w 0x2b5c3a487711416 0x1845598c491192 0x303417382d10546 0x4bc19882970432)))) (q (q (q (w 0x1c1e68cef07ee 0x37bc1828c46891b 0xb141fb8c0d091a 0x1c67783cd0596) (w 0x27ac31d8ae287ef 0x313455882d711d6 0x1d243b087710a12 0x1e5479388c9156e)) (q (w 0xd6c19a800700c2 0xfdc151836106c6 0x1846f88bb280c3 0x16ac741406187ee) (w 0x23aa246c3f7066a 0x142446487711562 0x179c2a78ad88c77 0xbac55885b30fc6))) (q (q (w 0x1f245e686430a26 0x209c4388629114a 0x313412f863b091a 0x2adc3b08a0b0a12) (w 0xd6c19a88c915ae 0x12361fb836106c6 0x19745c584c502cd 0x1f920b3c39d1842)) (q (w 0x16bc2d681671372 0x179444d88731056 0x23243b8825f0aee 0x165a289ce590ea2) (w 0x177412285131d96 0x17942bb87370ea2 0x229c5d98def1cb2 0x18424688a91146))))) (q (q (q (q (w 0x1861fb835b06c2 0x38921fbc24f1801 0x7bc68e448d8a96 0xeac16283c68a27) (w 0x99e2f682668b5f 0x32ca31dc5091561 0xe841e483cd0752 0x3b7411b8ea48743)) (q (w 0x1fca11bcb1f1932 0x1ff4651878f1cfa 0x1c1e66c86a50e0b 0x1e9c31481870f19) (w 0x2d40a887c6830f 0x61c2458e7d156e 0x1dc40d88e1919ce 0x232438284990d26))) (q (q (w 0x90a05accd90d5a 0x2d438341518562 0x367205ac579046e 0x328c3c787f30916) (w 0xe120c3ccd90ffa 0x1a4e1ce824382d2 0x1b1c1fb8c65051d 0x15e411b83530d5a)) (q (w 0xa8c07181fb0f2a 0x290c1e483cd0716 0x1ffa1a9c061000e 0x242425643f78e0a) (w 0x14240808a690ae2 0x34a2382cefd1dea 0x4ec0db8bf902fe 0x2d438247079762)))) (q (q (q (w 0x15e411b83f71d0e 0x9441ce8772816b 0x1ffc3fe87cd0bca 0x5a4041845e8ee7) (w 0x301471c8e3d073a 0x27e24dcc2a305ae 0x128e2518d410a86 0x128c19385a31719)) (q (w 0x27d413c81f508c6 0xd6c4dc83cb0716 0x8dc3ca836106c6 0x1c1c05a87730af2) (w 0xd4c1b1833500c2 0x27d205ac795000e 0xf341e5829b04de 0x18405a821b14b6))) (q (q (w 0xd4e31d8ebc816b 0x91c1c085b70355 0xa340d88643049a 0xcd4083810311ea) (w 0x1b1c24c87611416 0x232456b89e10d4a 0x26420d5c6290d5a 0x4ec6df81b702ee)) (q (w 0x6ac3e345a39762 0x390c411886f1126 0x6ac721841a8357 0x1c120d5cbc519b2) (w 0x106e3e487a9038a 0xfdc20d81ab0f29 0x168c2c78579046e 0xcd43ca8007016a)))))))) (q (q (q (q (q (q (q (w 0x6ae030897f06c6 0xf341d48f1101c5 0xd6c1a943f78792 0x18478083f7066a) (w 0x2d40d58c4b0f2a 0x6ae0c387fe816b 0xd4e1b082cb144d 0x2d4030841b9b92)) (q (w 0x404251856e816b 0x5a451d8ed10a96 0x1eac728838b1dc6 0x2004440808302a2) (w 0x1c1c4538a33046e 0x210c454889d0af2 0x147c18345a39e02 0x168c003430786c6))) (q (q (w 0x18420d80b500c2 0x24b42578af680c3 0x14242bb8bd11236 0x3af471c8e031ca6) (w 0x3bb205ac33506b6 0x2f442f08163095e 0x1a2c2bb824f13ba 0xd8e56b8a4b0d5a)) (q (w 0x18844e4857712e1 0x27a456b8a0b0c52 0xb9c18283c70546 0x1e545188b031b5e) (w 0xe7424683628837 0x18a43fd87cd0ffa 0x6cc6c1861286c7 0x168c0808ef88b47)))) (q (q (q (w 0x190c28485a906c6 0x23243b08629156e 0xd8e3ca88ef0d12 0x18ca2d1c35b18a1) (w 0x1f343fc839d091a 0x30146628e388e0b 0xcd41ad836305b2 0xd8e74387950836)) (q (w 0x12ac1c5848d0add 0xc1c49583630e8a 0x358c38286ad0d16 0xfda1b1c00700c2) (w 0x269c4958007016a 0x2d61b1879500c2 0x2b744d38e3b0741 0x2d4421892b1ac6))) (q (q (w 0x336205ac061000e 0xd8e0368d831346 0xebc283859d1dd1 0xf1c3118305095e) (w 0xcbc19882a305ce 0x40456b8a0b13c2 0x1a342b643a18d4a 0xe8419a8ab70a12)) (q (w 0x3a1c35281010c52 0xd8e382830706c6 0x2b3c308827d13e9 0xb7c25484ab079a) (w 0x3c0418383630e8a 0x18400380b50e0e 0x3cc46d9863284fb 0x168c35686c70aae))))) (q (q (q (q (w 0x1c1c780827d134e 0x9f60038061016a 0x154c2aa8a5d07cd 0x22740038633060f) (w 0x2d43ca827d00c2 0x7bc1b08a2e800f 0x272c5f3832a816b 0x1c169827f1aca)) (q (w 0x36dc67b427d80c2 0xa6c1a98a2706b6 0xb4c6d9827d0436 0x1ff2003c061000e) (w 0x32cc1e6406191ee 0xd4e59c8b0284fb 0x2b343e681cb0f1d 0x9141c143639d0e))) (q (q (w 0x3a143f943a18716 0xfde16583cc878f 0x263220dc1fb1879 0xd4459a448d826a) (w 0x1c9449d87270f66 0xccc0758bae8953 0x1c160938aee8d1b 0x1c1e0bb81270f59)) (q (w 0x1d160ae8a0f02b1 0x1dce0f280131655 0x2f4a47bc13112f9 0x2354431497180ba) (w 0xab447a497f90c2 0x2c224c6c7c70f16 0x20a464d49a381d6 0x26e668488589053)))) (q (q (q (w 0x19d24f0ca3508f1 0x11e24f4c05b00a6 0x10ec2a449eb8882 0x25ee259897a93f3) (w 0x2eba507c49f1d51 0x28be00280031bda 0x102251dc51d1721 0x28043de4409843e)) (q (w 0xb417385610fb2 0xd941b4833300d2 0x385409b8179066a 0x87c51d8409129e) (w 0x28060b180050006 0x28ba52dc9af1dc9 0x296c0c14a2f8432 0xac2a384808307))) (q (q (w 0x4dc0508005175e 0x1479441838306 0x60c4a781371402 0x60c4a781371676) (w 0x15142814183800a 0x60e0c1813d0a3a 0x1409b8cad0379 0x158c44441838306)) (q (w 0x10ec50e48898ffa 0x39c42f289e49403 0x287452a49e58cc6 0x253c76389af129e) (w 0x253c2bc8bf30306 0x352c41c41838306 0x12dc20183e70aaa 0x28ec28185050b1a)))))) (q (q (q (q (q (w 0x60e0c1813d0a3a 0x145d780230375 0x373c25e4403826e 0x126c1ff87e89477) (w 0x16ac4f243ff95e6 0x15dc1ff87ff055e 0x270c4a789af0ff6 0x100c44485630306)) (q (w 0x1a4016857917e6 0x296e2018929129e 0x22243e6839d0ef1 0x310c65189e48ef3) (w 0x16ac2bb87790aae 0x60c4e187ff0ff6 0x1de6201894f1112 0x198c3ed839d0f11))) (q (q (w 0x120c19a89da8f13 0x29542b7827d0a12 0x93c3c485570b46 0x1de42b188871116) (w 0x60c4e189af07fe 0x253c52d88891252 0x253c2bc8bf30806 0x845d7427d8806)) (q (w 0x28bc002827d0046 0x1374271873284fb 0x100e2f2874c87ff 0x137621d8caf08f5) (w 0x15dc2f28c6d0ed1 0x226470085ab118e 0x2d5c44e8891112a 0x138e28486630a86)))) (q (q (q (w 0x14271848f09b9 0x101c2828a7b0306 0x30f226ec27d027a 0x1374271c2190146) (w 0x159443c44dd8006 0x12dc5c947338ff2 0x1d362a18aeb0a0a 0x1de63fd856510f5)) (q (w 0x21fc3148ddb0805 0x2ad40d5856510fa 0x3bdc57544038a12 0x60c4e0813d0806) (w 0x155459d89ab0ef2 0x1426e87330e9a 0x2f320c1c27d027a 0x100e3318629151a))) (q (q (w 0x13763ff856510fd 0x1e2609e80051675 0x26ae541854511f9 0x4f40028baf195e) (w 0x60c13e878913b7 0x271c2a08af28307 0x1ef24f2c27d027a 0x2e6a52dc7af0aca)) (q (w 0x1ccc09e874d0aaa 0x276c0c189e504fa 0x318a0c1c27d145e 0x9f40c1821f0816) (w 0x9f61c98a188307 0x3cb23a6c1cf0e51 0x6b423c49db8302 0x11fa4f2c51709f6))))) (q (q (q (q (w 0x158c38b4a7b80ae 0x158c3fd4a83924a 0x158c3ff4887910e 0x12bc57c4a8d9116) (w 0x2c1c103864107d2 0x1ddc45c877f117e 0x16ac2bb86630ee2 0x2274559c5eb1173)) (q (w 0x226444a8acd9c02 0x163256ec891159f 0x159443e4ae38a3a 0x12bc1034aeb8ffa) (w 0x20e65a7883895df 0x14744e086290fe1 0x18a455947f18a12 0x2bbe57784fe9567))) (q (q (w 0x1da45d089d315d1 0x14244ec88c70866 0x2ba62d585e50cc6 0x22244e1862914aa) (w 0x26bc4a78887151a 0xcd40fd88ce910f 0x2644073832f0666 0xfa427b854900a6)) (q (w 0x10ec23e89e508f2 0x14240c186630a86 0x27643e888d0919f 0x1f4644a8e010aee) (w 0x233e2d58509119e 0x225470085e515c1 0x6b4570c5ab0cc6 0x145c28488cf0906)))) (q (q (q (w 0x22740d6856e919f 0x2272467c517119e 0x233c2b48a870fa2 0x19123e8c51b0a12) (w 0xccc19a81fb11ae 0x14c4c880e7065e 0x27941f484f717da 0x150c21d847d08f2)) (q (w 0x6b428481830cc6 0x22943148577150e 0x145c3e888991152 0x1d9419747d18a36) (w 0x26440bd80e711d6 0x279427b8bed00a6 0x150c21d847d08f2 0x224428481830cc6))) (q (q (w 0x224454381ad0c52 0x145c28d87d11146 0xa744194765910e 0x1f4633182a30562) (w 0x13fc1fd8acf07cd 0x152c2aa85530a6e 0x20ce44387650ada 0x16447587d10e95)) (q (w 0x13fc2a4847502fa 0x12740d687a5096e 0x2244331856b0906 0x1d2e22088a1113e) (w 0x154c29b883507cd 0x2244392874b0aaa 0x1d9424688331146 0x1f623a5c8870306))))))) (q (q (q (q (q (q (w 0x10cc2a48a67073a 0x23444ec84af08ce 0x18a42bb85090fe2 0xfa43bf8aee88cf) (w 0x120c2ff87310e92 0x152c32e84670ad6 0x18a455985e51172 0x2bac4e085ab0aee)) (q (w 0x221c3a5877909ba 0x3342233c1830cc6 0x2952398c467135e 0x119c398851d0b1a) (w 0x28746d08a968e63 0x32723a5c9af035a 0x1d2c28e84ff0b1a 0x15542a985370a76))) (q (q (w 0x1cc623381830e62 0x2a5c2b585371ae9 0x337441c83dd084e 0x119c398894f0e66) (w 0x17944f8820688cf 0x158444042078cc6 0x18a45744731911a 0x1c9c39587470e4a)) (q (w 0xccc09383788e97 0x79c0ee81e1134a 0x13a4103437983d6 0x15ac1ff88d10906) (w 0x1d2c31485ab0aee 0x249439587470e4a 0x267c23342078e4e 0x1d2e04d8a2289d3)))) (q (q (q (w 0x119c0c184e9040e 0x15dc1ff8824840f 0x18a42f2865b0b56 0x249439587470e4a) (w 0x26c4cf86630e4e 0x81c2a5853b0cea 0x60c68d84670306 0x28ec5ba420788ce)) (q (w 0x60c54281811492 0x119a1ffc20708ce 0x60c2748a850d0e 0x37fc4fe4687840e) (w 0x2aa4331873f11d6 0x22fc3a487311546 0x1afc36088c512f2 0x2a8c093824f11ea))) (q (q (w 0x26455382b11936 0x155c552868700da 0x2a141ff81811492 0x119c0c18aa909d2) (w 0x119c0c18d1b040e 0x60c40e8cd0840f 0x119c0c1874b040e 0x29640d4877087ff)) (q (w 0x15dc29d86751842 0x1d1c39287290bca 0x155c2a586630e4e 0x119c0c183ff0e96) (w 0x344a0d4c467133e 0x6a409d851d13b6 0x6a610384670306 0x15c41ffc4270959))))) (q (q (q (q (w 0x292451d8d71143a 0x267c5408a850302 0x6a410384670306 0x12dc5d3841089d3) (w 0x147453b858d0a0a 0x81c0d484e90276 0x2a1a0d4c4670306 0x26bc48d856f173e)) (q (w 0x6a4103c49b11fe 0x1fa42c48bde88cf 0x9dc2c4880e89d3 0xccc14b87808d0f) (w 0x14c4c880e71296 0x89c27b85f117da 0x1554406847d13ca 0x146c34384e907c6))) (q (q (w 0x6a424d81830a3a 0x16241f345f188ce 0x154c29d827717c6 0x17c452b86bf8aaa) (w 0x119e23381a90936 0x2e84274842d17bd 0x11e429d8a57143a 0x3b1c13b858919a6)) (q (w 0x9de0d4849b0306 0x13a609d81831a31 0x183213bc46704ee 0x1a1a233c5890b16) (w 0x15bc2aa8ac7085a 0xb2465945f19502 0x2a143088da91b96 0x10fc22885cb0c92)))) (q (q (q (w 0x17c4540818317be 0x10fe0d48277129e 0x1a3432482970c25 0x6f42a480ab1346) (w 0x60c542813102fe 0x149c1f3843f0712 0x253c2f8852d1502 0x187a14bc1a904ee)) (q (w 0xf9c14b80090302 0x17c4293852d1502 0x2a1c0d48277129e 0x2a040d485f10a5a) (w 0x2a1214bc57104ee 0x60c263899f182a 0x15b421fc553129e 0x2a0414b8a370aa6))) (q (q (w 0x2b1a14bc2770352 0x15542a185371aea 0x9dc0d487330ade 0x2646574451852e) (w 0x344463f88fd1322 0x60c22885cb8276 0x2d3a228c277052e 0x9dc3998a370a86)) (q (w 0x114425084a5052e 0x9dc14b85cb0352 0x2ff42b741a98306 0x9de0d4894f135e) (w 0x254a14bcefb17f5 0x11e404d83fd14da 0x60c29d853f08fa 0x15bc2a985550352)))))) (q (q (q (q (q (w 0x2ab414b427784ee 0x9dc0d485790ae2 0x14b45e044518306 0x15542a983e708a2) (w 0x9dc54081a90ade 0x172e183856e88a3 0x6a413b8a8108a2 0x31ac0f18c9884ef)) (q (w 0x29bc228c40517ee 0x2514202847f00ae 0x6a42c78183194e 0x376c28a45f184ee) (w 0x61c2b28ce70fb2 0x61e66c8aeb09ba 0x358228ac4f716bd 0x150c30fc3e70802))) (q (q (w 0x1ccc2b785550aa6 0x346c2f882770352 0x253a13bc2770306 0x12941f38553126a) (w 0x9dc24d84a10e66 0x61c2b28a668be3 0x354464241878356 0x15240c38cdb0e42)) (q (w 0xa5c4708d4109f6 0x15b428e85170a2a 0x9dc0d485791532 0x60c399894f0be2) (w 0x15542a9861e830f 0x253c39981870ad2 0x6b20c3c2770352 0x187e59481ab896e)))) (q (q (q (w 0x9dc2bc82370a3a 0x6a42c78ca70be2 0x23b45394687830e 0x328c2b1879e8e7f) (w 0x1cfa3a5ca8d0562 0x7ec39fc74b049e 0x4fc4d98baf1252 0x6a40c1800900b2)) (q (w 0x9dc0c3849d0906 0x24a23a5c5f1151a 0xccc0fd821b0e7e 0x1d2c54180e101ce) (w 0x131c23a84710a92 0x60c6088ac1052e 0x123c24e81a90906 0x9dc0d685f1151a))) (q (q (w 0x15e42b689af030e 0x250a238c6871112 0x9dc0d4858f194e 0x17c44d789428be3) (w 0x61e238818704ee 0x6042a4447189d2 0x267c47084bd150a 0x61c13b8183087e)) (q (w 0x10fe2b684711502 0xf9c21484211701 0x2a0421f85550aa6 0x10fe23882770352) (w 0x254c25e81811ae5 0xcb46a885a089d3 0x38ac23a82f7018e 0xf94294852711ba))))) (q (q (q (q (w 0x126c238818309d2 0x10fc24784950352 0x61c13b899f0af2 0x6a65858dd4818f) (w 0x254a063c0c70ad9 0x267c29f81b90136 0x61c0c180c70aa6 0x9dc21f848f092a)) (q (w 0x1fb42b28848818f 0x198c3684183818e 0x1ccc319894e830f 0xc745bc85fe84ef) (w 0x1d743ad86db13a6 0x10fe3318347143e 0x3442bf85b50e25 0x28a431085eb0bfe))) (q (q (w 0x1b6c3bf897913a6 0x1dac3b087630ed2 0x18a41a3843f0c8a 0x150c4e08a5b088a) (w 0x15b4284851d0a3e 0x253c26d87330cc6 0x1794241818305de 0x15e42b7827709ba)) (q (w 0x28ac52d443f95d6 0x142428e851f1382 0x137421f87790ada 0x2bac2b7848304ee) (w 0x28a20c1c183129e 0x10fe0808277866a 0x224444c8ae11139 0x147428b8237035a)))) (q (q (q (w 0x126c24185090af2 0x1ebc1778a1a88e3 0x2b043f682511002 0x1ac4d785631822) (w 0x31c2b7848f08e2 0x212a0c1c56d0306 0x11c606387ed0ac6 0x1376272834100d1)) (q (w 0x3642274c90d0da5 0x158e0c185550e66 0x8da2b2c467153d 0x2b3444845f18af2) (w 0xfec71a4687912a 0x2b742a146d187ce 0x14740c185550a96 0x158c28e85650be2))) (q (q (w 0x101471a45658306 0x22642c686868be3 0x152c35f85f10da2 0x158c2b285530aaa) (w 0x15a46b045638306 0x154c2aa83e70842 0x158c39981830acb 0x329c5668e388be3)) (q (w 0x7c40fa88990b1a 0x15a42a5894303ee 0x158c0c185f10936 0x32541038a8c8ac7) (w 0xc8432d81fb0bca 0x1dac3b186db12f2 0x13a41a388890c8a 0x198c2848ac111be))))))))) (q (q (q (q (q (q (q (q (w 0x253c238854b018e 0x154c2aa89af07ce 0x294a103c5630306 0x158c4a78183135e) (w 0x2f72103c629040e 0x17145df85cd0a76 0x81c4e18a1d152e 0x26bc2a9855507ce)) (q (w 0x60e2b1894f0306 0x2b04322834711bd 0x11ea103c6630a12 0x232c51444718a6a) (w 0x54603c81508a6b 0x2d322b1c1cf0f15 0x17c60c185cd8272 0x1a1e0638d951091))) (q (q (w 0x6da35fcc711039 0x1b842b746d18a72 0x1ef2389ca810da7 0x7443c647338a22) (w 0x14f40c1473f839a 0x158e2b187ac8a7b 0x1d2e3d481d10f91 0xcd41a0893f00d1)) (q (w 0x17ac3bb88bf0c8a 0x119c44c88951c02 0x22740fb85090cc6 0x155c2a580c7109e) (w 0x1d6e36985710ade 0x1d960ee81e70ba9 0x15c23bcc2bf1c1d 0x1f623c0c75b0a36)))) (q (q (q (w 0x1a1a3e8c7db0ac2 0x81e1ef83db040e 0x183455485eb1545 0x1d8c4bc865b0bc6) (w 0x10b42a58629040e 0x1d6c33185711532 0x15c2103c7810e62 0x15bc103875b17fe)) (q (w 0x5540778d54840f 0x1584424465b82a6 0x1efa343c0c71096 0x273a3adc7bd0ac2) (w 0x1e060fb81f106ea 0x1fa642989dd0fa9 0x36123f8c46717c1 0x39042df85a10466))) (q (q (w 0x14b428e8712901f 0x2bea389c2070ae2 0x14f429d80a5175a 0x1b842c381f10b12) (w 0x14742b78183018e 0x1c4c10385710a5a 0xafc26888c2840f 0x15b2268c2070906)) (q (w 0x120c4e2453d8a3e 0x2ca457e4713840e 0x14742c684c909aa 0x29f40a181ba904b) (w 0x129437086329067 0x1a3a41cc207106b 0x1f8c3d4868f839e 0x152c2a985571a82))))) (q (q (q (q (w 0x5e40cb484b840e 0x256c1c588f1110f 0x150c6a084590e96 0x15b4284851f0a2e) (w 0x22a41a086291096 0x60c063883910aa 0x1a3c3ee484b840e 0x2da2347c54b0aae)) (q (w 0x14243e1888983a2 0x1e8c347856d0a7a 0x22645c284ab1c02 0x7dc0f881f5113a) (w 0x1a3e10380c71096 0x81a425c42109fd 0x60439345658aca 0x145414b85490816))) (q (q (w 0x23843e483470806 0x14f454c85090a2e 0x22a417785650ada 0x81c063883910aa) (w 0xa5e0c1857918e2 0x7c45d686851121 0x1e4063884f0b12 0xf8c6d982d316ae)) (q (w 0x12ac3d183df0cc6 0x21e444a8899040e 0x1a3c0348579052e 0x25e41c9865c852f) (w 0x198c31486450ec6 0x13443e544038bca 0x31c48184030f56 0x1e9c31488888807)))) (q (q (q (w 0x350420188a70f8e 0x14f42b685090a2e 0x134614b82070aca 0x274c32e8b4114e5) (w 0x198c3b1876912f2 0x14562f282070906 0xa8c1c58b3314e5 0x191419a83cd0792)) (q (w 0x120c33185e50a2a 0x6043a34515840e 0x12bc0dd81b70cf2 0x1dfc51486230202) (w 0x19143b587610db6 0x214c3e382ef068e 0x31c33186290a2a 0x6ea311c18318e2))) (q (q (w 0x60439581390cf2 0x19160c18c710a92 0x19142a284f9036d 0x142428b88e10c46) (w 0x1a42b2856d0a7a 0xa5c103818309a2 0xf2c4ef89f489a3 0x17c435f4545879a)) (q (w 0xf8c25681831522 0xa5c2fb84d107be 0x250c1034297840e 0x123c2a18a5489a3) (w 0x31da2b2c297040e 0x2940dc81bb0272 0x22442bb87131076 0x225444c87a3163e)))))) (q (q (q (q (q (w 0x161c2c4889d109e 0xa5c24d849d0aca 0xa5e1038183018e 0x159610384270dc1) (w 0x14742b6851d0b1a 0xe8c3bc4297852e 0x15847848b0e8be3 0x15e4035859f0c52)) (q (w 0x1b842108429018e 0x2a0451b8aa90bca 0x152c14b8aa30aa6 0xa5c39882070906) (w 0x191644c83e68c47 0x1a449f833509c9 0x22543d187dd0be2 0x7dc442889d109e))) (q (q (w 0xa5c24180c71286 0x191424e85570a96 0x154c311849b092a 0x1aa311c20708aa) (w 0x1d6c1a3867989ca 0x1a1c063856d1582 0x81c54084a10e62 0x1372342c2970c46)) (q (w 0x1ac28486290a2a 0x2a8c34380c70ada 0x2aa43988623052e 0x1f2226ec2970d0a) (w 0x295456084e5068e 0x126c42a8899091e 0xa5c44580c7040e 0x81c26e849b1152)))) (q (q (q (w 0x31c14b867889cb 0x1452342c3410cf3 0x19e41a387c70c52 0x380428a467989ca) (w 0x1a433c8ac1112a 0x81c26e848f0d0a 0x188c2b6850909ca 0x100c28a80688cf3)) (q (w 0x213c4298c271582 0x127424780c70cf2 0x1424272820709ba 0xdda28ac6230ada) (w 0xf3442186799a1a 0x1a1615182b112a2 0xe0c0b189231465 0xcd41e4838b1336))) (q (q (w 0x1d4c36d868b063e 0x1a4087868514e6 0x2b0420182ef0f96 0x215c44e88a70f56) (w 0x123c24181830a2a 0x139410384dd093a 0x1424063829700d6 0x2a92201c6230ada)) (q (w 0x61c0e8856d07da 0x1b84087833f0726 0xa5c03586870eb6 0x109c06383b10f02) (w 0x33420c3c2070806 0x31c3c0818709a2 0x33420c3c3b10806 0x100c44c83ed9286))))) (q (q (q (q (w 0x100a268c2070936 0x137614b8a810aca 0x2edc71e826f1a41 0x34d41e683cb154e) (w 0xa8c15885a912a2 0x31c33186030bfe 0x350455281830906 0x81c54084030a4e)) (q (w 0x2aaa272c579052e 0xa840db8549013e 0xe0c5538163048a 0xf241c58a191336) (w 0x28a4191833503f6 0x13943a986db0d16 0x2a8c34380c705de 0x2e64554820711c2))) (q (q (w 0x60c201856d0a4e 0x2e645b382971502 0x43c26e856d0a4e 0x100c3438a810eb6) (w 0x31c14b806b0ac2 0x383a26ec18700d2 0xebc1ce83cb0546 0x7dc0fa88950fba)) (q (w 0x152c2b4855714aa 0x139626882070906 0x285228acedf0805 0xf2c41d83af014a) (w 0x7d40fb82a30562 0x1b6c13b89ce8ac3 0x43c2b08a730ea6 0x213c44a87a30f86)))) (q (q (q (w 0x1344272856d0a2a 0x61c03484dd093a 0x120c0c180c700d6 0x31e2018297040e) (w 0x2a942f88ba900d1 0x28dc6a0842b1552 0x2a8c54087d107ce 0x29a414b82070906)) (q (w 0x15b42ab85530a96 0x60e06384030a62 0x22543d185f10fb9 0x1344272806914aa) (w 0x152c2ab8183093a 0x100c06385310ada 0xc02034c2070906 0x6f2063c0ef05d2))) (q (q (w 0xc3407f41838142 0x158a0c3c15b02be 0x27fc1dd42078e7e 0x1a446442778726) (w 0xc064838844852f 0x1f1a201c27505c9 0x8428244d1868e 0x19a445444dd804a)) (q (w 0x70c3c644e58cce 0x2d0453145158392 0x1d243b886030ac3 0x6fc3f745638bca) (w 0x1eb22b2c7d70f72 0x158453945f1838e 0x188e16e8d348ac3 0x198e1a282010641))))))) (q (q (q (q (q (q (w 0x249a342c26f04b1 0x19ac43246878b1a 0x34dc3ff468f8cd2 0xdc44a68d348d7f) (w 0x17c60e185f08e27 0xfda398c2cb1a69 0x129c2b8475386de 0xc0457288448eb7)) (q (w 0x258c0d7476380d2 0xd2c33d476980d2 0x1de615783ba8ed7 0x1f323bfc8f110c9) (w 0x15942f887af039a 0x1e9410287968acb 0x23e10e808e8be3 0x17723e8c51f0ae1))) (q (q (w 0x171a41cc87d16ce 0x336414642138426 0x228410288548b8f 0x1f340e7878e9077) (w 0x18a444045158a2a 0x222646983849087 0x6ca0d7c069035d 0x1a427741b380d2)) (q (w 0x6c603481b089df 0x13ca0dac0690369 0x1a427a44f380d2 0x13c603484f089eb) (w 0x11b2235c06908d5 0x1a4234446d80d2 0x11be034846e88d3 0x1bd2352c0690d49)))) (q (q (q (w 0x1a445e46f580d2 0x22f60348ab69173 0x2b92461c0691595 0x1a457348c580d2) (w 0x233603488cc9193 0x1ab240dc0691035 0x1a43c146ad80d2 0x233e0348ad68f07)) (q (w 0x1992468c06911dd 0x1a456f466580d2 0x235e0348b3c91a7 0x1e521f9c06907e5) (w 0x1a45b6479580d2 0x237e0348c9e91bb 0x2352402c0691009 0x1a45e848d580d2))) (q (q (w 0x23ae0348b0091c3 0x2b6241fc069107d 0x1a471248ed80d2 0x23c60348b2291df) (w 0x19ba47fc0691cb9 0x1a473e466f80d2 0x24360348e58920f 0x2942493c0691d65)) (q (w 0x1a445a492980d2 0x24d60348ac8916b 0x28823bec0690ef9 0x1a4664494d80d2) (w 0x256e0348ca4929f 0x24ba361c0690d85 0x1a4142492f80d2 0x258e0348c06850b))))) (q (q (q (q (w 0x1d3a35ec0690d79 0x1a434a474f80d2 0x24ce03489328d2b 0x242a4c8c0691dad) (w 0x1a4782490b80d2 0x27060348efc935f 0x3c524e1c0691e41 0x1a406149c580d2)) (q (w 0x7e034801e8187 0x92240ac0691029 0x1a4195424980d2 0x276603489f68657) (w 0x11724efc06913e5 0x1a4003445d80d2 0x21d60348874800f 0x1e52034c06912fd))) (q (q (w 0xdb431a497f853a 0x14c4420856c8c6b 0x1c7c279484186e6 0x393c27487ec93cb) (w 0x2e842338a0089d3 0x11b24f8c51d0936 0xfbc087831f0e1a 0x1f0c43c884f00f2)) (q (w 0x28dc3d18891110a 0x217a386c4830956 0x7144da49f38cd6 0x27de0e28798936b) (w 0x218c3eb839d1431 0x27fe1ce87de93fb 0x2c0a50dcbbf0dc1 0x1b842b54a219b62)))) (q (q (q (w 0x89601182249447 0xbbc5db870d0f29 0x1474169849b066a 0x119c4e78b710552) (w 0xf942c4858d1b66 0x210431181f703ea 0x1b8406b42a98af2 0x288a386c4a50942)) (q (w 0x1c346078841977e 0x15b2154c2a90e1b 0xdb467b4a2b8dc2 0x1fac2b54a3b86e2) (w 0x2946740879e8fd7 0xdb4529c669183d 0x1dc0d9437186e2 0x180c13585ba94ab))) (q (q (w 0x1d40d94a598c0a 0x299e21d894494b7 0x64a537cb4708d9 0xc3c1ba4a7d80ca) (w 0x125441281ac86eb 0x2a065138794904b 0xef4541c3350546 0x2c32542c3bf1cc2)) (q (w 0x193a136c26d0af2 0x103a1afc35f1ada 0x84c2968c850052 0x239a109c80306ce) (w 0x9b44d9440f80a6 0x6c2136c21b1af2 0x1a6e0b48c8f0d36 0x15c2401c08b08fd)))))) (q (q (q (q (q (w 0x4f460d4a8d8dae 0x2a8e65585d0952f 0x144a552c1690361 0x1a840d94aa78472) (w 0x2409f46a180ea 0x35437d4aa98006 0x8ac14546fb8982 0x641158c809557)) (q (w 0xa3c14680cd008a 0x126436381b30362 0x2aac7454aad85fa 0xf0455683be9557) (w 0x12643564aad8dee 0x56a55bc1b51567 0x18c20c5c56d0316 0x1ab414b86f70ee2))) (q (q (w 0x233a318c66b0726 0x246e34ac992f2 0x2b3637b86ac9597 0x15ca567c24f11a5) (w 0x22ec0034ad79582 0xac615888b695b3 0x2fa245bc1c50f71 0xf8425e4add8936)) (q (w 0x2b8610d85a695bf 0x25a2572c07708d5 0x12842b789f31d92 0x1a3c4f98969143a) (w 0x2b9c4f9884095cf 0x1b82420c9690d1e 0x129634784a513e6 0x15b2347c28f0f29)))) (q (q (q (w 0x12964208ae7094a 0x2b4c4b8809d00bd 0x259427848418882 0x1ee4087884492cb) (w 0x9ac132838692d3 0x9ae481830084cb 0x215464286490e41 0x35042b743019142)) (q (w 0x245e0e3891693e7 0x1832569cd750c95 0x39c0de4a37946e 0x2400280ab1296) (w 0xa5c5ca4ae78262 0x2bae03686a495d3 0xef2577c06d1879 0x146f94acd959a))) (q (q (w 0x18843ac878295e7 0x4240e3895e95f3 0x2bee14b874892bf 0x10842cf4b018c0a) (w 0x274c47c4b099622 0x1a9247cc66515d2 0x1c7c27a4b0d838a 0x2c8e1578ae8961f)) (q (w 0x1692358c6b1119d 0x12943be4b2b87d2 0x2cd638786649667 0x1a59cc4a70dc1) (w 0xd944468b3b8cce 0xb403582df079a 0x6fc56c87be967b 0x222c33487db00d6))))) (q (q (q (q (w 0x2e5c5488924968f 0x1fd40038f2506ca 0x1ac2128669168e 0x10960168b3d1116) (w 0xb459ec96b00d5 0x2d1e09281bb003a 0x222c336800700d5 0x14a4739888d1732)) (q (w 0x2d360c288850a62 0x1fd40e4885b1562 0x2d1e212879f168e 0x4940dd801d1679) (w 0x73c0e0885b0fea 0x10943cf8b470fb6 0x205c33688e2967b 0xd84471c88d000e))) (q (q (w 0x168c1e583c917b2 0x1f6c0e8885b00d6 0x1e7c59e87bf0396 0xd846de4b47884a) (w 0x17d40dd8b471332 0x216c3ed87f500d6 0x1efc0e881cb038a 0x10943cf8003167a)) (q (w 0x15a46b38ab88beb 0x26c0038e310ca2 0x19a466b80530096 0x72c3ed8dbf124a) (w 0x1e7c442896b0f7e 0x24ac44585f5084a 0xd841e6823d0476 0x1efc5a68e2c8ad3)))) (q (q (q (w 0x1fd40e081c50fb6 0x15a6212879f0ad2 0x2e445d84e515b1 0x7040e587f50f7e) (w 0x1e7c2b489990fb6 0xd6c47140b9884a 0xf2c1e48bd906c2 0x2c205cc06b0172)) (q (w 0xb2212cd811746 0x2dc5be40b98172 0x3fe26b80fe816f 0x19422b4c30b1825) (w 0x19921bac64b06ea 0xa5c56d45f58ea2 0xa6a3cfc5e50cd2 0x317a112c29d044a))) (q (q (w 0x124c23e847f0876 0x1f6e297875a8f7f 0x2332442c6711645 0x25423f48e3868e) (w 0x25ae5648660924b 0x20de14788370521 0x28224cccb0710c1 0xe1c02180130496)) (q (w 0x234434488d70362 0x2b12504c8cf126e 0x1c02562c6ed0ec2 0x308a242c487090a) (w 0x2b261e583c90472 0x2cca559cab30361 0x2b661d881cf0722 0xfbc56dc9e511a1)))))))) (q (q (q (q (q (q (q (w 0x2cce1ce88ee9647 0x323259ec2bf11b9 0xe4c4b54b47813e 0x23b631488ec92d7) (w 0xef415982b90ed5 0x108c5ed476b877e 0x1b82211c47d08fe 0x14b42724b4d9132)) (q (w 0x2d362b78571169a 0x2a542524b4f8906 0x2d5e1998854952b 0x15c25afc6e115fd) (w 0x70c4104b698a5a 0x2dc665889b296db 0x2dd609a813d0e4d 0x22e25bcc4a5119d))) (q (q (w 0x3c3c6e04b7d8386 0x108c75b4b819632 0x17d62fa85e0971b 0x2e463f081c310c5) (w 0x2e4e2528ae90fdd 0x2e5614786c70d59 0x3adc76787db150d 0x219c0e187e4950f)) (q (w 0x9ee13d8452972f 0x1e7a57acaf50d59 0xbbc4694b9b8726 0xa2e157828a973f) (w 0x2e9e3c583470f55 0x23fc5d4c9390d25 0x25745e34bb385de 0x10b42e84bc19452)))) (q (q (q (w 0x2f1658c864d03de 0xcf41c78eab0361 0x1df424c8117066e 0x129435686a515d2) (w 0xe3433d4bd18762 0x2f4e0d28191070a 0x235c4628e570de5 0x1ab4345898f17a6)) (q (w 0x204379c3b1094a 0x2f441c7833d00fa 0xa5c37683bf0782 0x32fa4c7c3b1094a) (w 0x1d44854bd1857e 0x5742178a889217 0x72452d442f82b2 0x2a2645886d694b7))) (q (q (w 0x2f4e28e8eaf027d 0x2be25b1c2c916c5 0x29842e34af98aee 0x1ffc670878e8b8f) (w 0x2e8c58280d697bb 0x1ffc35f860081af 0x2f8625288d097bf 0x24cc3ff49e593ca)) (q (w 0x2f4e5e9864e97cf 0x23c25f4c2d31b65 0x2fb6080832f05ce 0x11b206cc58d01b1) (w 0x12747184bf78916 0xda4298865097f3 0xc6588c3c97f7 0xf325fec21b1a0a))))) (q (q (q (q (w 0x10642ff4bff85a2 0x43c2794415882a 0x30062208c868bff 0x86c0d4826d0ba9) (w 0x301e50e865084db 0x2e024f4c00313d1 0x2e0600383650436 0x2e04071c0e317b1)) (q (w 0x2f625c0c00706ca 0x273c1198e0904e6 0x303e013800706ca 0xf32609cdb5000d) (w 0x303e0038365181e 0x30560f78eeb000d 0x2e3624e8b8d1885 0xd944e78c0f182a))) (q (q (w 0xd9458c4c0f800e 0xd9410b8b5c9633 0x35141898b18982b 0xca41b28c151e0e) (w 0x2f466684788653 0x2cbc216859d12a2 0x7bc11183130ad2 0x2f640138365139e)) (q (w 0x303e0038c0f0652 0xb6c1e682731c11 0xca45ec8c0f182b 0x1c1b289cf004e) (w 0x38e1b280e28653 0x2ea44614c0f800e 0xca61948c0e9753 0x304a607c2731db5)))) (q (q (q (w 0x1410b8e0904e6 0x2f6418282f7185a 0xd941978331139e 0x2d7217bc329000e) (w 0x26c2194c3cd0466 0x303a4d8c49d164a 0x2f641e682db060a 0x2f62592c3650c72)) (q (w 0x1c5c083651bb2 0x368c2aa8ab4981f 0xb6c1398e3d0626 0xbdc6078bd9079a) (w 0x1c1b289cf1702 0xbde334887e85b7 0x14b42b4859d1361 0xf3475b8c1506a6))) (q (q (w 0x9c4e78bff17b2 0xbdc6ac8365065e 0xb6c2728b2505b6 0xd84108832886a7) (w 0x8461b083531b86 0x351216dc4e505b5 0x2f12194c3651e1e 0xca46ac835f0612)) (q (w 0x2f62194c3651632 0x273c1948a271306 0xb6c1b28b5d06ca 0x3bc2108c3530422) (w 0x199c6f742db86b6 0x1b5c16c82db0653 0x38c24d891b0ade 0xb6476d40e38422)))))) (q (q (q (q (q (w 0xd946ac82db079a 0x84407180070c72 0x9c38a8e0881c7 0x28821a9c32f1606) (w 0x2eac1a98edb0e2a 0xd4e1b289cf0c72 0x273c1a982d91c0d 0x2b41e6435386ca)) (q (w 0xd4e1b2835317b2 0x108c011830715a9 0x126c233891b0ade 0x8c2e582228daf) (w 0x1b5c472857b08fe 0x38c1a9849b08ce 0x3c6458b40e38422 0x59452842238446))) (q (q (w 0x24ac071416580ea 0x5a448540e38422 0x172e333888086a7 0xb6471e46d7800e) (w 0x24ac5ec83cd015a 0x1b5e10886d706ca 0x2fb446b40e381c6 0x14ec4e88a569217)) (q (w 0x15ec10d880d0ba6 0x33dc1b288e5137a 0xb4c6d9835b06c2 0x38c16986d7079a) (w 0x4d428340e38422 0x1ffc53987fc8423 0x218c57c886086c3 0x162c77f4507894a)))) (q (q (q (w 0x200e40189ac8daf 0x11b2406c2af1a99 0x7043cc49838906 0x26b628a87d70fde) (w 0x1292382c12b0e09 0x12545b442a98552 0x9260df82489363 0x31fa383c707192d)) (q (w 0x19ac5e349bd800a 0xdc61b884a493a3 0x2a222c8c6670b21 0x119c5634a219b66) (w 0x89e233822694a3 0x31a233c58d1775 0x75c35c40c7872a 0x1a6e0e1869a8d73))) (q (q (w 0x592539c66b1781 0xc40141658336 0x2a262728e989007 0x2a124e1c6691385) (w 0xf4c37d46718ce2 0x25ee1e9897a8df7 0x158a3b1c4a50ec5 0x72c32d45638cd2)) (q (w 0x127404a847c8cb7 0xec425283be950b 0xdc61b884e4958f 0x1a24d7c66d135d) (w 0xce40634069894a 0x23b633388ec818f 0x13d2335c66b12d5 0x28f43f6496b87d2))))) (q (q (q (q (w 0x2b561518eb4947b 0x24fa57cc39b18f9 0xf0c30a4b039e2e 0x9ec2b8842d1606) (w 0x1c27280b514ba 0xd6c16c832884f7 0xd6e27283c90796 0xf9c4b980b504f6)) (q (w 0x155c2a98b3b113a 0x2d600384e50aaa 0x36cc3708a211259 0x1c27280b505a6) (w 0xf0c2d18b02816b 0xcac4f68def04fe 0x2a642e9835b0c1e 0x1c272892b016a))) (q (q (w 0x2ec45b28d0484f7 0x1f9451987851002 0x254419489a717fa 0x15e4588860b079a) (w 0x14a41c587cb04f6 0x2a641ad888d0956 0x2e642b7856d1256 0x38c230889d0c66)) (q (w 0x199c00384e5016a 0x199c3d54007800e 0x299403b8cf8816b 0xb1452283ca84f7) (w 0x3b6c703832c8657 0x1c1b286391942 0x149c6c98b4c86b7 0xb6c1898b2f1b82)))) (q (q (q (w 0xf3454a893f03de 0x32840c2866917b2 0xf0e00383650c72 0x168c307c6690fc5) (w 0xf3454a823306b6 0x8ce1e1800706ca 0xf0c30785a31af5 0x8ce00383650466)) (q (w 0x27521e1c97b09e1 0x119656d866508ca 0x6e44738d9312a9 0x1b404184650fea) (w 0x22ec11986391942 0x10b407185a90546 0x1424182832f0202 0x2d743ca85270a3a))) (q (q (w 0x15a416d8d451b82 0x9cc1ad8313165e 0x1c5ec8365079a 0xc4c6e08795172a) (w 0x9cc1ad82db03f6 0xd941e682a317b2 0xf0a232c233000e 0xfc41f5871f049a)) (q (w 0x111456d88d112b6 0x225c41386451116 0x1474293879508ca 0x370421681010a12) (w 0x15a40fd832f165e 0xd6c16d83050626 0x9cc151823301c6 0x1c5ec8365079a))))))) (w 0x1c1b283cd1c3a 0x8ce59a80c481c7 0x16dcdb5000d 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,16644579511),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,708171223601783476480765640736),(22,14362869846),(29,53198934853679317580349574),(30,62266173752288553118916752),(40,111611974123661),(48,11142617133720371707918),(49,1666398389762056242),(52,1035933472109625382),(53,14362787926),(57,673463562802440916150167601159),(61,122406174417886809864421391),(66,1582191371073917348503010435743750),(71,1040428282691068039),(86,75264524470952838343073969),(88,132506453770393),(89,203543699298603833271004418297796624095009789440016390),(90,136349106577424),(91,564566249851293671611146838159),(92,14362001441),(93,114910240563337),(97,5030631862443092946351995080081464),(98,100949475365900790123339790),(99,15385107005270667796505),(100,16616688747293212372292601788047179791),(107,1121521664963879057),(108,136903694909585),(113,16107708599),(123,6789217056979600720008),(127,995394484165582994),(130,8486430102296889712670),(137,1540278906014392339),(142,118477903405421912725274630),(160,963870386419859607),(162,1657386792259280973),(165,673497714993779046120530518030),(167,6774938895399978805198602399047727),(168,508965587066937361),(178,614082942625356764696279244815),(179,34714700495732396962055167619476091854772104347677),(193,932332544376094855),(195,65289816381322892860866696),(197,7969804172997873025160),(199,8154433764214355206280),(200,117570471175457090184601610),(204,66498447197157976588845200),(208,1026940026079535257),(211,136904500281489),(212,127008761110697),(213,1026938926702141647),(214,125358554357967),(215,1288047087694594070),(216,1288047087694594062),(217,1288047087694561294),(218,1288046537603203086),(233,80273610948643),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(252,194620672491619),(255,2089335797133173826439968242941962),(259,702645114417717281),(261,10846928735012546469894),(262,10847144907794660253702),(263,10847144912192706764806),(264,968389381894627475),(265,75264155630656302175609001),(272,100067437764751),(273,8486439136440018600103),(274,8486322025807343861928),(275,9150670557827942711496),(281,38689795655747387625971726),(283,9150666051479267893455),(287,900821639964467334),(289,1414163271698866205),(292,1288077324264382489),(296,136350046003230),(298,10994736874783114616842),(300,95669055742111),(301,11678351531),(302,11544125578),(306,172630640795674),(307,284383374390356128959444418741978210379772631227629602),(309,1116998272919207993),(310,4868350301485943929640145283825803),(315,4722659247635105710106),(317,54408008319311277428695055),(318,1414189111228907567),(322,3288653839),(324,1360113478899441702),(325,11142342363015744405542),(331,3383424),(338,122105197422654854925770786),(340,16712081537),(344,11142342353119804121105),(365,12953510064),(369,1080963428250927248),(374,1396146123604934675),(378,12215287987),(379,131955220815950),(384,5050914270840438401461761145094198),(387,132506655162589),(404,1116991675178483841),(405,106114617548942),(425,14508844018487257410543633),(427,614054529363309102598229131288),(428,2434136759790973803798492227059736),(429,869295345477451944),(431,1121515066753458342),(432,13577884589027586605086),(433,711654513233231905),(440,131953811882113),(442,75264192533143952200892568),(444,74960485190077466081837190),(452,16175038609),(460,117269494126181939113377821),(463,15089887047995372142626),(464,172636010537010),(470,66498004479808205233537172),(483,708163967980821443047607353376),(492,14942313105852063088706),(502,136904500191439),(505,12322888955985366491143),(507,106115221545129),(508,12027736550504451858438),(511,9187559527530716823696),(513,8855301943827094438029),(516,127007486042247),(518,1085473625417834557),(519,8523224525001234538639),(521,1035947225669755014),(522,13577380161132188737607),(525,96216798019623),(529,8412710712440176369806),(530,132506453254297),(531,16711819465),(535,68916926097749931902288020),(536,932341339932188702),(540,1486230763086635018),(542,8412670174545636294795),(543,170436718682167),(552,8523368657784717525126),(553,15906611372),(557,1121528813669032093),(558,188030850195478),(559,3947873474142919671822),(561,7674638260566769148044),(563,136904768725208),(564,1504246261309063238),(565,1504246261309063182),(566,1504246261309030414),(567,1504245711217672206),(568,8154411254464099434638),(569,932356186829086879),(578,123314603015258981840576578),(582,118761685704851),(585,1026937277300465809),(587,136902151209141),(588,3547423),(593,1026938926567440529),(594,1572993),(596,326709291443578763060133405436107263696928),(602,1522263958689046546),(616,684613670927802423),(622,118761685377159),(625,932345739924816007),(626,16644964481),(628,963870386419859479),(629,1360145914492403726),(631,1540279456911474758),(632,1540279456911474710),(633,1540279456911376406),(634,1540278906820018198),(643,1035933475196633138),(649,101167352111273),(650,711654512695713825),(652,1121521666105204940),(656,1121514518809747640),(666,207261700382742),(670,14765711513),(673,125358889951436),(674,9150454355355390673048),(684,959353042628714636),(688,114861530536284879497953360),(689,15200986373594341408848),(690,864778000343957537),(691,9150404801458388541468),(700,227),(701,136355079839911),(710,16711983320),(712,1693419986183716889),(727,869295894897729693),(729,2454431560583041301546289728946210),(732,13282160193960348811304),(733,297137347494716228791800496162),(734,891425031574052344718489354278),(736,15975596522643776733231),(737,132506654875817),(739,747788326878469900157426458666),(741,136353267327054),(742,118208171483271),(743,1117024664621465768),(744,1080992019110232232),(745,1117020816129196200),(746,9150666051479267508390),(757,1711434386438447196),(758,279807395206457740615961870370),(759,277331515939561726010775109666),(760,8486322008206566809616),(761,16108069036),(762,576519582752784426),(767,12617969311017995788313),(775,131951865372700),(783,8523422701530539237583),(785,136905372475561),(792,299615645351229325294250237986),(793,132506453770455),(794,1121515068766822581),(795,16443408564),(797,1286233),(813,25577393810344079191474197003519500690074068238353),(817,11437526317883373985814),(818,3473536),(821,7248511041),(823,544971292731113504),(824,96722588789153246367678496),(825,14351864145614343323654),(826,8486466158039661658246),(827,14499438098204019736582),(828,9150418326558640300184),(829,14315123789751604543522),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,119311173214354),(834,103915527168159),(835,9187577558973267247304),(836,3514655),(837,3547451),(838,116010759012502),(839,1360182748199043086),(841,172626681258013),(842,4464621008333423632416),(843,3514649),(845,38688024520587542322618382),(847,1292624905967648790),(848,14508844018487257410486289),(849,1121530462063755417),(850,576478346570022926),(851,14499591230488700059682),(852,14647165183078376472610),(853,106114617548957),(854,3539072),(855,213862125977699),(856,70376529477682),(857,3186983),(860,262473513392659557448776220682),(862,38688024574639534078345233),(863,131951999426590),(865,4722830383871055749134),(867,3547439),(869,2271877479334687806636249575604240),(871,3318099),(872,121510196142230),(873,15302525128),(874,16624574905800796888285198),(875,130304208887976),(877,3547447),(879,2028399433919380983149711151349784),(880,15302631624),(881,126456722907200),(884,108202661326189092844003375),(885,80273610948675),(888,1704093),(889,1115127105272491392062596523577869252337680390),(890,316932297167877614730114940942),(891,3547457),(892,80273610948709),(893,2028471242300489109506482273075206),(894,30226576963107594317611036),(895,7302553858654636807934968194465862),(896,15052993570294320398402),(898,824242854582894622),(899,6752224488540732620824),(901,3023183),(902,16712081636),(903,3481935),(904,3514703),(905,136903694753961),(906,1121528813870096557),(907,711649014735487006),(909,3088727),(910,3449175),(911,3514711),(912,1044962122311065775),(914,1035908187906162790),(915,1080944184179867760),(916,702641815480746012),(917,1116972981198831736),(918,14765654105),(920,136902151102633),(921,7600743172038122463310),(922,3449191),(923,3481959),(927,702640711069343769),(928,7084297404314104045593),(929,13892837515),(930,55616786497414924738887814),(931,80273610948714),(933,8855121781696299016225),(934,47153494035810481221148689),(935,4722722284834474082321),(936,3481963),(937,106114617516185),(938,136903694032953),(939,55617118538808251510825103),(940,3449203),(941,14497161361),(943,175926222979120),(945,74960485185570012660121622),(946,74962256293718157952106630),(947,1040449725315760270),(948,16926990787607296603275286),(949,64474048483590812123112580156039102481),(950,10551929453568162258970),(951,911181903773496907051444265040),(953,16616688715104353277841031299877453839),(954,64685206127272410331078795),(956,96718788444595699669467183),(958,576496490458251296),(959,1080969474155085885),(960,1121522214183026840),(961,3440768),(962,3210003707894929006617),(963,4722762847470307696671),(964,118209782341767),(969,122408203798455938494070850),(970,1425454),(975,63779258589244),(985,684627416971264024),(991,8523422699330978586766),(1000,14430109849),(1001,1441218408795873321),(1005,13490135185),(1012,11585375019187311075354),(1013,1121515068431245496),(1016,9187564032779745878220),(1025,7674777888649368551563),(1026,62129588469840),(1028,819735405792378934),(1030,1080899647985541163),(1031,9187564043226314096814),(1033,927821796849270862),(1034,1288046537804554262),(1035,963869287847886934),(1037,4464634545524142047297),(1038,125903880405126),(1040,11806492703664302719005),(1042,75264487735108272215695567),(1044,8486452634044761030790),(1046,5756032695184325312527),(1047,6715398548333900587023),(1049,7896026206101245640838),(1050,132506453729489),(1051,11142914363599129722894),(1052,13356523686532559257642),(1053,8855473083357954695207),(1054,132506990280785),(1055,10551785325185745502233),(1056,936862533691736203),(1057,136353267228750),(1061,972895731106586825),(1076,74962256293718160435437736),(1082,4722659247634904252433),(1089,65288783417697960520188038),(1090,508942495779250208),(1091,990895282786115724),(1092,544986136473649178),(1109,864786795631353905),(1110,196819561537603),(1111,196819561537571),(1112,125359158403281),(1113,113813011112078),(1114,62129588273200),(1115,7084234306634415071249),(1116,35737349390365),(1118,8120893496),(1119,3449209),(1120,3088705),(1121,1288047087694618646),(1122,576491542320398358),(1123,13872496542763753201752),(1124,4722911466257004249113),(1125,3088695),(1126,576527280542253112),(1127,3408000),(1128,3506304),(1129,70372099964954),(1130,576519583088295974),(1131,576478346570055702),(1132,8855121769051915493463),(1133,100615380738099),(1134,4362469408),(1135,4362485802),(1136,70376529608786),(1137,4722911482202137485337),(1138,132506722099376),(1140,11142297321521979711530),(1141,544999334170386520),(1142,8121057372),(1143,8120926268),(1144,70372771119130),(1145,87421443227783),(1146,1360145914559586318),(1147,7637776301465502171283),(1148,316949224232465717916732882976),(1149,113812742217870),(1150,968374535870169230),(1151,1288059732078338073),(1152,16617114724944771795730637837180223498),(1153,1116992773347090489),(1154,208915330334773),(1155,508965587066945553),(1156,118211527385238),(1157,55617339787097659532369946),(1158,3473521),(1159,1121528814205984944),(1160,132506990739663),(1161,8523422700980246069390),(1162,559606930624056423382736355374),(1163,86441406191734919298015257),(1164,13960290457),(1165,16175005903),(1166,118208171557017),(1167,118208171548814),(1168,824254950418817166),(1169,113811198828698),(1170,936862535235395729),(1171,62129588420650),(1172,576519580202450991),(1174,16175005897),(1175,255041945181199821217651351566),(1176,3449143),(1177,508942496047685664),(1178,62126769430560),(1179,3416379),(1180,2580767),(1181,864771402066083904),(1182,103915929870492),(1183,106115221586076),(1184,594245071879327059109264850984),(1185,125359158337743),(1186,1040449725382910154),(1187,3481903),(1188,1026919682631098536),(1189,8486326530506415587462),(1190,2596396037224576281015540133412895),(1191,576519583088328746),(1192,12953493680),(1193,7822338331537795268742),(1195,70126220951324129169359015),(1196,9150404794861318774800),(1197,576487143736950822),(1198,2629943),(1199,38688024552122086167142425),(1200,2810167),(1201,70372771053594),(1202,1292581477406097430),(1203,26599578080272879938953242),(1204,7084369463005371957271),(1205,1540340479806816278),(1206,968361341193633816),(1207,6490985146439458115534816635379744),(1208,114363102224523),(1209,132506453778641),(1210,1040432131183337622),(1211,170427993604118),(1212,3416445),(1213,247614305056154502556540813318),(1214,932341340804694166),(1215,96768432914478),(1216,113810125070475),(1217,1504317179809021966),(1218,932341891634380959),(1219,14315123807345938333762),(1220,96217939001483),(1221,87421510426771),(1222,91279507839656994017574926),(1223,2028436574841048480573492880998431),(1224,70372771160090),(1225,788217356300238987),(1226,132505648357579),(1227,130305953980587),(1228,886434588447054839993682411584),(1229,172627352543258),(1230,10671538323),(1231,12282224787),(1232,3383631),(1233,116010826260627),(1234,828762946549137542),(1236,131951596937240),(1237,7932924202246808387719),(1238,864778000343892001),(1239,544997684231733304),(1240,16711803081),(1241,1040432130981970062),(1242,26599578080259685329543182),(1243,990911229328965786),(1244,8486466157489234174016),(1245,1035913683047817277),(1246,1035946125621125267),(1247,13208413754460270542886),(1248,1117024656500129848),(1249,63779258589276),(1250,4722875446807444709393),(1251,968389382498336903),(1252,86868331618334),(1253,9150670557827942449320),(1254,1035914786183626779),(1255,16711983288),(1256,175926222979104),(1257,3481969),(1259,7600923328665922953231),(1260,576527279736946744),(1261,113810125013131),(1262,1414189110020775962),(1263,510079054511412088701194592278),(1264,8892357580805170086086),(1265,792727552393306248),(1266,864739512805802006),(1267,1085469226834428073),(1268,1035945575932190859),(1269,114363102445707),(1271,14497259731),(1272,1121528813803217103),(1273,125359091253393),(1274,103916265373852),(1275,7084198277837396107289),(1276,990907380635639962),(1277,15906472108),(1278,11585420055184255893551),(1279,126454307012669),(1280,1121521666105139403),(1281,11437526291494759424041),(1282,7932888169050602029190),(1283,9150454358654328406168),(1284,1427393350175690777634459941120333750793879570),(1285,3416435),(1286,8855148809893817745441),(1287,132505043869835),(1288,1117010369292337304),(1289,1121528813870317752),(1290,10671595662),(1291,936862532081139847),(1292,1414189110893363247),(1293,1121528813669032152),(1294,136904500256972),(1295,203417771982898),(1297,125358822785224),(1298,11879669898),(1299,1040432681274704047),(1300,170428060852246),(1301,15302590664),(1302,1116976274834137143),(1303,12282355847),(1304,1085473625417785500),(1305,136351119769643),(1306,1085492868750647503),(1307,1085497268139491540),(1308,136904768684244),(1309,75264044855604722401665196),(1310,7084369466306188484638),(1311,1360165705768886314),(1312,203416228479031),(1313,118209849516191),(1315,96218677321870),(1316,87421510361227),(1317,3416427),(1318,134704537428114),(1319,1121528813870399654),(1320,132506722214096),(1321,1080962878159519873),(1322,10551893412126692392977),(1323,132505916866767),(1324,4103511361042210280158765329497078970909524002),(1325,10551830369978246414353),(1326,16175128777),(1327,1080959577744744497),(1328,1080969473349263407),(1329,1711429987989159996),(1330,810742502202146832),(1331,1040449725382910157),(1332,1769677),(1333,105563585773629),(1334,100615985512595),(1335,100953275899579284265820174),(1336,136353804820632),(1337,292764765795909654),(1338,7933045820878834753671),(1339,8486470663288824971398),(1340,968388282987135177),(1341,936862535571259531),(1342,8117274542246028517515),(1343,8855301946026721869968),(1344,1040432681274703918),(1345,1040432123062132782),(1346,113813010768017),(1347,125358218354833),(1348,113648177709817270874538040),(1349,138851822372180542020913183647253517320198),(1350,132505983910064),(1351,1704141),(1352,10671497355),(1353,7464226349788575595481029014847522),(1354,12349448321),(1355,972895730905047175),(1356,1802441),(1357,14765629643),(1358,1679563),(1359,125359158403287),(1360,119311374639250),(1361,8855486620552029077654),(1362,1288047087694618638),(1363,100617193644201),(1364,963857191877664907),(1365,411078048925822023393198867443441444667426),(1366,589390329183402365469699661432475378507790),(1367,118211594494102),(1368,1769629),(1369,576478346570055694),(1370,14765629585),(1371,576477796478664718),(1372,66498742214450520209424524),(1373,136903627784342),(1374,1630365194696540234),(1375,1121528813870252208),(1376,125358889861273),(1377,132505110650929),(1378,1020135437826175646525613670425),(1379,1441187618913386528),(1380,1026926830530494635),(1381,96768768565387),(1382,576496490458316832),(1383,576519579531337754),(1384,1040449725517127830),(1385,75264635318065312367788238),(1386,96218407903247),(1387,1026941675279843481),(1388,35737349365777),(1389,576509136654090262),(1390,13208954238095219023970),(1391,117661905821842),(1392,1040455772025577647),(1393,16711983319),(1394,12322785372643845726225),(1395,69520835510653945872801936),(1396,576496490189815840),(1397,644085117605896214),(1398,114363102478471),(1399,96218408632335),(1400,12953452601),(1401,100616455315591),(1402,576490992228941846),(1403,8486475169637500305608),(1404,1711438234930470957),(1405,3022976),(1406,75264635363109006095343816),(1407,136903963369680),(1408,576522881690370096),(1410,13758603409),(1411,13208413754460270772294),(1412,8560329705974331482318),(1413,1040455771153162409),(1414,4722506108203465580558),(1415,1932092074401251350),(1416,8560329705974331457736),(1417,1040455772629491847),(1418,1121530463808970968),(1421,125359091187865),(1422,995412625906122888),(1423,1044962122311327951),(1424,11437373169657520209951),(1425,4722830402015615115286),(1427,13208332681419566997542),(1428,1040450275608510671),(1429,127558852329543),(1430,10551893412126692425745),(1432,14497259677),(1433,8120926237),(1435,17780452892580513814275791073520713762),(1436,125359158337681),(1438,62126769307665),(1439,12953452605),(1440,12952510513),(1441,12953550905),(1442,12952477745),(1443,118209245339783),(1444,792729753094414482),(1445,203426093613138),(1447,131950053294161),(1448,124526480408516941180502096),(1449,10551929440373620023313),(1450,113811735699591),(1451,8855238887383789076534),(1452,134704403062968),(1453,13577312602188029632529),(1454,8855306451275415355536),(1455,1121521665970929864),(1456,12953518141),(1457,72846193157825370428661928),(1459,131955220652110),(1461,114857140314786373384503353),(1462,11806492703664302710813),(1463,136905372762332),(1464,8523413676186657964167),(1465,66498742345067553988214924),(1466,8855405529915917942896),(1467,851277098341736590),(1468,3408064),(1469,972895731106177177),(1470,35737349382173),(1471,61479147827040502342054075154961858594),(1473,132506990485703),(1474,74960116241692341310070841),(1475,8412584596254762442891),(1476,9150233644879191466009),(1477,1630361895557636173),(1478,125358218289294),(1479,127008761258150),(1480,864776897475911711),(1481,7084261323835139424286),(1483,9150449837458353037343),(1484,132506453770452),(1485,63779258589249),(1486,203426094538802),(1487,70372435509274),(1488,8486479672687237652682),(1489,125359158263965),(1490,1040450275608092807),(1491,9150269686871960772624),(1492,225197575635181590),(1494,8560329705972183711912),(1495,100616455241874),(1496,127005875232903),(1497,30238650376217),(1498,1121523315976560841),(1499,8560329705974532849870),(1500,136902151110809),(1502,9187564043226448634072),(1503,136905372664009),(1505,136902151209113),(1508,175926222913568),(1509,8194979881215310306588647251050566),(1510,13651707639209487368242),(1511,1121523865061097589),(1512,111228886720091576624226321),(1513,75264635110867839376048262),(1514,123616834470152191827386402),(1515,10551929453568162258958),(1516,136902151209143),(1517,1026942225639629000),(1518,7464520993120554812133553014702110),(1519,111230030553340381506175006),(1520,3506368),(1521,1085485721589465289),(1522,111611101716619),(1523,72541378640772006982975518),(1524,132506520658095),(1525,8117513262166759915663),(1527,7379494858986439647366),(1528,1630361895557480459),(1529,1040455772629557383),(1530,1044962121035997319),(1531,12322933991431280402446),(1532,1121521665433641105),(1533,136904768413849),(1535,106115221545105),(1536,7637866373457177067654),(1537,16443449524),(1538,810742502202245148),(1539,1121523865866567864),(1540,72846340947973834312122568),(1541,270246216762343446),(1542,968375087236792473),(1544,1121521666105155791),(1547,100615985504398),(1548,116009685147786),(1550,118210788794518),(1551,1080962878159519856),(1552,1711438234393477149),(1553,1026919682966642856),(1554,299615645683329272013247643682),(1555,136351656615990),(1556,15089733908563597942790),(1557,1441218405574549536),(1559,117269494144196338226946082),(1560,11806492703664101392409),(1561,203417772114002),(1562,1121521666373574813),(1563,1085463728873414798),(1564,932356186829086859),(1565,8486322025257252274310),(1566,96218408665226),(1567,1044962122311000233),(1569,14765645969),(1570,106114684625049),(1575,1026934525031293073),(1576,106115221594269),(1577,7121294492848293650486),(1578,990895282651816076),(1579,13208350699117684908079),(1580,1049465169229701254),(1581,1040428282691272873),(1582,66498447057536491931697290),(1584,96218677100583),(1587,203417436569655),(1588,12212194965348715659298),(1591,1950085030084952078),(1592,14429708435),(1593,98416425255046),(1594,788212957448323207),(1596,7637740263872121651338),(1597,96218408771726),(1601,824254948606820487),(1602,1040432681274695830),(1603,788210208669253766),(1604,170428060852262),(1605,136347495292971),(1608,1630427866859126826),(1609,118208171581587),(1612,1040455773166624934),(1613,8486326528305781686406),(1616,15369437304),(1617,8855148803289835233310),(1619,125908511481958),(1620,1630414677014831202),(1623,8486326528305781686415),(1624,127008760782983),(1626,15503319175),(1627,1026941675816779983),(1628,116009148244110),(1629,716156463526002742),(1630,121510397894802),(1632,10671595670),(1633,963870386017198219),(1635,828762947891486858),(1637,125358822817999),(1639,1121521666306547919),(1642,12685041810),(1643,87421711663243),(1644,927828394320977935),(1647,12322888959833724805134),(1648,111225898279992691517685777),(1649,4722722293080878473238),(1650,12617969311018801094687),(1651,927828395126538267),(1652,1080950782457413659),(1653,1040427730720604295),(1654,7600923336362504347663),(1656,96217938968711),(1657,96217938993287),(1658,10671562899),(1659,8412526042313250930856),(1660,810742502202261534),(1661,864790096045736000),(1662,7084337941660231131200),(1663,132506721845420),(1664,972895730300797075),(1665,815247750492995727),(1666,8523413693231168536710),(1667,100616455315603),(1669,7084265881866633003072),(1670,12416573609),(1671,968370137823658119),(1672,968374535870177414),(1674,69521167655635563243274390),(1675,1040449725315334291),(1679,1035929631335964806),(1681,112712559599764),(1682,788217355763310608),(1685,1035927977034801206),(1687,1040457423172321486),(1688,14765629581),(1689,869298093920968847),(1690,136902151110825),(1692,1802329),(1693,761945),(1694,11585672257869074858031),(1695,1040455770549117063),(1696,125358554357905),(1699,96768768704678),(1700,13577348635934797389872),(1701,1085492869287575764),(1702,131948911910955),(1703,7637780809464317075622),(1704,131957033476281),(1705,1630362445917470767),(1707,113813010899089),(1710,1117024664621293736),(1711,74959009283906837427200087),(1715,1080981022584717456),(1716,91819892498566),(1717,968374535870070923),(1719,972895727415115923),(1720,115462479495307),(1722,8597218685024632193230),(1724,96768768655499),(1725,101167352152230),(1727,7121294485151041167390),(1728,16174882969),(1729,1085482419764977679),(1730,136905372336297),(1731,1612347497450889254),(1732,8892199938323725557814),(1733,819740897712529435),(1734,7121262966551994310710),(1735,1026941675883913423),(1736,125358755676364),(1739,208915330203708),(1740,87421443252359),(1741,128106460790951),(1743,130303940485286),(1747,136904500183244),(1749,1040449175492542598),(1750,8523359645636050149510),(1751,8486331036855224877224),(1753,16175112368),(1756,869291496851218598),(1757,614091105974070521880817033383),(1759,100615985537171),(1762,75264635363083714307678358),(1766,96217939026059),(1769,100615985512601),(1770,127005942538409),(1771,1612380483001057383),(1774,1085481323139948679),(1775,6789226074074862731402),(1776,6752296548333794738314),(1777,6789226076824111595666),(1778,96217938968721),(1779,1819518574713471015),(1780,101167352037523),(1786,824246153319178382),(1787,11745353867),(1788,96217938968715),(1789,1085497268139303088),(1790,1026942225639727261),(1793,1116991675178483829),(1794,124806650757288),(1795,1026919682631073959),(1797,13208413754460539248710),(1798,113643749955257346237980728),(1800,702640708787593232),(1801,13577312603837296934929),(1803,136903225057464),(1805,7932924197298468274200),(1807,968375087236792467),(1808,1040432681274720431),(1812,1040437628540108969),(1814,118760209195161),(1815,511804786775567017320404041085301027045410),(1816,136904500183197),(1817,995410430506762264),(1819,810742502202212376),(1823,8486430115490425069607),(1827,96768767647783),(1828,963853886832238615),(1829,100059182391339),(1830,792729753228730503),(1831,963870386016215063),(1833,1035926881885814886),(1834,1630433370859986986),(1835,14351864145615215878150),(1837,3367548648892260790728930442054176270729756678),(1839,87421510344839),(1841,10884029392041627942946),(1843,231450888945686),(1844,16711614617),(1845,1035886192102858791),(1846,11142869348493644128270),(1847,1441257440988823600),(1850,8486213926217247629345),(1851,106115489980561),(1852,8855473044873370263623),(1853,106115489964177),(1855,120960574898330),(1862,10847144907794660253719),(1863,123617129618052973334986786),(1864,7708226811946639649682388093968432),(1865,87421711753363),(1867,96217939001489),(1869,1914089222441812010),(1870,932341891634380939),(1871,8523413693231168536719),(1872,824255500577259655),(1873,87421711687819),(1877,2028404384168011861222356397809670),(1878,136902151053457),(1879,136905573728409),(1880,9187564043776405405867),(1883,14497210513),(1884,1026939476323311761),(1885,125354862911633),(1887,1026941675816779921),(1889,1396207703839662130),(1890,10670530583),(1891,126458200187085),(1892,136904500289753),(1893,96768768688167),(1894,10671570967),(1895,125359090770065),(1898,136902151151773),(1900,13872496542763753201720),(1904,125358285881497),(1906,136904500175005),(1907,869295895233265820),(1910,120960373178443),(1911,990907380299702411),(1913,15302074513),(1921,1040450275608486038),(1926,119310837670039),(1929,106115490054193),(1938,100615985438855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2393250 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb741ad80ad17b1 0xb6c00380e305b2 0x2b62a58548800f 0x316a071c3ad0329) (w 0x2a216dcc3f047a 0x20021adc0050012 0xd044544365947a 0x20021d6c85510ca)) (q (w 0x27421e1c7fb1c1a 0xafc3c744658682 0x168e3f785698ffe 0x19163ff808310fd) (w 0x2d8a446c12301d9 0xfbc27748bb859e 0x24ae0c08d0a91cf 0x6ec495818118e9))) (q (q (w 0x13d24aac0a50372 0x21fa4b0c32312c2 0x16b44bd49a79cf2 0x133c4588c0893ab) (w 0xb4003806a899f 0x27b62928502805b 0x496092801d0375 0x24be43f892f1141)) (q (w 0x1ae2510ca5f0ef9 0xe141c1804504c2 0x1ebc1a88800948b 0x2c5e09d8e1a9607) (w 0xfec51a8a7b17c5 0x29ee3fc8ef2946b 0x1bf258cc6290f3d 0x14445914b258896)))) (q (q (q (w 0x35a597c7f509d2 0x2f6a59ace31094e 0x355c75b8ecf0fb6 0x2d363ed86d29677) (w 0x3ae2597cb2f0f5d 0x2d8e5828d910a86 0x1df2511c9f11445 0x133c5de4b658ad2)) (q (w 0x1fe43704b698b7e 0x2e561b48eae9703 0x56a5d5c3ef1c15 0x1f820afc15f061a) (w 0x21625ddc7a70382 0x21f25dec7d90722 0x14445624bc1849e 0x2f161278962958b))) (q (q (w 0x2ab25e3c4830ae5 0x129453087a90392 0x2194413889710e2 0x12945b287ee97b3) (w 0x1ffc0e187e296cb 0x2fb6157860297c7 0x2ff640085110f5d 0xd443ea80070fad)) (q (w 0x29847094c09868e 0x1eb2607c8650f32 0xa2433d4c099812 0xa2619b833d185e) (w 0x165a176c11505d9 0x17522cbc2310456 0xc643af4b0b9616 0xa5c494895b0dda))))) (q (q (q (q (w 0x214a18cc393049e 0x93c4744c139a56 0x48c096893a982b 0x30b65d1856e9837) (w 0x127461fc49b14c1 0x6dc0ba893a9883 0x1ea40e487fe988f 0x109445b4c4990ca)) (q (w 0x1092625c85f0f32 0x71c0e4878b0f46 0x36ec14f4c4b9896 0x5e472f8a14989b) (w 0x24ec04888fa98b7 0xa45d74091800e 0x1c49d80910056 0x58c1738ace8123))) (q (q (w 0x60e09b81830666 0x60a271c4e30f29 0x1a920c1c007094a 0x1294080812b116e) (w 0x1fbc03a8baf000e 0x60e00388630306 0x8544ad8c3f0445 0x93c0c181fb043e)) (q (w 0x218c3cc84a504fe 0x1c49d84e3000e 0x1d455640918122 0x10b448d4183855a) (w 0xf0a111c5cf0ba6 0x1d43ff43c384a2 0x71c40044e38f52 0xc64145cf8f96)))) (q (q (q (w 0x60c35645d38146 0x22de19a89d08307 0x2a5a61fc71f09e1 0x3a8452f4c5f8a3a) (w 0x273c5a64c638546 0xeec1df83350aca 0x1bc424e8393094a 0x7241e04c65893a)) (q (w 0x273c3fc87a3066a 0xe4c28a83be98d7 0x31ac1f6856f0aae 0x2d5435686f718ca) (w 0x129400180050122 0x14ec57643ed800e 0x28c52f45158ade 0xfb428a849d18c6))) (q (q (w 0x28e00180050122 0x295c76385530fe1 0x317c051849b13e2 0x8450b40a38812) (w 0x3de1ae80f687db 0x1f7209ec13d138d 0x2e0442f835d8386 0x1f6c2b8856d0946)) (q (w 0x10262b2851f135a 0xd7642f835d0ff1 0x1c2b2812f0811 0x128e0e187288813) (w 0xd744d68a870ac9 0x24ea3f8c0070a2b 0x1f6c51544a38946 0x271e0f78a7e8fb7)))))) (q (q (q (q (q (w 0x87e10f8b0b0661 0x9062d082410ba9 0x285e09881370e51 0x1f9431489c30fc1) (w 0x15bc5e8878c94bf 0x152c32c87dd1d9e 0x196633682970e92 0x297c32c879f0fc1)) (q (w 0x1f8232cc7e50c52 0xe2c7894a7f8bca 0xcd453f865d0c06 0x15bc2848483117a) (w 0x1dc43a4854b0ada 0x1f5c314866d052e 0x19663f28a5f0cb2 0x302453fcd391179))) (q (q (w 0x297c2a587e50cb2 0x276427389be8cb3 0x16ac1a286630402 0x198e33686ad0db6) (w 0x6862b781a10ad9 0x1caa4dfc8050ffd 0x1caa52fc1390266 0x218a543c17702ea)) (q (w 0x293a585c7a7057e 0x2bda5e8ce071c0a 0x3a8c502484b9096 0xeac0064a058126) (w 0x3c341ba400d8752 0x1c2c67043758b3e 0xbe01780728e17 0x17942ee861911bd)))) (q (q (q (w 0xe4c3cf890d0ea2 0x23c40ce831e80e7 0x1bdc19b82e913a2 0x6761c986ad0db6) (w 0x1c8c17786930aa1 0x1124356868b17aa 0x2cda62fc19d0cd6 0xcf42248073083a)) (q (w 0x274c3af88b50c02 0x131435686f7121a 0x179433583930f3e 0x220411b802c883b) (w 0x176430b846909de 0x13ca224c71f0e22 0x12d433e846d0026 0x189455e80d50872))) (q (q (w 0x107c2d688a30892 0x21cc41587010832 0x234438f87111136 0x233c505890d0ea2) (w 0x1e7c26285f709ca 0x94c2f2866b0726 0x16ea06ac7190e12 0x3541eb8b8b0aee)) (q (w 0x19ac48687510bfa 0xad40f285e517aa 0x35644d82bb1056 0x121440089851101) (w 0x15e406a880518be 0x1e5412282ef1336 0xa8c157807317aa 0x226c439882b083a))))) (q (q (q (q (w 0x17dc27286ad0d16 0x19ac1c9879f098a 0x2002039c8a70bca 0x67418f88f11d8a) (w 0x1b6c039833705d2 0xe4c2fb84e50d5a 0x7ec766832280e7 0x215c15181630536)) (q (w 0xdda06ac6ad0db6 0xf344a88d0d19ea 0xa7401180990e56 0x67651982450536) (w 0xa8c16989071151 0x58c4918881114e 0x6760038a33033a 0x674174ce970f55))) (q (q (w 0x676519880102c6 0x28cc400816305d1 0x74408f87ca85d3 0x264395877d036e) (w 0xa8c1ebc1b9013e 0x29b4395441f9002 0xa7406a80230132 0xba420f83d70536)) (q (w 0x20040ce84a510ce 0xe040b18a33048a 0x1c472b40d586fe 0x3642038c1b3035e) (w 0x2a4a0cec63312e6 0x30c475541af95f6 0xf5e08486a085d3 0x38b220fc4971591)))) (q (q (q (w 0xe2c5a144498a62 0x360437080b0892f 0x16ee546856e8163 0x17fa2ecc29319fd) (w 0x108c2b845fd8a22 0x17fe1b4832e8847 0x2b32335c30312e9 0x2f541cf879f05fe)) (q (w 0x1a862df8eb0873f 0x1c2614f8d9b08fd 0x11d42cf46138c26 0x2e8a38ccabf0b7e) (w 0xdf44624a6d925a 0xec425288d7159a 0x2a4e0e281b2951b 0x90457084750c21))) (q (q (w 0x11b255fca270436 0x2164332870f107a 0x86c2528241157e 0x15e40368ae107d2) (w 0x20f60038831144e 0x20c410d848d1a09 0x42c5494abf800e 0x32643cc87ef10b6)) (q (w 0x126455f8097014a 0xda432487b90d5a 0x1c8410d84a5107a 0x289c2bc8cb100da) (w 0x9740f480071062 0xa5402a8cb11b3e 0x1c41885790436 0x86c786835e852b))))))) (q (q (q (q (q (q (w 0x14241af483d95c2 0x20f464c885b15b6 0x15e457083e9094a 0x40400388310436) (w 0x2a4e0e28a54907b 0x4bc24c87ef0f72 0x216468286ad11fa 0xb5430587991082)) (q (w 0x2ebc080883d0baa 0xc0048059009e 0xa5414f8c3d1846 0x86c42f84a50352) (w 0x1c41885790e42 0x1a9404b89f6809f 0x1d3c6258408852b 0x26442c8d050fde))) (q (q (w 0x2dc44d984a5013a 0x175416a87990202 0x13c14d857905b6 0x102600388310436) (w 0x1ee43f785111369 0x4d4090813110b6 0x1e6467d840903d6 0x219c2ea82d50592)) (q (w 0x86c14d8ae107d2 0x1b42bc8b7105b6 0x1c418804f1366 0x1ee414a87ee83d7) (w 0x4d409081311a0a 0x1b410d8007094a 0x1c2c5fb42958202 0x22442c87990813)))) (q (q (q (w 0x245414a893b013a 0x129418b81eb0c72 0xfa439085a90b1e 0x1b42bc8b7115c2) (w 0x13c14d82a31366 0x7ae00388310436 0x1fbc42d810b1619 0x102442c80a51932)) (q (w 0x9043cc83690f72 0x33ec45d82c710ca 0x7ac64289750606 0xa6c16d806d0546) (w 0x16a41f4804f1366 0x12942bc872115c2 0x1c418821b10be 0x7ae28889e4809f))) (q (q (w 0x23aa120ca6111e9 0x14743e585090c52 0xbf413185b2852b 0x1d44320865d0bba) (w 0x199426087610ee2 0x22f447688e1052e 0x89c2f186290cce 0x1f2c22287bb0f62)) (q (w 0x1f2216dc7c50aee 0x14243e282db052a 0x6b42a1851d0a36 0x1f1c28b87c30f7a) (w 0x1ef428b81ad14ce 0x28da14ac7c30a86 0x19742d487c90bc6 0x18a43e186410f3e))))) (q (q (q (q (w 0x14743e585170a12 0x1f1c14b87710ec2 0xa8c4a880fc85b7 0x1f2422c890718aa) (w 0x348c3c58b990ade 0xe4c3d687b916c6 0x150c16d838b073a 0x1b843e382950a2e)) (q (w 0x1f2c333851b0f86 0x12dc42540fd8a3a 0xb6e156878a852b 0x197c1ce8a6d0f59) (w 0x15b407e87c30a96 0x199c07e82970ee2 0x10263e586290f96 0x352a385c3dd1469))) (q (q (w 0x3f43e18aff052a 0x3f43e18a1b0812 0x2efc51142958812 0x1f0c20482950936) (w 0xc1c2b5429581fa 0x20d407e82950f86 0xe444c842958f86 0x6e40b181770f5a)) (q (w 0x35ac3dc84a50f6e 0x19944a3898c8813 0x2643da84a50f72 0x1026204806d010e) (w 0x10243dac96d036d 0x20d66b787b28f77 0x20f6204896d0375 0x1eec41e84dd1069)))) (q (q (q (w 0x102607e840912da 0x242c5b181690f59 0x1f0c1df82bf0f16 0x1ee425282950f92) (w 0x23721dfc4090f5e 0x1eda3ddc2bf0392 0x5a419a8991077e 0x2d8c3d6856516da)) (q (w 0xa5c37687bb0f16 0xa543e487c30726 0x10243d787b9094a 0x190c1dc8604877f) (w 0x20d615f878a8f5b 0x20f61c98b6b13a1 0x210603b8a6f14a9 0xffa42dc0fd0ad9))) (q (q (w 0x1d6c370445588aa 0x3f43e1885b08aa 0x216e07e8571052a 0x15b245dc0fd0ae1) (w 0xa5442d88bb104a 0x187a412c0fd0f86 0x28aa30fc0fd0f86 0xf7607e87c307ba)) (q (w 0x10a44848ec30b49 0x29a425644298842 0x1b6c1ee8d410852 0x3f43e182ef0d5a) (w 0x1edc41287cb0cda 0x1f2430f83bf000e 0x38cc2b643dd852a 0x12bc50f442981fa)))))) (q (q (q (q (q (w 0x1e0c3ac82ef1096 0x1f2c33680070f6e 0xa543e483dd104a 0x15c421483bf01fa) (w 0x391c1c1429581fa 0x1b6c34583dd9912 0x5d40ef442985de 0xedc4ad417582ee)) (q (w 0xa041c1461f92c6 0xee4336c2ef1912 0xbbc46f43b7876e 0x212e127894c904b) (w 0x1dc424485b85de 0xb8c50348bb8f2e 0x2152484c0070796 0x341248ac7c9021e))) (q (q (w 0x5a446b494d8006 0x2292416c6a5105a 0x199c51949b58552 0x93c334827f136a) (w 0x330c01080aa936b 0x279600381b70372 0x286e0fb81f10651 0x24ba515cccf05ed)) (q (w 0x118442a87a900f2 0x1c0358669169e 0x1634370492f894a 0x28de33487a8946b) (w 0x1294003866910a9 0x29b633487fe94cf 0x2832537c66710ad 0x42414a4abf8cd2)))) (q (q (q (w 0xd4e0e0835295f7 0x2282586c30905e9 0x1c5374b378cd2 0x2d146444a6f894a) (w 0x1b944a3893111d2 0x129417783830dce 0x26d453786e5840a 0x1b94427870c8dcf)) (q (w 0xe2c4da80070dce 0x199c45146e7894a 0x1c05885449687 0xeac1944b4f894a) (w 0x170c6d98b4f0752 0x129437382a91686 0x1b9e1e584a48b87 0x126c23e45c38b86))) (q (q (w 0x199e33388a6969f 0x126c1118a510add 0x120c66f806a96d7 0x1294003856f0c66) (w 0x1ac2bb86e896e3 0x2dc44b985551b22 0x1c445b585cb00f2 0x23a436086c50e6a)) (q (w 0xa8c16e80071686 0xb6450d8a6f136a 0x12942e182df016a 0x2eb205ac2a90cce) (w 0x1b842b7860b0af2 0x286c16e827f000e 0xaa425285c305b2 0x229205ac0b514ba))))) (q (q (q (q (w 0x11542b642d98cd2 0x255c2d045c38ae2 0x277449c883e8b97 0x19a40cd8ce90f92) (w 0xf2c52983ab0c1e 0x12944a88d351772 0x2d416c8a6709ca 0x20c5c682f68ccf)) (q (w 0xf241c5845f00da 0xd4c51b82d706e2 0xb644da84a502d2 0x226433382a3016a) (w 0xf5a16cc0b50cd2 0x38b45ae42f7838a 0xbdc3e4853106e6 0x26d413f84a5015e))) (q (q (w 0xa8c05a8a6709ca 0x2cd451b42f78cce 0x183c272889905ee 0x294a16cc0b505b2) (w 0xb6217bc37118a2 0x157431b42d98cd2 0xf3411e856d0ca6 0x5e44f2423d894a)) (q (w 0x112411e851d1822 0x9fc5ae81f11c62 0xb645368ed5015e 0x8f625280b509ca) (w 0xf2c13a8557110d 0x129411e83710756 0x8f605a82d914da 0xa8c49785790b95)))) (q (q (q (w 0x2d413f84a5000e 0x2c443728b3685b3 0xb64373838b0af2 0x14743248c111456) (w 0x26d454c856d0ade 0x7d427280af14ce 0xffa16cc0b506e2 0x139453485711286)) (q (w 0x139476480b5015e 0xb6405a837103ea 0x2a5411e8ee685b3 0x9fc16c8b5d03de) (w 0x2be05a84a5015e 0x7dc0f881f514a5 0x8f476481a6847b 0x2d40578a3709ca))) (q (q (w 0x294c1e483130c9e 0x2d427284a506e2 0x9e459c846285b3 0x2a5473d82d706e6) (w 0x8f425281a705b2 0x2d427280af146e 0x12940578a371d5a 0xe12057c0b509ca)) (q (w 0x2a5205ac39505d6 0x1294003832906ee 0xb6608c806a85af 0x302a194c1f51435) (w 0x2bec724435382d2 0xffe03b80c487af 0x13941698d0d0799 0x117e25280af0f2a)))))))) (q (q (q (q (q (q (q (w 0x1394169895105ad 0x117c25280af0f2a 0xb5e27283290162 0x220a194c4a51772) (w 0x14c45e1831119e6 0xb141688a6d14a6 0xdcc19482d30596 0xb5c25280af0f2a)) (q (w 0xc4c32782d68653 0x1522189c4a50792 0x15bc0db844d01ca 0x287468186e102fe) (w 0xdc4189852d047a 0xb4c16582c514a6 0xb5c25280af0f2a 0x20cc01382a088bf))) (q (q (w 0xc4c28e845f0376 0xb145368a5306e2 0x1e5400382d30596 0xca416b84a5015e) (w 0x117e057897e804f 0x3bc07886691281 0x54c22280310066 0xb5c2848a1d02aa)) (q (w 0x170c34b81cb047a 0xb5c0fd83210db2 0x24c51b860f14ce 0x40414d80af0f2a) (w 0x1aac12f8335130a 0x1e541e6837108be 0x7a44ce84a5015e 0xdc422f809f0132)))) (q (q (q (w 0x1e544d48a6d079a 0x9c19484a5015e 0x28ec38a82248063 0x1c1e683cb0c46) (w 0x9c6d982d7094a 0x9e05787950062 0x1da2018c2a905ad 0x183c55f81691d96)) (q (w 0xcd41b883d70d56 0x2bc3ca83cd1772 0x9c0cd82d7094a 0x183a019c03114ce) (w 0xf241c583a906a6 0xb14529837114ce 0x2bc3ca80330596 0xc4298851d1c9e))) (q (q (w 0x1294003802705ae 0x18d45ac40ef83f6 0x294c1b880ef0c9e 0xcc1658031058a) (w 0xb5c0578795094a 0x26a45d98a6681df 0xbda078c0270062 0xcc1658031058a)) (q (w 0x54e0578795094a 0x266c1c58bc301e1 0x1b4552869d126e 0x28dc0e080ef0542) (w 0x5a4533803305a2 0xc401381530c1e 0x1294057879505ae 0xb2c1898c22804f))))) (q (q (q (q (w 0x1e541378371079a 0x8f401384a5015e 0x9c11e841e8067 0xc425282d70066) (w 0x3be1e684a48067 0xdc41b6826f1591 0x1294018823d01de 0x29b2018c02705ae)) (q (w 0x183c3c28a251bee 0x9141e4838b0752 0xdc401382cb1292 0x1474035823d058a) (w 0xcc29889a9000e 0x1e5401882d305ae 0x30ea013c4a5015e 0x9c575403180da))) (q (q (w 0x219c62287ca8067 0x1eac40081c9038a 0x218c58c8864815f 0x1fbc2b48b9281df) (w 0x1dfc5f1877c81e3 0x1f6a0a9c02710ca 0xd7405841558a62 0x3bc433423d8aca)) (q (w 0xe7411e815501df 0x1f5c2b289ad06ba 0x18141dc89d8847b 0xa5c3a485b5090e) (w 0x2e04767426f804e 0x20c55942a99b02 0x72443042c5804e 0x1d7c3f742d78f4a)))) (q (q (q (w 0xc4e013877885ef 0x2c02194c02711a1 0x71c3c54353804e 0x7243d7436d8f1e) (w 0x1b521b6c36d03a2 0x7660eb81d903aa 0x29121b8c99910c9 0x107e11782ef066e)) (q (w 0x117e2208ba31ddd 0xf2c1518a3f0371 0xbbc1438af488c7 0x38fa243c027173e) (w 0x121a252c5f100f2 0x6e40dd81630202 0x9c1e044e580da 0xeee01383ba8783))) (q (q (w 0x19022b4c0270c8d 0x9c32145cb804e 0x180e01386028be3 0x1802302c0270cc1) (w 0x9c32e4601804e 0x188e013865e8c1f 0x1a921dec0270779 0x9c37a4635804e)) (q (w 0x190e01388c48c83 0x1e1a323c0271191 0x9c14b4653804e 0x197601388cc852f) (w 0x1e0a32fc0270d59 0x9c4674661804e 0x199601386648ccf 0x235a334c02711a5)))))) (q (q (q (q (q (w 0x9c618469d804e 0x1ab601388d48d4b 0x3382360c02711c1 0x9c47846c5804e) (w 0x1b6601389288dab 0x253a372c0270ef9 0x9c4ad46e7804e 0x1b0e01386c28dd3)) (q (w 0x258a37ac02719c5 0x9c35e4715804e 0x1d3e013874e8d7b 0x59a3b4c0271321) (w 0x9c4e24167804e 0x30e01380c28ef3 0x30823bec02713b1 0x9c4ef4783804e))) (q (q (w 0x1e1e01388748f0b 0x2ab213bc02704ed 0x9c52c4833804e 0x21d60138ae8907f) (w 0x2db2441c02712bd 0x9c34d4887804e 0x23160138b9e8d37 0x2082464c0271411)) (q (w 0x9c4b74821804e 0x233e01388f8919b 0x2c8a3b5c0270ed5 0x9c2fa48d1804e) (w 0x234e0138ab68beb 0x242a46ac02715b5 0x9c20a48d7804e 0x23860138bdc882b)))) (q (q (q (w 0x1ac2478c02717bd 0x9c11946b1804e 0x23e60138af88467 0x2b32485c0271441) (w 0x9c5974929804e 0x24e60138ace925f 0x60a471c02711c5 0x9c5e24183804e)) (q (w 0x1076013841c9293 0xf0a0d7c027035d 0x9c5f643c3804e 0xba601382e8929f) (w 0xe7a18cc0270631 0x9c3d6439f804e 0x255e0138e908f5b 0x187a41ec0271079))) (q (q (w 0x9c425461f804e 0x216e013885a9097 0x1a3a013c0271059 0x25643cc468f9156) (w 0x22ae1c88928905b 0x11424adc3931251 0x114600480050a32 0x279a4afc9310cc1)) (q (w 0x14742e1496383da 0x25be19f89288b87 0xdd24c2c95f0645 0xbbc2bc87630b7e) (w 0xdd64aa81290202 0x24ac1ba8e9705c9 0x16fe00181ef03e6 0x2e16682c70015))))) (q (q (q (q (w 0x241c43282cf06e9 0xa8c431895510b2 0x217c2df800b0f32 0x7ec73386608017) (w 0x264080800b053e 0x33f4675400b9bf2 0x2e0058c711276 0x264a163c39d0ed1)) (q (w 0x58c3b4417782ee 0xa8c1778276859b 0x1ca474b8acb02c6 0x10240e6873f067e) (w 0x9de09c81290266 0x25b40e88a05001d 0x4cc09c82771b9a 0xb9421287b284ef))) (q (q (w 0x7a40f38b4903a2 0x324c0ba8d25103a 0x5d604f80990126 0x140c074874d1a49) (w 0x5d439f84090a3e 0x6ec0498099013e 0x772074c277036e 0x190a0bacd0f1326)) (q (w 0x15dc74d41e985de 0x316467f42778cca 0xc00382d31af2 0xe4c30c860e86eb) (w 0x15dc1ba886111be 0x19943b887510bba 0x97412d85f3052e 0x102613882450bc6)))) (q (q (q (w 0x114c4fd8adf0a91 0x16fe02c800904e2 0x183a30cc27104ba 0xdd431488630726) (w 0x96c12e85e30be6 0x102414b877104e2 0xf6c22b8b5e86eb 0x1864138858b13f6)) (q (w 0x10241ba88a7132e 0x18241af886886eb 0xa7c5d784fb0dae 0x86c3908ae10352) (w 0x96c02a80090af2 0x1b1c32f405584e2 0x102619a840c86bf 0xa4e52782930d41))) (q (q (w 0x183a22bc82510ad 0x13ee1c982970ee2 0x13ea2ecc5d90b41 0x219a22bc4570c52) (w 0x287c1c18335081a 0x183a206c2ef1912 0x215c42285f10812 0x1d643b8840d184e)) (q (w 0xa5c36d868b117e 0x7ec22b865f0cc2 0x17642d486091af2 0x152402a84af0526) (w 0x178c22985f30b7e 0xdd42bc8997048a 0x974138825b00b2 0x25c412e405584e2))))))) (q (q (q (q (q (q (w 0x15413889fb0922 0x1f8435687de80ab 0x9c402a85f284b7 0xa8c1e58a6080ab) (w 0xdd63a8866484e3 0x141a204c5ab1b0d 0x2112206c84505de 0x114e430886318ae)) (q (w 0x1f2442a833f03d1 0xbbc49c445790ca 0x13ee29c85008923 0x152c42b8b330fa9) (w 0xd3461245bf8a3a 0x22f430785cb0a9a 0x201c1ce8c271666 0x215c3ea8509108e))) (q (q (w 0x176614b87710ec2 0xa5428b8b9910aa 0x213c2df851d0a3e 0x33d454888088b7f) (w 0x2a7450e45f39b32 0xfac4244609909e 0x94c008847312f6 0x1fa41c388090f2a)) (q (w 0x15240b1818102fe 0x12bc1f48807109a 0x18243ea839d10a6 0x15543db88150fda) (w 0x213c50e8531088a 0x197c34586890faa 0x2354194871f09e2 0xe1e2df806b0a12)))) (q (q (q (w 0x20241f5c09f0f29 0x14c0b1817f0fd2 0x197c34581bb036e 0x40429884e908e7) (w 0x11ca1c3c5bf070e 0x37ec42a44738202 0x183c15185fb0bc6 0xe8e2d483a316fa)) (q (w 0x2c44298b1910a9 0xe9c36f4609909e 0x2b041d18609074a 0x11cc3f684e90216) (w 0x1f544278807109a 0x1d842e582310ee2 0x16fc0358c27052e 0x14241c38857117a))) (q (q (w 0x1f541ce86088747 0x1bea1d2c38710ae 0x16e413283f502da 0x1edc1a685d90d02) (w 0x1c041ec873b074a 0xe746cb860f0a9e 0x1f544238807109a 0x8c432f868b0ee2)) (q (w 0x172c46a8419117a 0x309c14b876110ae 0xe8c27884b1070e 0x1ac28483290e3e) (w 0x1f40da43878b7e 0x12c44c3897b1cae 0x2354278841907e2 0x6d6194871f0d12))))) (q (q (q (q (w 0x21543cb88bb17ed 0x1fb442780b1160a 0x1aba1d1c8490e22 0xd5436f86dd11f2) (w 0xfbc50f86c105d6 0x21240da83a309da 0x201c42683b10342 0x1dc419487ed108e)) (q (w 0x172c11886610eb2 0x22f431482970ec2 0x147c03581490a12 0x11141c3852f1746) (w 0x21520dac84f1582 0x213c21288531736 0x18a41c381b5108a 0x365c592860e836b))) (q (q (w 0x52c0d943558c52 0x1e5c41785f9038a 0x36246c682cb10aa 0xea4629860f079a) (w 0x1edc13583c90716 0x1dc434485cb036a 0xca419a86910ec2 0x18e431488bd052e)) (q (w 0x52e3f683870a12 0x2a4c0b189f91091 0x12bc06b879716a6 0xca4344871f09e2) (w 0x1ac727855f0f6e 0x147450e852d0a62 0x1424427814b10ae 0x12f20a5c7ed070e)))) (q (q (q (w 0x5e42a4819301be 0x2e8c616844d08b2 0x147c2978ac10a52 0x6d61c3814b109e) (w 0xe8e1f384591571 0x134c66180b718b9 0x6dc1d183e10a2e 0x155c54c856f0372)) (q (w 0x213c0da80b782f2 0x19820a5c14b070e 0x18a42e541b58e3a 0xe9e0a58a68874b) (w 0x17cc42781a70a89 0x363417c81ae87b3 0x120c42b83d90546 0x15bc0d384bf10aa))) (q (q (w 0x211c40389f30712 0x2c6c3db41af909e 0x213c0d787970396 0x1e5a0d7c3a70faa) (w 0x6fc0e087b71d9e 0x1f5442781af0fda 0xbe659c8da6835f 0xf662a58b3310ad)) (q (w 0xe9c17c87d5035e 0x23ca17cc1af109e 0x63c21580390176 0x112429883730ae2) (w 0x1edc0d783d90177 0x1f5417c87970396 0x213c45887da85f3 0x6fc3db81c10f2e)))))) (q (q (q (q (q (w 0x1e5c42781af169a 0x1f540df87b70382 0x1bb20d7c2f90fda 0xbe61dd81bf852e) (w 0x1e5c0e68ef30f6d 0x1f540d78845039e 0x63475f41af909e 0x2fc56b40f981f2)) (q (w 0x2fe01b8ba300ce 0x6ba0c6c14b0ad9 0x56a0c6c18d0aae 0x19e0338ac101f2) (w 0x15b207cc18d12b5 0x12546c841af9b1e 0x6be0d78ba30abe 0x183a1d3c14b1561))) (q (q (w 0xe0a1ecc6ef12f2 0x24dc33343f181aa 0x11ce1c887688893 0x135c0ae823f1639) (w 0xc7c746831c847f 0x121e24388d2897f 0x135e3e181cd0fb9 0x33ec53281cf1809)) (q (w 0x7e46f3862089db 0x1eac0e787e48a53 0x164c2d288608abf 0x1c442d4868f17ee) (w 0x197c19483530d8e 0x122c41885f714c2 0x25940d945b98f32 0x12c426286c08b7f)))) (q (q (q (w 0x17ce1f48bf68bb3 0xed41228c610639 0x1984498899b118a 0xc761778667126e) (w 0x1982182c30505e9 0xbbc1ee45f98eb2 0x27c10e82a087bb 0x2c541878bd0843b)) (q (w 0xb2616782c91426 0xca2167c3410779 0xe4c535430f961e 0x298c4bc86668c13) (w 0x7dc1c98cfa8c33 0x99a350c1f503e2 0x3b64285850d0676 0x21ac40c857d11d6))) (q (q (w 0x199c4bc88bf0b56 0x1cd4331866513a6 0x3a8c4a942678cc2 0x1abe54889528cc7) (w 0x290a36bc38b1631 0xc4e18986dd866a 0x7446df866314c9 0x7c41ef81f709ae)) (q (w 0x1f0c1f283e303ea 0xc4e0df831289af 0xcd46df81771bbd 0xafc56c82f90fba) (w 0xc4c3ca8de50f46 0x7dc0f88cfb0726 0xbe20bbc13b03ea 0x126c1518d15066a))))) (q (q (q (q (w 0x161c390860d1b66 0x33ec1c9858b0b12 0xc4e0fa81f703e2 0xab430a84ab14c9) (w 0x7d40f881f70546 0xbe2331c58b0b12 0x7c467d86630dba 0x1e5236ec1f503ee)) (q (w 0x5dc44c86dd0626 0x7dc0f88cfb0726 0x22620bbc13b03ea 0x2442189c2af0cc6) (w 0x36ca331c58b0b12 0x12ac3e846dd8546 0xd740e38c4b0f86 0x7d40f88cf919f6))) (q (q (w 0x12ac17046ef83ee 0x7d40f8860d1b66 0x2e122c5c58b0b12 0x7c40fb8335139e) (w 0x14c42c6473b83ea 0x1cec4ad458d8f02 0x7dc0f88cfb062e 0x102444a473f83ea)) (q (w 0x35ec44c81fb1942 0x1b9419a87350dba 0x1c8472989290cc2 0x1cfc42785890b0e) (w 0x7dc0fa8cfb0726 0xc4c372440983e2 0x33ec1c984090f2a 0x10260fa81f703e2)))) (q (q (q (w 0x1f0c26b81c719f1 0x135e0fa81f103ee 0x16cc39fc5090b95 0x2e2c2ec82eb0ada) (w 0x365c47c86210a96 0x135c5fd889d1c06 0x28bc44a85770726 0x33ec43588190b12)) (q (w 0x19843ac88bf0812 0x205c33389791496 0x1d360f881f703ea 0x15c42ab84ab09d9) (w 0x99c28488990ada 0x7c40fb8629117a 0x163444e840903ea 0x33ec3a6884f0e76))) (q (q (w 0x7c40fb81f5102e 0x16840fd8c8884cf 0x2244390884f0e76 0x33ec2c4858704ce) (w 0x24c40fa81f703e2 0x68c4c142678cc2 0xfa42ab83210ae6 0x167c67c835d03f6)) (q (w 0x329c07488790b42 0x213c20485891122 0x33ec39d88bd0a12 0x7c4571889d0b0e) (w 0xeea074c1f703ea 0x3b6444c86dd0d42 0x22fc67d873b01d2 0x199438786611262))))))))) (q (q (q (q (q (q (q (q (w 0x7dc70182970dda 0x2b8c44e81f103ea 0x2f1c3d640e984ce 0x22643e185ab0a3e) (w 0xd7437781c70aae 0x1c84729817719f2 0x2b8c701889d01d2 0x199445f89d304ce)) (q (w 0x33ec2c485870cc2 0x10240fa81f703e2 0x1cec1c982f881d3 0x33ec07487950626) (w 0x5de0fa81f703e2 0x36bc0d1c3350ebd 0x1aba133c1f103ee 0xd74276899f1e4a))) (q (q (w 0x7d40f883df03ee 0xbe620483e507c6 0xf7c4cf8c5b12a5 0x99a1aec3e507c6) (w 0x1e5418982970dda 0x7dc0f88cfb01d2 0x87a133c17703ea 0x16245fd85870256)) (q (w 0x5ec07980e2843f 0x71c3e1821f103a 0x33ec204835d19f2 0x155c0fa81f703e2) (w 0x99c2c5817705f2 0x1b5c0cb421f81d2 0x33e40e48a6500ca 0x22545fd8dd3113a)))) (q (q (q (w 0x1624001817d09ae 0x7d40f8840919f6 0x87c17c855703ee 0x3a40bb858b1132) (w 0x5de19a8d7a81d3 0x3a210fcb071139 0x15f442d426797d2 0x1c427886b1032)) (q (w 0xf7217cc0e9112a 0xf2c189c3350716 0x120c45a82a3079a 0x1a4c3ee85570ade) (w 0xbbc32f86db0d16 0x213c44a82f90f2a 0x3a43318899000e 0x7c42c38bac85f3))) (q (q (w 0xd7607480070b12 0x7d40f882f919f1 0x125c51442f983ee 0x2d1436143dd8ed2) (w 0x1b6c17c84e51912 0xd7472982050cbe 0x7dc0f881f504fe 0xd760748007109e)) (q (w 0xf7632f86db07b9 0x4044918163109e 0xd743ca80a50376 0xbe617c80e9000e) (w 0xbbc47a8b410db1 0x197c363884f09ca 0x22543ca80e9000e 0x213c10284ea86bb))))) (q (q (q (q (w 0x7c41ae8cf90106 0x197c36381f703ea 0x21e407480070f2a 0x22421aec89505f2) (w 0x16242c3835d175a 0xd76074800703e2 0x15c45ff851f06ed 0x11b45fb848314ca)) (q (w 0x199444c83e90e1e 0x161c0fb82670b3e 0x1c2c481f503e2 0xd7417c887901d2) (w 0x97414c440995c6 0x3a41ae81f505a2 0x26842848b508533 0x12b42458bf70ae2))) (q (q (w 0xac01282990f46 0xf7c1f484110006 0x16ac2fb80e907c6 0x10247298ae3113a) (w 0x7c40fa82f910f2 0xa5c5a8402b83ee 0x12b424585710a12 0x3a41f183df0f46)) (q (w 0xbe443c8ae3113a 0x278c14e42998bee 0x4b40ab89530112 0xb441bb8c1d0246) (w 0x16ac015829917fe 0x1c1f283e307be 0x2b8c44e80e906ba 0x7c40fa84091ca6)))) (q (q (q (w 0x99c1ae402b83ee 0x22401588988113 0x152c1c586188057 0x147c13d856d1cee) (w 0x7d40f881f7123e 0xd7417c887901d2 0xac03680891132 0xb340dc4123912a)) (q (w 0x281c5ff838b04f6 0x7c40fb812306ee 0xd74003884f03ea 0xbe443c8ae301d2) (w 0x34ba015c02b00da 0x48e01582f90b0e 0x13cc3fc81011bc9 0x29942b885090ca6))) (q (q (w 0x213c0448899018a 0xfbc330871d06ba 0x48c7298cdf0906 0x7c40fb81f5102e) (w 0x1c332870f10f2 0x31617c802b01d2 0x15c4080850911a1 0xf7c13d84ad0376)) (q (w 0x205c17c887907c6 0x7d40918e530056 0x1b404481f703e2 0xb3474b40c5818a) (w 0x39dc1c58007109e 0x55e074835d018a 0x142430e80d9043d 0x4643298b2109ea)))))) (q (q (q (q (q (w 0x2ffc19a815719f2 0xfbc0448899018a 0x1c7439a81231ca6 0x205c32f86610db6) (w 0xbe443c835d0056 0xf940748007109e 0xae0fb81f103ea 0x2260158ee106c5)) (q (w 0x1c5c38280a317f9 0xa2c2c988f0818b 0x184212824f09c6 0x13d40628aa90ffa) (w 0x1c744a387cd09e2 0x19843328ad90e92 0x4043ca82ad052e 0x1c3f780e5095e))) (q (q (w 0xac3c787f50ff6 0x3a42208c3881d3 0x198438e84f507d2 0x3adc08084af0fea) (w 0x198438e84f10a12 0x40425787f50e0a 0x3140da84f081d3 0x12bc08080e91552)) (q (w 0x15a2074c7f501ca 0x2c0c2d484f10e36 0x3140518bf51002 0x12bc0808aa9027e) (w 0x1fd400387ef01ca 0xd4c3ff40c581d2 0x200c241849b1882 0x25aa091c0070f2a)))) (q (q (q (w 0x17433084810e3a 0x5820abc4311366 0x133410b83270072 0x12540d6849d0b4a) (w 0xfa409188030b52 0x1c7427884f50a12 0x1c140ab812b0cc2 0x3943fa80e9018a)) (q (w 0xe60158101095e 0x1c5c27e81ad13d5 0x39401c84f9152e 0x2f4c58140c58056) (w 0x1c5c940e9866a 0x12741b685a301d2 0x132c2648a570ad6 0x4bc00387ef018a))) (q (q (w 0x39401c84f9152e 0x1c2c21e89e08073 0x71c31a40c58056 0x1b4045893b0f66) (w 0x1c07281010902 0x3a609784f9152e 0x48e27c802b1995 0x1b401c81010c69)) (q (w 0x55c0c989ac82af 0x3a400380530096 0x48c26484cd0072 0xcd415186408247) (w 0xdb40abc9a50536 0x30640ef893b014e 0x394080806d0246 0x4bc27c8a97000e))))) (q (q (q (q (w 0x18d2074c03901d2 0x3a4240412380ea 0x48c220800e81d3 0xdb44fb82948247) (w 0x3a40038123036b 0xe427c8a97025e 0x3002091c10101ca 0x1e5407284f9152e)) (q (w 0x29a091c0e90246 0x30640ef893b02ae 0x6d4091806d00ae 0xe400380e50202) (w 0x3a409784f9152e 0x1e544428b748247 0xcd423f8c87093e 0x13e454b80071276))) (q (q (w 0x1ecc0e3803301ca 0x1c07281011276 0x4bc27c8a970072 0x48e07484410246) (w 0x48c4d2844101d1 0x3a607284f9152e 0x1c74278849d02c9 0x174c3ca86350cc2)) (q (w 0x4fc05183ed005a 0xe407284af0202 0x23ec00740a381d2 0x24431a818300da) (w 0x48e37581d30df2 0x1e52019c033190d 0x28c09580330246 0xce01c80e50202)))) (q (q (q (w 0x1bc2051c4710ad5 0x15941b68123893a 0x128c627800e825f 0xcc0e4812f0256) (w 0xe400380e50122 0x155c0d040338056 0x4be3f8812b8056 0x40431a806d0901)) (q (w 0x110401c8aa9025e 0x1562019c0e90066 0xe63f8817d00ca 0x12bc080830f0059) (w 0xce01984fd07d2 0x8401485410901 0xce01980e5028e 0x1e843c8885b0f4d))) (q (q (w 0x6bc39440658f36 0x10c400786350382 0x4040368021012e 0x3a6015803301ca) (w 0x13f407481ab08fd 0x28a074c02b0066 0x4be01584b7035a 0x4bc0108eb7014d)) (q (w 0xcc27e84f901d2 0x15c426481ac8043 0x200a053c02b0342 0x6ac019802109fa) (w 0x4ba074c02b0066 0x13f401080e9013a 0x27ba010c03309f2 0xac019c1ad098e))))))) (q (q (q (q (q (q (w 0x50c48c86d281d3 0x15c2097c02b01ca 0x28a09fc0e909f2 0x4bc05080291542) (w 0x3a401080e5027e 0x39465e856a8053 0x2a8401080290276 0x84014813b01ca)) (q (w 0x1ee40f588668043 0x28655382e48053 0x8601580330041 0x2e1a019c101061d) (w 0xac5b140a38056 0x197c2528c6e81d3 0xac1f3412f8dd2 0x50e01581ac827f))) (q (q (w 0x2bf20a3c02b0a85 0xac50e41578056 0x60e0158ac082cb 0x18ca0d5c02b0a31) (w 0xac5cc41ad8056 0x74e01588b0836b 0x30420efc02b1745 0xac48941eb8056)) (q (w 0x7d60158d4083e3 0x2f6a0fbc02b1285 0xac67b42178056 0x99e0158c34843f) (w 0x38c213dc02b1d9d 0xac75d42998056 0xbe60158306859b 0x1b82183c02b1401)))) (q (q (q (w 0xac6fe435d8056 0xf7e01589f286ef 0x36421f1c02b0849 0xac56443e58056) (w 0xfb60158c2287cf 0x124a204c02b085d 0xac4b944118056 0x10be0158bf8884b)) (q (w 0x288a06bc02b01ad 0xac267443d8056 0x124e0158c0688e3 0x1efa24bc02b1669) (w 0xac59d44a38056 0x108e0158422894b 0x32da264c02b16d1 0xac00644cb8056))) (q (q (w 0x133e0158c4c801b 0x68226bc02b1859 0xac05841a18056 0x13b6015870c8163) (w 0x69a0cec02b0339 0xac5b741a78056 0x13ce0158ef289e3 0x552154c02b0551)) (q (w 0xac6d341558056 0x116e015845a89f3 0x114222fc02b08bd 0xac1d144518056) (w 0x2de01580b68747 0x19a05fc02b017d 0xac0d740678056 0x13f60158ee4835f))))) (q (q (q (q (w 0xb2228cc02b153d 0xe541cc402b8056 0x5b40b586d90ce6 0x7f4101849105de) (w 0xf34686821e82d7 0x2cfc58c421f92a2 0xe562978b808593 0xe663f785a3158d)) (q (w 0x2af2209c4f70825 0xf54619437586ea 0x13de330875907a6 0xf443ca824f0be9) (w 0x84781454387aa 0x5ec0ca45599652 0x107c5e4457d83be 0x290220fc39313a2))) (q (q (w 0x161e2fc83d307aa 0x15622c4cb83044d 0x17e4312458b8a3a 0x90a2c6c3d307aa) (w 0x74c4a242438722 0x150c43745f98ab2 0xf0456a81b28a87 0x21ca319c6f70932)) (q (w 0xdd443844f789ee 0xf444378579149e 0x211c2a1821b07aa 0x11721bac4f70b0e) (w 0xccc32581010a3a 0x166c45681fb0b52 0x1c7c17386270e6a 0xca42c686c10cc2)))) (q (q (q (w 0xf541e7837510da 0x161c42384f707a6 0xf3e085864086eb 0xf462b280e906d9) (w 0x1ee43cc81c50fdd 0x168c47043d386da 0x1014329806a87ab 0x12ec33a445d87d2)) (q (w 0x15dc2fa84330a92 0x51a27bc0050b1e 0x7344104543956a 0x215423288a88b0f) (w 0x105c2e5458d90ca 0x19e220bc5b10b2a 0x1c4a883cd09da 0x119c2b9464185a6))) (q (q (w 0x144a233cb09176e 0x16ac2b4436786ce 0x76c593881e8a27 0x1a24194457383aa) (w 0x198e1ba89008ca7 0xfa41fa82110059 0x1ce43b585bc8423 0x166c10886770ce6)) (q (w 0x32c4d18de903f6 0x51c27f421186ea 0x166e1668c4887eb 0x16f62ac8525046d) (w 0x221c11786a51191 0x1c432877f02a6 0x197c08486f710aa 0x1ffc44b88270d3a)))))) (q (q (q (q (q (w 0x24a233cc3750fc6 0x2a92350c8650efe 0x54c38a86890506 0x1dfc3f187ff0652) (w 0x2a92357c86517c6 0xbac130822f0ee6 0x1c5435081530d12 0x209c194869d0daa)) (q (w 0x1dfc3f187ff112e 0x54e1ba886517c6 0x5fc0b180cb000e 0x58c16346c382f6) (w 0x1b0c42a817b0fc6 0x70427987a88d87 0x1b4e3f187ff141a 0x33a436a46d78aae))) (q (q (w 0x22a236ec0070efe 0x156c20488ef06d2 0x1f8c07183930a96 0x1ffc33389370486) (w 0x31cc06e82e70d86 0x219417980050012 0x2ea2179c99f000e 0x15f4204c7e30da6)) (q (w 0x3741738159006e 0x1ffc002800918e6 0x6dc3ff8119006f 0x140048c730d86) (w 0xbd40f783030e8a 0x3741798855060a 0x222c002800918e6 0xc0c1e4845681bb)))) (q (q (q (w 0x222c18282f5122a 0x2bbc23742f381ba 0x175c6e28663064a 0x181431688a90bce) (w 0x209c06586231b2e 0x140048c73112e 0x94c00388650726 0x2a6c221446f914a)) (q (w 0x237c237854b0a92 0xa5c19487710e22 0x3ac00482e70d86 0x1c432888b10fe) (w 0x267c3ff444385e6 0x1e545f08689122e 0xbcc00388650886 0x21fc44580dd0f92))) (q (q (w 0x1e54180886881bb 0x15e40d488df1a9a 0x26f424688650b1e 0x31cc1738317000e) (w 0x2702179c0050012 0x140c2848abb075a 0xf2443243018762 0xc1417a83030602)) (q (w 0x2463980dd05e6 0x2f3206ec0eb000a 0xb9c68b8aaf02ae 0x3ac06e86671416) (w 0x55e002800918e6 0xc8c6f382090cf9 0xbce1ba81191642 0x54a180c4090ffd))))) (q (q (q (q (w 0xec6065815399d2 0x171461e81df17d5 0x1c8410d8ae110d2 0x10262bc80090352) (w 0x24a4221c1c70f91 0x2f346e2833506d2 0x1ffc20486671416 0x1b643ca897d0762)) (q (w 0xb9c45288650726 0x374002800918e6 0x351a237c0eb0d86 0x31244e38bd70d3e) (w 0x1ffc08c806d012e 0xdc3e4448d83e6 0x7ec15182e51106 0x9742468c3d053a))) (q (q (w 0x4640f781f30606 0x11bc42a830505ea 0x1b643ca897d0ffe 0x31cc17388650726) (w 0x37445280050012 0xde0ab888b0d86 0xc1417a83030791 0x18d201bc037000e)) (q (w 0x132a06ec7ff0dae 0x1f240e285bf0a12 0x7ec4b041579116 0x46424083e9187a) (w 0x25d442a82ef05eb 0x1403685410cea 0x222c07584af0012 0x1b0c4be87ff0976)))) (q (q (q (w 0xbd442a430381ca 0x142a0867512ea 0x222c07584af0012 0x3944be87ff0976) (w 0xc1617782f58d86 0xfa4624841108fd 0xe0434486ad0362 0x30f427b832903f6)) (q (w 0x215400389751142 0x14dc45282f5060a 0x1ffc07584b90012 0xc0c07286c312fa) (w 0x17fc31488a885eb 0x1b0431a810b0f92 0x229445087ff0aee 0x12bc00389751892))) (q (q (w 0x25f425d888b01d6 0x25c18180e50d86 0x6840ab430585ea 0xc0c25c84af01ba) (w 0x46417a80970f52 0x25f43ff830510aa 0x12ec44580e50d86 0x1b465c84e281bb)) (q (w 0x23d20abc0dd0f2a 0xbd63ca88a506be 0x55c06e879514c2 0x55c06e82f48607) (w 0x1b641c5827082af 0x21541778157114a 0x3743ca8303000e 0x7ec08c8b5682af)))))))) (q (q (q (q (q (q (w 0xfa427587ff09ea 0x11f423c806d012a 0x1ba2138c4af0a82 0x19944a384eb0192) (w 0x251c13840c986ea 0x229419486650e3e 0x12ec44580eb01ca 0x55c20880dd0f2a)) (q (w 0x37d43ff40dd8972 0x32c27580c900da 0x251c4528897104e 0x237c17586c30cca) (w 0x3122075c00710ca 0x2a244e88157885e 0x4c4090833502a6 0x7ec199832d16ea))) (q (q (w 0x219446f82e701d6 0x35340658009000e 0xa5c3b086ed0f2a 0x209c42587fe81d7) (w 0x2192138c375112e 0x19944a388df08c6 0x1b0c45286d90716 0x215417782710f2a)) (q (w 0x22943ca8d4d01d6 0x30f40fd898481d7 0x244be80a50202 0x9c617780eb0d86) (w 0xc8c00a81570c69 0x19ec72b86611262 0x209c1d6833d066e 0x21943ff8317112e)))) (q (q (q (w 0x92c17781e906ea 0x11241c28383114a 0xe4c13882ef0202 0x71c539415790ca) (w 0x2c3401b42f58212 0x1f2419f82f48607 0x21940ab80ed01e6 0xc5c18182710ffe)) (q (w 0x7a20abc6c301ba 0x3b407987c90212 0x1b0c06e83170606 0x307a17ac2710ffe) (w 0xd1c45485af0e62 0x3cc3e482f5066a 0x37436180ed01ea 0x3ac0ab83170606))) (q (q (w 0x13fc23b8c3a81eb 0x152421d81ab08a2 0x14842d781df04ba 0x1f240a083471152) (w 0x1b0c06e8009000a 0x3ac0ab8271062e 0x320a0c33501ea 0xcd40a083c90ea6)) (q (w 0x4040f4815701d6 0x19e445240f581ea 0xc4552414199d2 0xca43348689048a) (w 0x222c08c8ba88063 0xc5c2bc80310b7a 0x5043e487e305de 0x1ffc07a86d319d2))))) (q (q (q (q (w 0x3ac065800504e2 0x3ac47b83b08063 0xc442a80070d86 0xa74654848081eb) (w 0x1ab43d483e9012e 0x353c0b881fb0422 0xa8c117833511ae 0x225c41386e51252)) (q (w 0x21941c988f70ffe 0xa5c3768577000e 0x1d4439b88a51142 0x215407a84090cca) (w 0x1b0c06e80eb0062 0x5062cd844281bb 0x21943ff80f501ba 0xc442a800711ee))) (q (q (w 0x2cc2018c6c301d6 0xc0c36e86371806 0xde17380370612 0x188406ec5771149) (w 0x3ae45086671416 0x15d4319875d0c41 0x86c7108d05066a 0x71c37a879501d6)) (q (w 0x222c43f87c90216 0x2f2a075c00710ca 0x20430e80f58cfa 0x143c288873702e2) (w 0x199434e8635061e 0x209c45089a711a2 0xdd4085887f112e 0x20430b80f482af)))) (q (q (q (w 0x143c288873702e2 0x1a7431a830f01d6 0x269c0ab88d10cca 0x209c06580051142) (w 0xdc018887f112e 0x1f240e3888b0216 0xdd400388650ffe 0x71c37a87951b5a)) (q (w 0x21fc00287c90216 0x219444587ff0062 0xc2c4d140eb800e 0x155c076819501c6) (w 0x1b0c065815301e6 0x38e0908007006e 0x3aa033c0bf00cd 0x34c462e40bf81c6))) (q (q (w 0x3cc2ab819300ce 0xb3402840678012 0x64c07282790a92 0x3cc2ab8067032a) (w 0x1ea2028c6c30602 0x1a244548a93092e 0x21fc08c83290c8e 0x1a72033c85505de)) (q (w 0x19c36980e399d2 0xbbc08c80510f92 0x1ffc01880bf10aa 0xe2c1c140519116) (w 0xa6c1d083c480cf 0xcd41e889d0817f 0x54c0768e1f01e6 0x240038b7510ca)))))) (q (q (q (q (q (w 0x12ec01b86c30196 0x39614b86ed00a2 0x2a4c3f180e90f51 0x1ffc3e4810911fe) (w 0x3ae42a83290d12 0x1ea43ca838b1ced 0x54c59682c50daa 0x223407986d319d2)) (q (w 0x39442a82ef01d6 0x1b0c06583290d12 0xdc3ff803110fe 0x262c01bc0510976) (w 0x267c01b40518d86 0xf241fb800c81cb 0x4043218457066a 0xbbc02886c3036e))) (q (q (w 0x3601b80e510aa 0xbe1ba802f0165 0xbc2418a8f09f1 0xce445483cd0546) (w 0x115c32383350686 0x1b444587a90c86 0x6e46388e970202 0x225c41380cb036e)) (q (w 0x1a44018887f0d86 0xbbc02887c9052e 0x1f8c01b80e510aa 0x3a5c3d4402f801a) (w 0x343f1802f0396 0x1443e480370d86 0x7ec6d5883a801b 0x6dc63881010646)))) (q (q (q (w 0xdc01886c3000a 0x215417786611262 0x36006879501ca 0x15c42b6855d0285) (w 0xde1ba8792805f 0x19f2000c3750001 0xdd433f405186ea 0x3961ba87008167)) (q (w 0x19da075c3750ce5 0xdd437e40f386ea 0x4861ba85ec81eb 0x30a20abc3751849) (w 0xdd40ff419386ea 0x7fe1ba85b28357 0x396a108c3751c5d 0xdd403d425d86ea))) (q (q (w 0x6461ba819080f7 0x59a138c3751cad 0xdd432d416786ea 0xbd61ba883284f3) (w 0x2322180c3750c61 0xdd4379430386ea 0xc261ba898e860b 0x212185c3750909)) (q (w 0xdd420e408586ea 0xba61ba82e8865b 0x216a038c37500e1 0xdd4425433986ea) (w 0xd561ba83548687 0x1f8a0b5c37502d5 0x4f453a435f839e 0xdd60cd87f0827b))))) (q (q (q (w 0x351a1c0c45b09e1 0x1c1bc43a19c9a 0x2e18b800a86f3 0x15121d8c19b0f09) (w 0x69427543d1800e 0x86c1c987951292 0x21945d788a503f6 0x19944a387ff000e)) (q (w 0xfde24e847c834b 0x69452d87a90116 0x1c43289db0ffe 0xc4220865f0932) (w 0xe422f80e28063 0x1ea404584a31166 0x11043ff8aa914b6 0x197c24c800710ca))) (w 0x1d0c01880210202 0x63 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,1581239),(5,69823399047483876339875895),(6,16107331696),(7,657604719695413264),(15,708171223601783476480765640736),(16,14161666199),(19,5756032695184392445974),(20,74960485050426290113871894),(21,9187564043225642967215),(22,1753174),(23,14497210525),(24,594281042219204086071615684655),(25,83018967040070),(27,14942407690241203429452),(29,53198934853679317580349574),(30,62266173752288553118916752),(39,127005874454574),(40,1823976541990764550),(42,1941675),(48,11142617133720371707918),(49,1666398389762056242),(50,648548586065485840),(51,172636009545770),(52,1035933472109625382),(53,14362787926),(56,117578587648272830700896273),(57,1116958685869383735),(61,14942074387581001416719),(66,193132550029904561722414415878),(68,7674764355859045810209),(71,1040428282691068039),(72,932345737978658880),(80,72542633550858105283510416),(81,869298643206905995),(83,118761417466009),(86,115462278168669),(87,74959894831216162702819361),(88,1974425),(89,1841990940500246534),(90,172626882568218),(91,977381185369120920),(92,14362001441),(93,9187473950338549227664),(95,94907798111719942306185266),(97,614090803520885369427733446712),(98,8892299034010014236811),(99,15385107005270667796505),(100,17780452845531537844068355078585835538),(106,1116958681171476507),(107,136902620717201),(108,136903694909585),(110,131948912369763),(114,1837523629186318408),(116,14429692049),(117,1751918947952836614),(119,1117024661868642364),(120,72542633438249964670287902),(121,1769933346462318598),(122,3689767695691845009436),(123,6752323568832181616776),(124,100059920662582),(126,119311441264664),(127,995394484165582994),(130,8486430102296889712670),(137,1540278906014392339),(142,118477903405421912725274630),(144,34156176172663297475412002),(145,13892821137),(146,87421443186823),(149,13892821145),(151,69520835506133846121111594),(158,968389380887666823),(159,14228750536),(160,594269253126202288162694504479),(161,14228791503),(162,1657386792259280973),(163,14564384972),(165,14564114486),(167,6774938895399978805198602399047727),(168,508965587066937361),(169,8855301933380928405522),(170,16711360657),(171,36574175498453280274939938),(175,972877035583225992),(178,16711885004),(179,517289347477400918497127154218438469369885),(181,32342455271229892979867677),(186,64986219916900675764797586),(187,100617394896953),(193,14564294809),(195,65289816381322892860866696),(197,7969804172997873025160),(198,12214255649),(199,8154433764214355206280),(200,14351814606019314769930),(201,1841990941372801030),(204,66498447197157976588845200),(206,16174997708),(208,14765645977),(209,175934276116528),(211,16711909521),(212,127008761110697),(213,255045873156951779398740230154),(214,16175038679),(215,14430101661),(216,1288047087694594062),(217,1288047087694561294),(218,16175038676),(223,321),(233,14832836817),(236,247723820377620494),(238,91819019944070),(239,14832697501),(240,98416089710726),(241,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,3758546966),(245,136903761993935),(248,1040449725315334286),(250,14228791441),(251,14832771279),(252,194620672491619),(255,299613227610234533879222730786),(259,702645114417717281),(261,10846928735012546469894),(262,10847144907794660253702),(263,10847144912192706764806),(264,62476170260689333168994633920605913122),(265,75264155630656302175609001),(267,121510599155912),(270,1040427732599824519),(271,106114684674220),(272,100067437764751),(273,1117020816129253544),(274,8486322025807343861928),(275,9150670557827942711496),(281,4169428079254035374094),(283,9150666051479267893455),(286,864778000343236641),(287,547234787217611050929297162374),(288,91282754682830183748460558),(289,1414166020477935645),(292,1288077324264382489),(296,136350046003230),(298,10994736874783114616842),(300,95669055742111),(301,1035913680900112412),(302,411077715827796721407849408258558233034758),(306,172630640795674),(307,136904030412957),(309,1116998272919207993),(310,4868350301485943929640145283825803),(311,36574175403863393710907425),(312,1751918948825391110),(315,59380809392170),(316,3122240455364267479424979806590255961794068497),(317,14765203601),(318,1414189111228907567),(322,3288653839),(324,7870322672226120318008302663680034),(325,11142342363015744405542),(329,9187564043226314039467),(330,14429650968),(331,413),(332,16711811229),(338,122105197422654854925770786),(340,1085454381883727902),(344,11142342353119804121105),(354,355810211233259546),(355,3691225114),(356,869291493226848363),(358,10537345169),(359,11806461178467179749408),(363,8486367044206531452959),(364,963870379506655255),(365,5608458752491461664792),(369,1080963428250927248),(372,435578046327214119732859204997215586295814),(374,1396163716931960851),(377,421969577030705656456758333513648002187274),(378,8782530966035846037480816169443342),(379,11806780985167745253406),(380,16175128797),(384,36574175457913735997825058),(385,17780452833152137192924103201905655826),(386,136123747861482616841628892061897515417606),(387,136903761977547),(388,247611886540337897858333409311),(389,15053052125886106181711),(391,47834259308566),(393,94912114672356136347623479),(396,481920897947926575),(398,6456999972683248836634),(404,428),(405,106114617548942),(406,279806791333812212415374688290),(412,3948053621976305254431),(417,32342455271231542784180255),(425,62129386946608),(426,114852417425861756366323740),(427,614054529363309102598229131288),(428,2434136759790973803798492227059736),(429,927828394523099279),(430,1810632),(431,8855139778499468075025),(432,13577884589027586605086),(433,711654513233231905),(434,9150449851754554531870),(435,136901480013993),(438,711652313672458273),(440,886437612163876186140134916160),(442,932345738648887327),(443,121510599254173),(444,9150409306712719835270),(448,16712081565),(451,119309226704950),(452,16175038609),(458,995414825264947230),(460,792354167776081625900378226718),(463,8295785334684867015603541810364448),(464,96768768704647),(465,544757698065646726459652522136),(466,206716307046488),(467,12215099446),(470,9150666030035837517881),(472,7600761145750876053526),(475,94912114113838305774002209),(477,1441187618913452080),(478,1441187618913452064),(479,118210386133016),(480,1441187618644951072),(481,113648177664750485657550878),(483,708163967980821443047607353376),(487,215421213946476432188386779150),(488,1116998822272401560),(489,864778000075456545),(490,911196411547478132293647327262),(491,83566574952471),(492,176479401771068),(494,106106563280918),(495,14765686929),(497,16174522521),(498,14430109900),(499,106115490021547),(501,87420772081710),(502,98967926169768),(504,94909826965273894141018139),(505,12322888955985366491143),(506,118211594518726),(507,113813010653326),(508,12027736550504451858438),(511,100949475365900790123454481),(513,8855301943827094438029),(518,1035933479626244160),(519,8523224525001234538639),(520,116562259992721),(521,1035947225468428422),(522,1657386792527667271),(523,113652235457531251960594505),(525,96216798019623),(527,792376529730643263652635197472),(529,121509995208846),(530,16175046865),(531,16711819465),(532,15975673097578183327799),(536,932341339932188702),(540,1486230763086635018),(542,9187564042675350528200),(543,170436718682167),(553,108207347222574408523055151),(554,9187559534127987933328),(558,69823103931107737904537631),(559,945869734624338059),(562,1441218405574565920),(563,9187523510829668024526),(564,1504246261309063238),(565,1504246261309063182),(566,1504246261309030414),(568,1085495068377948360),(569,35737819127834),(579,247723820109217814),(584,58827563458586),(585,136904768585912),(587,16711393425),(588,3547423),(594,113811198779537),(596,326709291443578763060133405436107263696928),(602,1522263958689046546),(607,767611684168065468537604784168),(612,1121528813870358728),(613,120960776306895),(615,74962293209700666021634190),(616,684613670927802423),(619,13960282269),(622,118761685377159),(626,87414865780751),(628,963870386419859479),(629,1360145914492403726),(630,2040049),(631,1540279456911474758),(632,16712081628),(633,1253521),(636,16711811276),(637,8154433776309922652310),(638,16711803037),(643,1035933475196633138),(649,13872496541113814548536),(650,932350686586437665),(652,14832836823),(660,8195009662498192237714924686901287),(666,207261700382742),(670,14765711513),(673,120960843440273),(684,127008090284239),(687,9150287701274698194977),(688,114861530536284879497953360),(689,15200986373594341408848),(690,864778000343957537),(691,9150404801458388541468),(692,1693419987324829752),(697,1612415116274950179),(700,227),(701,136355079839911),(707,1441187618644795417),(708,9150670557827942711495),(709,136904701567183),(710,96723216235200369814011936),(712,1693419986183716889),(715,1612345298024603689),(721,8855301933380122583070),(732,4016392523092514450816431739633678),(733,16174940336),(736,15975596522643776733231),(737,1121528263040680080),(739,747788326878469900157426458666),(741,1693419988130267224),(742,118208171483271),(743,9150296712871999447073),(744,1080992019110232232),(745,113811735830663),(746,9150666051479267508390),(748,53882311598165),(757,1711434386438447196),(759,277331515939561726010775109666),(760,1693419988130267192),(761,12323321319691535917070),(762,58830449360938),(764,1040453024387555530),(766,12618117929805699014681),(768,1657386792527921200),(769,1657386792527724592),(772,12886179901),(775,208914994790460),(777,72845455409661261185933454),(780,62129588371516),(783,2398288421857022713882),(794,17594266599438),(797,1286233),(800,132504104591512),(801,30790016974870),(802,8855364983772758269967),(803,544983387359035417),(809,287),(812,136349911752732),(814,66528238829624),(815,432),(816,420),(818,424),(819,416),(821,8523229028602338467990),(822,94912114091320857795633199),(823,544971292731113504),(824,96722588789153246367678496),(826,8486466158039661658246),(829,14315123789751604543522),(832,15089887040847405711394),(833,119311173214354),(834,103915527168159),(835,9187577558973267247304),(836,3514655),(837,3547451),(838,116010759012502),(839,91280983714334314741415950),(841,172626681258013),(842,4464621008333423632416),(843,3514649),(845,2398292919408732020750),(846,17594266632214),(848,8855301932278463528992),(849,1121530462063755417),(850,1441187618443493401),(851,14499591230488700059682),(852,14647165183078376472610),(853,106114617548957),(854,58830784872486),(855,72542633438256565498273818),(856,7785300018),(857,3186983),(860,262473513392659557448776220682),(862,2398346971400487747601),(863,131951999426590),(864,7785431122),(866,13577312602188029493265),(867,3547439),(869,2271877479334687806636249575604240),(871,3318099),(872,121510196142230),(873,1080950782457413665),(874,4026941466),(876,58827899027503),(877,3547447),(879,2028399433919380983149711151349784),(881,126456722907200),(882,35738154827808),(883,58830784905258),(884,26391433527334),(888,1704093),(890,355810211233259542),(891,3547457),(893,2028471242300489109506482273075206),(895,7302553858654636807934968194465862),(899,6752224488540732620824),(900,70427603770432002836521102),(903,3481935),(904,3514703),(905,136903694753961),(906,4026875930),(908,75264524642109966758838415),(911,3514711),(912,1044962122311065775),(914,1035908187906162790),(915,1080944184179867760),(916,702641815480746012),(917,1116972981198831736),(918,14765654105),(921,7600743172038122463310),(922,3449191),(923,3481959),(927,1693472765024043112),(928,7084297404314104045593),(930,55616786497414924738887814),(931,80273610948714),(933,8855121781696299016225),(935,355801964828868625),(936,3481963),(938,136903694032953),(939,55617118538808251510825103),(940,3449203),(941,14497161361),(943,175926222979120),(945,74960485185570012660121622),(946,74962256293718157952106630),(947,1040449725315760270),(948,4026982426),(949,7870367244415686452791706793541649),(950,10551929453568162258970),(951,911181903773496907051444265040),(954,64685206127272410331078795),(956,508963937799495697),(958,66527433523256),(959,1080969474155085885),(961,208914457788445),(963,292764765259038737),(964,118209782341767),(970,1425454),(975,63779258589244),(985,684627416971264024),(986,968361341394960408),(989,62126769299473),(1001,1441218408795873321),(1012,11585375019187311075354),(1013,1121515068431245496),(1025,7674777888649368551563),(1026,62129588469840),(1028,819735405792378934),(1030,1080899647985541163),(1031,9187564043226314096814),(1033,927821796849270862),(1037,4464634545524142047297),(1040,1441187618644819997),(1044,8486452634044761030790),(1046,9150449851753615007760),(1050,5608458778880814489624),(1051,11142914363599129722894),(1052,13356523686532559257642),(1054,114859759901112006355722272),(1055,500915584819723041118006952914951292125218),(1056,6775032974612055878588697816588305),(1057,136353267228750),(1076,74962256293718160435437736),(1082,35737886392352),(1090,508942495779250208),(1091,1441187618644811805),(1092,544986136473649178),(1109,35737886261277),(1111,196819561537571),(1113,113813011112078),(1114,62129588273200),(1115,175934276116512),(1116,35737349390365),(1117,7600878292668978028559),(1118,8120893496),(1119,3449209),(1120,3088705),(1121,1288047087694618646),(1122,3691331610),(1123,13872496542763753201752),(1125,3088695),(1126,792356585258722879859044245536),(1127,36574175408367542557081632),(1128,463919145969901590),(1129,17044175241230),(1130,48384350666774),(1131,6789226010844420366362),(1132,8855121769051915493463),(1133,100615380738099),(1134,4362469408),(1135,4362485802),(1137,544999332492271641),(1138,132506722099376),(1139,12618036865563303231567),(1140,11142297321521979711530),(1141,544999334170386520),(1142,8121057372),(1143,8120926268),(1144,13577884589029197217822),(1146,1360145914559586318),(1149,113812742217870),(1150,968374535870169230),(1153,1116992773347090489),(1154,208915330334773),(1155,508965587066945553),(1156,74962256122560483270262928),(1157,8855220860884947009568),(1158,3473521),(1159,1121528814205984944),(1165,16175005903),(1166,118208171557017),(1167,118208171548814),(1168,824254950418817166),(1169,113811198828698),(1170,936862535235395729),(1171,62129588420650),(1172,35738154893344),(1173,864778550032515136),(1174,16175005897),(1175,529893348768790964247219265566),(1176,3449143),(1177,508942496047685664),(1178,62126769430560),(1179,3416379),(1181,864771402066083904),(1182,103915929870492),(1183,106115221586076),(1184,594245071879327059109264850984),(1186,1040449725382910154),(1187,3481903),(1188,58827899002906),(1189,8486326530506415587462),(1190,8523413693231168536715),(1191,13577312604387119996975),(1192,12953493680),(1194,932350687727312960),(1195,940945655496914586780666634288),(1196,9150404794861318774800),(1197,4362534944),(1198,2629943),(1199,311),(1201,132503567728809),(1203,26599578080272879938953242),(1204,7084369463005371957271),(1207,292766964819165209),(1208,114363102224523),(1210,1040432131183337622),(1211,170427993604118),(1212,3416445),(1213,247614305056154502556540813318),(1214,932341340804694166),(1215,96768432914478),(1216,113810125070475),(1220,96217939001483),(1221,87421510426771),(1222,91279507839656994017574926),(1226,132505648357579),(1231,12282224787),(1234,828762946549137542),(1235,8855473096552094556231),(1237,7932924202246808387719),(1238,864778000343892001),(1239,544997684231733304),(1240,16711803081),(1241,1040432130981970062),(1243,990911229328965786),(1244,8486466157489234174016),(1245,1035913683047817277),(1246,1035946125621125267),(1247,8855148782952561377310),(1249,63779258589276),(1251,1080969475833340048),(1252,86868331618334),(1253,9150670557827942449320),(1254,1035914786183626779),(1256,175926222979104),(1257,3481969),(1258,18777475348516194578546800924689514502),(1259,7600923328665922953231),(1261,113810125013131),(1266,529900603615079837267882344592),(1268,1035945575932190859),(1270,1121514518809354390),(1272,1121528813803217103),(1274,103916265373852),(1278,11585420055184255893551),(1279,126454307012669),(1281,11437526291494759424041),(1285,3416435),(1287,132505043869835),(1288,1117010369292337304),(1289,1121528813870317752),(1290,10671595662),(1291,6752224489090489335836),(1292,1414189110893363247),(1295,203417771982898),(1299,1040432681274704047),(1300,170428060852246),(1302,1116976274834137143),(1304,1085473625417785500),(1305,136351119769643),(1306,136904030486728),(1308,136904768684244),(1310,7084369466306188484638),(1314,6368939089060312347606961734664232),(1315,96218677321870),(1316,87421510361227),(1317,3416427),(1318,134704537428114),(1319,1121528813870399654),(1320,132506722214096),(1322,10551893412126692392977),(1323,132505916866767),(1326,16175128777),(1327,9150553421901131235448),(1328,1080969473349263407),(1329,1711429987989159996),(1330,810742502202146832),(1332,1769677),(1336,136353804820632),(1337,292764765795909654),(1339,8486470663288824971398),(1340,968388282987135177),(1341,86871687438366),(1342,8117274542246028517515),(1343,14764941368),(1344,1040432681274703918),(1345,1040432123062132782),(1346,113813010768017),(1347,9150301219222755262584),(1349,138851822372180542020913183647253517320198),(1350,2398328961400091959318),(1352,10671497355),(1353,10551893411576533925905),(1356,1802441),(1361,8855486620552029077654),(1362,1288047087694618638),(1364,963857191877664907),(1365,411078048925822023393198867443441444667426),(1368,1769629),(1370,14765629585),(1373,136903627784342),(1374,1630365194696540234),(1377,132505110650929),(1378,1020135437826175645975857856537),(1379,1441187618913386528),(1381,96768768565387),(1384,1040449725517127830),(1385,75264635318065312367788238),(1388,35737349365777),(1390,13208954238095219023970),(1392,1040455772025577647),(1394,12322785372643845726225),(1395,69520835510653945872801936),(1398,114363102478471),(1400,12953452601),(1401,100616455315591),(1403,8486475169637500305608),(1407,136903963369680),(1409,9150296712868308394014),(1412,8560329705974331482318),(1413,864770300876505137),(1416,8560329705974331457736),(1417,1040455772629491847),(1418,1121530463808970968),(1419,968374535332282392),(1420,66528037658684),(1423,1044962122311327951),(1424,11437373169657520209951),(1429,127558852329543),(1430,10551893412126692425745),(1432,14497259677),(1433,8120926237),(1438,62126769307665),(1443,118209245339783),(1445,203426093613138),(1447,132505044336782),(1450,113811735699591),(1453,13577312602188029632529),(1456,12953518141),(1458,72542633438249964938723358),(1459,131955220652110),(1465,66498742345067553988214924),(1467,851277098341736590),(1468,3408064),(1469,972895731106177177),(1471,61479147827040502342054075154961858594),(1472,121509457936414),(1476,9150233644879191466009),(1477,1630361895557636173),(1479,127008761258150),(1480,864776897475911711),(1482,136905573720217),(1483,9150449837458353037343),(1485,63779258589249),(1486,203426094538802),(1488,8486479672687237652682),(1490,1040450275608092807),(1491,9150269686871960772624),(1493,108203325476540737525571663),(1495,100616455241874),(1496,127005875232903),(1498,1121523315976560841),(1501,702640713820807199),(1502,927847086824210493),(1504,113254932537387),(1508,175926222913568),(1510,13651707639209487368242),(1511,1121523865061097589),(1515,10551929453568162258958),(1516,1072128616654514500039738646542),(1520,3506368),(1521,8855148809891133005857),(1522,111611101716619),(1523,72541378640772006982975518),(1527,7379494858986439647366),(1528,1630361895557480459),(1529,1040455772629557383),(1531,12322933991431280402446),(1534,9150296712869919252510),(1535,106115221545105),(1540,702645112874147868),(1542,968375087236792473),(1543,911196411547415061556221181999),(1545,126456051818550),(1546,11142315362309238030383),(1547,100615985504398),(1549,7932964726946336424000),(1550,118210788794518),(1557,1441218405574549536),(1559,117269494144196338226946082),(1563,1085463728873414798),(1564,932356186829086859),(1565,8486322025257252274310),(1566,96218408665226),(1567,1932092624492707862),(1569,14765645969),(1571,58034306113265254154682432),(1572,8855301933380123099169),(1573,8892195420977785741343),(1581,10671595655),(1582,66498447057536491931697290),(1587,203417436569655),(1588,12212194965348715659298),(1592,14429708435),(1596,7637740263872121651338),(1597,96218408771726),(1602,1040432681274695830),(1603,788210208669253766),(1604,170428060852262),(1605,136347495292971),(1608,1630427866859126826),(1612,1040455773166624934),(1613,8486326528305781686406),(1617,8855148803289835233310),(1623,8486326528305781686415),(1626,15503319175),(1629,716156463526002742),(1632,10671595670),(1635,828762947891486858),(1642,12685041810),(1643,87421711663243),(1644,927828394320977935),(1647,12322888959833724805134),(1650,12617969311018801094687),(1651,927828395126538267),(1652,1080950782457413659),(1654,7600923336362504347663),(1656,96217938968711),(1657,96217938993287),(1658,10671562899),(1660,810742502202261534),(1664,972895730300797075),(1666,8523413693231168536710),(1667,100616455315603),(1672,968374535870177414),(1675,1040449725315334291),(1679,1035929631335964806),(1681,112712559599764),(1689,869298093920968847),(1690,136902151110825),(1693,761945),(1694,11585672257869074858031),(1695,1040455770549117063),(1699,96768768704678),(1700,13577348635934797389872),(1704,131957033476281),(1705,1630362445917470767),(1707,113813010899089),(1710,1117024664621293736),(1711,74959009283906837427200087),(1715,1080981022584717456),(1716,91819892498566),(1720,115462479495307),(1722,8597218685024632193230),(1724,96768768655499),(1727,7121294485151041167390),(1729,1085482419764977679),(1730,136905372336297),(1731,1612347497450889254),(1733,819740897712529435),(1739,208915330203708),(1756,869291496851218598),(1759,100615985537171),(1766,96217939026059),(1769,100615985512601),(1770,127005942538409),(1771,1612380483001057383),(1774,1085481323139948679),(1776,6752296548333794738314),(1777,6789226076824111595666),(1778,96217938968721),(1780,101167352037523),(1786,824246153319178382),(1787,11745353867),(1800,702640708787593232),(1803,136903225057464),(1812,1040437628540108969),(1819,810742502202212376),(1823,8486430115490425069607),(1829,100059182391339),(1834,1630433370859986986),(1841,10884029392041627942946),(1844,16711614617),(1845,1035886192102858791),(1846,11142869348493644128270),(1847,1441257440988823600),(1850,8486213926217247629345),(1851,106115489980561),(1855,120960574898330),(1863,123617129618052973334986786),(1865,87421711753363),(1867,96217939001489),(1870,932341891634380939),(1871,8523413693231168536719),(1873,87421711687819),(1879,136905573728409),(1889,1396207703839662130),(1891,126458200187085),(1894,10671570967),(1900,13872496542763753201720),(1910,120960373178443),(1938,100615985438855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2393250 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe63eb86531549 0x2b1c071c37f0519 0x1bdc36381b1034b 0x10265f0865f0d12) (w 0x11f220ec3fd1005 0x2743908d790c16 0x11045a7442f8436 0x144448286de8887)) (q (w 0x18442e585f10bc6 0xb423a85a90c52 0x32642d385a110ce 0x7ec0ea871910ba) (w 0xa8c15682a70556 0x110c036828d09d6 0x1e541278007062e 0x1dc43b0865f0d8e))) (q (q (w 0xa9e220842f052e 0xb408583e30f8d 0x1af4156869b0fc2 0xaae00388630726) (w 0x101456884b70189 0x1ff435e81010556 0xe4c5a7806d0136 0x1e5400382a710c6)) (q (w 0x3162208579085e 0xb422f84af061d 0x2e3c3c6801b0032 0x7ec0b480511932) (w 0x23d4275878f054a 0x1e4401f806d0136 0x197c3638a0f0f42 0x252417582f1169e)))) (q (q (q (w 0x1e643d383930db2 0x1e545078007018a 0x3162208579085e 0x1fbc3c782ad00c1) (w 0x312c4d640618f2a 0x6cc0808cae854f 0x1a243638061054e 0x26c04e83290cbe)) (q (w 0x283c003800900da 0x1fba030c443018a 0x1b9403440c597ce 0xa841f482a303f6) (w 0x110461c89b31596 0xaae0298059000e 0x58c03089330d5d 0x182415587950302))) (q (q (w 0x2524431442f800e 0xaac3ca842f000e 0x14540b180070c12 0x2002155c0070302) (w 0x15943fe81551632 0x1c0dc86d3135a 0x26c4d6415586ea 0x18400381550116)) (q (w 0x31630480c482ab 0xe600389330071 0x21943f1869b0f51 0x1e5453080c50072) (w 0x1b4045809b013a 0x1824155815500c2 0x120c45a4039800e 0x24cc062c86308fa))))) (q (q (q (q (w 0x10be003860914c2 0x282136c00704d9 0x5a438a40a1800e 0x7ec12d8b650887) (w 0x91412b80a11af2 0x3a7212dc3e9000e 0x96c02f8a470806 0x30e4136867511fa)) (q (w 0x15e400384410006 0x10bc485886484b7 0x184220825b0f2a 0xe4003860902aa) (w 0x11041fb41558556 0x19d201cc03902aa 0x132a0aac4410006 0x86c0aa8413096e))) (q (q (w 0x117c0ef80210d1a 0xc04e8c391166 0xfd212dc0390882 0x9b622f83db07f6) (w 0xc13680211051 0x32bc0958aa88557 0x2415581550136 0x11e46ae859e82ab)) (q (w 0x20da155c3fd176a 0x28ca045c06d0116 0x1ba4095836d119e 0x120c3ca8a61018a) (w 0x1674277864b14fa 0x22c240847d07d2 0x276c26684c703f6 0x8425e8a4d0d1a)))) (q (q (q (w 0xaac22f81df095e 0xca432f871f0d8e 0xb42bc81a90062 0x5f400384410012) (w 0xe412d81550f2a 0x33540cb403180c2 0x15e458f8d51065e 0x17e4136804b0042)) (q (w 0x55401887670ab2 0x2401c817d04b6 0x2112010c0610882 0x12942b240318ed2) (w 0x1b940184039935a 0x8402c8c3a8063 0x27400184410ece 0x50c25b85488097))) (q (q (w 0x27423e88b306ba 0xafc4ac40598882 0x197c37b86e5077a 0x12e025805880c3) (w 0x58c01c86090061 0xa8c010818102fa 0x1d241b040599596 0x13a2045c2970d3a)) (q (w 0xd8a045c08b0342 0xb4c168808b0342 0x14fc56582a300b2 0x840b1817d0302) (w 0x110404e847d0906 0x39fc0a1404b8096 0x11f4459835d00b3 0x12e04e84410096)))))) (q (q (q (q (q (w 0x17e12b827500bd 0x39fa045c1d3136d 0x11f2062c4410aa6 0x31622080c50286) (w 0x214c4318465114d 0x196032878e82ab 0x12c1ae81f70839 0x7dc2aa8088832f)) (q (w 0x110402c41d38aae 0x200c341856a80b3 0x1104004854900b2 0x26062809b0096) (w 0x7dc2208ba10ae1 0x31404d8009032e 0x241ae81f714f2 0x258c51840098882))) (q (q (w 0x5f40b187e880b3 0x84004865f0d16 0x1a4a062c04b0f2a 0x31424887e105de) (w 0x5f40b1865f0d16 0x316004804b0f2a 0x3143f684910ff9 0x58c02587950042)) (q (w 0x375a004c0090302 0x863288de90b52 0x12e6c387370cc9 0x20fa062c1630d39) (w 0x1b943a48231071a 0x5f614b835310ea 0x65e2b681f70ae1 0x190c194861b187d)))) (q (q (q (w 0x8c61a3810f11c6 0x1e6212dc38b0ed1 0x218443287ef07fe 0x9d667486ae84db) (w 0xe12155c43717e1 0x2f8a1b0c383008a 0x50643287ff0282 0xc6e36a831b0d39)) (q (w 0x1ae21c2c06d0541 0x93c43143db8086 0x22041a387bc87eb 0xfee075867a87ef) (w 0xeae1d583a914c9 0xe0a201ccf3188d 0x24c43458a29076a 0x104e17786610cbe))) (q (q (w 0xb445ff8d1f053d 0x178c13b441d800e 0x6e41c58d32885f 0x231417781630706) (w 0x19ac6424437848a 0xa8c1528a808883 0x11260818050854b 0x197a08ec0f30239)) (q (w 0x42437a445185ea 0x116e1a388bc88af 0x188407585850cf5 0x75c1778247049a) (w 0x31c4248874688bf 0x17340038163031a 0x2f428e87ea88c7 0xd1c1e483cd0e56))))) (q (q (q (q (w 0x4cc1778643066a 0x118c0db81b90202 0x173414a8007031a 0x1c4c1d540bd9522) (w 0xcd45d383c90a3a 0xb744a282228267 0x146c28e8471042e 0x126c48d81ad0b76)) (q (w 0x1ea40e587e28447 0x2e9c4d787a485bb 0x142428e89450f56 0xf942b78571089e) (w 0x50c28b819688c7 0x26ba231c46308cb 0x25143f287df068e 0x15c422785090a3a))) (q (q (w 0x72c23283e50ade 0x63411182dd08c6 0xf9605e8295000e 0x15c4227c51d0cb1) (w 0x15b422a865888c7 0xf9405e8463089e 0x2ccc3d5444f8bee 0x15b42b8854b08aa)) (q (w 0xf44171893c88c7 0x72c231851d1212 0x2f413f85f7089e 0x672171c3e5052a) (w 0xb740d6851914d2 0x2f605e829505c6 0xb8e5588007016d 0x142445e40bd817a)))) (q (q (q (w 0x1f940e587aa87cb 0x118e1518906889f 0x1962232c4271469 0xf4416982dd1666) (w 0x1e541718465089e 0x152c2b88295017a 0x14642b7446f8ada 0x72c3f0447188de)) (q (w 0xf4415188b50f4e 0x11c424184a105ba 0xb8c237851d028e 0x2ddc4fa42dd852a) (w 0x39dc168809301d2 0x1e5416e846f97fe 0x1d6c1ae40bd817a 0xf4428e81a705bb))) (q (q (w 0x351a238c0e905a2 0xb2c1e682350d56 0x155c0cc42358756 0x7a2186c30d1a46) (w 0x6340e281090266 0x11c41b18295000e 0xc3467c4133817a 0x1aac1e583c90596)) (q (w 0x22f40a681e8861b 0x34d41e680af066a 0x4cc1868d7f0596 0x1c0c6847106c6) (w 0x2ad2099c0bd052a 0x53628d81471702 0x5342b6875b1701 0xc3628d875a829b))))))) (q (q (q (q (q (q (w 0xd741d5c5430ad9 0x155c1b1430d861a 0x2002238c0bd061a 0x3cc38144779712) (w 0x16d410183f9008e 0x34c236846b135e 0x1e743d4831f0642 0x71408488d30f22)) (q (w 0xca438883470efa 0x1692069c65f0db6 0xa3c1f487fb03f6 0x328c3f98bf7135e) (w 0x1b1c069878f0ffe 0xca432f85a90e22 0xd1c66c84db0efa 0x142428e848308ee))) (q (q (w 0x11c42b6856f035a 0x1e541868363035e 0x63414a80bd0266 0x147c55840bd800e) (w 0x4ce32c87e281a7 0xc365dd82970ac5 0x1eac31489c31775 0x2ccc40041c18382)) (q (w 0x1b4c23281330382 0x147c2b6854b0ae2 0x15c20e0c0bd01a6 0x147c2b681c1084a) (w 0x70605e84f3017a 0x2dfa1fccaf11451 0x8ec1e244259406 0x1d1211dc36f02b2)))) (q (q (q (w 0x2fba1b7c3c90312 0x5740ac8523024a 0x247c4a883c90622 0xdac0f781c10252) (w 0xebc11d4125817a 0x7b40f38e9301b6 0x247448f80530252 0xdbc0c4875681b7)) (q (w 0x9cc48f80db075e 0x247409483c9079a 0x56663881c081b7 0xe74444854b0a79) (w 0x33040b1872905de 0x49406d83730e56 0x14c0ac8007031a 0x704094891d123e))) (q (q (w 0xf9426e40db817a 0xb1c3f24159866a 0x56649f816302b2 0xf9a0aec51f0315) (w 0xdcc0ac41898d0a 0x247c48e8179127e 0x2f40e0812501b6 0x57205ec007031a)) (q (w 0x36e09c81b7003a 0x4e406d851f02bd 0x36e09c81bb003a 0x1df443381d10f55) (w 0xa5428e85a904d6 0x6ec04680230b4a 0x2e9428480db017a 0x36e5d881390816))))) (q (q (q (q (w 0x4e428086d10ad9 0x39b4346813c824b 0x1e54011806d0272 0xd740d68a61013e) (w 0x1e5432f86c70a36 0x2340128125013e 0x1f5a012c0db017a 0x23610387990396)) (q (w 0x9609c80250375 0x15c204fcc3d0f29 0xf4a06dc56f0a32 0x4e62b2812581d2) (w 0x26b428f81df0ad9 0x10ac01280bd07a6 0x3a42b240db81b6 0x9405e80db006a))) (q (q (w 0x36e1e187fe806b 0x9601280bd0271 0xa7c150823907d9 0x4f606980248273) (w 0x56c09e80ff0ad9 0x94096851f02be 0x492002c035000a 0x26b2012c0bd01a6)) (q (w 0x2f401ac56509e6 0x2dc2b64025804a 0x23bc22740b78aae 0x6740fb81f508aa) (w 0x29a42b8854b0aa6 0x24ea07fc2950ada 0x14641ef8d71040e 0x1407f8517028e)))) (q (q (q (w 0x4a409d80b718e2 0x2dc30480bd036e 0x2f40db81290276 0x1ca4239818c81ff) (w 0x6040bc8d111256 0x2f407f812582c6 0x49207fcc71000a 0x4966388005017a)) (q (w 0x1439481cd0f69 0x2a44103412d98e2 0x1e62096c12d123a 0x247414a81cb1522) (w 0x2f409687d71276 0x135a002cc71000a 0x24742ab8a990746 0x3fc25b8125000a))) (q (q (w 0x18243b44005804a 0x2f60b1825a804b 0x3fe151861114c1 0x4963eb8b3310cd) (w 0x7a2096c00d0e4d 0x1e5209ec769076a 0x173c4334147812e 0x56e34080e482b3)) (q (w 0x11420aec2d50f29 0x1544e5415f855e 0x62e040819280ab 0x1b6c036841b0645) (w 0xa720cec65f0c6a 0x70616982930e32 0x5e00a80170d59 0x11602280470be9)))))) (q (q (q (q (q (w 0x25ba023c3351251 0xe3c55541cb8726 0x11602281b083cf 0x8340f6c0510d6d) (w 0x6740fd894c83df 0x8e60d4886883ef 0x16a42b488cb1911 0x96e08c89768477)) (q (w 0xbd43cc85f30b71 0x7ec194871117b2 0x1b1c3ca8a61051e 0x1bb420f42738cbe) (w 0xa4e3338937052e 0x7541484295926a 0x4e4642429d83ae 0xef415f882c8273))) (q (q (w 0x398c25f42c7958e 0xc466158c2e85eb 0xdae148880d051d 0x4e610d84410271) (w 0x4e21b7c3510b0d 0x1a740d8810100da 0x2eba1d7c3290d12 0x77464c435b86b6)) (q (w 0xf0e08587b883bb 0x11fc0fd806d09d5 0x23042e543df8b4e 0x183415185a91792) (w 0x172a1f2c6290c22 0x1bdc45f8bc91586 0x178c307877b0eee 0xf96314839307ca)))) (q (q (q (w 0x2c7c28481fb0475 0x1e5211dc5591932 0xf9e16283af875e 0x18020c8c1910cf5) (w 0x1f52205c5810b06 0x4e220dc3a71156 0x23721adc21b06b6 0x21dc40882710622)) (q (w 0x1aea188c08300fe 0x1e5212ac25500a2 0xaec17a441f8472 0xc12220c38f071a) (w 0xad415d807d0102 0x29ca227c3090c6a 0xd441e744518232 0x1a6c3ec83e30f7a))) (q (q (w 0x360c255879d055a 0x182449443cf8336 0x1f542b3845088ab 0x24a413d890288a3) (w 0x1f5442a839100c2 0x18246cb4465874e 0xa9a235c54b0aae 0x34f2153c19b0712)) (q (w 0xcd4513879511de 0x1b94494868b0546 0x11c6304819b0cbe 0x30f2239cae10f29) (w 0x83a02ec9b300ba 0x7b6114801903da 0x215c3f282ef0485 0x110622082ce88ef))))) (q (q (q (q (w 0x5bc47a81ed09d5 0xf9c67686f502e2 0x163c0cd8317009e 0x197c36388591016) (w 0x97435b820e83db 0x1024372807f00f6 0x1ec54580c880f7 0x1ee127834f0696)) (q (w 0x8e409689350f29 0x269203fc00917e6 0x9aa107c21b1bd2 0x2411d8d171836) (w 0x221a11dc84510ce 0x1bb40b483910636 0x45c0d9431b852e 0x754145882688fb))) (q (q (w 0x18d40c5869c8517 0x45c08880b28317 0x41c37a40b38316 0x289c152879500a2) (w 0x23744e882a3066a 0x1f941f187cb0d4a 0xf9c0b4817102de 0x1bb444d882b1102)) (q (w 0x155c2384111852e 0x133c3ca41178a96 0x1e520c5c06d1b06 0x139c1ad846d079e) (w 0x182c0c586350202 0x15ac24184ab0c0e 0xca4388819b0a12 0x16a414b8761074a)))) (q (q (q (w 0x45c0d6802d1622 0x4462bc811114ba 0x22a408bc08302bd 0x57e44d882b1102) (w 0x6cc1d880e919b1 0xa9619486890336 0x1a721d2cab10761 0xa5c37681b30622)) (q (w 0x19120d9c3290d12 0x13aa188c19b126a 0x22944e8807b0032 0xa740b782af112e) (w 0x6cc18881b1034a 0x44411c879502be 0x197c37686890d8e 0xc5c2c782970652))) (q (q (w 0x7b4431407b8af2 0xbe4153407b80f6 0x20c5e0861e8223 0x197c363836b033e) (w 0x7ec0d485d48107 0x8e43ca808302bf 0x57c27540838af2 0x1b1c0418ced10c6)) (q (w 0x44411c865f0f2a 0x1ee03d819b0af2 0x126c52e835d0add 0x1fa0afc07b0107) (w 0x1fe0af807b0af2 0x182415881230f31 0x1fc43180ef049e 0x4b43ca865f0d8e)))))))) (q (q (q (q (q (q (q (w 0x2fcc004815f0472 0x1e9a03fc07b0af2 0x120c24e894f0bca 0xdd42ab81c90ade) (w 0x15e45f98111025a 0x48e14b87490012 0x6542ef80df1dd9 0x93c0bd85e50716)) (q (w 0x48c431809101de 0x4b43ca8b791496 0xdd42ab81110472 0x242bc8bf300fe) (w 0xc6c45d407b80f6 0x240c2b38aa509e6 0x1ec19489290d12 0xf5c0f4407f8c12))) (q (q (w 0x1fc1d383e304d6 0x2c6423b407f80f6 0x14f401640918c12 0xd040f4811907ae) (w 0x2442ab83a700e6 0x1bb4345858d02aa 0x1ec03f82970cbe 0xbec067830280ff)) (q (w 0x90c461884d100e 0x159c11781690636 0x1a2430489290dca 0x24632f868b0652) (w 0x1f5c1f183d70ec5 0x1a2c42282ef0d26 0x37e03f807b0cbe 0x180c2238ae50581)))) (q (q (q (w 0x1c8c18586cd0aa2 0x48e1a28e8f0d52 0x40428485030059 0x48c51488bd1642) (w 0xe5c1cd84c1095e 0x17942f58693143e 0x202c17780ef0672 0x2164431886710ba)) (q (w 0xa5c3b88749108a 0x1d6449883290e22 0x1ec32f868b0cc2 0x1fe03f80df10ca) (w 0xf5c18f895d0779 0x5a44b340df84d6 0xb423c845107d2 0x37c0c1851f0876))) (q (q (w 0xbbc284849b0c12 0x29741ae8a570296 0x29ca06fc07b00fe 0x37c1f1826b07ae) (w 0x29741ae8a570296 0x214a06fc07b00fe 0x48e03d83a70122 0x1ce1d6834100e5)) (q (w 0xb40918119151a 0x1ec2bc80df046e 0x230c3eb40df80fe 0xb408c819c8247) (w 0x1e54589893b0476 0x242bc82ef0686 0x218c42e880b00fe 0x1fe03d80df108a))))) (q (q (q (q (w 0x4640c6807303d1 0x1ec0c680050172 0x234a06fc07f0222 0x8342ef801506fe) (w 0x19ec2a886b3088e 0xd14260872304b6 0x1ac43a88e8f1262 0xe6c33086431386)) (q (w 0xce448685e5072e 0x3bc17781850c52 0x219c431823d10ca 0x44406f880b10ba) (w 0x2e408c858f0336 0x1ec03f818d000a 0x4ac62183d280f7 0x37e1c8844280ff))) (q (q (w 0x19bc1a086950881 0x223c40f885105de 0x24c414b86ed1142 0x9c433d41118cc2) (w 0x5ee606802c82bf 0x61612585e90bb9 0x5bc17581ab0191 0x28cc4a486d902e2)) (q (w 0x229c415889b0f2a 0x6562bb84168193 0x69612582690bb9 0x6ce3ef83e30f89) (w 0xba4028806f0361 0x1b2c03881070206 0x28a2038c1e50cf6 0x64468410387ae)))) (q (q (q (w 0x1ab42ca820b0c7e 0x2a9200cc57707de 0xca434480df07b6 0x4c178825483db) (w 0x75c14182610086 0x37c4618aa50486 0x197c34583290d12 0x178c1ec83bc8027)) (q (w 0x82e39683e48087 0x1c6117834900e1 0xc5c0b480b506ad 0x1f2c1f180910fca) (w 0x694064827f00e2 0x1a24376868b1496 0x197c5bc8929045e 0x237419482970aee))) (q (q (w 0x20ac45188a70726 0x1c62fb807b1136 0xb420b85d901c9 0x1f141df85770d02) (w 0xa5c3b087c70f62 0x17ba05ac6610e6a 0x16a439f40c99046 0x4720d2c6150ad6)) (q (w 0x1e340b88cdf07e6 0x3340d987cf0fb2 0x62c31a8aa50362 0x1a2403d819b0122) (w 0x126c24183290e22 0x3240d283e30956 0x160c2258269016a 0xd442a5860f0bc6)))))) (q (q (q (q (q (w 0xa8c11783410696 0x24a447787610ee2 0x18a42fb829711ba 0x1c603d80710726) (w 0x3942d684150b29 0x1e7c1cf8b8b0c5a 0x229c2f285770c32 0x274c39b8751045e)) (q (w 0xe4c48688dd1252 0x226c41588a31152 0x79401b802c8123 0x1ec43e283bf118e) (w 0xdc0bd40b58f92 0x79452285cb05ce 0x228440f89350bf6 0xde13485830726))) (q (q (w 0x5ea064c8270bdd 0x22bc26182e70422 0x24d42d588c7148a 0x4cc1d380370192) (w 0x198439a87610026 0xcd4117865f0d16 0x160c494834b0682 0x183c13488ef0896)) (q (w 0x18a41c982970ee2 0x2502009c8dd0122 0x15dc36084170982 0x2d400985e51142) (w 0x183c2c1844b04d2 0x1cd4117834b06a2 0x24a447787610ee2 0x18a414b866111ba)))) (q (q (q (w 0x1ec03880910726 0x1a740c886de8027 0x9dc024837f04c6 0x198439a85970bb6) (w 0x41c224403785fa 0xdfc131869d03ca 0x176c13b80370092 0xbf433087350b2e)) (q (w 0x33c1758302806f 0xd52024c69d0daa 0x5a41be88ef0982 0xb5402a8c3680e3) (w 0x2cb43ca87991242 0x1b40cd885919da 0x6c40368add0362 0x1d8420b840d00e2))) (q (q (w 0x1b0443086610e6a 0x1dc431485070dc6 0x1a2442e8867052e 0x15603d80130652) (w 0x3bc76c85e5006d 0x1b8c431805510ca 0xa5c5bc87611496 0x1ec430885d1016)) (q (w 0x4e00988670c52 0x1e5201bc33511ad 0xdc49440558ba6 0x16142c1860e806f) (w 0x2461668e7480e3 0x26bc32a83b91a91 0x143413740b5918e 0x2d2064c0050172))))) (q (q (q (q (w 0x51418080f50986 0xa5c3b087490192 0xb343d540b58b56 0x66c5cb80c982b2) (w 0xb5a066c0130392 0x66c048c0350122 0x502067c07b0026 0x15cc1c98071016a)) (q (w 0x1cd414b87710172 0x155c15380050cc2 0x4c0cd81c3006a 0x1c606780cd00f6) (w 0xd2c286850b0241 0x16ac76c88eb1036 0x1c443f88110fa6 0x1bb405c8629019e))) (q (q (w 0xa9c00282970ec2 0x4c0cd80350aae 0x2e6c3d34071819a 0x3243148c431892) (w 0xa9c03880350aae 0x7240cd80350aae 0x1b8c1b840358026 0x155c15386610e6a)) (q (w 0x1ec43380051372 0x66c0098035047a 0x1c42ab807e80e3 0xd40cd8013047a) (w 0xcf415d83c08027 0x1c6040847c806b 0x8bc16182710d91 0x23744e88185006e)))) (q (q (q (w 0x209c45285770726 0xcba05ac2970dda 0x1894173837d008e 0x6c40808a77095e) (w 0x1d6419486890c6a 0x5bc04240478cc2 0x5c1c987bb006e 0xfc43e8577008e)) (q (w 0x21ec13f87891026 0x5e4de887f1022 0xcd43138043121d 0x284c58a802b0726) (w 0x1d542ca402b8296 0xfe4498292806f 0x2d2a021c24f11bd 0x21657b8687095e))) (q (q (w 0x75c0ed89271045 0xcdc130815e8193 0x274446f8769067a 0x209c44b83090726) (w 0x1a2403882970dda 0xd72066c2ef0652 0xf5c60e856d0802 0x7540f740cf8202)) (q (w 0x1f40b780f58456 0x18d434e8a290646 0xbbc2c780cf054a 0x1a2403886611262) (w 0x2ffc5d340718652 0x115c54983350f2a 0x147c07e83d70206 0x24c4194868900e2))))))) (q (q (q (q (q (q (w 0x2ac4673407d8cc2 0x33e0cd80cf0d3a 0x33c28f83f70205 0x1f6330893100fa) (w 0x1bd466c84f307ed 0x8ac07986b5041a 0x5bc12d81d5002a 0x18d434e89310082)) (q (w 0x66c17786430cc2 0x163c03e802d0232 0x1f616e856c8083 0x1f543448aa51176) (w 0x3f61d3814b0652 0x33a020c0070082 0x1c6020851d00e2 0xec466c852d01ad))) (q (q (w 0x96a067c19b074a 0x198449882ef03ee 0x1e542bc802d0232 0xb408c8bd7019e) (w 0x104194868900e2 0xc8a020c00701fa 0xbbc514816f01ea 0x32d40f181dc80e3)) (q (w 0xb40f880091a2e 0x33e02081010232 0x2406bc2ef0339 0x65a07ac0cf0082) (w 0x23ec03240fd8a12 0x1b403a80fd08ba 0x1040cd80070c6a 0x19607a8795019e)))) (q (q (q (w 0x1c020814b032d 0x14bc1ae404180ca 0x1d626888a680cb 0x203a067c7331101) (w 0x3d600385790382 0x169c0cb850908b9 0x3f612d81fb000e 0x65c1ae81eb0add)) (q (w 0x3f2083c9b10207 0x1c0c686611262 0x1042bc80050172 0x310c24e842281fb) (w 0x117a090c097023b 0x1d6414688f503f2 0x51632f86c70cc2 0xa8c14080670789))) (q (q (w 0x7e417f862080cf 0x1cbc03388f5028a 0x96c10181fd0326 0x1b1c345833503b2) (w 0x67c0b789310eb2 0x121c330865f0c86 0x63408c858f05de 0x10400280b9000e)) (q (w 0x7ec2d48b2a828b 0x56614786c517ee 0x1f40d3852d06b9 0x11b405187d882f7) (w 0x15c415084830152 0x23541c18509048a 0x4400d82cb0716 0x2ffc1e683c903f6))))) (q (q (q (q (w 0x5c419a825b00e2 0x24c4345819f02d2 0x197c1ee86430e22 0x4640cd83290cc2) (w 0xbbc3ca80050172 0x12b200dc007031a 0x6a051c56f1532 0x51407e80410b1e)) (q (w 0x14439785288037 0xe0c0b78193048e 0xbbc3b48a1906c2 0x197c34586610eb2) (w 0x38a020c20303aa 0x19c0208487033e 0xcd432f868b0d8e 0x96c17781190c86))) (q (q (w 0x1405c86611262 0x1bc2020c007031a 0x7ec05f40518956 0x24c43218323066a) (w 0x19e32f868b0cc2 0xea411a81c51c6d 0x81412d40a98d56 0x1405c818d0082)) (q (w 0x12bc0564041800e 0x2fe08c83dc815b 0x38e37a8e3f0645 0x10205fc163017d) (w 0x5163ca80fd92be 0x25e24f80970c25 0x2e408c82d300cd 0x514003818d000a)))) (q (q (q (w 0x516003818d05de 0x65a0c5c407047d 0x4641eb802d0a3e 0x50c0c585008323) (w 0x15c42b680a7092a 0xf5c01681210a3e 0x61a053c1010232 0x12b421584211a02)) (q (w 0x34c2b88a691ace 0xf5c01684f30a3e 0xe0a069c1010232 0x7ec150824516c2) (w 0xbbc5148323066a 0x197c34586611262 0x144a0c3c63500da 0x21ec44083f7019e))) (q (q (w 0x26bc3e240cf90fe 0xb2c0e28af10f92 0x31720c5c0a9046a 0x64e269869d02c6) (w 0x2409080a7091e 0x155c2b7856d0286 0x107419583a0833b 0x34c0c3419f85a2)) (q (w 0x1c1d3819d030f 0x2405380d6833b 0x29e00381970296 0x67c45d40d7830e) (w 0x35c3ea8aa500da 0xca4344819d014e 0x2ba053c0070036 0x664054818b0596)))))) (q (q (q (q (q (w 0xd8c0a186ab09a6 0x14240c181650ade 0x4840cb8ec703a6 0xc4a054c0050336) (w 0x1b6c5ff8e7705a2 0x2fc2a440af8d16 0x12bc05780a3089a 0x15b42b7850919ca)) (q (w 0x2be194871f0cbe 0x13cc0bd82d107a1 0x224241830c817f 0x15542ab86d3017e) (w 0x63405480af0a96 0x66c05380050172 0x14ca044c01b000e 0x2a646218a710326))) (q (q (w 0x13f401781af0322 0x1c1d385570256 0x1b408e402f8012 0x52a013c635004e) (w 0x1c0cb80270322 0x3f40448795005e 0x38a013c0890f2a 0x197c36d80d305de)) (q (w 0x2243ca801b000e 0x5a4162401b804e 0x6c1d388490faa 0x9c0448795000e) (w 0x1b6c04487950082 0x10b4528401b8cbe 0x13b42b78a11004f 0x126c0588223032e)))) (q (q (q (w 0xfda020c01b005f 0x5140f48ba70e9e 0x155c1c083d70712 0x6c0588007074e) (w 0xb7c1e840898082 0x2a616983d0814f 0x33641eb8d8b0361 0x29c05487950762)) (q (w 0x6c058819b09da 0x1c02083290d12 0x295470840418112 0x1a240cd869d19ce) (w 0x13b405340a98652 0x2c4044804106c6 0x31e200dc19b0036 0xf22020c923014a))) (q (q (w 0x58c1c581b7087e 0x22617784911432 0x4041e480bd036d 0xbbc6448323066a) (w 0x297c678872a815f 0x1c9c67987c8817b 0x7cc12c40bf801a 0x18c44040d38312)) (q (w 0x94c1fd406390f6 0x12cc41c81850c5e 0x80410486210c4a 0x204417780af0aee) (w 0x197c36d887b10ee 0x199c52586610eb2 0xb4c10f40d7805a 0x1e540fd82d31b72))))) (q (q (q (q (w 0x1b6c3458089015e 0x16411240e38cbe 0x93c3ca82d3000e 0x39ac0574059848a) (w 0x197c34586db0112 0x229c2fe87c681fb 0x14c405d856c823b 0x13ec21084ac8177)) (q (w 0x24742b68a690ae2 0x319a090c1290a3e 0x4a63fd89c904a2 0x4a402080fd0f29) (w 0x50e33087590036 0x50a032c0650341 0x14bc49741438012 0x15c43c78b81029a))) (q (q (w 0x26fc241848b0ade 0x20043fe87f30b56 0x51600387ff0ff6 0x1d1c3928bab0e55) (w 0x37dc67980bf1026 0x198439a80fd0f2a 0x20120c1ccf50292 0x60c01641878916)) (q (w 0x50c0a284f30242 0x61c3a341838036 0x2d1c2d5800f1026 0x2f346fb846f017a) (w 0x31c407e82ef0f2a 0x50c0a286610eb2 0x16144ea40bd8036 0x18843128595086a)))) (q (q (q (w 0x2f341048abd0556 0x1b6c17780af0aee 0x199c52587590cbe 0x47433087350ae6) (w 0x33c194871f07de 0xa5c3b080bd005a 0x60c00d8143028a 0x2c6405b89fe817b)) (q (w 0x2f445088a3113e 0x1c0a181450306 0x14e45bd40b78036 0x48428f891d0756) (w 0x2e04215818e817b 0x14c41b985710ada 0x152c54c8102819f 0x40e27e87cd0f06))) (q (q (w 0x147426284e904f1 0x1e7c3e684450a12 0xe2c6bf80a30ada 0xf2c69a854b066a) (w 0xa8c15b8561079a 0x1c3c789070916 0x1ebc3ff87e70fee 0x33c081817b0fe6)) (q (w 0x1a5c00d86bf0ffa 0xa5c3b887490652 0x35e06b887c8207 0x15bc241838519bd) (w 0x155421384f8823b 0x10dc06b811d06ba 0x170c3ca81fb005a 0xca438880fd015e))))))))) (q (q (q (q (q (q (q (q (w 0x41c32f868b0db6 0xfe207ec10302f6 0x1f14483810f0546 0x35c450889f0f4a) (w 0x41c2e180fd005a 0x197c36d817b0176 0x1d6409440d78206 0x1d207ec01b0cc2)) (q (w 0x6ec080832100b2 0x4bc736806d050e 0x1e541e880a70546 0x1b1c058864105c6) (w 0x3f4017865f0db6 0x24b40ef4059800e 0x2942053c1ad06ee 0x27c421e856b0b92))) (q (q (w 0x116c3d740fd8936 0x6c0cb850900ca 0x241c15182c8823b 0x1ebc28482308243) (w 0x534279807d005a 0x4743f981210f1e 0x6c3fe88010ffe 0x4760f1876480fb)) (q (w 0x1e52069c43701a5 0x9fc05541218432 0x4be14d87948157 0xb820a1c29f0f29) (w 0xa843ca414584fe 0x60e10d8794829b 0x1e5204cc0990f29 0x2743ca40938126)))) (q (q (q (w 0x2960528794813b 0x1e520c3c27f0edd 0x1dd43ca418984ae 0x63e13f8c9a8317) (w 0x1e520c8c27f1295 0x9fc6574193990e 0x67667987948333 0x1e520cfcd570f29)) (q (w 0x10c43ca41a19af2 0x69e4be8794834b 0x1e520d6cde10f29 0x37943ca41af9366) (w 0x6ce39087948363 0x1e520e0c9890f29 0x84c3ca408f811e 0x74e74b8794838b))) (q (q (w 0x2b9a0eccacb0f29 0x248c3ca41dd84fe 0x7ae4ba879483d3 0x1e520f7c2250f29) (w 0x9fc48541f192aa 0x7de69f879483e7 0x1e520fccdcd0f29 0x10a43ca41fd8e12)) (q (w 0x84613f89e48403 0x1e52109c27f0d1d 0xc743ca417582ea 0x2e00587948433) (w 0x1e5210dc21d0f29 0x2843ca421d98f6 0xe601c87948143 0x1e5202fc05f0f29))))) (q (q (q (q (w 0x9fc139421f8806 0x89671487948447 0x1e5204bc0970f29 0xd9c3ca423186b6) (w 0x19e0338794846b 0x1e5202ec05d0f29 0x4e43ca403d807a 0x83e10787948273)) (q (w 0x1e52020c0410f29 0x1e243ca40bf817e 0x5e00b8794846f 0x1e52015c02b0f29) (w 0x1405c42399bee 0x8ee00480408173 0x1094123839b0705 0x1b6c34587590676))) (q (q (w 0xbbc32f8661117a 0x90e083807c847f 0x3d412888e31001 0x1ebc1ae8a570a12) (w 0x6c12180b114ba 0x1d445e88a681eb 0x41c28480650487 0x40c05b4065832e)) (q (w 0x192017c0f5005e 0x1b6c00480410112 0xbe017865f0d16 0x22f202cc059016d) (w 0x204a032c8ed1a76 0x4bc3a3800f08c6 0x2de11c80bf0436 0x287c31484df047d)))) (q (q (q (w 0x229c45287a717ee 0x224272887d1126 0x2f4279806b016e 0x1c44003814919ea) (w 0x19843ac868b0652 0x7540fd82ef0b1e 0x2de32f86db015e 0x55a05ec2250ba9)) (q (w 0x19426085f1018e 0x4cc3e380751666 0x1d8433380b705c6 0x287c45281d5052e) (w 0x18a4330875905de 0x7ec05e8089114e 0x1b6c3458579015e 0x1a2c01780d30cbe))) (q (q (w 0x19602c807d0cbe 0xd1c53f40758162 0x29741ae88010f5e 0x38c284824280fb) (w 0x6c1ae807d0ada 0x1d402c806514ba 0x19610d8d0480b3 0x19c2b6851d09d1)) (q (w 0x241c2b182a30a96 0x122c0a8829705de 0x33c003817b0f1e 0x6c3f987ff0ffa) (w 0x3a7a00dc059005e 0x8440dc80670442 0x1da40358163021e 0x1c2bc82ef0b86)))))) (q (q (q (q (q (w 0x1f1c3f0839d0176 0x2ec17180d7005e 0x19e00d805902f6 0x22406981fb00c9) (w 0x197c36d868b015e 0x16401785790b86 0x16406b817b00ce 0x1324278401b8036)) (q (w 0x164276801a805f 0x15b42a58b328037 0x1c1d387d5070e 0x166003801b10ae) (w 0xe1c2b6854b0c31 0x1f541ce8007074e 0x6c4298855074e 0x1e02c84ed000e))) (q (q (w 0x67410f811f1275 0xf8c4b4806a8037 0x108c2b74059814e 0x19e0ce872680cb) (w 0x19443278b9d1ae9 0x75c08d825c80eb 0x814474832305da 0x15fc310407d86f6)) (q (w 0x122c42040898b0a 0x540ea815e815f 0x2de5eb825b0eda 0x2f3a03ac51d00e9) (w 0x12bc2cc86b10b52 0x404282850307d2 0x1cd432f86db0646 0x24d43ff40bb8cc2)))) (q (q (q (w 0x2ee29280ba817b 0x2940f481630431 0x3a40578798817f 0x99c03f40af8a3a) (w 0x46c1b080ea80ff 0x31e144832305da 0x1f2067c5ad02b5 0x21d447482fd067a)) (q (w 0x197c36d86c70dca 0x25e0ae809680fb 0x46c0b980010d31 0x190c36a8361022a) (w 0x1fba000c65f0d16 0x7e400d40d383e2 0x75417a401b8f72 0x32241c7838d0452))) (q (q (w 0x197c36d892910ea 0xbbc33087590112 0x1a9c1c7836081af 0x322410686b501e6) (w 0x46c08a85b70c56 0x1df432e89370db6 0x1c5bc865f0c86 0x138450f40e385de)) (q (w 0x2de432180e31416 0x1fbc18b8a3d0172 0xbbc3fb87e7000e 0x2a1c4c5872a81c7) (w 0x1642079c1f9033a 0x9ac3dc89690a6a 0xc5c005806b0162 0x80415183ba81eb))))) (q (q (q (q (w 0x19b43af41038dee 0xe4c37b86db0d16 0x191c05887b8821f 0x46c1018322822b) (w 0x4be087865e823f 0xe2099c17f034d 0x58c09e403980fe 0xc142bb81848293)) (q (w 0x2f5c3b6817100e2 0x197c36d84990232 0xbbc04486671496 0x4f20a8c6610eb2) (w 0x8ac179835902e2 0x46412d8b2103aa 0x22405c865f0db6 0x55e330875905de))) (q (q (w 0xe4c19683b90001 0x55c3f787ff0fce 0x292c31481850c5e 0x12cc04486210cce) (w 0x19843ac85770c4a 0x228a000c0b905de 0xe341fd41118222 0x75410480d1056a)) (q (w 0x322451488751252 0xbbc044865f0db6 0x1bb401a86610eb2 0x92068c2ab052e) (w 0x96003816302f2 0x240d38ec3013d 0x4040a44157814a 0x22820a4c1bb0372)))) (q (q (q (w 0xf5c06240dd81ba 0x12bc09585570a92 0x1a4c31284330fae 0x34c43186e3157a) (w 0x197c345800710ca 0x199c52586610eb2 0x4ac3ef40c585de 0x1fec19f831b0f8a)) (q (w 0x2dc035415b81ae 0x18bc3d783bf02e7 0x126418b81cb030a 0x199c525865f0db6) (w 0x19843ac86210112 0xad40b9417f85de 0x2d9419a83370d46 0x182449482c70dca))) (q (q (w 0xc5c003812b09e6 0x22432f86db0932 0xd4330875905de 0x9420b9c2970dda) (w 0x5fa0cbc0070026 0x1bb4003803502e6 0x15dc3108627052e 0x5ce17786610eb2)) (q (w 0x8bc008815f0ed1 0xe4c4e881850c5e 0x209c3ff88dd025a 0x56c2bb862102e6) (w 0x199c52582970dda 0x19843ac82ef0112 0x46062803f0012 0x1b6c008802502ad))))))) (q (q (q (q (q (q (w 0x2012008c2ef0cbe 0x2cc072830b0b5a 0x2af4155862d086a 0x1fbc43186e3081a) (w 0x202c430886510b2 0x2243338a4b062e 0x2ce330875905de 0xcd4227807505b1)) (q (w 0x35c3fd887b0222 0xc5c0ed80dd0aee 0x19843ac82ef0112 0x3161c9839880eb) (w 0x2f5c12d801502a1 0x14c4569806b018a 0x32401a817f09e6 0x126414b86ed062e))) (q (q (w 0x1894257865f0db6 0xfc03a86210c4e 0xbbc33087590166 0x1ffc066887e806b) (w 0x1d43108197006a 0x1d6400380b3007e 0xd600882ef0cc2 0x10d440282bd019d)) (q (w 0x18bc316848b120e 0x10343cc8185157a 0x219442c88630dc6 0x199c525880b10c2) (w 0x2ce59e87a480eb 0x1c031807301a1 0x18943338a4b062e 0xbbc33087590aee)))) (q (q (q (w 0x3362a5883c80c7 0x1dc437685310ada 0x72c41a88dc819f 0xa5c0598063019e) (w 0x940e98075007e 0xbbc0448011006a 0x1c18b86610eb2 0x72c06787c880c7)) (q (w 0x74c03a80630b1a 0x2240088035004a 0x1bb418b800705de 0x463308759052e) (w 0x1da201ac51d15a5 0xa5c37682cf07e2 0x18e177865f0d16 0xe403ac0130251))) (q (q (w 0xfea067c23b000e 0x1654259822d0412 0xaac312862f0d5a 0x1b8c20689b9030a) (w 0x202c430885910c6 0x199c5258735062e 0x19843ac82ef0112 0x4460128ecc81a3)) (q (w 0x4c03981291452 0x34432f86db062e 0x2e43308759019e 0x4a60038011000a) (w 0x2e440e484970f4d 0x71c00041518ffa 0x16b437d40018386 0x1da453184350412))))) (q (q (q (q (w 0xe4c55e86ad0b2a 0x43f981050556 0xa5c3b885770c4a 0x2e43338a4b0e6a) (w 0x19843ac82ef0112 0x2443fd40018282 0x50406481510002 0x600280b901a2)) (q (w 0x21f444f82330f4d 0xee419b832d0123 0x4040968a290192 0x74c0db806d07d6) (w 0x411c80250292 0x22432f86db0252 0x1d6406780d105de 0x4400280b90cc2))) (q (q (w 0x17ec6a94001800e 0x218c3718453182a 0x4618b886110ca 0x81460a83b31911) (w 0x42064c2ef0db2 0x1cd432f86c7000e 0x43338a4b0cc2 0x41649a88a48023)) (q (w 0x10a094c0110002 0x31c05c404385de 0x4a40878393040a 0x2240218823113e) (w 0x1d64000801105de 0x198436386db0d16 0x5403840018cbe 0x2f5c3b6801182e2)))) (q (q (q (w 0x1f9200ac25b0232 0x28b41b2839101e6 0xc5c003807b00c6 0x1c62c780d70682) (w 0x50403d80e31001 0x162c057885880f7 0x1a4c00a87d700d6 0x1c43287ef0026)) (q (w 0x1264000858f062e 0x1c4432f868b0db6 0x1a72063c2ef0652 0xbbc19186350022) (w 0x1ffa008c65f0db6 0x2aec08080111736 0x3abc31386b1095e 0xcfc19a82ef077e))) (q (q (w 0x13cc3d7401181ae 0x440358015018a 0x35c01f8071067e 0x163c18b8007018e) (w 0x126414b86ed0002 0x1822008c65f0db6 0x219c07786470036 0x16a42334015800e)) (q (w 0x21643cc848b100a 0x5401280d303a6 0x2194005886300d6 0x42bc8317000e) (w 0x2e17780110336 0xafc3138eaf0f15 0x26409640158f3e 0x9140fb897f002a)))))) (q (q (q (q (q (w 0xe4c46e88df0546 0xcd419f802503a6 0x2c06b803f00e2 0x163c2bc801105de) (w 0x16a4402400b8002 0x1fc14c84831612 0x218c3f7823d0026 0x46002800710ca)) (q (w 0x42c7800700f5 0x7d41e940158016 0x15b42b785310a4e 0x5041c98a630a96) (w 0x1c008801502a2 0x1dc400580010af2 0x3b0c74f4011852e 0x9406981b9036e))) (q (q (w 0x42bc800705de 0x66c32f86db000a 0xc8a00ac00b0022 0x52474f81fb0222) (w 0x4400a82ef017e 0x42bc865f0db6 0xa2a000c00b000a 0x2b450f400b83ae)) (q (w 0x4621981630bd6 0x13f424b8c0f10b1 0x17942ef801110ce 0x218c4fe824f0922) (w 0x1dc43a4800710ca 0x1d6432f868b052e 0x43338a4b0cc2 0xa54452401185de)))) (q (q (q (w 0x19843ac82ef0112 0x1a2c177801104fa 0x1f1a00ac0010cbe 0xcd4039833f1cd2) (w 0x1bb418b80071cde 0x4418c8011052e 0x5400883b70002 0x432f86db0d16)) (q (w 0x340fc80668003 0x1e9c0e787e08023 0x6e5f2819e802b 0x1d2c3d4801106bd) (w 0x6e00d80408023 0x322402c816b0fad 0x217440583171452 0xd8201fc65f0db6))) (q (q (w 0xbb403e80eb0766 0xa2405d806b0236 0x32419188230f8e 0x1b6c3638317040a) (w 0xbbc044865f0d16 0xcfc19a86610eb2 0x219c314850680b3 0x18e1c9806280cf)) (q (w 0x197c24c806f0089 0x1ac4f687b8808b 0x28a459081010212 0x12d2037c2ef062e) (w 0x424367869d02de 0x165c1ac80b703ca 0x61431284af00de 0x1b8c3f7862d0c5e))))) (q (q (q (q (w 0x202c431850710c2 0x1cd432f86db0932 0x22431c86671496 0x1be330875905de) (w 0xa8c1228d8503dd 0x354a039c8dd11be 0x141c37186d90cae 0xbbc3338a4b10c6)) (q (w 0x227c02c810e80f7 0xd4068806a80b3 0xd618b840d0c4e 0xd406781f100dd) (w 0xbbc3128067095e 0x19843ac80070dc6 0x19e0038074806b 0xd4000831700e6))) (q (q (w 0x1ae330875905de 0x1ac039819b00c5 0xd4000831705de 0x4276806680d7) (w 0x352033c6610eb2 0x4f451484130682 0x1b6c01281b70202 0x66c03580350cbe)) (q (w 0x13b4000402580ce 0x1640aa4025804a 0xc5c003807b0086 0x9432f82970dda) (w 0xd8417680ea806b 0x43c1c982050512 0x47c0218823113e 0x2e4177807b0112)))) (q (q (q (w 0x1a2c3ac8025006a 0x197c33086c70db6 0x5742dd4025800e 0x3d443340358956) (w 0x400980250fde 0x10e0128071000e 0xbbc13583e313f9 0x1c0008317007e)) (q (w 0x1bb40aa865f0d16 0x10c18b8007052e 0x1c0098062807f 0xbbc08a403f807e) (w 0x2e4000800710ce 0xf8c4d64043807e 0xe4c1a0810280b3 0x1f2a031c0430cbe))) (q (q (w 0x1eac2af81d107c6 0x40218063006a 0xd04097403f807e 0x1eaa031c043007e) (w 0xa8c15685bb0956 0x10c03188a70632 0x29740178001007e 0x1f1a000c001004a)) (q (w 0x122012c7a703a2 0x2c2c46e402f8b2e 0x6b40998192807f 0x582021c0a50012) (w 0xda407d80c10a56 0x2aa41f680a10822 0x27c0a1818912e2 0x326411a8139035e)))))))) (q (q (q (q (q (q (w 0x7a2031c1830af2 0x27a40e04067843a 0x7b2035c0050082 0x24a413082bb05f6) (w 0xe4406f86e50daa 0x17ec2ca406f82d2 0x23ec21983e90bb6 0xafc3cb819f028e)) (q (w 0x199c45c87351496 0x1f5442885770cc2 0x211442a8853074e 0x27a038c001000e) (w 0x4ac3e640738012 0x2d9407883911606 0x361c0fd8073028e 0x1ffc33085ab0e6a))) (q (q (w 0x20043f787fd0ff6 0x2aea039c0070026 0x3b203ac1350976 0x124c26c8325064e) (w 0x132c21385d10d0e 0x151c2a0853b0ad6 0x1d433a8ec7060e 0x154004809f0326)) (q (w 0x1eec007407b846a 0x51c00381a51276 0xda41e1400f813a 0x21843f780210c6a) (w 0x198439a800710c6 0xfc45b802080fb 0x1bdc39a807d0166 0x3b1c32f866102ca)))) (q (q (q (w 0x4b40078075005a 0x1ec0368147013a 0x1c402a800700e6 0x3e03880550086) (w 0x1ffc2d585a311e1 0x12740a380648043 0x1fec14b87490042 0x1ac01c80131002)) (q (w 0x122007c007001e 0x211401880218576 0x44268807000e 0xe4442a87ed02d2) (w 0x1c42283a70faa 0x182018c00110a6 0x1f541c888550036 0x40038845074e))) (q (q (w 0x12740fe401b8062 0xa8c15f86510f2e 0x52c20d86e5066a 0xe9c3ea839110aa) (w 0xc40528007108a 0x107a00dc01b0002 0x3c00d80318af2 0x83c32485708093)) (q (w 0x11cc0d9809d08ea 0x6c02a857900c6 0x282024c00f0092 0x50c02e8189033e) (w 0x124052814d013e 0x6e007801b0306 0x63400380390061 0x12600780010036))))) (q (q (q (q (w 0x60c02480a500cd 0x4007801b031a 0x10e41758c68801f 0x9dc2f083830bce) (w 0x9140f7401b830a 0x8bc1518d850036 0x1a2c5258bc90726 0x199c02286ed01f2)) (q (w 0x211460982970cbe 0x2144429884d100e 0x1e5c00380130002 0x40078461012e) (w 0x6c11d87ec8037 0x26545a7401b8002 0xac00987ed014a 0x1c422800f0296))) (q (q (w 0x162200dc01b0002 0x11fc21985db0bc6 0x82a015c49b169e 0x126c1c988ef0a96) (w 0x1c00988010fde 0x3f4024c00f008b 0x1540214063801e 0x62a021c0630036)) (q (w 0x12202ac1a10c16 0x2e3c02a809f014a 0x3c2bc81b31932 0x12600d80430306) (w 0x124031c579149d 0x6c0218183001e 0x10e24d80648037 0x246c2b7839506d9)))) (q (q (q (w 0x1ac3f7849b006a 0x1c009801b001e 0x1265c0856e806b 0x15404f804108ea) (w 0x15e423981b3171e 0x1c00980350306 0x6c0c68005001e 0x1ac01c40358002)) (q (w 0xe600d8035000e 0xd401c818300c5 0x400d818d001e 0x6e52e8048801f) (w 0x23f40c880e7031d 0x24d442a40358276 0x4422818d0073 0x1fba020c00f000e))) (q (q (w 0x3c0038013017a 0x11ec24181868093 0xdc421983e9150a 0x219c371824f0dce) (w 0x1c432886310c2 0x198439a82970e92 0x357c2544055801e 0x6ec09881270012)) (q (w 0x10401a802d000e 0x6e201ac049001e 0xabc45c87e5150e 0x3c02a80351152) (w 0x1c1fa40358092 0x15447a810480ab 0x1b404a8a61051a 0x1b1c0248007006a)))))) (w 0x1ac00f0cbe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,55),(2,1761313),(3,193),(4,1695883),(5,1360219033223684131),(6,16107331696),(7,1695790),(8,72541415890073113474744353),(9,16644571167),(10,702640713821069345),(11,39881505360132799395595038771172868127),(12,487333201014065487681190789789440178241576),(13,1085494517749235742),(15,708171223601783476480765640736),(16,18777515905897182548976413706994049050),(18,684626315311587361),(19,1085489020795486409),(20,74960485050426290113871894),(21,896343550735798011287080624226),(22,1753174),(23,487302129944563309734228102554402567741466),(24,1117024664486862894),(25,83018967040070),(26,9150666050928236347424),(27,108208048306892169431007289),(28,8855256846250518372384),(29,53198934853679317580349574),(30,62266173711751757956251694),(31,7084198304780330213408),(32,16107823286),(33,16174932110),(34,1117025212631859232),(35,38219666106967725941118444439186169870),(36,1117024662876045344),(37,58830852251686),(39,127005874454574),(40,16174522513),(42,4295352363),(44,8892195421528146444321),(46,8523310093394624233518),(47,61057284817148273964965934),(48,74960116079530312219459616),(52,1035933472109625382),(55,279806489102357303808936370205),(65,16175128783),(66,7505108120034717828284770453880930),(69,977398231155163290),(70,7084252369418885275673),(71,1040428280677720110),(72,69520835334980021743443982),(73,87420906364974),(76,87420772114478),(79,91268995694638),(81,1080984870674071696),(83,16174997661),(84,7600761199077190000662),(85,7600707155339020124207),(87,454664767158075461489915563803857628954655),(88,1974425),(89,8486150854381987700768),(90,492768747853350729740447297526393785679878),(92,704545),(97,614090803520885369427733446712),(98,792354167776081625900713771038),(102,114859759901114763456290848),(108,136903694909585),(109,113648177709826067369754654),(110,131956831289443),(114,1837523629186318408),(116,14429692049),(123,6752323568832181616776),(127,8707800057076181770287),(131,2040015),(137,1540278906014392339),(139,279804674938864631319263182879),(142,9150666051473898553478),(144,100616522227758),(145,86445280354767018848935958),(146,1116998271173886016),(156,1040432129304018990),(159,14228750536),(161,96768164479022),(162,7084346956007787855919),(165,14564114486),(167,6774938895399978805198602399047727),(169,8855301933380928405522),(172,61151262878699353175269125449089949710),(179,517289347477400918497127154218438469369885),(186,64985924732963950345469998),(187,100617394896953),(189,2039953),(190,2434168957717639150335545359745056),(193,127005875298350),(198,12214255649),(199,8486326515111373619247),(201,657603620183785518),(202,113652235457531252229070921),(203,16644292725),(204,8486326515111373692975),(208,96768164454446),(209,175934276116528),(212,127008761110697),(213,255045873156951779398740230154),(216,87421241925678),(218,16175038676),(223,321),(226,75264155630656302175559726),(233,87421510361134),(236,96767426256942),(238,69520835510645698730262575),(239,14832697501),(240,98416089710726),(241,124804368777350),(243,3367551376800496292246586264113355109792301090),(245,1040432131183132718),(249,8855085709465080946720),(252,87421711638574),(255,299613227610234533879222730786),(259,702645114417717281),(261,8892321549803355381792),(265,91280983579209279060885518),(267,121510599155912),(270,91269868142638),(273,39880734452748334682312746103413661710),(275,9150670557827942711496),(280,69823066965548806469451822),(281,4169428079254035374094),(282,136901479964718),(283,118209782013998),(284,10671448110),(288,91282754682830183748460558),(292,1288077324264382489),(306,172630640795674),(309,1116998272919207993),(310,6774919088358833793343727323439168),(314,8855301933380928405551),(317,14765203601),(322,3288653839),(331,413),(332,16711811229),(340,1085454381883727902),(341,1630361895557521419),(365,5608458752491461664792),(379,11806780985167745253406),(380,16175128797),(391,47834259308566),(404,428),(425,62129386946608),(439,1441218405574352921),(444,9150409306712719835270),(452,16175038609),(465,544757698065646726459652522136),(467,12215099446),(471,8523219946076536823834),(483,708163967980821443047607353376),(489,864778000075456545),(490,911196411547478132293647327262),(495,747785607533317614725862613039),(497,16174522521),(501,87420772081710),(505,12322888955985366491143),(511,100949475365900790123454481),(516,58030837634430405412380686),(517,202317723639856),(519,8523224525001234538639),(531,16711819465),(535,130299309383722),(554,864776894724636704),(562,74962256244154367358713888),(564,1504246261309063238),(565,208922041909369),(587,16711393425),(588,3547423),(619,13960282269),(630,2040049),(633,1253521),(687,9150287701274698194977),(690,864778000343957537),(697,1612415116274950179),(700,227),(701,136355079839911),(712,1693419986183716889),(733,16174940336),(736,15975596522643776733231),(739,747788326878469900157426458666),(741,1693419988130267224),(746,9150666051479267508390),(759,277331515939561726010775109666),(772,12886179901),(775,208914994790460),(797,1286233),(802,8855364983772758269967),(815,432),(816,420),(818,424),(819,416),(824,96722588789153246367678496),(832,15089887040847405711394),(836,3514655),(837,3547451),(838,116010759012502),(846,17594266632214),(848,8855301932278463528992),(854,58830784872486),(857,3186983),(863,131951999426590),(867,3547439),(874,4026941466),(881,126456722907200),(882,35738154827808),(891,3547457),(895,7302553858654636807934968194465862),(899,6752224488540732620824),(903,3481935),(904,3514703),(911,3514711),(914,1035908187906162790),(915,1080944184179867760),(917,1116972981198831736),(923,3481959),(928,7084297404314104045593),(931,80273610948714),(933,8855121781696299016225),(935,355801964828868625),(936,3481963),(940,3449203),(949,7870367244415686452791706793541649),(956,508963937799495697),(959,1080969474155085885),(963,292764765259038737),(975,63779258589244),(985,684627416971264024),(989,62126769299473),(1028,819735405792378934),(1033,927821796849270862),(1037,4464634545524142047297),(1040,1441187618644819997),(1051,11142914363599129722894),(1057,136353267228750),(1082,35737886392352),(1090,508942495779250208),(1091,1441187618644811805),(1109,35737886261277),(1115,175934276116512),(1116,35737349390365),(1118,8120893496),(1119,3449209),(1126,792356585258722879859044245536),(1128,463919145969901590),(1132,8855121769051915493463),(1133,100615380738099),(1134,4362469408),(1138,132506722099376),(1139,12618036865563303231567),(1143,8120926268),(1144,13577884589029197217822),(1146,1360145914559586318),(1165,16175005903),(1170,936862535235395729),(1172,35738154893344),(1173,864778550032515136),(1177,508942496047685664),(1178,62126769430560),(1181,864771402066083904),(1186,1040449725382910154),(1187,3481903),(1188,58827899002906),(1195,940945655496914586780666634288),(1197,4362534944),(1212,3416445),(1213,247614305056154502556540813318),(1216,113810125070475),(1222,91279507839656994017574926),(1231,12282224787),(1235,8855473096552094556231),(1237,7932924202246808387719),(1238,864778000343892001),(1239,544997684231733304),(1244,8486466157489234174016),(1245,1035913683047817277),(1246,1035946125621125267),(1251,1080969475833340048),(1254,1035914786183626779),(1257,3481969),(1259,7600923328665922953231),(1278,11585420055184255893551),(1290,10671595662),(1291,6752224489090489335836),(1308,136904768684244),(1316,87421510361227),(1317,3416427),(1322,10551893412126692392977),(1328,1080969473349263407),(1332,1769677),(1339,8486470663288824971398),(1341,86871687438366),(1345,1040432123062132782),(1346,113813010768017),(1347,9150301219222755262584),(1352,10671497355),(1356,1802441),(1361,8855486620552029077654),(1362,1288047087694618638),(1373,136903627784342),(1378,1020135437826175645975857856537),(1388,35737349365777),(1398,114363102478471),(1401,100616455315591),(1407,136903963369680),(1409,9150296712868308394014),(1419,968374535332282392),(1420,66528037658684),(1432,14497259677),(1433,8120926237),(1438,62126769307665),(1450,113811735699591),(1453,13577312602188029632529),(1459,131955220652110),(1465,66498742345067553988214924),(1468,3408064),(1482,136905573720217),(1488,8486479672687237652682),(1493,108203325476540737525571663),(1495,100616455241874),(1496,127005875232903),(1502,927847086824210493),(1516,1072128616654514500039738646542),(1520,3506368),(1522,111611101716619),(1531,12322933991431280402446),(1534,9150296712869919252510),(1540,702645112874147868),(1545,126456051818550),(1547,100615985504398),(1581,10671595655),(1605,136347495292971),(1608,1630427866859126826),(1629,716156463526002742),(1635,828762947891486858),(1643,87421711663243),(1644,927828394320977935),(1647,12322888959833724805134),(1652,1080950782457413659),(1654,7600923336362504347663),(1666,8523413693231168536710),(1667,100616455315603),(1672,968374535870177414),(1681,112712559599764),(1711,74959009283906837427200087),(1715,1080981022584717456),(1716,91819892498566),(1739,208915330203708),(1759,100615985537171),(1769,100615985512601),(1770,127005942538409),(1774,1085481323139948679),(1777,6789226076824111595666),(1786,824246153319178382),(1803,136903225057464),(1829,100059182391339),(1834,1630433370859986986),(1844,16711614617),(1847,1441257440988823600),(1871,8523413693231168536719),(1873,87421711687819),(1938,100615985438855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2393250 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12401a8b550081 0x1b404a8240806b 0xabc2d588f08093 0x1ffc40087ef0ff6) (w 0x232031c2970e92 0x24ec4c0805b150a 0x6e409b81310f72 0x218c02481bb182e)) (q (w 0xd4031865f0d8e 0x104003800f0026 0x1965f28a8480b7 0x305c09880250e8e) (w 0x36fc3a340678376 0x19c04a809b002a 0x335c28880c2802b 0x285a033c1b9150e))) (q (q (w 0x1c1c033820700ca 0x58c4a483b50722 0x6ec60b81b90262 0x18c02d80150172) (w 0xd4003800f0026 0x1b1c00a80490082 0x10401a80630cbe 0x16c003800f0026)) (q (w 0x3c020806316aa 0x11400ac0070026 0x1060218014806b 0xa34147824d0355) (w 0xab41c6838f0196 0x26c3cb88cd1012 0x1b1c020806d012a 0xd414b865f0dda)))) (q (q (q (w 0x21444268007108a 0x89a021c00f0002 0x214c24d8aed1caa 0x10c5258ddd1c96) (w 0x5400780010cce 0x1b8c0154043806a 0xae43186671496 0x25447a842f01fd)) (q (w 0x218c02a802b00da 0x218432f849b0d8e 0xd400a800f000e 0xb456287b28057) (w 0x1161f180a71b7e 0xd441b787870f19 0xa32024c2970dda 0x16e64587ab055a))) (q (q (w 0x11402480b11319 0x25404d849b00b6 0x197c363804100da 0x10c01a8015052e) (w 0xd2015c00f0056 0xae015804316aa 0x15bc5d08027042d 0xac002849b1236)) (q (w 0xe340f34015802a 0x197c49988850d8e 0x10cc6484027855e 0x93c202894507be) (w 0xe4c31e879e8057 0x1ffc15788f105ee 0x1d2437687ef1002 0x4c00787fd052e))))) (q (q (q (q (w 0x126c00d4035800e 0x540038013006a 0x1b404a88368037 0x7ec6b48df50d8e) (w 0x3c2ea811d0cbe 0x6c2bc81a91762 0x16ea01ac009002a 0x215445c849b0546)) (q (w 0xe9c3ea83911266 0x3c0008007108a 0x10e46d88bc8083 0x10a022c0350081) (w 0x1ee44fe81310a22 0x2ec400480b106f2 0x3c003801b002a 0xac1fe802d09ae))) (q (q (w 0x1b1c3458a4b07be 0x1c431865f0cce 0x5424d8579001e 0x126c17c820a8057) (w 0x104022802b002a 0x242bd8cc68057 0x2084151833511ca 0xff426b87e51172)) (q (w 0x2624d82970dda 0x11fc492806d00b5 0x1b1c454849b0012 0x20ac645865f004e) (w 0xac42b889b10ce 0x163c0078001000e 0x632004c01b002a 0x20c0008009006a)))) (q (q (q (w 0x24d43934009802a 0x1c01c8844801f 0xda473440158002 0x2608380088037) (w 0xc09083eb013d 0x26f468881748007 0x29dc34680278276 0xae09d82370012)) (q (w 0x9a01ac1270361 0x8dc09d8baf0306 0x2640f040278012 0xe609c81eb07d6) (w 0x1dc42a583911b2d 0x215c14b84650faa 0x1c0008845074e 0x7ec4de8bae8083))) (q (q (w 0x1ff45d5804b005a 0x1fec40085ab0fe6 0x1cdc00380130ffe 0x10e00480410cca) (w 0xb458b835101b5 0x1fbc40087fd1756 0xa5c3b087ff0fe6 0x1cdc00380130ff6)) (q (w 0x10c00480410cca 0x1cdc5d588628087 0x216443088670cca 0x1160168009000e) (w 0x206a024cad90fc9 0x16ac5d5884316ce 0x1eaa025c6650e6e 0x2cc01f804b167a)))))) (q (q (q (q (q (w 0xb40048007008a 0x12e02080430056 0x1c944098d5f11a1 0x40409b81310302) (w 0x12c0d881d3006a 0x104004802b005a 0xfac39340358086 0x12e00681a10286)) (q (w 0x271c43a83351bc5 0x21940d8804b0546 0x234202dc00d000e 0x16c080812711b2) (w 0x269c45286ad03f6 0x10c020802b005a 0x22a4450800910fe 0x15dc0174035806a))) (q (q (w 0x5a444383910e6e 0x1f5433286ed00de 0x1fb41d38851052e 0x1c4228807109a) (w 0x12dc51c402f8002 0x10628e8abb1546 0x1fbc42c80af0245 0x19943878009000e)) (q (w 0x1fca02dc65f0932 0x1f8200bc009002e 0x18e44987fd00de 0x21425380cd15fd) (w 0x147407480630aee 0xa5c3b8865f0dee 0x1e9a032c6610eb2 0x15aa033c7fd14aa)))) (q (q (q (w 0x1d6428e8085084e 0x2a4062406b8cc2 0x19c2bb806b0aae 0x126402d801700ca) (w 0x404003865f0dee 0x2401782350082 0x3a43d24017806a 0x1fec34e874f139a)) (q (w 0x40400b800910f6 0xd401782350082 0x234431d87d6802f 0x13cc3dc810b0492) (w 0x1c3f7885904da 0x13cc1e340418012 0xcd422a405b8012 0x1942032c0070662))) (q (q (w 0x4044688509116e 0x16540fd85a900ca 0x15dc02d83ef0d5a 0x199439b849700c6) (w 0xbc32f84990dee 0x18e3dd879c80b7 0x1ab40fd88b70661 0x18c1f783ff0f4e)) (q (w 0x1bdc332870f0012 0x1c06240678cbe 0x28e2038c65f0dee 0x40446885091662) (w 0x15dc2ca85a900ce 0x1cdc38783ff0f4e 0x2403183ef0cca 0x19408080a880cf))))) (q (q (q (q (w 0x1e9c35681fb00ce 0x1c403183ef07fe 0x1c3c016804100b6 0x5c32f84990cca) (w 0xbe01a8009005e 0x7e24b84f3003d 0x2d6c5fb841902f9 0x1e9415f80770916)) (q (w 0x218440f887b003e 0x18e4003802f0ff6 0x1264332870f13a6 0x2401a80170cbe) (w 0x20403b80b4802f 0x1c4328237008e 0x1d44450887f0ffe 0x215406e80090cca))) (q (q (w 0x295200fc0170002 0x125c5d787a90202 0x44c356815303f6 0x229400f802d134e) (w 0x21fc00687ff000e 0x126400088551142 0x5c194871f0cbe 0x33200bc0350012)) (q (w 0xa5c03586ed0ee2 0x147401588451826 0xd40048001000e 0x304c01b401f802e) (w 0x21243ea83ef1042 0x1c42283a70296 0x199439b80090002 0xca017c65f0dee)))) (q (q (q (w 0x1b421a81bd12f6 0x122c11983f308d2 0x16b449581d30f32 0x7ec155859515e6) (w 0x26e443180690dc6 0x1c405885d10b2 0x1cdc387802d0012 0xc3a019c6650ea2)) (q (w 0xfbc36a879f0c36 0x60440987470c12 0x4dc098816302f2 0x1c0d881d30202) (w 0x2cf43ce40378012 0xf841d140418012 0x28c54c856f1ba6 0x59a023c55702f2))) (q (q (w 0x1e843c685ad0bf6 0xaec15a82bf0b2a 0x182401f86e50aee 0x1042b983ef008e) (w 0x1c0178033006e 0x1d4439b802d002e 0x7c14b87710cca 0x1c9200fc009006a)) (q (w 0x74c09b81310302 0x26ec372402f8362 0xbc3d28047057e 0x1c00f885110c2) (w 0x7e00b80090002 0x3400182390e4d 0x400b801f10aa 0x2c0c5fe89ae802f))))))) (q (q (q (q (q (q (w 0xc1bc401f9002 0x5a017cdbf03f2 0x88c42c4033802a 0x75c66c885d0fde) (w 0x5c33289470b8e 0x31201ac009000e 0x298466c80350812 0x1bb400b8007092e)) (q (w 0xd60048043052e 0x1fbc6768aa50fad 0x1f3201bc009000e 0x102c5de8391022e) (w 0xdc00582af1266 0x251c344803504ea 0x1c332832913a6 0x2fda005c0170012))) (q (q (w 0x24ea01ac2130b26 0xfe4cf8a911e4a 0x16ac01f87790f31 0x219442c886110ce) (w 0x3a020c009000e 0x3e4cf8a911e4a 0x267c5488f2506f1 0x275c01a87788087)) (q (w 0x2164430803f0f32 0xd6004800710ca 0x3c0f980470c11 0x19944a3870f006a) (w 0x2c00b8009000e 0x1824499400b8066 0x1932007c497000e 0x348c22c8b73062a)))) (q (q (q (w 0xd4c09f81df0b52 0x39a42418d671c2e 0xc43f640178532 0x2c00380130002) (w 0x74c0ec8cba8067 0x184151826b0362 0x1f541c886e51252 0x1c4228855074e)) (q (w 0xc400540358002 0x22e2019c033006a 0x1bc0b483910042 0x21541d387ed0faa) (w 0x1c4228807109a 0x125c30440218002 0x5dc43a4035800e 0x8c401e82a3138e))) (q (q (w 0x13c0c18009000e 0xd401ec00b0042 0x13c14b86ed0ce2 0xd600580330042) (w 0xebc67484970079 0x1ffc01980210016 0x7640c94021806a 0x74c049808f01c2)) (q (w 0xa8c15f87970362 0xe9c3ea83910dca 0x4003884510aa 0x3a7a01ac0210016) (w 0x7e4013819303c6 0x60c57980091b7e 0x1bb433880070c12 0xd4010804f052e))))) (q (q (q (q (w 0x74c17240278016 0x26410e805d00be 0x4dc09d8727038a 0x9c006804b0072) (w 0xcc01080350306 0x860058009000e 0x24d43f74015802a 0x562013c0070026)) (q (w 0x2984019c79913ae 0x9c00a8043006b 0x2f8438888590016 0x19944a389d3000e) (w 0x305a013c0090042 0x9a01ecdd3081e 0x1f22013c021126a 0x21c3f18c1706de))) (q (q (w 0x298446e404b9d46 0x1c9a02dc00710ca 0x1bb402d8f250096 0x340038865052e) (w 0x4c01387ff1152 0x9e00a8021000e 0x33b401b84970445 0x202c42e87ef10b2)) (q (w 0x9c0038be10d12 0x8449a80090042 0xd4003803e806f 0x2f84388800b002a) (w 0x84332894713a6 0x1c0048859006e 0x3c00b8608806b 0x24cc442838b066a)))) (q (q (q (w 0x9c0038035055e 0x2f62007c0090042 0x1ffc3228275092e 0x5e004865f000e) (w 0xf40268dd50075 0xcd40438a490546 0x1dfc35087270dca 0x5c02d84971e4a)) (q (w 0x9c0078865001a 0x2c0038021002a 0x2e453d801e8017 0x1c00987fb0fde) (w 0x1d241ea400f8016 0x243f98297001e 0x4c40087fb0b56 0xc40c6400f800e))) (q (q (w 0x255a00ac00b0002 0xabc17b86bf0726 0x274c4bc86ed002a 0x20043328667052e) (w 0x3c00380130fde 0x2c021818c801f 0x63200ac00f0002 0x5e00580010082)) (q (w 0x229c3e383511cdd 0x2c64543855e803f 0x374c60b806d0122 0x7e439540218172) (w 0x941038b191b7e 0x2402283930042 0x2c0c68003000a 0xe00a800f0002)))))) (q (q (q (q (q (w 0x305c2e0806d0121 0xe4c58c4005824e 0x1c3c0a78005004a 0x63405c86650cbe) (w 0x298400580090002 0x540018017000e 0x49c01c4003801e 0x13c0178d07040e)) (q (w 0x2ec405540058306 0x246e98c1700a6 0x6340078003000a 0x5e00a800b0002) (w 0x24003803310b1 0xa34127801e8043 0x36fc1bc8cd700da 0x1c3c3768021040e))) (q (q (w 0x199414b89d3128e 0xc0028a611762 0x2c000818d001e 0xe00b8007002a) (w 0x3c9439381bf0095 0x1ffc00688a910ca 0x2c0c680070026 0x1bb40d140058002)) (q (w 0x7407b82971bc6 0x14c3f187270046 0x49c6e98c17039e 0x443a587a914c2) (w 0x1ffc0068865000a 0x2c0c680070026 0x362001c0030002 0x14c45ca827b09aa)))) (q (q (q (w 0x4fa002c4970aca 0xda46b38e1714d2 0x26b41e982990a62 0x6340018009000e) (w 0x1c00280010016 0x4005818d0006 0x360bd8002800b 0x14000818d008e)) (q (w 0x1ee2002c0090016 0x14007c207011a 0x1c001800d0036 0xe000800b031a) (w 0x2c0c4ad400587c6 0x1400380130fde 0x17bc0ca80e4800b 0x2ccc307854f0a9a))) (q (q (w 0x25e43fd85f7032e 0x22fc332873716f2 0x1e3c15986810cc2 0x1b940018b030552) (w 0xd3c3fb87e70696 0x20043f783911252 0x1b92005c0070026 0xe44006c9291506)) (q (w 0x143e6800b0fde 0x400380130fda 0xab4154878e8017 0x1fbc1c880030dca) (w 0x4c3e680070026 0x2c0c4944011800e 0x1f341c8800b0022 0x1c00987ef000a))))) (q (q (q (q (w 0xc1548058800b 0x2e00280070026 0x2c1e980510ac9 0x1600380050006) (w 0x4003804f1089 0x4627680028017 0x9ac4554005800a 0x10c00240138faa)) (q (w 0x425585710296 0xe9c00940158006 0x4e0008007108a 0x316c1bc80570115) (w 0x28542b781b50ada 0xc00bc1791b7e 0x5b4132401b800a 0xd342d881ff12f6))) (q (q (w 0x22f42e5860f0a9e 0x12c430486291666 0x144446888e7021a 0x2c0158861005a) (w 0x2442c885d1016 0x1400180b10f72 0x1c7c32f868b0ec2 0x11ac00d87d70652)) (q (w 0x1c43382970ee2 0x6644d58bae8017 0x51200ec13b031e 0x7fc30a821504be) (w 0xd343a0818f0b52 0x164408085cb0906 0x26e4014851119be 0x21840ee801d005a)))) (q (q (q (w 0x1d843dc880b0006 0x1e4332870f052e 0x18a43cc800910b2 0xcca00ec00710ce) (w 0xb9c0fd8d050276 0x15e402a89fd0522 0x183c2f1801d1762 0x1824314854f0a9a)) (q (w 0x1f5c0058079024a 0x1b1c345846b0036 0x1e6414b865f0ee2 0x24003885910ce) (w 0xc0588013002a 0x642f7400b800a 0x2ccc359860f0a9e 0xb43b582b30c52))) (q (q (w 0x1f143d887bd0f16 0xd44604802b0f82 0x1b94006834b069e 0x1dc439b86091252) (w 0x1c14b86650dda 0x542fb80090002 0x2c4009802f0016 0x5a00cc0050006)) (q (w 0x5e00280030aae 0x24a4372835105b5 0x2c00a80070c12 0x2c40098019002e) (w 0x122466f40198006 0x15dc35686ff050a 0xb41f7873d114e 0xd2401588a30d02)))))))) (q (q (q (w 0x1c3c39b82b90566 0x199456c8929001a 0x2204415889b0bee 0x1f2c00a87ab0012) (w 0x4c01787e50722 0x2c00280030162 0xab402440058032 0x643d58005002e)) (q (w 0x2c400a80130016 0x5c0c640058006 0xa000c001000a 0x182447740098162) (w 0xc00383890a96 0x140038009001e 0x2c43e540098002 0x2443387e5039a))) (w 0xc00380050002 0x22 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s2393250 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3979,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z926,Z1780,(R Z2881 u55 55)⟩,⟨⟨Z318,Z4112,Z318,Z318⟩,Z1130,(R (R Z2010 u111 111) u119 119),Z3328⟩,⟨Z512,Z1311,(R Z2218 u111 111),Z3641⟩,⟨(R u109 Z659 109),(R u29 Z1464 29),(R u34 (R u18 Z2557 18) 34),Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4006,(R u65 Z125 65),(R u65 Z125 65)⟩,Z964,(R u98 Z1826 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z344,Z4154,Z344,Z344⟩,(R (R Z1181 u95 95) u119 119),(R u112 Z2051 112),Z3464⟩,⟨Z541,(R (R Z1366 u31 31) u59 59),Z2257,Z3745⟩,⟨Z728,(R u62 Z1515 62),(R (R Z2642 u119 119) u123 123),Z3910⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1011 82),(R u109 Z1893 109),(R Z3092 u59 59)⟩,⟨Z398,Z1203,(R u34 Z2122 34),Z3539⟩,⟨Z561,Z1401,(R u125 (R u109 Z2319 109) 125),Z3803⟩,⟨Z779,(R Z1631 u31 31),Z2679,Z3932⟩⟩,⟨⟨⟨Z249,Z4073,Z249,Z249⟩,(R u18 Z1077 18),Z1958,(R u62 (R Z3201 u61 61) 62)⟩,⟨(R u65 Z443 65),Z1229,Z2174,Z3589⟩,⟨(R Z617 u80 80),Z1425,(R u63 Z2399 63),Z3858⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3984,(R u65 Z28 65),(R u65 Z28 65)⟩,Z937,Z1791,Z2898⟩,⟨⟨Z329,(R Z4119 u117 117),Z329,Z329⟩,(R Z1150 u31 31),Z2018,Z3337⟩,⟨Z518,(R u82 Z1323 82),Z2223,Z3670⟩,⟨Z703,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4010,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z971 18),(R u98 Z1837 98),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z348,Z4163,Z348,Z348⟩,Z1187,Z2056,Z3489⟩,⟨Z545,Z1381,(R u112 Z2262 112),Z3763⟩,⟨Z739,Z1538,Z2647,Z3914⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4038,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1027,(R u34 Z1916 34),Z3117⟩,⟨(R Z405 u80 80),Z1212,(R u98 Z2148 98),Z3545⟩,⟨Z565,Z1406,(R (R u109 Z2324 109) u111 111),Z3826⟩,⟨Z785,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2690,Z3936⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4081,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1089 18),(R Z1979 u55 55),(R u63 (R u62 Z3266 62) 63)⟩,⟨(R u65 Z450 65),(R u29 Z1236 29),Z2181,Z3596⟩,⟨(R u29 Z621 29),Z1430,(R u112 Z2472 112),Z3862⟩,⟨(R u82 Z902 82),Z1746,(R u62 Z2762 62),Z3962⟩⟩⟩,⟨⟨⟨⟨Z88,Z3993,Z88,Z88⟩,Z948,(R Z1795 u97 97),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z333,Z4142,Z333,Z333⟩,(R (R Z1155 u31 31) u55 55),Z2040,Z3392⟩,⟨Z524,(R u82 Z1331 82),Z2233,Z3686⟩,⟨(R Z718 u80 80),(R u29 Z1503 29),Z2598,Z3898⟩⟩,⟨⟨⟨Z158,Z4019,Z158,Z158⟩,(R u18 Z985 18),(R u98 Z1841 98),(R u62 Z2977 62)⟩,⟨Z374,Z1192,(R u57 Z2067 57),Z3496⟩,⟨Z550,(R (R Z1392 u95 95) u123 123),(R u112 Z2268 112),Z3784⟩,⟨(R Z748 u31 31),Z1606,Z2655,Z3920⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4044,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1039,(R u98 Z1937 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z421 1),Z1216,(R u98 Z2157 98),Z3572⟩,⟨Z574,Z1413,(R (R Z2351 u45 45) u48 48),Z3830⟩,⟨Z794,(R u34 (R u1 Z1666 1) 34),Z2696,Z3942⟩⟩,⟨⟨⟨Z305,Z4095,Z305,Z305⟩,(R u82 Z1109 82),Z1985,(R u63 Z3273 63)⟩,⟨Z472,(R u57 (R u29 Z1254 29) 57),(R Z2193 u59 59),Z3616⟩,⟨(R u29 Z632 29),Z1438,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3873⟩,⟨(R u82 Z909 82),Z1764,Z2795,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,Z960,(R u34 Z1802 34),(R u57 Z2921 57)⟩,⟨⟨Z340,Z4146,Z340,Z340⟩,(R Z1176 u95 95),Z2044,Z3446⟩,⟨Z531,Z1343,Z2252,Z3706⟩,⟨(R Z723 u80 80),(R u29 Z1508 29),(R (R Z2619 u55 55) u59 59),Z3903⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4026,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1007 82),(R Z1874 u45 45),Z3071⟩,⟨Z385,Z1199,(R u109 Z2097 109),Z3521⟩,⟨Z556,Z1397,(R u109 Z2309 109),Z3794⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1623,Z2670,Z3925⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4067,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1070 u93 93),(R u98 Z1944 98),(R u62 Z3197 62)⟩,⟨(R u65 Z434 65),Z1223,(R u98 Z2163 98),Z3578⟩,⟨(R Z612 u80 80),Z1420,(R u109 Z2362 109),Z3837⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),Z2719,Z3949⟩⟩,⟨⟨⟨Z310,Z4107,Z310,Z310⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),Z3321⟩,⟨Z498,Z1288,Z2200,Z3620⟩,⟨(R u109 Z648 109),Z1446,Z2511,Z3877⟩,⟨(R u82 (R Z916 u66 66) 82),Z1770,Z2871,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3981,(R u65 Z24 65),(R u65 Z24 65)⟩,Z934,Z1781,(R Z2883 u55 55)⟩,⟨⟨Z320,Z4116,Z320,Z320⟩,Z1132,Z2011,Z3331⟩,⟨Z513,(R u82 Z1316 82),(R (R Z2219 u111 111) u123 123),Z3644⟩,⟨(R Z665 u93 93),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4007 u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,Z966,(R u98 Z1827 98),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z345,Z4156,Z345,Z345⟩,Z1182,(R u112 Z2052 112),Z3465⟩,⟨Z542,(R (R Z1367 u31 31) u59 59),Z2258,Z3749⟩,⟨Z729,(R u62 Z1516 62),(R Z2644 u123 123),Z3911⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4032,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1012 82),(R (R Z1901 u97 97) u117 117),(R Z3093 u59 59)⟩,⟨(R Z400 u80 80),Z1205,(R u34 Z2128 34),Z3540⟩,⟨Z562,Z1402,(R u109 Z2320 109),Z3806⟩,⟨Z780,Z1643,Z2680,Z3933⟩⟩,⟨⟨⟨Z261,(R Z4074 u117 117),Z261,Z261⟩,(R u18 Z1081 18),Z1960,(R u63 Z3235 63)⟩,⟨(R u65 Z446 65),Z1231,Z2175,Z3591⟩,⟨Z618,Z1426,(R u63 Z2401 63),Z3859⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1740 98),Z2753,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3987,(R u65 Z29 65),(R u65 Z29 65)⟩,Z938,Z1792,Z2904⟩,⟨⟨Z330,Z4120,Z330,Z330⟩,(R (R Z1151 u31 31) u55 55),Z2021,Z3339⟩,⟨Z519,(R u82 Z1325 82),Z2226,Z3680⟩,⟨Z704,Z1500,(R u98 (R u82 Z2586 82) 98),Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4013,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z972 18),(R u98 Z1838 98),(R u57 Z2969 57)⟩,⟨Z349,Z1188,(R u112 Z2057 112),Z3491⟩,⟨Z546,(R Z1388 u95 95),Z2265,Z3765⟩,⟨Z742,Z1540,Z2652,Z3916⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4039,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1032 29),(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z406,Z1213,(R u98 Z2151 98),Z3546⟩,⟨Z571,Z1407,Z2329,Z3827⟩,⟨Z788,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2691,Z3938⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4088,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1094 18),(R Z1982 u55 55),(R u63 (R u62 Z3268 62) 63)⟩,⟨(R u65 Z452 65),(R u57 (R u29 Z1242 29) 57),Z2183,Z3613⟩,⟨(R u29 Z624 29),Z1432,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3864⟩,⟨(R u82 Z903 82),Z1751,(R u62 Z2767 62),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3994,(R u1 Z99 1),(R u1 Z99 1)⟩,Z950,(R Z1796 u97 97),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z334,(R Z4143 u117 117),Z334,Z334⟩,Z1156,Z2041,Z3399⟩,⟨Z525,(R u82 Z1332 82),Z2239,Z3697⟩,⟨(R Z719 u80 80),(R u62 (R u29 Z1504 29) 62),Z2604,Z3899⟩⟩,⟨⟨⟨Z159,Z4020,Z159,Z159⟩,(R u82 Z997 82),Z1852,(R u62 Z2978 62)⟩,⟨Z377,Z1196,(R u57 Z2080 57),Z3498⟩,⟨Z551,(R (R Z1393 u95 95) u123 123),Z2273,Z3786⟩,⟨(R Z749 u31 31),Z1617,Z2656,Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4045 u117 117),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u29 Z1043 29),(R u98 Z1938 98),(R Z3123 u128 128)⟩,⟨(R u1 Z423 1),Z1217,(R u98 Z2158 98),Z3574⟩,⟨Z588,Z1414,(R u112 (R u109 Z2356 109) 112),Z3832⟩,⟨Z830,(R u34 (R u1 Z1668 1) 34),Z2697,Z3943⟩⟩,⟨⟨⟨Z307,Z4099,Z307,Z307⟩,(R u82 Z1113 82),Z1988,Z3317⟩,⟨Z486,Z1264,(R Z2195 u59 59),Z3617⟩,⟨(R Z640 u45 45),Z1439,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3874⟩,⟨(R u82 Z910 82),Z1765,(R (R Z2801 u117 117) u126 126),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,Z961,(R u34 Z1810 34),(R u57 Z2922 57)⟩,⟨⟨Z341,Z4149,Z341,Z341⟩,(R (R Z1177 u95 95) u119 119),(R u112 Z2045 112),Z3460⟩,⟨Z532,Z1344,(R u112 Z2254 112),Z3716⟩,⟨Z724,(R u62 (R u29 Z1509 29) 62),(R (R Z2620 u55 55) u59 59),Z3904⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4027,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1008 82),(R u109 Z1880 109),Z3085⟩,⟨Z386,Z1200,(R u109 Z2103 109),Z3524⟩,⟨Z557,Z1398,(R u125 (R u109 Z2310 109) 125),Z3799⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R Z1628 u31 31),Z2671,Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4068,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1071 u93 93) u117 117),(R u98 Z1948 98),(R u62 (R Z3198 u61 61) 62)⟩,⟨(R u65 Z437 65),Z1225,Z2170,Z3579⟩,⟨(R Z613 u80 80),Z1421,(R u109 Z2364 109),Z3839⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3950⟩⟩,⟨⟨⟨Z314,Z4108,Z314,Z314⟩,(R u82 Z1120 82),(R Z2006 u111 111),Z3323⟩,⟨Z501,(R u18 Z1290 18),Z2205,Z3632⟩,⟨(R u109 Z651 109),(R u29 Z1452 29),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3879⟩,⟨Z917,Z1777,Z2872,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,Z1789,(R Z2884 u55 55)⟩,⟨⟨Z323,Z4117,Z323,Z323⟩,Z1135,Z2014,Z3333⟩,⟨Z516,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3651⟩,⟨Z671,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4008 u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,Z967,(R u98 Z1828 98),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z346,(R Z4158 u117 117),Z346,Z346⟩,Z1184,(R u112 Z2054 112),Z3467⟩,⟨Z543,Z1369,Z2259,Z3756⟩,⟨Z735,(R u62 Z1519 62),(R (R Z2645 u119 119) u123 123),Z3912⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4035,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1023,Z1905,(R Z3094 u59 59)⟩,⟨(R Z401 u80 80),Z1210,(R u34 Z2134 34),Z3542⟩,⟨Z563,Z1403,(R u125 (R u109 Z2321 109) 125),Z3813⟩,⟨Z782,(R (R Z1653 u80 80) u95 95),Z2681,Z3934⟩⟩,⟨⟨⟨Z275,Z4075,Z275,Z275⟩,(R u18 Z1083 18),Z1965,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z447 65),Z1234,Z2177,Z3593⟩,⟨Z619,Z1427,(R u63 Z2402 63),Z3860⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),(R u62 Z2755 62),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,Z940,(R Z1793 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z331,Z4122,Z331,Z331⟩,(R (R Z1153 u31 31) u55 55),Z2027,Z3341⟩,⟨Z521,(R u82 Z1328 82),Z2231,Z3683⟩,⟨Z715,(R u29 Z1501 29),(R u98 (R u82 Z2587 82) 98),Z3896⟩⟩,⟨⟨⟨Z139,Z4014,Z139,Z139⟩,(R u18 Z974 18),(R u98 Z1839 98),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z352,Z1190,Z2060,Z3493⟩,⟨Z547,(R (R Z1389 u95 95) u123 123),(R u112 Z2266 112),Z3773⟩,⟨(R Z745 u31 31),(R (R Z1548 u93 93) u126 126),Z2653,Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4042,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u29 Z1037 29),(R u98 Z1932 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z417 1),Z1214,(R u98 Z2152 98),Z3547⟩,⟨Z572,Z1410,(R u62 Z2348 62),Z3828⟩,⟨Z789,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2693,Z3940⟩⟩,⟨⟨⟨Z300,Z4091,Z300,Z300⟩,(R u82 Z1103 82),(R Z1983 u55 55),(R u63 Z3269 63)⟩,⟨Z455,(R u29 Z1247 29),Z2185,Z3614⟩,⟨(R u29 Z626 29),Z1433,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3866⟩,⟨(R u82 Z906 82),Z1752,(R u62 Z2768 62),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3995,(R u1 Z100 1),(R u1 Z100 1)⟩,Z951,(R u34 Z1800 34),(R Z2911 u128 128)⟩,⟨⟨Z335,(R Z4144 u117 117),Z335,Z335⟩,Z1158,(R u112 Z2042 112),Z3424⟩,⟨Z528,(R u82 Z1334 82),Z2243,Z3703⟩,⟨(R Z720 u80 80),(R u29 Z1506 29),(R (R Z2615 u55 55) u59 59),Z3900⟩⟩,⟨⟨⟨Z172,Z4022,Z172,Z172⟩,(R u82 Z998 82),Z1855,Z3007⟩,⟨Z378,Z1197,(R Z2086 u45 45),Z3500⟩,⟨Z554,Z1394,(R u109 Z2307 109),Z3787⟩,⟨(R Z750 u31 31),Z1618,Z2664,Z3922⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4046,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1046,(R u98 Z1942 98),(R u62 Z3194 62)⟩,⟨(R u1 Z424 1),Z1218,(R u98 Z2160 98),Z3575⟩,⟨Z590,Z1415,(R u112 (R u109 Z2357 109) 112),Z3833⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),Z2699,Z3944⟩⟩,⟨⟨⟨Z308,Z4103,Z308,Z308⟩,(R u82 Z1114 82),Z1991,Z3318⟩,⟨Z491,(R (R Z1283 u93 93) u121 121),(R Z2196 u59 59),Z3618⟩,⟨Z645,Z1441,Z2488,Z3875⟩,⟨(R u82 Z912 82),Z1766,(R (R Z2804 u117 117) u126 126),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4004,(R u65 Z115 65),(R u65 Z115 65)⟩,Z962,(R u34 Z1811 34),(R u57 Z2932 57)⟩,⟨⟨Z342,Z4150,Z342,Z342⟩,(R (R Z1179 u95 95) u119 119),(R u112 Z2046 112),Z3462⟩,⟨Z536,(R (R Z1363 u31 31) u59 59),(R u112 Z2255 112),Z3719⟩,⟨Z725,(R u62 (R u29 Z1510 29) 62),Z2630,Z3906⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4028,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1009 82),Z1882,Z3086⟩,⟨Z389,Z1201,(R (R Z2114 u97 97) u121 121),Z3536⟩,⟨Z558,Z1399,(R u109 Z2311 109),Z3800⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1629 u31 31),Z2673,Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4071,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1074 u93 93) u117 117),(R u98 Z1949 98),(R u62 (R Z3199 u61 61) 62)⟩,⟨(R u65 Z440 65),Z1226,Z2171,Z3581⟩,⟨(R Z614 u80 80),Z1423,(R u112 Z2368 112),Z3841⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3954⟩⟩,⟨⟨⟨Z315,(R Z4109 u117 117),Z315,Z315⟩,(R u82 Z1121 82),(R (R Z2008 u111 111) u119 119),Z3325⟩,⟨(R Z509 u66 66),(R u18 Z1299 18),Z2211,Z3635⟩,⟨(R u109 Z653 109),(R u29 Z1453 29),Z2541,Z3880⟩,⟨Z922,Z1778,Z2878,(R Z3976 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,Z1790,Z2897⟩,⟨⟨Z328,Z4118,Z328,Z328⟩,Z1141,Z2017,Z3335⟩,⟨Z517,(R u82 Z1322 82),(R (R Z2222 u111 111) u123 123),Z3665⟩,⟨Z681,(R (R (R u29 Z1471 29) u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4009,(R u65 Z128 65),(R u65 Z128 65)⟩,Z969,(R u98 Z1836 98),Z2965⟩,⟨⟨Z347,(R Z4160 u117 117),Z347,Z347⟩,Z1185,(R u112 Z2055 112),Z3488⟩,⟨Z544,Z1375,(R u112 Z2261 112),Z3757⟩,⟨Z737,(R u62 Z1520 62),(R (R Z2646 u119 119) u123 123),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4036,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u29 Z1025 29),(R u34 Z1910 34),(R Z3096 u59 59)⟩,⟨(R Z403 u80 80),Z1211,(R u98 Z2145 98),Z3543⟩,⟨Z564,Z1404,(R u125 (R u109 Z2322 109) 125),Z3823⟩,⟨Z783,(R (R Z1654 u95 95) u128 128),Z2682,(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z288,Z4077,Z288,Z288⟩,(R u18 Z1087 18),Z1969,(R u63 (R u62 Z3265 62) 63)⟩,⟨(R u65 Z449 65),Z1235,Z2179,Z3594⟩,⟨Z620,Z1429,(R (R Z2404 u45 45) u48 48),Z3861⟩,⟨(R u82 Z901 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2761 62),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3991,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z941,(R Z1794 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z332,Z4141,Z332,Z332⟩,(R (R Z1154 u31 31) u55 55),(R u112 Z2039 112),Z3385⟩,⟨Z522,(R u82 Z1329 82),Z2232,Z3684⟩,⟨Z716,(R u29 Z1502 29),Z2594,Z3897⟩⟩,⟨⟨⟨Z146,Z4017,Z146,Z146⟩,(R u18 Z981 18),(R u98 Z1840 98),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z353,Z1191,Z2064,Z3495⟩,⟨Z548,(R (R Z1390 u95 95) u123 123),(R u112 Z2267 112),Z3774⟩,⟨(R Z747 u31 31),(R (R Z1551 u93 93) u126 126),Z2654,Z3919⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4043,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1038 29),(R u98 Z1936 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z420 1),Z1215,(R u98 Z2154 98),Z3564⟩,⟨Z573,Z1412,(R u62 Z2349 62),Z3829⟩,⟨Z791,(R u34 (R u1 Z1663 1) 34),Z2695,Z3941⟩⟩,⟨⟨⟨Z302,(R Z4093 u117 117),Z302,Z302⟩,(R u82 Z1107 82),(R Z1984 u55 55),(R u63 Z3271 63)⟩,⟨Z471,(R u57 (R u29 Z1248 29) 57),(R Z2191 u59 59),Z3615⟩,⟨(R u29 Z630 29),Z1437,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3868⟩,⟨(R u82 Z907 82),Z1763,Z2776,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3996,(R u1 Z101 1),(R u1 Z101 1)⟩,Z952,(R u34 Z1801 34),(R u57 Z2920 57)⟩,⟨⟨Z336,Z4145,Z336,Z336⟩,Z1161,Z2043,Z3437⟩,⟨Z529,Z1341,(R u112 Z2250 112),Z3704⟩,⟨(R Z721 u80 80),(R u62 (R u29 Z1507 29) 62),(R (R Z2616 u55 55) u59 59),Z3901⟩⟩,⟨⟨⟨Z185,Z4023,Z185,Z185⟩,(R u82 Z1000 82),Z1868,(R (R Z3016 u121 121) u126 126)⟩,⟨Z383,Z1198,(R u109 Z2091 109),Z3505⟩,⟨Z555,Z1395,(R u125 (R u109 Z2308 109) 125),Z3789⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1620,Z2665,Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4048,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1052,(R u98 Z1943 98),(R u62 Z3195 62)⟩,⟨(R u1 Z426 1),Z1222,(R u98 Z2161 98),Z3577⟩,⟨Z599,Z1418,(R u112 (R u109 Z2359 109) 112),Z3835⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1719 34),Z2710,Z3946⟩⟩,⟨⟨⟨Z309,Z4106,Z309,Z309⟩,(R u82 Z1115 82),Z1997,Z3319⟩,⟨Z497,(R (R Z1286 u93 93) u121 121),Z2198,Z3619⟩,⟨Z646,Z1444,(R u57 Z2499 57),Z3876⟩,⟨(R u82 Z914 82),Z1768,Z2859,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4005,(R u65 Z117 65),(R u65 Z117 65)⟩,Z963,(R u34 Z1813 34),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z343,(R Z4153 u117 117),Z343,Z343⟩,(R (R Z1180 u95 95) u119 119),Z2047,Z3463⟩,⟨Z539,(R (R Z1364 u31 31) u59 59),(R u112 Z2256 112),Z3722⟩,⟨Z726,(R u62 Z1513 62),(R (R Z2641 u119 119) u123 123),Z3907⟩⟩,⟨⟨⟨Z194,(R Z4029 u117 117),Z194,Z194⟩,(R u82 Z1010 82),(R u109 Z1887 109),Z3091⟩,⟨Z392,Z1202,Z2117,Z3538⟩,⟨Z560,Z1400,(R u125 (R u109 Z2312 109) 125),Z3801⟩,⟨Z778,(R Z1630 u31 31),Z2678,Z3929⟩⟩,⟨⟨⟨Z244,Z4072,Z244,Z244⟩,Z1076,Z1955,(R u62 (R Z3200 u61 61) 62)⟩,⟨(R u65 Z441 65),Z1228,Z2172,Z3582⟩,⟨(R Z616 u80 80),Z1424,(R u112 Z2370 112),Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z3955⟩⟩,⟨⟨⟨Z317,Z4110,Z317,Z317⟩,Z1129,(R (R Z2009 u111 111) u119 119),Z3327⟩,⟨(R Z510 u66 66),(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),Z3639⟩,⟨(R u109 Z657 109),(R u29 Z1455 29),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z924,Z1779,(R Z2880 u55 55),Z3977⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
