import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2387278 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 10469531676) (lf 548871) (lf 548871)) (lf 96218878664843) (lf 44535523106831) (lf 66528305913909)) (node (node (lf 3154239499) (lf 14631305280) (lf 3154239499) (lf 3154239499)) (lf 1482805) (lf 14832804051) (lf 3326211)) (node (lf 84023517546404981246148614) (lf 1116998273120764072) (lf 121510733389981) (lf 3440961)) (node (lf 417827) (lf 47834057990151) (lf 7315480619) (lf 3539313))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 5436465229) (lf 66527500640313)) (node (node (lf 927820697673220230) (lf 16912449603) (lf 927820697673220230) (lf 927820697673220230)) (lf 16443187381) (lf 1540279456911376406) (lf 3424537)) (node (lf 119857237680274) (lf 8389107741) (lf 7718363235) (lf 3342667)) (node (lf 1876149) (lf 1035941177416278150) (lf 139104396091565) (lf 3416479))) (node (node (node (lf 1006739467) (lf 16643981347) (lf 1006739467) (lf 1006739467)) (lf 11745411214) (lf 132505178546321) (lf 1990875)) (node (node (lf 3422773267) (lf 136353804124246) (lf 3422773267) (lf 3422773267)) (lf 100617327796375) (lf 5973401625) (lf 3162407)) (node (lf 8117414157133615890572) (lf 70922862534705) (lf 1612345848116068390) (lf 3244381)) (node (lf 127005875314855) (lf 15638077641) (lf 132506990739664) (lf 9664225296))) (node (node (node (lf 13624500363) (lf 138550143057966) (lf 13624500363) (lf 13624500363)) (lf 91882494582086001678942224) (lf 120410953375891) (lf 8658067577)) (node (node (lf 99516339626131) (lf 16644874360) (lf 99516339626131) (lf 99516339626131)) (lf 35737953443865) (lf 14832853203) (lf 3473719)) (node (lf 4362346513) (lf 630851) (lf 66528037642313) (lf 3309929)) (node (lf 7046897705) (lf 6241755211) (lf 134706483716307) (lf 12885426200)))) (node (node (node (node (lf 1335431) (lf 126454307012636) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 1504246261309030414) (lf 139104933028083)) (node (node (lf 5301723143) (lf 131954281152576) (lf 5301723143) (lf 5301723143)) (lf 4094107701) (lf 16443449557) (lf 3514795)) (node (lf 117657878806662) (lf 3422904347) (lf 1135028616763703500) (lf 3547567)) (node (lf 1466531) (lf 98531217785703672605851654) (lf 199018852991018) (lf 3277173))) (node (node (node (lf 10134610055) (lf 14362632278) (lf 10134610055) (lf 10134610055)) (lf 26941189349415) (lf 7583965261) (lf 13872528070709319761976)) (node (node (lf 82209907429036952849072136) (lf 15369617486) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1499191) (lf 119311441649815) (lf 3359007)) (node (lf 51129237069845) (lf 139101174472885) (lf 1876069) (lf 3539279)) (node (lf 56628003282983) (lf 5973286983) (lf 1080994217999302828) (lf 3408255))) (node (node (node (lf 5033287691) (lf 100067235512366) (lf 5033287691) (lf 5033287691)) (lf 62125695688749) (lf 1728595) (lf 68727329366077)) (node (node (lf 10403094675) (lf 15436824678) (lf 10403094675) (lf 10403094675)) (lf 101167352037526) (lf 5973385241) (lf 3359023)) (node (lf 1812127759) (lf 11806492703664302850080) (lf 127008828350631) (lf 3408225)) (node (lf 127005875298439) (lf 1663051) (lf 132506990739664) (lf 9664503824))) (node (node (node (lf 95117487743115) (lf 117659958689846) (lf 95117487743115) (lf 95117487743115)) (lf 3557187603) (lf 1089990970819895442) (lf 8658034801)) (node (node (lf 1237015) (lf 133056342933606) (lf 1237015) (lf 1237015)) (lf 94298575369917379513745432) (lf 14698504347) (lf 3211577)) (node (lf 35736342732817) (lf 1679561) (lf 108807751488355205353373736) (lf 3441003)) (node (lf 15637749927) (lf 7315628109) (lf 16309313715) (lf 1785880)))) (node (node (node (node (lf 89070240874630) (lf 138548935098396) (lf 89070240874630) (lf 89070240874630)) (lf 3288702989) (lf 114912858267791) (lf 139104933028021)) (node (node (lf 96216999387275) (lf 13825065027) (lf 96216999387275) (lf 96216999387275)) (lf 7852236853) (lf 9003002018649834406036) (lf 3227913)) (node (lf 84628054252200188107210772) (lf 172626681348122) (lf 6241853473) (lf 3260741)) (node (lf 1384611) (lf 113812943986823) (lf 7584194637) (lf 3375481))) (node (node (node (lf 13355901063) (lf 1335397) (lf 13355901063) (lf 13355901063)) (lf 1360113478899417126) (lf 7583965201) (lf 136904835801273)) (node (node (lf 936836693155233928) (lf 136353267253326) (lf 936836693155233928) (lf 936836693155233928)) (lf 30239992635415) (lf 972895731106496662) (lf 3490079)) (node (lf 103914654638235) (lf 139100905906333) (lf 958565) (lf 3293523)) (node (lf 56628003266567) (lf 5436416009) (lf 62129722695729) (lf 3539327))) (node (node (node (lf 9597722763) (lf 117659421818926) (lf 9597722763) (lf 9597722763)) (lf 35737416622097) (lf 12470386349580669698066) (lf 14020102025498287898684)) (node (node (lf 14161207443) (lf 16913219708) (lf 14161207443) (lf 14161207443)) (lf 66524279136309) (lf 103972048106303450790821912) (lf 3522863)) (node (lf 157231907782670) (lf 106115490054304) (lf 127558852591782) (lf 3539297)) (node (lf 1384489) (lf 120410416455883) (lf 64329148424243) (lf 133050571571216))) (node (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 7717969971) (lf 7852433491) (lf 8657969217)) (node (node (lf 5838675991) (lf 136355548954736) (lf 5838675991) (lf 5838675991)) (lf 136901614297269) (lf 6241820701) (lf 3391803)) (node (lf 4362346521) (lf 1876173) (lf 136904835915977) (lf 3244397)) (node (lf 1400875) (lf 13758980237) (lf 2007157) (lf 16107044888)))) (node (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (lf 12684992683) (lf 114363102478478) (lf 2039929)) (node (node (lf 113811198713999) (lf 15435874371) (lf 113811198713999) (lf 113811198713999)) (lf 12148170901) (lf 48934106488855) (lf 3490065)) (node (lf 221203) (lf 4362575901) (lf 1585337443753328672) (lf 3211591)) (node (lf 1482921) (lf 118211393151111) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 9740205152083120300038) (lf 16107044899) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 96218677297294) (lf 132505178595529) (lf 1121530463204868280)) (node (node (lf 1812111379) (lf 15369683030) (lf 1812111379) (lf 1812111379)) (lf 1396146124410372118) (lf 5973401685) (lf 3227941)) (node (lf 8117288054694580748428) (lf 35738222010417) (lf 2007269) (lf 3490135)) (node (lf 88859811120682653817520134) (lf 14564270279) (lf 13577380161132188991536) (lf 10939924496))) (node (node (node (lf 11476787339) (lf 126455514972206) (lf 11476787339) (lf 11476787339)) (lf 62126769446957) (lf 118211795902611) (lf 16980484285)) (node (node (lf 7748434236364146507923) (lf 16108003440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524279136297) (lf 119311374647496) (lf 3391797)) (node (lf 270365) (lf 614467) (lf 62129454243913) (lf 3424615)) (node (lf 7046766631) (lf 113263389532298) (lf 1666395090623021106) (lf 286744))) (node (node (node (lf 1140973579) (lf 138550679928886) (lf 1140973579) (lf 1140973579)) (lf 133602945179827) (lf 7852499029) (lf 3195139)) (node (node (lf 3691175943) (lf 138555109113976) (lf 3691175943) (lf 3691175943)) (lf 136902151184565) (lf 12839492372788570325020) (lf 3522875)) (node (lf 12886220944) (lf 47834058006599) (lf 8855486620552901755048) (lf 3408241)) (node (lf 3154468875) (lf 15906611405) (lf 68727329415253) (lf 10940022812))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113260167282716) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 95669055742114) (lf 43435743043599) (lf 112434528969722038816768052)) (node (node (lf 5301723147) (lf 12885729344) (lf 5301723147) (lf 5301723147)) (lf 3825639475) (lf 16443416787) (lf 3350935)) (node (lf 118209782145171) (lf 4094058539) (lf 139103053766813) (lf 3473729)) (node (lf 811043) (lf 56630151012359) (lf 6644391979) (lf 3391859))) (node (node (node (lf 4765048839) (lf 13825064995) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 5436465225) (lf 13872528070710125199448)) (node (node (lf 927837190347636870) (lf 117661569302606) (lf 927837190347636870) (lf 927837190347636870)) (lf 12685058197) (lf 1540278906820018198) (lf 3490073)) (node (lf 119857237680266) (lf 68723839311925) (lf 106994141352965631956762658) (lf 3359055)) (node (lf 1026919682631073954) (lf 1035945575462789254) (lf 132507057627309) (lf 3506557))) (node (node (node (lf 1812045835) (lf 16644333688) (lf 1812045835) (lf 1812045835)) (lf 96218677297294) (lf 1080978823360118984) (lf 16913416410)) (node (node (lf 5570256915) (lf 138552827412566) (lf 5570256915) (lf 5570256915)) (lf 101167352135846) (lf 66526426882121) (lf 3211559)) (node (lf 2214813719) (lf 11806492703664571351088) (lf 1612345298024710182) (lf 3342685)) (node (lf 100617059360903) (lf 15638143177) (lf 16175169768) (lf 113259361976336))) (node (node (node (lf 7453250302387237781643) (lf 105565330604086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 91882494649641645356941328) (lf 133605092909203) (lf 8658067569)) (node (node (lf 117108525670547) (lf 16912449637) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023593) (lf 14832853195) (lf 3506487)) (node (lf 270353) (lf 630857) (lf 66528037642281) (lf 3342697)) (node (lf 7046766601) (lf 7315497035) (lf 134706483716275) (lf 548888)))) (node (node (node (node (lf 1204363) (lf 131951865233436) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 1504245711217672206) (lf 136905641320661)) (node (node (lf 43433863536647) (lf 133053792796736) (lf 43433863536647) (lf 43433863536647)) (lf 3825639445) (lf 14564368533) (lf 3547567)) (node (lf 117659959222418) (lf 172627352502314) (lf 1135028616763703452) (lf 3178821)) (node (lf 1859747) (lf 98531217821732469624815622) (lf 199018181902378) (lf 3309941))) (node (node (node (lf 11208351879) (lf 1785891) (lf 11208351879) (lf 11208351879)) (lf 26941189349391) (lf 5436448785) (lf 136905641238745)) (node (node (lf 114909770817679) (lf 126457662455886) (lf 114909770817679) (lf 114909770817679)) (lf 31339772796967) (lf 118211661586583) (lf 3408159)) (node (lf 51129237069837) (lf 106115557073053) (lf 827491) (lf 3244369)) (node (lf 56628540153895) (lf 7047028807) (lf 1135037413527748780) (lf 3441023))) (node (node (node (lf 2885902347) (lf 105564793733166) (lf 2885902347) (lf 2885902347)) (lf 35737416622121) (lf 63227757764691) (lf 14020102025498824900700)) (node (node (lf 14161191059) (lf 16107913328) (lf 14161191059) (lf 14161191059)) (lf 100617260679318) (lf 8120901705) (lf 3408175)) (node (lf 157232310468630) (lf 106115557171361) (lf 127558852821190) (lf 3440993)) (node (lf 6715398561535624495238) (lf 5302231115) (lf 1990771) (lf 15369109520))) (node (node (node (lf 95118293049483) (lf 14631223350) (lf 95118293049483) (lf 95118293049483)) (lf 7717953587) (lf 1744981) (lf 1056889)) (node (node (lf 1677910035) (lf 136354877866086) (lf 1677910035) (lf 1677910035)) (lf 94300641405253634983526424) (lf 990912328639266970) (lf 3277113)) (node (lf 4362346525) (lf 1745097) (lf 136905372803303) (lf 3457387)) (node (lf 12416524425) (lf 14027432139) (lf 16309182643) (lf 827416)))) (node (node (node (node (lf 1105927) (lf 11677319203) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 113813078204559) (lf 9150688575524852891828)) (node (node (lf 113809185431691) (lf 14362001475) (lf 113809185431691) (lf 113809185431691)) (lf 93091568025198314593337364) (lf 1761367) (lf 3244301)) (node (lf 84628054252200188107210760) (lf 1548349) (lf 6241787937) (lf 3293509)) (node (lf 1417379) (lf 127008023060679) (lf 7584194605) (lf 3424633))) (node (node (node (lf 13356032135) (lf 1876131) (lf 13356032135) (lf 13356032135)) (lf 1360113478899417102) (lf 101553901283135817486237712) (lf 136905574121688)) (node (node (lf 936836693155217544) (lf 138552290541646) (lf 936836693155217544) (lf 936836693155217544)) (lf 1396146674501828646) (lf 118761685827734) (lf 3522847)) (node (lf 103914654638229) (lf 1135012671898681516) (lf 1876195) (lf 3342675)) (node (lf 56628540137479) (lf 7047159881) (lf 62129722499121) (lf 9663873040))) (node (node (node (lf 10403029131) (lf 14631157806) (lf 10403029131) (lf 10403029131)) (lf 62126769446959) (lf 12470512450370236071954) (lf 16980549869)) (node (node (lf 12013756563) (lf 15435874405) (lf 12013756563) (lf 12013756563)) (lf 35737953558569) (lf 136903762043093) (lf 3178801)) (node (lf 1318945) (lf 12953551008) (lf 127008761233574) (lf 3162467)) (node (lf 3288670247) (lf 113813212455051) (lf 1666395641519816786) (lf 136349106503696))) (node (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 7717937171) (lf 6241853525) (lf 1056833)) (node (node (lf 47832447000599) (lf 138554572243056) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719529) (lf 8389369933) (lf 3440955)) (node (lf 106113677893777) (lf 1876181) (lf 136904835915945) (lf 3342701)) (node (lf 3154485291) (lf 14832771277) (lf 68727597867123) (lf 16241279000)))) (node (node (node (node (lf 2617368583) (lf 12885426211) (lf 2617368583) (lf 2617368583)) (lf 11611234445) (lf 114363102445710) (lf 66528306077785)) (node (node (lf 113811198697611) (lf 16107044931) (lf 113811198697611) (lf 113811198697611)) (lf 16443154611) (lf 47834326425623) (lf 3522833)) (node (lf 221195) (lf 8389140541) (lf 1585337443753263136) (lf 3342663)) (node (lf 1876137) (lf 127007486173319) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 9740205152083657170950) (lf 16107462768) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11745444006) (lf 114912858284177) (lf 136904768684216)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 101717107957927) (lf 66526426882133) (lf 3260709)) (node (lf 8117414157133615939732) (lf 35738222010401) (lf 1892455) (lf 3539287)) (node (lf 100617059377319) (lf 15638012103) (lf 13577380161132188794928) (lf 95667175669776))) (node (node (node (lf 13624270987) (lf 131953073193006) (lf 13624270987) (lf 13624270987)) (lf 35737416572945) (lf 120410819158163) (lf 139104664527037)) (node (node (lf 1220629) (lf 16241279077) (lf 1220629) (lf 1220629)) (lf 66524279136281) (lf 136354006221012) (lf 3359031)) (node (lf 2214797329) (lf 680003) (lf 62129454243881) (lf 3457383)) (node (lf 3825606697) (lf 119860459298954) (lf 16443662563) (lf 1335320))) (node (node (node (lf 1140973575) (lf 12885450816) (lf 1140973575) (lf 1140973575)) (lf 133602945163411) (lf 6241820693) (lf 3227907)) (node (lf 5838659591) (lf 136902151184553) (lf 139103053766869) (lf 3350935)) (node (lf 1335331) (lf 56630151028807) (lf 9150634525732254580904) (lf 3457393)) (node (lf 385067) (lf 8707854109071898132620) (lf 68727329415221) (lf 95667980976156))))) (node (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (lf 94569476931722) (lf 1504246261309063238) (lf 112434676543674628493180980)) (node (node (lf 43433863536651) (lf 15369502784) (lf 43433863536651) (lf 43433863536651)) (lf 4094074931) (lf 14295916693) (lf 3449251)) (node (lf 118209782145159) (lf 4094058523) (lf 139103053717661) (lf 3506497)) (node (lf 1368227) (lf 56630687883271) (lf 199018853187658) (lf 3424627))) (node (node (node (lf 11208302727) (lf 13825761358) (lf 11208302727) (lf 11208302727)) (lf 1062952877763674252) (lf 7583965263) (lf 13872528070710125199416)) (node (node (lf 1187857) (lf 14631419982) (lf 1187857) (lf 1187857)) (lf 16443220149) (lf 119311441748167) (lf 3391773)) (node (lf 119857170497674) (lf 68723839311917) (lf 126459139874978) (lf 3457359)) (node (lf 1368103) (lf 1646665) (lf 139104127393965) (lf 3359103))) (node (node (node (lf 1812062219) (lf 16912449571) (lf 1812062219) (lf 1812062219)) (lf 35737416622125) (lf 941365585509941392) (lf 2072701)) (node (node (lf 5570453523) (lf 1785957) (lf 5570453523) (lf 5570453523)) (lf 101167352135830) (lf 66526426882073) (lf 3309863)) (node (lf 2214813711) (lf 11806492703664571351072) (lf 128108608643239) (lf 3318163)) (node (lf 127005875364007) (lf 14564270217) (lf 16175169744) (lf 117657408552976))) (node (node (node (lf 9887797121271134789642) (lf 12214362166) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1466419) (lf 981902380739747986) (lf 1056893)) (node (node (lf 116558702747794) (lf 16913309820) (lf 116558702747794) (lf 116558702747794)) (lf 66524816023577) (lf 14698569931) (lf 3522871)) (node (lf 532513) (lf 827477) (lf 108807456308923179341512744) (lf 3359083)) (node (lf 12416524455) (lf 6241787981) (lf 134706483585203) (lf 13825064984)))) (node (node (node (node (lf 1335435) (lf 133051376877596) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 114912858300615) (lf 136905641320629)) (node (node (lf 5301985295) (lf 136352327729216) (lf 5301985295) (lf 5301985295)) (lf 7852204085) (lf 16443482325) (lf 3383707)) (node (lf 117659959222406) (lf 172627352502298) (lf 1135028616763637916) (lf 3195205)) (node (lf 434217) (lf 118211393167559) (lf 1941613) (lf 3342709))) (node (node (node (lf 13355835527) (lf 1786019) (lf 13355835527) (lf 13355835527)) (lf 26941189316623) (lf 7583965257) (lf 136905641238713)) (node (node (lf 720655664502898824) (lf 131955220676686) (lf 720655664502898824) (lf 720655664502898824)) (lf 31339772796951) (lf 118761685926086) (lf 3440927)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 860261) (lf 3162451)) (node (lf 30239724199943) (lf 5973352521) (lf 1974385) (lf 3473791))) (node (node (node (lf 5033385995) (lf 11677491246) (lf 5033385995) (lf 5033385995)) (lf 26941189333009) (lf 63227623530515) (lf 14020102025498824900668)) (node (node (lf 10403111059) (lf 16242131058) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 5973286937) (lf 3457327)) (node (lf 157232310468622) (lf 106115490054304) (lf 127558852821158) (lf 3490145)) (node (lf 8486285992611741450374) (lf 5302214667) (lf 64329148555347) (lf 126453501706256))) (node (node (node (lf 112710479093899) (lf 12214640694) (lf 112710479093899) (lf 112710479093899)) (lf 63225475784723) (lf 5973385299) (lf 8658034753)) (node (node (lf 1677910023) (lf 138553901154406) (lf 1677910023) (lf 1677910023)) (lf 94300641436780481642561560) (lf 1810525) (lf 3309881)) (node (lf 35736342700049) (lf 1876169) (lf 132506789404873) (lf 3539307)) (node (lf 15637881001) (lf 14832738507) (lf 133605898215603) (lf 1875992)))) (node (node (node (node (lf 1006706695) (lf 11678277678) (lf 1006706695) (lf 1006706695)) (lf 7315365933) (lf 114363102478534) (lf 9298262528114529304756)) (node (node (lf 96216999387271) (lf 1785923) (lf 96216999387271) (lf 96216999387271)) (lf 12416622771) (lf 48934106587207) (lf 3326221)) (node (lf 1269787) (lf 4362575925) (lf 1585337443753328720) (lf 3342661)) (node (lf 1482915) (lf 118210990497927) (lf 8389501005) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 15435874339) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899384334) (lf 132505178595533) (lf 136905574121656)) (node (node (lf 1204243) (lf 14631485526) (lf 1204243) (lf 1204243)) (lf 1396146674501828630) (lf 118211594469526) (lf 3178789)) (node (lf 103914654638221) (lf 1135011022027194524) (lf 1908965) (lf 3359063)) (node (lf 88858040197222780681601030) (lf 5973286921) (lf 62129454063665) (lf 85771570872336))) (node (node (node (lf 11476770955) (lf 11677769774) (lf 11476770955) (lf 11476770955)) (lf 62125695688721) (lf 120410953392339) (lf 16980549821)) (node (node (lf 14161240211) (lf 15436914790) (lf 14161240211) (lf 14161240211)) (lf 35737953558553) (lf 136903762043081) (lf 3211569)) (node (lf 2214830105) (lf 12953518240) (lf 1908841) (lf 3309923)) (node (lf 3825541159) (lf 120410282221707) (lf 1666395641519816754) (lf 138548129792016))) (node (node (node (lf 918828891648401546) (lf 133053121708086) (lf 918828891648401546) (lf 918828891648401546)) (lf 92487031301390908245950482) (lf 7852466261) (lf 3162371)) (node (node (lf 3691175955) (lf 136355683172466) (lf 3691175955) (lf 3691175955)) (lf 136902151184567) (lf 6241755165) (lf 3473723)) (node (lf 10805805200) (lf 125358554317000) (lf 136905372803273) (lf 3285391)) (node (lf 3154485291) (lf 15906513101) (lf 66528306159701) (lf 16643981336)))) (node (node (node (node (lf 4764852231) (lf 12886237248) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 113813011087502) (lf 66528306077753)) (node (node (lf 113811198697607) (lf 16241279043) (lf 113811198697607) (lf 113811198697607)) (lf 12685090997) (lf 1540279456911474758) (lf 3227925)) (node (lf 120407060603027) (lf 8389107765) (lf 1585337443484827680) (lf 3162443)) (node (lf 1482925) (lf 127008023044231) (lf 110016824881924623227781164) (lf 3375485))) (node (node (node (lf 109962438189190) (lf 16241279011) (lf 109962438189190) (lf 109962438189190)) (lf 96218677297294) (lf 132505178595473) (lf 2072819)) (node (node (lf 3422740499) (lf 131955757547606) (lf 3422740499) (lf 3422740499)) (lf 101717107957911) (lf 5973401673) (lf 3309861)) (node (lf 8117414157133615939724) (lf 35738221944865) (lf 1612345848116297798) (lf 3211609)) (node (lf 127005338443943) (lf 13490512009) (lf 13577380161131920359472) (lf 100065222246416))) (node (node (node (lf 11476885643) (lf 133052584837166) (lf 11476885643) (lf 11476885643)) (lf 62126769446953) (lf 133604958691475) (lf 1139544861982818492)) (node (node (lf 46732801122323) (lf 16242221170) (lf 46732801122323) (lf 46732801122323)) (lf 35737953542169) (lf 136354006221000) (lf 3408183)) (node (lf 4362346521) (lf 811075) (lf 66527500755017) (lf 3178857)) (node (lf 3288670217) (lf 1679437) (lf 16443662547) (lf 11677319192))) (node (node (node (lf 3154255887) (lf 113262583201856) (lf 3154255887) (lf 3154255887)) (lf 1089971177462849698) (lf 7852433429) (lf 3260675)) (node (lf 5838921751) (lf 864792845495992488) (lf 121510733455517) (lf 3375425)) (node (lf 319523) (lf 56630687899719) (lf 9150666052578913616040) (lf 3482023)) (node (lf 3154468875) (lf 1695823) (lf 68727597867093) (lf 100066027552796))))) (node (node (node (node (node (lf 1204359) (lf 14631010332) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 1504246261309063182) (lf 112434676557187076642734132)) (node (node (lf 3154239495) (lf 126456722931776) (lf 3154239495) (lf 3154239495)) (lf 7852171315) (lf 14832836821) (lf 3482023)) (node (lf 100065692762246) (lf 4093992987) (lf 139103053652125) (lf 3522881)) (node (lf 1400995) (lf 98530627489893313900199942) (lf 199018853187626) (lf 3178869))) (node (node (node (lf 13355786375) (lf 14362001443) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 5436465169) (lf 13872528070710125068344)) (node (node (lf 82209907429036952849072140) (lf 13825253454) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 9002857885867424759956) (lf 119311441748119) (lf 3490077)) (node (lf 1286173) (lf 106115557138589) (lf 133056209641634) (lf 3490127)) (node (lf 30239724216359) (lf 5436416071) (lf 1135039063399366828) (lf 3383707))) (node (node (node (lf 2885804043) (lf 16912769148) (lf 2885804043) (lf 2885804043)) (lf 26941189365777) (lf 1080978823225868432) (lf 68727329366109)) (node (node (lf 10134659219) (lf 1876186) (lf 10134659219) (lf 10134659219)) (lf 828762948696850582) (lf 8120901717) (lf 3326247)) (node (lf 2214780943) (lf 11806492703664571285536) (lf 128108608413863) (lf 3375457)) (node (lf 127005338427527) (lf 15638012041) (lf 16175136976) (lf 14630912016))) (node (node (node (lf 86321394720907) (lf 113261912113206) (lf 86321394720907) (lf 86321394720907)) (lf 3691421747) (lf 1089988771796639890) (lf 8658067521)) (node (node (lf 116560313360530) (lf 131956831289446) (lf 116560313360530) (lf 116560313360530)) (lf 66524279021593) (lf 14698569883) (lf 3178809)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 108807751456828358694338600) (lf 3391851)) (node (lf 11342766217) (lf 5436448781) (lf 16309313747) (lf 14362001432)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 114912858300559) (lf 139104933028053)) (node (node (lf 81605370723237347941498886) (lf 138551351017536) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 4094074901) (lf 16443416725) (lf 3211529)) (node (lf 48929945346057) (lf 172627352436762) (lf 6241853521) (lf 3227973)) (node (lf 10773348927599370633250) (lf 127007486189767) (lf 8389533805) (lf 3252619))) (node (node (node (lf 11208417415) (lf 1876003) (lf 11208417415) (lf 11208417415)) (lf 25841409253391) (lf 5436416017) (lf 136905641107641)) (node (node (lf 936828446616682632) (lf 133054732320846) (lf 936828446616682632) (lf 936828446616682632)) (lf 31339772698647) (lf 118761685926038) (lf 3473695)) (node (lf 85837127663781805736280076) (lf 139101174472861) (lf 893029) (lf 3277139)) (node (lf 56628540203047) (lf 7047094345) (lf 62129722695761) (lf 3506559))) (node (node (node (lf 5033517067) (lf 113261375242286) (lf 5033517067) (lf 5033517067)) (lf 62125695688745) (lf 63227757748243) (lf 14020102025498824769596)) (node (node (lf 12013723795) (lf 16644784248) (lf 12013723795) (lf 12013723795)) (lf 35737953558581) (lf 8120901657) (lf 3506479)) (node (lf 157232310435854) (lf 12953551032) (lf 1044962122311188646) (lf 3514795)) (node (lf 8486322021408760414342) (lf 12175202411205714526218) (lf 64329148555315) (lf 131951059927056))) (node (node (node (lf 112711552835723) (lf 15369420854) (lf 112711552835723) (lf 112711552835723)) (lf 3691405331) (lf 6241820755) (lf 1056881)) (node (node (lf 3691192343) (lf 133057014022256) (lf 3691192343) (lf 3691192343)) (lf 106115288719541) (lf 8389369941) (lf 3359035)) (node (lf 2214797329) (lf 1745101) (lf 132506789404841) (lf 3178861)) (node (lf 15637749897) (lf 15906480331) (lf 1099011914909499570) (lf 15435874328)))) (node (node (node (node (lf 2617319431) (lf 12214255651) (lf 2617319431) (lf 2617319431)) (lf 7315234829) (lf 936862535504150670) (lf 9298276040562678857908)) (node (node (lf 113809185431687) (lf 1876035) (lf 113809185431687) (lf 113809185431687)) (lf 12685058227) (lf 48934106587159) (lf 3244303)) (node (lf 237595) (lf 4362575917) (lf 1585317652275527712) (lf 3162439)) (node (lf 1417385) (lf 127008023109831) (lf 8389500973) (lf 3539321))) (node (node (node (lf 22541666230281) (lf 15436374118) (lf 22541666230281) (lf 22541666230281)) (lf 1360112928808026126) (lf 114912858316945) (lf 136905573990584)) (node (node (lf 1543675923) (lf 14362124374) (lf 1543675923) (lf 1543675923)) (lf 1396146674501730326) (lf 1777753) (lf 3195173)) (node (lf 6936696433977169445004) (lf 1581121) (lf 1941733) (lf 3424599)) (node (lf 88859811084653856798556166) (lf 14027399367) (lf 13577380161132188991568) (lf 9663963152))) (node (node (node (lf 10403045515) (lf 15369355310) (lf 10403045515) (lf 10403045515)) (lf 35737416605713) (lf 133605092925651) (lf 16980484317)) (node (node (lf 14161436819) (lf 16107044965) (lf 14161436819) (lf 14161436819)) (lf 66524816023607) (lf 1117012018962530504) (lf 3162419)) (node (lf 4362346525) (lf 581699) (lf 66528037642343) (lf 3408231)) (node (lf 2751782921) (lf 120410416439435) (lf 1666395641519685682) (lf 10469212184))) (node (node (node (lf 1171471) (lf 136351656640566) (lf 1171471) (lf 1171471)) (lf 100617462112403) (lf 5973385237) (lf 3187075)) (node (node (lf 5838659603) (lf 138554706460786) (lf 5838659603) (lf 5838659603)) (lf 136901614297257) (lf 8389369885) (lf 3506491)) (node (lf 12886220956) (lf 1630279) (lf 136905372803241) (lf 3375473)) (node (lf 368683) (lf 14027432077) (lf 66528306159669) (lf 16912449560)))) (node (node (node (node (lf 2617434119) (lf 548899) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 1712209) (lf 66528305946681)) (node (node (lf 783705509597364358) (lf 16643981379) (lf 783705509597364358) (lf 783705509597364358)) (lf 12416622741) (lf 1540279456911474710) (lf 3211543)) (node (lf 120407060603019) (lf 8389107757) (lf 1859683) (lf 3244363)) (node (lf 1876141) (lf 963883583378350214) (lf 139104396091597) (lf 3391869))) (node (node (node (lf 1138699) (lf 16241680498) (lf 1138699) (lf 1138699)) (lf 11745443982) (lf 132505178579089) (lf 2072795)) (node (node (lf 5570224147) (lf 133055269191766) (lf 5570224147) (lf 5570224147)) (lf 101717107859607) (lf 8120901719) (lf 3326245)) (node (lf 8117414155484147122316) (lf 35737953509409) (lf 1612345848116297766) (lf 3178845)) (node (lf 100616656707719) (lf 14564335817) (lf 132507057856721) (lf 105562780467216))) (node (node (node (lf 13624369291) (lf 136351119769646) (lf 13624369291) (lf 13624369291)) (lf 62126769446929) (lf 133605361377491) (lf 3129472)) (node (node (lf 10182981059645553156114) (lf 16643981413) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 66524816023605) (lf 136354006204616) (lf 3424567)) (node (lf 270361) (lf 598083) (lf 66527500754985) (lf 3211625)) (node (lf 7046832169) (lf 5436448843) (lf 16443662515) (lf 12214255640))) (node (node (node (lf 5301739535) (lf 117660629778496) (lf 5301739535) (lf 5301739535)) (lf 1089970077883973778) (lf 14564368595) (lf 3293443)) (node (lf 47832446984199) (lf 1116994424628740264) (lf 139103053766861) (lf 3408193)) (node (lf 352291) (lf 56630687948871) (lf 7315677227) (lf 3506545)) (node (lf 352267) (lf 44535523139655) (lf 68727597867061) (lf 105563585773596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ee12a825f1095 0x23ec3dd82530f7d 0x23ee21284048f77 0x23f61ab835d0a79) (w 0x23fe0be81830a7d 0x1062480c3bf06e9 0x8ca481c41d076e 0x1e9c354490580fa)) (q (w 0x1fba483c6fd0d53 0x242e2ab8909899e 0x1fc2486c7a70df9 0x1062487c8f1099e) (w 0x1c1a488c099086e 0x242447547078d16 0xd2434487049213 0x1e543c949138d62))) (q (q (w 0x1b22380c701122b 0x1e543a549178f4e 0x1d2e313851d0f26 0x188a3c9c1650a39) (w 0x1aa43a349198aae 0x197a48ec14f1237 0x1e42346c68d0f4a 0xb94313491f8f4e)) (q (w 0x248e3d387a49243 0x1474492c65f0e8e 0x1bbe3d386ee924f 0x24a647384310f99) (w 0x150c3adc6870eb5 0x24b603e87cc9257 0x197c491c9230f21 0x1b22498c919125f)))) (q (q (q (w 0x247c36d46c9921a 0x24ce26787e6923f 0x15f249ac2cd0589 0xa420d493783d2) (w 0x24ee1f589009273 0x1e9c3bb493d8836 0x197c2de893f8f4a 0x10dc21d83749283)) (q (w 0x1ace34586b2886f 0x1d3c34c4943829a 0x8c24a2c77f0d33 0x245c3bb4947835e) (w 0x252e12983489293 0x1a244a6c7af0cbd 0x1df4357494f8d62 0xc6440549518d9a))) (q (q (w 0x255607887e892a7 0x201a4abc3770835 0x256e1a289598632 0xb2a4aec0e90589) (w 0x14724afc543034a 0x10724b0c43102de 0x7ec119493d927a 0x259631085bc92c7)) (q (w 0x1d1c3bb83490a3a 0xe5c3e649678dfa 0xe5c46449698f8a 0x1e6436b496b916a) (w 0x9d60c782750d6a 0x15ea36bc2d70565 0xd0a4b6c3bb0a8e 0xa8430b496f8636))))) (q (q (q (q (w 0x17fc18e864c8c2f 0xfd42e149718cc2 0x9401e49738b8e 0xedc1df84b2804b) (w 0xcc1c981cc92eb 0xe8421a837492ef 0x25440a64979876e 0x57c077814e92f7)) (q (w 0x25fe37786fc92fb 0x59418d83450616 0x15ac2e149818cca 0x1a763c7869c9307) (w 0x153249dc47f1275 0x20a40084985838a 0x26263a7874c930f 0x1df4392498b8e0a))) (q (q (w 0x1c9e3a787268e4b 0x146a342c6850dbd 0x1e8437846df9236 0x22024c7c6ab131b) (w 0x20b400849918ce6 0x264e4238010905b 0x1c5240ec81d0021 0x265635f83670d06)) (q (w 0x197a4cbc3970829 0x71411d47ab8f56 0x266e34386cc9333 0xada4cec703046a) (w 0x2c090499f859a 0x20cc00841218246 0x1e9c36d412386ea 0x20ce38086268db7)))) (q (q (q (w 0x1b8a4d0c6db0df9 0x1ac415b89a38d12 0x1cde3ca8736934b 0x26a625089a78d5a) (w 0x1ab239ac7a70e69 0x206400849ab8d0a 0x1b343be87ac9033 0x26b611a86cd8cbe)) (q (w 0xd4a368c68b0da1 0x71416549af865a 0x13fe27f83749363 0x26ce43484bf10ed) (w 0x1e7a39ac7350e8d 0x1a2435849b58f42 0x1ac60f481a28d13 0x63c374879b0d6d))) (q (q (w 0x22e441481a2936f 0x22e638583669053 0x211e47288470345 0x1a0e0c786830d7d) (w 0xa2e1b3828b0e2a 0x18ec29c860d0d61 0x12ba358c1850c6e 0x62416546bf88c2)) (q (w 0x14843f749b9830a 0x26764ce83469377 0x1d1c391c7a70e45 0x23b42b588f2937b) (w 0x18263048632937f 0x10244e0c7250d5d 0x22f42b588ba9387 0x105402d809e938b)))))) (q (q (q (q (q (w 0x26a40a749c78836 0x27260e285509353 0x20424e5c1c50485 0x1e924e6c31b0632) (w 0x1e9632f8347121a 0x53a486c5570a81 0x26dc17549139226 0x205400849cf91be)) (q (w 0x26e64dc8010902b 0x12ba412c8250021 0x6140e649d188b2 0x170c1e0857a839b) (w 0x6ec12049d38b8a 0x275e08b880893ab 0x53a3d7c74f0f5d 0x19ac47849d9929e))) (q (q (w 0x14e431a49db8cde 0xf0c2e349dd8a6a 0xfac22349df877e 0x278620d841d077e) (w 0x217a4f1c6870ef5 0x111a4f2c851097e 0x1d924f3c36b06de 0xe6c20d47658f4e)) (q (w 0xc840fd830e8f4f 0x65c0ce82fe93d3 0x27ae128834885ff 0xf6a3c2c7950f09) (w 0x27b620d841d07d6 0x23224f7c58d0b85 0x18a24f8c86b035e 0x14dc2d549f38f22)))) (q (q (q (w 0xd144bf830c93eb 0x27e60b887e693ef 0x1ad44fdc7990ce9 0x189a4fec18f0006) (w 0x1e843c149ff8bea 0x28060fd82368f07 0x1b2611986c9068d 0x19d633b86750005)) (q (w 0x106a33bc3b70745 0x17cc2eb4a038062 0xadc48f8628940b 0x107433b8418940f) (w 0x1bc43d086ca8cef 0xb5416b87f48d97 0x282e19a834e9413 0x217a506c1970332))) (q (q (w 0x10e41ba4a0f83f6 0x1a2e34586f89423 0x1fa237cc5f30c9d 0x6bc2a14a1385b6) (w 0x285e377879c942b 0x1c0a4f9c55713e5 0x1f92343c77b0d0e 0x9c42ec470385b6)) (q (w 0x13ee27d84fe8ef7 0xad227fc4890c25 0x1daa4d0c3451342 0x86411f476b8efa) (w 0x2866138830c8efb 0x1b743b3c7a10ecd 0x287624184669437 0x106a50fc2f3069d))))) (q (q (q (q (w 0x14842c54a218872 0x2896345830a9447 0x17024a4c9490465 0x1e643964a278b1a) (w 0x1c72514c70b0e5b 0xf3c385871d8f32 0x17cc4594a2b86ce 0x216c12887ce945b)) (q (w 0x28c61138253145f 0x1942517c7bb145d 0xb6c4464a338b1e 0x28de1dc83a0946b) (w 0x106a51cc4b5095e 0x163c2dd4a3b8056 0x1d663ca8758947b 0x28fe0e681e50589))) (q (q (w 0x1ffa520c3970839 0xcc25a4a438642 0xe3420a4a45805e 0x292627284ac948f) (w 0x12d249dc93b0965 0x9941654a4b8732 0x293e0cb8300949b 0x1852528c48106e9)) (q (w 0x294e319863b0542 0x105a52ac521110d 0x10342564a5787a2 0x18dc0f6857894b3) (w 0x28fc1654a5b8c66 0x1f6e3ed8010947f 0x29761aa829d06a5 0xd9c00189fb0e15)))) (q (q (q (w 0x99c13789fc8e17 0x6460c8801093f7 0x297e319853914a5 0x14fc16685550c69) (w 0x26540c74a61856e 0x14962998524932b 0x298e3328673111d 0x142e285836f0a19)) (q (w 0x1dfa286c4310a39 0x7b431b4a658e9e 0x1f43de4a678c66 0x3c40a54a699092) (w 0x197c491862694d7 0x1462536c5f31247 0xb9c0894a6f924a 0xedc2a84037806e))) (q (q (w 0x263c18742e78782 0xad44d5814e931f 0x19b441983449357 0x16ae1fc85aa9067) (w 0x29c62c583090bb1 0xf2539c58f0b09 0x7ac013c027077a 0xef62b585c683d7)) (q (w 0x1cd625087350a39 0x18a453ac5550b8d 0x168c1ba4a7785ca 0x147253cc9df0b86) (w 0x29f60a68a7b9236 0x52a53fc07f084e 0xe5c25a4a81822e 0x106c01589c69507))))))) (q (q (q (q (q (q (w 0x17c02b8418950b 0x2996532874c950f 0x2a262ac842d0b6d 0x1ce2545c15f0fb9) (w 0x29ec0a549a39346 0x2a3621285b694f7 0x52a547c4230a39 0x133c28c4a91929e)) (q (w 0x2a562768a6e9527 0x128432f87af0e71 0x2a5e3d4865e8f5f 0x1f7254cc4f714dd) (w 0x133c3ee4a9b81e2 0x1e7c3d087a8953b 0x192c3d4c65f0f3f 0x1c5638a8366953f))) (q (q (w 0x1282550c1710fb9 0x1dc0a74a9b9536 0x2a9620f851a9547 0x1cd2553c5bf0c65) (w 0x1f72554c0f302e2 0x1d3c39c4aab8982 0x2ab607e87ae8e73 0x1e7e32f879f0ca1)) (q (w 0x197c188868b0f61 0x1b9638486e4955f 0x2ac632f82b50f62 0x2ace2568031095d) (w 0x105255ac17114dd 0x107255bc419005a 0x1eb432f4ab98052 0x1d3c3d186508f5b)))) (q (q (q (w 0xe84256474d8e9a 0x2adc1d14abb9566 0x246c0a64abd882a 0xcc01882c89237) (w 0x2b0617b863a957f 0x732561c4250b75 0x2b1616182c5005e 0x197a563c0fd0295)) (q (w 0x155c29e493f927e 0x2b2e17982c29593 0x18ea566c0d10589 0x2b3e2b9854d03ca) (w 0x15cc568c1c10a99 0x1c3e387836695a7 0x152c2a68033073d 0x2b5e1cd855295ab))) (q (q (w 0x24de2a589370aa5 0x1bc637887a1152d 0x15ac3194ad9861e 0x2b76545851a95b7) (w 0x193a56fc1e90af1 0x137c2564ae18be2 0x2b9626f84ae95c7 0x1712389c71306cd)) (q (w 0x7642b44ae7887e 0x29ba574c53d0a86 0x28a41b34aeb9516 0x2bb607e82b49453) (w 0x146a378c6f10619 0xc4c1a74aef924a 0x23ee1bf88fa95e3 0x14fa579c3970959))))) (q (q (q (q (w 0x1fc0a64af5834a 0x2be61bb840895ef 0x270e03f89c30299 0x9257dc2f50c6d) (w 0x62c292402583ce 0x9fe0c4827e8a4b 0x184a0e5c1850395 0x14e430a46138a72)) (q (w 0x149e0c585268c2b 0x812101c1870405 0x6140e74205830e 0x25b629a896c839f) (w 0x185a13ec18904f9 0x14dc2d446178a72 0x15e629a85788b53 0x169a2bec5350af9))) (q (q (w 0x14d42bd45a78a6e 0x28be19b8a2e8af7 0x25da27fc53909fd 0x19a448c4977830a) (w 0x159629685649233 0x1e4a302c5310c09 0xd5c1c547938ce6 0xf3e1ac83ce8717)) (q (w 0x15a22b3c52d0acd 0x14c430345698a5a 0x180e29886028c0f 0x16720dac17d0369) (w 0xd6c229459d8a5e 0x11461ad845088a7 0x6da0dcc17d0371 0xd5c1c441b782fa)))) (q (q (q (w 0xe1e1ab83868713 0x2582291c1830a45 0x19bc28649618cde 0x9d60c082748a1b) (w 0x2aa24e7c841139d 0x19b44b34aa98982 0x19fe33f800292cf 0xa340c6810005)) (q (w 0x19ec00146798cf2 0xe33e80028cf7 0x63a33ec6b5031d 0x1ae40c746b58d6e) (w 0x1ae635d818e8d6f 0xa4a0c7c6bd031d 0x1c341b342938db2 0xd9e38883668d77))) (q (q (w 0x1a9232fc7b10cbd 0x1e8414946a58f42 0x1a863ca86a08527 0x1a9a351c74f0d45) (w 0x1c2434d46a78e9e 0x1af63cc87528d37 0x1b0236cc7990e2d 0x1e6c33c46c18f32)) (q (w 0x1ad63cd86b48cf3 0x1a4235dc79b0d75 0x1e3c33d46918f1e 0x1ade3c786b68cf7) (w 0xa384c78f0e1d 0x1dd435c40038eea 0xd9e3ba83668d73 0x19fa386c7450e61)))))) (q (q (q (q (q (w 0x1d14389467f8e8a 0x1a5637d86948e1f 0x1a02363c6fb0d8d 0x61400846818df6) (w 0x6560ca8010830b 0x420c5c18b0021 0x61c008417b82f6 0x6260c48010830f)) (q (w 0x420c9c1930021 0x20c400846fb9042 0x1c4e41b80108e23 0x4238bc83f0021) (w 0x1fe400847319076 0x1d3e42180108e8b 0x68a008c7b90021 0x340d140098012))) (q (q (w 0x3e00781a2801b 0x68e295835d0a45 0x25b2291c5330a4d 0x199c4b7452783d2) (w 0x1dd60b18a7e8ea7 0x12ee26184bb0e1d 0x171a261c3770829 0x1e3e4fa81970af6)) (q (w 0x1e5600680090311 0x17123ccc3190689 0xeb44ca479b87f2 0x1ec61a8884a8f43) (w 0x1ee62ae855f1329 0x1fe600380d1147d 0x16ea410c68d0df9 0x129c1624831927e)))) (q (q (q (w 0x20ee1e88abc906f 0x53241fc59f0b89 0x16c1ed48439382 0x25be20d841512db) (w 0x216c539876b0f59 0x29fe07b86809383 0x2bfe0a78afd81f6 0x2b6a192c3250d05)) (q (w 0xde43854b018c16 0xcac1a943818702 0xc6c34383469607 0x24fe49f85b6960b) (w 0x1192583c8210691 0x77c3414b0981a2 0x2c3634087329617 0x3400780091029))) (q (q (w 0x2c4603b814c961f 0x24d2589c1f71329 0x163c42d493584ca 0x2c5e1668af0962b) (w 0x214a418c58f1061 0xe7425a4b198c82 0x2c7618983529637 0x215c17c82fb161d)) (q (w 0x2c864108344963f 0x16c00283a30835 0x2a42591cabd07b6 0x3a42594b2581d2) (w 0x158c1078994964f 0x16ec32689710ac2 0x2ca63bb879d0b6e 0x2572595c02b0309))))) (q (q (q (q (w 0x1c3c3b0495d84ca 0x1ad43af8564965b 0x2cc602d8814965f 0x255e250807712ad) (w 0x166e2cd85991329 0x18a4599c2cd06a9 0x163c2db4b358f22 0x2ce607889d8966f)) (q (w 0x2cee16685f10c6d 0xafc2574b3d8c9e 0x2d0618d87a4967f 0x1fe25a1c2f50c75) (w 0xddc25a47f981ae 0x2c3e42b8b0e968b 0x15925a3c9890a29 0x2d26491862303c2))) (q (q (w 0xdd25a5c5210b09 0x137a283c5050a0e 0x1a0c3b94b4d86de 0x2d460b88344969f) (w 0x12cc25680d108d1 0x2d562b6854a96a7 0x2a7442f4b578726 0x2d6e197835296b3)) (q (w 0x5c40b3884b0ff6 0xe4c2a547fb82a6 0xeec1db85c096bb 0x17141e085c296bf) (w 0x21843fd87dc96c3 0x18a414686048ff7 0x1cdc54d46058c46 0x10125b1c37f0f56)))) (q (q (q (w 0x1a025b2c3e507c2 0x102420280490032 0x27945b1885096cf 0x128405f845296c7) (w 0x190442e4b69893a 0xf625b6c85316d7 0x24545a44b6f87de 0x2dc635d875f0f56)) (q (w 0x147425081470811 0x17cc5b8842306f2 0x2db431f886109e6 0x214c42f884d10aa) (w 0x2d8c2d689e510a2 0x262439387ab0e6e 0x18fc4304147929a 0x214c0a384ef06f3))) (q (q (w 0x28a65148b68828f 0x2d225b1c17306a5 0x188a5b6c6bb0ebe 0x2ca25b9c5b70c8e) (w 0x25c40c74b298be6 0x2ca40d185870412 0x213442a858f0b76 0x26d43b3868d1026)) (q (w 0x216c3d689e3152e 0x158438785570eaa 0x13cc2778b730ac6 0x1eac48a884d10aa) (w 0x216c21287ad13c6 0x1c243a084f896e7 0x51c5b983788e83 0x51e429885f13ca)))))))) (q (q (q (q (q (q (q (w 0x17542e980c508a1 0x2796193800c818b 0x54c55083551095 0xb345b884230a3a) (w 0x213442a8a6d0be6 0x14ec2d6894d1312 0x13cc429885f16d6 0x5cc1aa4aa189de)) (q (w 0x1cb429080c496e7 0x17cc311855d1172 0x24543c2884d10aa 0x2dd627784f30f56) (w 0x2154211842516e2 0x17cc27784f3109a 0x2a845ba885896e3 0x190442e849310be))) (q (q (w 0x2ca2550c853028e 0x2dc4550885b0b1e 0x13cc277864110ba 0x217c409884d10aa) (w 0x1a340a3849310a6 0x2c6a0a3c85306f2 0xee426f4aa1820a 0x2ca623088149637)) (q (w 0x16125b8c3770965 0x51a5bac3e907c2 0x1ec20a3c85f153a 0x1a0c3b147b18626) (w 0xb3419d87b096ef 0x2a5c4da89230c9e 0x17cc5b547b182a6 0x29bc3fd8a6f0f62)))) (q (q (q (w 0x51e429814710be 0x1ec61a2898b0a31 0x51e42f8a9d028d 0x1fee2a983bb0a99) (w 0x2d324c5c39d0965 0x1b7c0a54b4d86d2 0x2de61bf849c96d7 0xd0a5bdc61f0c9d)) (q (w 0x17f42cd82e304ba 0x2df6328864f0bfe 0x2d4a5bfc5990b6d 0x289a5c0c36b0726) (w 0xc6c1a24b838aaa 0x2e1e2b685c6970b 0x13f628084fd06e9 0xb345c4c5f10c69))) (q (q (w 0x1c1c4da83450c9e 0x107c28d87510e92 0x2bba5c5c56b077a 0x9cc2eb4b8d884a) (w 0x13cc5968566971f 0x14740ef83b309de 0x26242db85bb0a36 0x2e463d6894d13c6)) (q (w 0x16125c9c2f5069d 0x12942754b958c8e 0xc843a6851a972f 0xcc0e5474d89ee) (w 0x9fa5ccc54d0a96 0x2e6e16582c9052a 0x29bc16684b70c6d 0x3dc2514b9d868a))))) (q (q (q (q (w 0x15d41ba4b9f889e 0x135426983749743 0x2e962b8854a9747 0x2b525aec57116b9) (w 0x294a5d3c54b0772 0x2ea62b58adb091a 0x240624383f31201 0x2eae1b5857514a5)) (q (w 0x15345cc8455167d 0x2b3c5298ad50c76 0x2e4259fc56b1756 0x213442a8bad9516) (w 0x12b25d7c53b0c32 0x43c0a74b299652 0x163c5d74bb18152 0x215c59f885b084a))) (q (q (w 0x2cfe0a3886107fa 0x14745d7c41f0779 0x2ece0a3868d0e8e 0x2eca5dac31b068d) (w 0x2cfc25b87dd02be 0x163c5d64b3f8a46 0x14ec59f885b084a 0x51c30c884d10aa)) (q (w 0xc0c3264b3f90c2 0x170c2ea858d0b0e 0x218442e86330be2 0x2a442018a70975b) (w 0x1eac3c2852113b2 0x3a45458a970ece 0x214425684b30892 0x155429e837706fe)))) (q (q (q (w 0x1e742908147175a 0x1eac3c287590d1a 0x2cfc42c8a970ece 0x9ac2ea440390ba) (w 0x204c42a86830bf6 0x13bc2fc864a94e3 0x8242ad8a710e2a 0x2a242c385b70b76)) (q (w 0x2704212858f0796 0x1484426885510b6 0x1e14346879d0eee 0x29c654b87670f56) (w 0xdfc1ff8b950189 0x1d843968b9595d2 0x1084277870f1172 0x148428e8a6f0846))) (q (q (w 0x1e143ac868d0e8e 0x2a2c54b87670f56 0x29c42d68403096e 0x21544308b3f10b2) (w 0x21740a38619109a 0xafc0e5414790a6 0x12cc2a7802f03ca 0x184417886348807)) (q (w 0x214c31f81468a9f 0x29c625b8aea828f 0x41a201c4030c75 0x1e142e94b3f805e) (w 0x15542a54bad8f56 0x2ede17886369767 0x1852582cb050b79 0xb225dcc5790332)))))) (q (q (q (q (q (w 0x2eda5ddc4b50a8e 0xefc5c34bb78c1a 0x2efe077814a977b 0x2f061b4836f09b1) (w 0x51a59bc425166d 0x1408341479632 0x130e1e484c29787 0x28aa5e2c3970a95)) (q (w 0xee455e404f809e 0x148429e4a2b882a 0x10544cb837710b2 0x98435a86d4957b) (w 0xe6449c84b28dab 0xdac3078a5a9273 0x15dc2b581cc978f 0x176414386069793))) (q (q (w 0x2a9455e42878ba6 0x1d1c3ac815f07a2 0x1eac3ee83750aaa 0x148c5ae8bc50d1a) (w 0x215c4288af308aa 0x2a960a3884f10ba 0x2a945e5caab15d5 0x2c52552c85314e2)) (q (w 0x18cc2f8864b0b8e 0xddc5944b1590c2 0x148455e853d07ae 0x18fc58a4b299272) (w 0x107c42e8b290aaa 0x1d1c3ce875915ba 0x213c428868d0f56 0x27f256ec853028e)))) (q (q (q (w 0x2f2c56e4b15808a 0x29c65388aa510b2 0x265c49c8b310835 0xb3431c4aa5872e) (w 0x29942dd4add8be2 0x127401083889653 0x3442594b31893e 0x2a965798397154a)) (q (w 0x11545e5c1031505 0xac1ba88150396 0x106c1e183d107ae 0xe5c42b8aa5132e) (w 0x2a74575481583d2 0x2a9635d8718953b 0x2bae1968329161d 0x2f3612c825d0d05))) (q (q (w 0x6ae2af81ab0a7d 0x29c65388a9d10bd 0x9d254ec0fd029d 0xf2420c4bcf8506) (w 0x2f4e01581ca97a3 0x180a5eac17306a1 0xe225ebc70f0f16 0x15542a84389803a)) (q (w 0xa4423a8bd697b3 0x118c08184ae88eb 0x194423a864a97b7 0x29c658c8a7088eb) (w 0x171a508c4351421 0x2c661ba84390aea 0xf6a523c439148d 0x25b420d4bdd8c82))))) (q (q (q (q (w 0x135a4b6c397132e 0x25ba26bc36906de 0xfbc3c74bdf871a 0x2f8611083528f1f) (w 0x10723c7c78f0b89 0xeec2e34be38792 0x10e41b4864112de 0xfb61f68a5097cb)) (q (w 0x1e2a497c92f0c51 0x299428e4a518e1e 0x155440a841f0b6e 0x20561cb8bc50aa6) (w 0x278c2c38a89009d 0x2a5c3d689c10ece 0x51c42688550a42 0x2a8a027c85b0b1e))) (q (q (w 0x3a43c0841d0d66 0x12b425985b709ca 0x20542aa84b70a1e 0x213c5388397178a) (w 0xe244ec4815828e 0xe263d587370942 0x46c2c480490299 0x2bf41c449c183fe)) (q (w 0x10b438a88b90db2 0xe2627984ef0a1e 0xe245c884bf0a39 0x1d9c35987471382) (w 0x214454b865f0d1a 0x163c0278859102a 0x204c426885510b6 0x214c27984ef028e)))) (q (q (q (w 0x15ac5e2404f94e2 0xddc53a853c8713 0x104c27548158836 0x161a532c4b510b7) (w 0x174c2ec86470612 0x3a408a8a650892 0x205403b89d9029a 0x107c1c488590a42)) (q (w 0x1d6435987470a3a 0x197c34687670f06 0x13c2768a970f56 0x29c443088530a46) (w 0x2a8e0a3884f10ba 0x14844e083cf0b09 0x22e45b6858d0e3a 0x15541d7841f0b82))) (q (q (w 0x1acc3a386230a3a 0x197c3468767122a 0x17cc2d68a970f56 0x215455189c190be) (w 0x13c27984ef109a 0x217453888610a46 0x29642754aa3828e 0x205421a8b1908aa)) (q (w 0x27645488077022a 0x2af252cc7ab0eb2 0xe6452989790aaa 0x12bc259845509ca) (w 0x1d642908a5901d2 0x215c1c487ab10b2 0x51c427885d0a46 0x214455184b716b2))))))) (q (q (q (q (q (q (w 0x214c291804f09da 0xe26430885d14e2 0x15ac2a583771535 0xebc29e48578a46) (w 0x46c3408715074e 0x27640a680fb01ee 0x2164290881500ee 0x1d1c28e841f10ae)) (q (w 0x1a3439b87590d66 0x213442a87ab0cbe 0x21740a3884f1026 0x13bc42688551382) (w 0x148c027814709e6 0x21741c4886114e2 0x2682027c3891556 0x162a0a3c31b04e2))) (q (q (w 0x1904027438983fe 0x72456b404f90a6 0x7241cd85509027 0x213e23f8468902b) (w 0x21562a583c3126d 0x249a42bc38f1749 0x18fc4294859883e 0x16d41a4404f809e)) (q (w 0x245437e851d0c52 0x25343d5868d1312 0x13e545804e90c3 0x27ca419c5f31065) (w 0x3a44ec49798d1a 0x270613282c29343 0x27ce1b483b912dd 0x168432c8b1f069d)))) (q (q (q (w 0x29c6308863694b3 0x17024d5c0ef1355 0x1972545c37507f2 0x296652c8a6715d6) (w 0x214c027866506f1 0xde62b5854a809f 0x18ea429c64114a5 0x122430a4a9b85f6)) (q (w 0x1432555c6351547 0x18d255ec4311652 0xc843284aeb854a 0x2c7e24284ea95fb) (w 0x2ca601780d10309 0x1f7a5acc3990965 0x13dc43c4b6d8982 0x11dc1454b918ffa))) (q (q (w 0x4b40ed821107ce 0xb9443b4211825e 0x11de57c84b28517 0x24f257cc1f1047d) (w 0x292c1cc84b308fe 0x2f9e2678a6e974b 0x1ec626782e50f61 0x2fa608c811b0d01)) (q (w 0x2fae16f83230689 0xc8c1a2828d0c9d 0x914125867c97db 0xc5416e834497df) (w 0x914125818e97e3 0x3c006881897e7 0x1f7a5fac00910de 0x2541204bf782be))))) (q (q (q (q (w 0x2fee07887de97f3 0x10725fec6410a45 0x81411d4bff8136 0x26a607889a89803) (w 0x101a584c47f1611 0xdac26e4c03937a 0x294430244db89b6 0x18164378bf489bb)) (q (w 0x1812528c0990481 0x5025fac32b064e 0x73a064c13d0192 0x87c03a4c0583d2) (w 0xdd2603c1390276 0x120c3094c09871e 0x27a450b8a329817 0x25c20b4a178642))) (q (q (w 0x25c20d4c0d8732 0x15c2754c0f8732 0xf5c20a841d1202 0x294c5dc8a5a9823) (w 0x2ee62f8863894a7 0x12ca35bc6b70e3d 0x154a38fc4ad1652 0x6945034c138a46)) (q (w 0x281e2a585530aaa 0x274a60ac2710569 0x7ec4a44c17832e 0x213c2594949947a) (w 0x62260cc3991496 0x24ec20d4c1b819e 0x30762cb864c9277 0x27f260fc4611471)))) (q (q (q (w 0x18fc459420b8416 0x308e1ec84ea9843 0x90a612c1c50591 0x72a613c187030a) (w 0x72e2a5855303d2 0x30a618c8169068d 0xe64525847f0965 0x30b61ce85529857)) (q (w 0x1542365c6cb0615 0xe5c2a94c2f8786 0x30ce1cb81ca9863 0x6640f2827f0589) (w 0x27f261acb9b039a 0x285a61bc1b10352 0x27744704c3989ee 0xd5c55283869877))) (q (q (w 0x2a961f98446870f 0x175a61ec63f10d5 0x1b441184c3f8f06 0x310e13882b29883) (w 0x14cc29a8bc511a9 0x290449d8a82988b 0x129449e493b872e 0x14ac4fe4c4788fe)) (q (w 0xf242c54c4986ba 0xf0c1dd84b29897 0x1d5e3b38756989b 0x299c14e834b05f9) (w 0x88c0314a678c6e 0xb451b4c4f843a 0x2e6a51bc4b5095e 0x8da628cc350056)))))) (q (q (q (q (q (w 0x12dc5b846cb8d96 0xac016855298a7 0x315e2f9862498ab 0x2f7e1b4897517bd) (w 0x248262cc2511769 0x6944e04921898a 0x1b4434582310616 0x28861c88a209383)) (q (w 0x10e42e383bb0835 0x316e2b5854c8873 0xc2a62ec41f14e9 0x1fa262fc267063a) (w 0xe3c6174c6181e6 0x7ec2908586985f 0x31960d28a4c98c7 0x1932633c3bb0745))) (q (q (w 0xee41d14c698b1e 0x31b629085d498d7 0x1f0a637c5750b81 0x1022638c08d00fa) (w 0x1b3411b4c7386fe 0x31d604689d88d9b 0x14724d6c1af1359 0x300e33784251806)) (q (w 0x31de4798a991015 0x200a63cc1630f7d 0x45c4054c7b822e 0x31fe27b851898fb) (w 0x2a32640c425080d 0x289432f4a8d8cde 0x21f2641c31b144b 0x2438b4c85811a)))) (q (q (q (w 0x812643c8dd001a 0x21ca644c23b0432 0x61411d4c8b8b8a 0x32360068009030e) (w 0x8fc11d80571655 0x32360078c8c9657 0x24006800f1039 0xfd44fa4c8f910a)) (q (w 0x324e2e185c71923 0x8ea64ac7fb073d 0x168460b4c9783ca 0x109c21888ac9933) (w 0x203c26787d69937 0x233c26787e8993b 0x3286626857a993f 0x328e1ec84eb0c85))) (q (q (w 0x28e2652c4110969 0x70c1654ca788c6 0xdbc2348ae49953 0x13dc4684ae586d2) (w 0x28b44574cab900e 0x21143dc88ec945b 0x32b629685f30bee 0x32be3ea85f30fa1)) (q (w 0xd52658c52110e1 0x71c1204cb385f6 0x90265bcc55196b 0x2b7a65cc029005e) (w 0x32ee31a86370786 0x12241b58adf0c75 0x1e8265eccbb0c2a 0x83c0ed828907ca))))) (q (q (q (q (w 0x16e4326864b0b6e 0x5c01d47a18cc6 0xdbc2224017876a 0x3306212851a997f) (w 0x325c12080590409 0x16e264bc1e5032e 0x1dc11f4cc38aae 0x331e3c285d8998b)) (q (w 0x5d255ac6731569 0x11041ba4cc9887a 0x26c04e8c1a9997 0x333612082c30592) (w 0x24fa667ccc90b89 0x15f249fc6630b1e 0x334631881ed0786 0x1532669c1fb0b0d))) (q (q (w 0x17c0924cd58ae6 0x199433588f880bf 0x141c198865c99af 0x336e17a82c299b3) (w 0x24ae290892b0f59 0x337600280330e3d 0x1d3a66fc3c10af9 0x1fd2670c7db098a)) (q (w 0xd52671c4bf0982 0x35c13f4ce585e6 0x179614d85e519cf 0x24ce67189331181) (w 0x33a63f284c11145 0x2aea675c29b0585 0x1fca676c4ad0776 0x340c24cef8982)))) (q (q (q (w 0x33ce196834e99e3 0x9fa67ac0590475 0x33de16482c3019e 0x274a67cc5a90cb9) (w 0x864110823b038a 0x33d41204cfb832e 0x33f60f4824099eb 0x33fe1b483db1205)) (q (w 0x2efa680c5771925 0xeec31d415582aa 0x18ec4994bbf895a 0x13643194d03896e) (w 0xdb429c83730a6a 0x1aec00081b89a0b 0x159c3ae875f0d82 0x219a3aec52d03b2))) (q (q (w 0x219a683c873084a 0x2fec4344d09811a 0x2c262538b0897f7 0x2b7a2d5c5370b55) (w 0x59463c4adf8a6a 0x5e0eb801698f3 0x28f20ebc6671769 0x3c3ca4a3d8cc6)) (q (w 0x1be633086f88f2b 0x32625dac6631465 0x4146544c99833e 0xdb61b68baa9953) (w 0x2faa4f9c3bf13e5 0x60c6244bab8cc2 0x31263378cc097d7 0x2efa660c67316a1))))))))) (q (q (q (q (q (q (q (q (w 0xdcc5e34bbf89aa 0x2f5e2988bd6978f 0x285a59bc66f166d 0x19bc61c4a178cc6) (w 0x32ee4ee8cba9873 0x340266cc19f19b1 0x19a44984d01832e 0x29b63308a6c9263)) (q (w 0x20ea53cc19f14f1 0x198c582483b86d2 0x166e297859a960b 0x2af23d8c66b0f61) (w 0x199c5f64abd8cde 0x30de0be8c3697db 0x32b23dcc52d0f71 0x19a459a4cad8bea))) (q (q (w 0x29de3368a76966b 0x42e08580070219 0x2aa2086c66f1511 0x18fc4294a898ce6) (w 0x2aa63338c5890a7 0x1d3260bc19f182d 0x5c43d8474d8cca 0x2d063338b408f63)) (q (w 0x252262cc6671905 0x19cc5c549498cc6 0x320e18c87a49717 0x23a685c21d0b51) (w 0x2042686c67b0d2e 0x70c5cd4d0f82b2 0x344e290853e9a23 0x345601985471809)))) (q (q (q (w 0xbbc68bc329069d 0x1f5268dcc8d1a33 0x200a68ec8b3084e 0x81268fc7b5084e) (w 0x348e0308d21843a 0x348611d8cf51a41 0x3232692c2ef069d 0x27d2693c2f305de)) (q (w 0x18fc4404d2986d2 0x34b60d282409a57 0x34be402874d1185 0x34c617982ef161d) (w 0x732699c63d19ed 0x33dc69ac27f000e 0x14dc2e14d37852e 0x19642e14d398a6a))) (q (q (w 0x34f620885529a77 0x315269fc3a10965 0x6ec4e94d418bd2 0xa41644d43838a) (w 0x34a6694857a9a8b 0x2ed26a3c0ab02e9 0x32ea6a4c749136a 0x33fc1d14d4b838a)) (q (w 0x353e6a582c89a9b 0x35462a687fb0af9 0xba635a86e905d1 0x1ba6476855711f1) (w 0x233a6a9c63f11d9 0x26420d4d558c82 0x356636181b49aaf 0x18d25bbcb770acd))))) (q (q (q (q (w 0x306c1614d5b8ad6 0x357e13b82c29abb 0x358631a829b0589 0x358e474855711e9) (w 0x1d3a6b2c00f184d 0x359e004800d001e 0x32542a94d6991c2 0x2af62c78abc992b)) (q (w 0x35ae45f85f31185 0xf26b6c0cd020d 0x134c57d4d6f878e 0x35ce0f48cf69ae3) (w 0x23926bac0310211 0x35de47088dd0be6 0x1d3c4c985f3190d 0x35dc004800d001e))) (q (q (w 0x25164a280a89aef 0x24006800f0315 0x7146a84d798a66 0x35f600781849af7) (w 0x120c30a4d7f801a 0x23cc2f988ee9b03 0x36162f988769b07 0x18926c3c2fb069d)) (q (w 0x3b43404d898aae 0x36365e687149b17 0x35626a2c02b1a89 0x34a46494d598d6a) (w 0x363e08182c49a53 0x364602c80610831 0x364e33087a90df1 0x18ea6cacaab1685)))) (q (q (q (w 0x366631a8d979546 0x366e17882f71af1 0x2a8c30a84831565 0x36762e586429547) (w 0x1fb4006800f0fb5 0x61a6cfc7ed0012 0x20926d0c00f0012 0x22a4007800d0012)) (q (w 0x22ac0d788669b47 0x14fc3ab8cd29b4b 0x45c4034757835e 0x2e626d4c14d1b4f) (w 0x15545c44dab8ad6 0x1d6c3c2853f0baa 0x1bd43798521035e 0x7ec6d5830b0e26))) (q (q (w 0x1bce13882a9044e 0x1bcc37ac23b161d 0x18f464381870626 0x3400481851af2) (w 0xcb430c8c3b001e 0x1812379c34f0652 0x240c286f30586 0x30ec0068795001e)) (q (w 0xd3c194832d0c32 0x2e260fd830a8de7 0x36a46d6c6ab131a 0x18d432d85c29b5f) (w 0x196e379834f0aee 0x2322379cb2d0ad1 0x1d5c52c4db18a42 0xbd4302858d191a)))))) (q (q (q (q (q (w 0x1484318862d0aaa 0x2438b856b0e26 0x14dc31e800d001e 0x196c17d82f90b42) (w 0x334c50d82b28eaf 0x13ec4164a1b835e 0x3c00485750eae 0xbec2d08537001a)) (q (w 0x1bd23abc65b05f2 0x340048187030a 0xbe429b85a1001e 0x286a37ac65b05f6) (w 0x1c4c50dc2710a42 0x1d5c37a82271732 0x3c004863d0e2e 0x16843028d79001a))) (q (q (w 0xbe416685370b1a 0x1bd632d82fb05ea 0x15a41f184711659 0x17642ea83ab03be) (w 0x8c429f85430b16 0x266c29081fb1436 0x1e0c370876b0eb6 0x6bc13882b30dba)) (q (w 0x1d5e31e8c870dbb 0x16b438886fb0e26 0xbd430282cd0c32 0x1c4632d82f905f6) (w 0xb3430c85ad0ead 0xbe417d82f50c0a 0x14a444b88d50cb6 0xbec17c87110012)))) (q (q (q (w 0x1d5c46a47118cb6 0x1c440068529112e 0x181416686190b5a 0x196c17c82fb05ea) (w 0x18f436e88dc8e23 0x3c294889711aa 0xb3430c85ad0e22 0xbd417d82f90c0a)) (q (w 0xbd41138dab0cb6 0x196c17c82fb1af2 0x1d5e69c8c8c8e23 0xbec17c8711161e) (w 0x351c12047118cb6 0x296600381cf19b2 0x2c3e0c981cf19e9 0x1b8c26089890a2d))) (q (q (w 0x21ac45a80f3182a 0x120455988cd0fd2 0x2d840cf8b0f06ea 0x17141f984ed083e) (w 0x13c1a9815314b2 0x15ac318865d0c7e 0x170c5b085c50c5a 0x196c17d82f5059a)) (q (w 0x1bd4388832d0c7a 0x3f407787e68a2f 0x231436e88c88e23 0x16b4466886b112a) (w 0x186431f85c30ad6 0x18f432d82f5059a 0x2bba28bc5170dea 0x1b74475465b8cd6))))) (q (q (q (q (w 0xbbc5cc86f590ee 0x23d444f88df1ace 0x296616685230b5a 0x2ace3f9866b17cd) (w 0x3400780091059 0x4ec0298074961f 0x19ac49340758282 0x2f9e6cf84cf165b)) (q (w 0x286e3f98a1b0fbd 0x2e645968909099e 0x148c52c8be705de 0x29660278153059a) (w 0x227c46f86dd10ed 0x242450d84cf11ea 0x227c46f86f48dbb 0x153436e8b2d11ea))) (q (q (w 0x13c52c82f303ca 0x54c16685230b5a 0x54c59688ce8dbb 0x310c372865e8deb) (w 0x19ac26787f30fbe 0x69416686f5119e 0xac102823e8deb 0x1bd46904a1b800a)) (q (w 0x163429b86dd1a4e 0x1bd63888bfa8dbb 0x171c1a9841f0db9 0x18fc28b85c30b42) (w 0x3400846dd8c7a 0x3c00487128e23 0x1b7252cc8d5001a 0x34ec1a746dd9a76)))) (q (q (q (w 0xca41a846dd8dba 0x2fee0078c8697cf 0x2b12643cd371589 0x310432f4d2784ca) (w 0x34de06185d89883 0x247269dc43d0b8d 0x1eb26d9cc49011a 0x2342054db58cc6)) (q (w 0x36e607e82b69b6f 0x8d411880470415 0x36f608b81549b77 0xd1a6dfc4890c2d) (w 0xb545a84dc184a6 0x754146818e96a3 0x15cc54d4dc38a62 0x371e31f88b49b8b))) (q (q (w 0x14d43194dc99186 0x1eec4444dcb8a72 0x163c66947bb9462 0x373616b8b069463) (w 0x532527c19d149d 0x1b9436b4dcf80fa 0x374e277870e9ba3 0xc926eac2e51981)) (q (w 0x37543f343238646 0x261a192c65f0e0e 0x10a45bf49879a8a 0x375e5e6878c96ff) (w 0xc6c0eb85131769 0x1ddc51e879d0dfa 0x13cc27787148a27 0xa346eb86029bb3))))))) (q (q (q (q (q (q (w 0x2a3e2658a8e9baf 0x33da6e9c4f31ba5 0x1d540d14ddb8b96 0x2b5e0e38ad69bbb) (w 0x8c4119801b0371 0x378600f81b69bbf 0x378e2a68cfd1aa1 0xb4616c82d10d05)) (q (w 0x248a325cdd30c95 0x1b046ef4de59266 0x12dc3c94ddf8cfa 0x37a603b841a9bcf) (w 0x2f426f5c0970f4d 0x7c46254bd180ee 0x19f436081b69897 0xc0c2d885869bdb))) (q (q (w 0x293e52782049bdf 0x8fa6f8c76b0b0d 0x1a046ec4df38136 0x1a0438d838a9beb) (w 0x37de01380ae8e37 0x37e604e81c30481 0x1a343ce8b7b14dd 0xd1454786831bb2)) (q (w 0x1bf434687471756 0xf5c5944dfb8d1a 0x24c1eb84189bfb 0x1bf45a887e69bff) (w 0x380608d867496a3 0x2d4266ac1bd19a9 0xc6c33388690d1a 0x380e08b880496a3)))) (q (q (q (w 0x38164c1821d1925 0x381e2c78df11b69 0x14fa704c1651641 0x15544f74e0b8f72) (w 0x383625b8b0093df 0x1ae42fc872f08a1 0x7dc08c85d50bb2 0x2a5c62c86f10f06)) (q (w 0x21fa707c31b0cce 0x109c5774b5196a2 0x384e0d282b89c23 0x2be270ac32b1051) (w 0x5341878e1780ee 0x386e03b82409c33 0x386270ec1a50475 0x386632f86b30d16))) (q (q (w 0x8e270fc6411169 0x25f415c8077034a 0xc2c0f887e70dea 0x197c35986e50d16) (w 0x21a445f82710cca 0xb343328ab08473 0x38561938e148fcf 0xc4c37a87e7069d)) (q (w 0x387c45f82710472 0x2bba11ccb5110d2 0x3e433a47e789ee 0x38860f8823c96a3) (w 0x46408d80890ce9 0x641d6870a9c47 0xf9c020847d016e 0x52c28c851b0c9e))))) (q (q (q (q (w 0x1e74097812d029a 0x1bbc35386891312 0x45c27b830d0dee 0xd3a020c6650642) (w 0x4b614b80b7852a 0x3012097c4291b19 0xc1455843e78056 0x181e238860688fb)) (q (w 0x3722353c6c10cf9 0x9c437842398472 0x240c55284188ddf 0x36263348d88954b) (w 0x53a6c6c32d1051 0xb347044dc981f2 0x29e2712c31b0cce 0x356c649863b0912))) (q (q (w 0x271645d88bd138a 0x2e72713c2531681 0x15a25cec65f0e0e 0x15a629f85430756) (w 0xdd2714c5551a75 0xfe62e289df07f2 0x38ae11b81490571 0x19f4700c1191c01)) (q (w 0xc7c0d681a71c5b 0x2abc1858c5f1c56 0x197c34586e50da2 0x19941388e2f83f6) (w 0x22fc44988b7104e 0x8e442888691c3e 0x3d45a842399186 0x2d4617c835090d3)))) (q (q (q (w 0x3822512c1fb1449 0x183c5084e098ce6 0x175430385d89c63 0x8e66e382388c0f) (w 0x19fa6c6c3291b19 0xfe2719c0870102 0x19cc19243f9890e 0xc9646188c10636)) (q (w 0x134271acdd317e5 0x2e82268c6bb0e7a 0x1cf62e285c70b46 0x1cf45d0c43f1995) (w 0xc2c0608bce9997 0x19cc41040c1861e 0x19cc5708b9c979f 0x2e766e9876095c3))) (q (q (w 0x24ac29f85690756 0x357c4c34e378a42 0x6941208cf719ea 0x1e743ac8ae11c6e) (w 0x76c4e2868d0f56 0x2f3c1a281d7059a 0xc6c33988b71126 0x22fc19286191186)) (q (w 0x16b411c88511c3e 0x19cc1668b20930f 0x2f3e461831b15c3 0x230c339868d0a25) (w 0x306a289c987117a 0x30941618cf51972 0x17ec7074e37838a 0x38643ce83090c9a)))))) (q (q (q (q (q (w 0x22ec290868d1c0e 0x209c45b8e251c6e 0x214445f831b0ce6 0x230c2c78e1f0472) (w 0x261c45e851304ba 0x21462908e068a27 0x271429d8d271449 0x19cc45e8bcf1a02)) (q (w 0x8e419288c30636 0x230c7138513044e 0x32f2192c87f0a26 0xc92289ccbb0536) (w 0x3002192c87f13f2 0x371c192498799ea 0x271631e8522864b 0x18442bc83c30c6d))) (q (q (w 0x7b456849f98a9e 0x2086410894a95a3 0x16725a7cb4f0b39 0x1dcc2ce4bcf87c6) (w 0x349e33987a49803 0x349a6e3c78d0c0d 0x155c4a04e0f84a6 0x2a5c3b3858a9283)) (q (w 0xb0a70fc5211c33 0x38da71cc297053a 0xc6c3338345059a 0x38f67198bf29c77) (w 0x162271fc1bb19ed 0x3a41644bd197a2 0x390611b814f034a 0xc941798e1506a5)))) (q (q (q (w 0x390e19283550472 0x391640685f31021 0x1472723c2d70ff9 0xddc2a84e49923a) (w 0x393610d813e9c97 0x25460a78951046d 0x393e302857710e5 0x39461ab835b0945)) (q (w 0x8b4729c241009d 0x32d272ac077034a 0x96c1a44cb5813a 0x396621888f29caf) (w 0x19f272dc055027d 0x8844c14e5d859e 0x13c64289d89cbf 0x1ab43428e129cc3))) (q (q (w 0x21c42b588729c27 0x1f0c21287ce9cc7 0x12642044c9b9936 0x399e26087e09ccb) (w 0x1474734c4271149 0x39b62bb85c69cd7 0xa2c3ef4e6f887a 0x28d43f0428b9412)) (q (w 0x6947254a359412 0x39c616a87f69c97 0x3c4739c08d029d 0x36860068da09ceb) (w 0x2dba5fdc8dd17f5 0x94c5614b6f80c2 0x39de0c282c29587 0x13d627a84f10e29))))) (q (q (q (q (w 0x2b6273cc1c119ed 0x14b43114e7b83f6 0x1a443494e7d8a62 0x39fe2b5863a8d27) (w 0x3a0645a80fd10d5 0x1c46004800f0e21 0x492741c4f71019 0x18da742c005000e)) (q (w 0x62473b4e878c1e 0x3a265f48dd89cef 0x2f5a080c69f0201 0x94c6e6469f875e) (w 0x1b040dc4e8b8cda 0xa343264e8d97de 0xb5c25f86289d1f 0xdfc2a14e918ce6))) (q (q (w 0x3a56023867e9d27 0x22c2723ce47101d 0x35a274bc86705ae 0x249a302c60505ae) (w 0x1cc274cc4bd0846 0x3a6e0068009001e 0x5ae339816b1905 0x231441588951329)) (q (w 0x235c44d89949907 0x8846494e9d9072 0x87c09c4e9f8b86 0x2ecc54643338666) (w 0x26dc1764bb386ee 0x3a86225870a936f 0x170a751c1590ffd 0x6bc6894ea58442)))) (q (q (q (w 0x3aa608b814c9d4f 0x201c04681591b51 0x58c3da4eab914a 0xca46b44ead82b2) (w 0x45c4f44eaf865a 0x23ca758c8f9101e 0x1b2a759c66f0cca 0x9543e146cb83f6)) (q (w 0x5645404eb5915a 0x5940af87e09d6f 0x3aee03e89d89d73 0x10c44934ebd8f8a) (w 0x57c0ac87d69d7f 0x3a6e46c8e9a9d83 0x31d2761cc7b1521 0x133c4584ec581e2))) (q (q (w 0x10944934ec78fca 0x3b2e4638b0e9d93 0x1eca766c4cf1ad1 0x3b1c21387d3099e) (w 0x2ec2767c5190a36 0x29c25d8c6b30d36 0x326c4934a7185e2 0x1c463e587109da3)) (q (w 0x3b4e3fb84cf11f1 0x29ba76ac9251d9d 0x31c44ec4ed79956 0x3b6e27b880e9db3) (w 0x3b7640184f71165 0x3b7e47984f71015 0x3b863fb84c11185 0x146276dcedb11f1)))))))) (q (q (q (q (q (q (q (w 0x32ca674cce91dba 0x10944874ee382e6 0x3b9628c851b1d8e 0x3b9e0b1815f0f65) (w 0x2fea774c4c10fdd 0x59c4054eeb94da 0x38e467b4eed8fe2 0x3bc60e981b89ddf)) (q (w 0x37d2779c3271b45 0x10b404080870232 0x229c45689d91522 0x3bca6fac8911046) (w 0x124c674834f0656 0x5cc76c4ef39d8a 0x368c078832b06a6 0x2d8a674c49319d2))) (q (q (w 0x3b146744ed98656 0x33a64928ef305de 0x255a762cc3b0f29 0x255e3d589d90e6e) (w 0x3bd620f8ef381e2 0x249a674c92719d2 0x57c6744ef79dea 0x57c63a88b299d3)) (q (w 0x107c4ab4ef981e2 0x2e9c5a14957924e 0xcac1938eca974f 0xebc5ce85649df7) (w 0x1d1c31180370a3a 0x1ab435489150d42 0xde0af807d029e 0x39225cec15f12ad)))) (q (q (q (w 0x2af277ecc711936 0x2af63e388cb04aa 0x3b0a77fc32f17a9 0xa941a74ec398ea) (w 0xbd46ad856b1b2a 0x33a62608ce89e03 0x1372781cc751149 0x10b41f2891508f2)) (q (w 0x29bc3d585571262 0x18fc67444dd965a 0x33a6078815f1e06 0x33a407884c11739) (w 0x3c40af8f02973b 0x13040af864112ae 0x324c6fa4ce981e2 0x33dc0f48a6f124e))) (q (q (w 0x13040af8ef918ea 0xbcc0cb819901e2 0x3c4260815f12ae 0x1f1a4abcb9d19d2) (w 0x45c03e88071dfe 0x255c31f8a9113b2 0x2e7417980f102be 0xd3c195880492af)) (q (w 0x209c44988b70082 0x12ba5cec8291186 0xcc51c4ce98912 0xd3a6fac2c9096a) (w 0x163c2128d2f1c2a 0x34be46188a3117a 0x53c0a5808d18f5 0x3c164998ec89df3))))) (q (q (q (q (w 0x2522783c8a3117a 0x252603e843104aa 0x15e2721c1731c85 0xbd457d863509aa) (w 0x1d443598eaa9e13 0x3c36195834e9e17 0x87e057821f069d 0x3b92787cf0d02e9)) (q (w 0x892785ccab1e16 0x1472112c32b00d6 0x5343548747193e 0x4540b98c711936) (w 0x39aa788c13f0282 0x4fa735c7c7193e 0x2a4c4674f138a12 0x2a4e65586a90e8e))) (q (q (w 0x3c560af8eab9d56 0x39aa75ac4091d69 0xd3278bcc71123a 0x3a478b81731df6) (w 0x3ad411a4f19858a 0x2f5275acc711936 0x2af44684bd58656 0x2bea78dc15f193e)) (q (w 0x17762ee85eb106e 0x151631a85450bdd 0x152a41bcf0f06a9 0x2d0a315c4ad0c56) (w 0x176c31584a90a8e 0x17741628cdb0a8a 0xb0425485528a8b 0x177c57d86351776)))) (q (q (q (w 0x15162ee85450bd2 0x2eee0af8f191d55 0x2dcc0468a93029d 0x57c0748f17114a) (w 0x3a96752834e9d57 0x3c3e195806b1e21 0x121c3ca8ea51e16 0x151c26f83730916)) (q (w 0x12d425789b90726 0x17ac5508eab0592 0x15145dd827904f6 0x57c4ab8641116a) (w 0xafc25585529777 0x12cc2a389729d57 0x67c5ab84df06ea 0x3ad40b980b292e7))) (q (q (w 0x94368872306ee 0xda43a88747126e 0x13b428483f31dca 0x61403589731e1e) (w 0x3aac16581a50392 0x3c5476580e7033e 0x22d423184570bce 0xbbc0af89570c82)) (q (w 0x2a4a059cbbb05ea 0x3b2c046814f1db2 0x3aae0af8f17114a 0x152426f84890bdd) (w 0xb2c25a84af0726 0x3a44ab88b50166 0x2eec17782f51d56 0x246c73540b38c82)))))) (q (q (q (q (q (w 0x4fc0b9811518e2 0x3c54195806b06a6 0x26e424584870f2a 0x2a8425784df0a6a) (w 0x17ac15d87fb0a9a 0x3a4059827b0bd2 0x2eec17782f51d56 0x57c4ab8641116a)) (q (w 0xcac66581748167 0x3c242698355069e 0x9e42ef8ec515f6 0x186417a89dd158a) (w 0x255c32088b5044e 0x3a46fa45498166 0x2b1413c85eb1d56 0x255c32088b5044e))) (q (q (w 0x3c6a48dc5490166 0xcac4ef835302e6 0x115c78a8ecb09be 0xb2c51f8cdd148a) (w 0x2cc4ab88b5044e 0x246c1778eab01d2 0x3c52550c6410a92 0x274c1118221027e)) (q (w 0x2c40b98f0a9777 0x1e545dd8f1b0886 0xdcc1b7848b090e 0x9c1ca8e8509be) (w 0x12d42578a39146e 0x3aac0748aa10bd6 0x2cc2a4891b05de 0x57c4ab8641116a)))) (q (q (q (w 0x28345b98f168167 0x70416480e90a8a 0x179431a439585e6 0xb141648df503d2) (w 0x12dc6808efc8a93 0x17745df83a1095a 0x3b8c2a480e9020a 0x15261ca82f3141a)) (q (w 0x37d22eecb731419 0x3c5c07482c50bd6 0xbcc1ca85490bba 0x255c0af88b50166) (w 0x2af472c40b38c82 0x1f1a1cac51d0f8e 0x246e0a7854980fa 0xe5451bc7510d66))) (q (q (w 0x2af61108cce9543 0x2e4c1aa8bbb8656 0x9e43ca85df1e12 0x89c4ee8545158a) (w 0x243c4a487d28a8b 0x327272cced3099e 0x2a4c5378eb59d6e 0x3b2c5ea8f0b9956)) (q (w 0x3c4677d834e9e1f 0x3c560af8a931235 0x22d42a286411e22 0x3a432080b312ae) (w 0x265c1f785c49e2f 0x33c24b6c43d12da 0x5cc1a88cf1864e 0x7ec2c54f1997aa))))) (q (q (q (q (w 0x1d9449b8f1b8a3e 0x106c3a383c90876 0x3ad403b8519083a 0x3c646558a93029e) (w 0x14ec1cb8c4512da 0x57c1138ac50586 0x1d96081810501d2 0x3c5c3b282791e1d)) (q (w 0x2cc45a815f0a8a 0x151607489570c82 0x2a0a3b2ccdf138d 0x17ac5254a938bd6) (w 0xb141648a93039a 0x3c3e42a84b29d6b 0x89c45a85451d69 0x1516059864112ae))) (q (q (w 0x1ac53d8115027d 0x122c243841f0656 0x25b426f89c71e2a 0x2bcc25b8cd1185e) (w 0x15442f3818b1af2 0x57c11383971862 0x151415f82f505de 0x3a445a8103020a)) (q (w 0x30be4ab86410166 0x115c765819f1421 0x12b42448ae29d6b 0x2b8e4e38eb50bde) (w 0x313c08a8c9f14f5 0x1034765819313a6 0x14e42e3841f0822 0x34ec57184ab0bde)))) (q (q (q (w 0xbbc0af8be50af6 0x1494081810501d2 0x3c4a571c2f5057a 0x142202fc05f07d6) (w 0x15c09f8f1387e6 0x64c035805f083a 0x279c76580e70656 0x17e11389c71e2a)) (q (w 0x4fa785c15f1e15 0x2a1c035c32b00d6 0x12344f38ecb0326 0x12ac2f78617091e) (w 0x17e07488b500be 0x3c2c02f8ed91d95 0x40c617852515c6 0x3a415e88b5020a))) (q (q (w 0xbbc3208957044e 0x17e059854505ea 0x25b475a8a850595 0xaf65418a93072e) (w 0x292c1cc8eb51509 0x53230bc2cb147e 0x1d4408a86b30a92 0x10344e9851d189e)) (q (w 0x1e542e3841f0822 0x12dc4dc84df06e6 0x17ac25a84af1496 0x328469d861704f6) (w 0x57c1138be5057a 0xbd445a805f0166 0x255c320854505de 0x2f7c2f38936857b))))))) (q (q (q (q (q (q (w 0x14ec5418397188a 0x89402e806a8bcf 0x185e64f8394844b 0x2a16320815f124a) (w 0x25c66e8cff09bd 0xb2c51f80051856 0x2a4e76c8ed6947f 0x12dc26f83730f2a)) (q (w 0x2b8e5ef85eb095e 0xf40f583c50965 0x2a145718a3e83d7 0x17c45a82bd0bce) (w 0x19044ab815f044e 0x151417a82ef0166 0xe5403b891c80bf 0x12dc2548d0113c2))) (q (q (w 0xbcc0cb8acb0d62 0x177c57d42bd81d2 0xaf46808aa1096e 0x28dc28e42bd81d2) (w 0x107c20684ad096e 0x36b40a743958f1e 0x17ac1ca806300ee 0x7a42b78acb04ca)) (q (w 0x324c18981350262 0x28345f28355069e 0x65c10182f30bba 0x28dc30b4131844e) (w 0x40c15e882d0262 0x57c07488b5020a 0x1774059864112ae 0x32ea059c05f05e6)))) (q (q (q (w 0x2a12098cd010bbe 0x7040f481311926 0x177405982c50592 0x17e02f82f3032e) (w 0x2ce08181050315 0xd540ba83271a49 0x34bc2b58ba68263 0x12a45a1413585ea)) (q (w 0x254215ec56b06f2 0x20941bcc1fb011a 0x4c441b800c872b 0x31ec50b88028a8b) (w 0xde445988ad1dba 0xaf41ca85451e32 0x2b144ee81351b1e 0x148c0d282f5044e))) (q (q (w 0x4d60748cdb005e 0x390c4028e031871 0x3c0445e89490f8a 0x129c60843799186) (w 0x279c30a818515f6 0xbc17a89c70262 0x13dc08b8a168a8b 0x179e4c987310e8a)) (q (w 0x179c1eb80931481 0xaf41cb85451e32 0x190c09a83791b1e 0x336c562802f0a46) (w 0x17c4ab815f044e 0x2e4a09ac2f513ba 0x33c15ec27f052e 0x35a209ac05f026a))))) (q (q (q (q (w 0x3b1a2a2c8471dd6 0x151230ac15f18ea 0x31d445146179526 0x5d419589e48d63) (w 0x247669c834f06aa 0xe5448e8b731d85 0x255c0af86b10206 0xdc537439581d2)) (q (w 0x230449987c51ad6 0x57c4618893116e 0x333c1958cf0806f 0x271c2df834f06aa) (w 0x40c1cb8bc5188a 0x3a44ab8227006e 0x14ec017805f0a46 0xf4420a491d8b5a))) (q (q (w 0xd3c2a3822113ea 0x247421e8d3b0b8a 0x4d402f8643072a 0x3b321cac02f034a) (w 0x57c0988efd106e 0x22a663a88a8923b 0x24744548f191d85 0x255c0af8d2f0206)) (q (w 0x22a6017813501d2 0x3af41cb87651789 0x380c5484765844e 0x13944cb491d9c86) (w 0x311442a84ad19be 0x1d9448e8397178a 0x14ec1ca88a90c86 0x89c1618ac5005e)))) (q (q (q (w 0x4d4074895702be 0x12b21cac05f0a46 0xeec09f89df09ce 0x274c2e382230af6) (w 0x1aa273c32b033e 0x13dc68f8193023e 0x151428e80db1a3a 0x3b3c27686150222)) (q (w 0x1ab435486a10e8e 0x31c40818105029e 0x255c0af86b11d56 0xb3402f813501d2) (w 0xda358c39505de 0xde291853b1862 0x36c276841f09cd 0x1d1c08885190a3a))) (q (q (w 0x36e35686a90d42 0x1f443e98a6d0fa9 0x36c273c14f00fa 0x274c110835302ea) (w 0x36e0af8545033e 0x36c2678ebb0fa5 0x1ac432180371d7a 0x4d4074895702be)) (q (w 0xafc17782cd00be 0x3b0a01bc5ad072a 0x185406dc5451db2 0x292230ac0e902be) (w 0x15ec523838d13be 0x34ec321891d1862 0x255c0af80370c2a 0x17c291813501d2)))))) (q (q (q (q (q (w 0xe5415f82ef059a 0x39644a784e6806f 0x3b6a273c0e902be 0x23846b38db31db2) (w 0x36c2678ec7121e 0x37dc20b40db82be 0x24c0348927083e 0x185c76c85e707ae)) (q (w 0x283c42840698a8a 0x133c487890911ea 0x36c61880691da6 0x139c48e8103020a) (w 0xb3417782bf006e 0x57c1138523072a 0x4d4074805f12ae 0x14742128ede806f))) (q (q (w 0x47c27540699dba 0x9fc71c8d2481b7 0x17c01b80cf0582 0xbd46b08d94806f) (w 0x22bc21387d0826b 0x2f2400382bc872b 0x35c15e44e7844e 0xde417a82c5096a)) (q (w 0x4d427385130a8e 0xbd44ee82c50592 0x1acc7888da8826b 0x57c6388e6b0ea2) (w 0xde614b8d24857b 0xdcc3ca44e7858a 0x2d5c2a384df1d4a 0x11840e684b5095e)))) (q (q (q (w 0x139c13f8b9d000e 0x255c09a8227057a 0xb24162826502be 0xaf602f8523006e) (w 0x7322bdc1fb1881 0x2e7400384611506 0x89c321837904fe 0xde616282650592)) (q (w 0x73425a85470b85 0xcd400380d70442 0xd3c14b827f173a 0x9941bc82bd16e6) (w 0xdc11382c50592 0xaf60af895700be 0x23044998a6d117d 0x30c465143799186))) (q (q (w 0x103427545e78a46 0x28e465085c70c86 0x137c243836f0bce 0x35c25a84af0772) (w 0xb2c003800b01a6 0x133c2a240d39736 0x21642e3440d9ad2 0x12bc2a384b70a8b)) (q (w 0x10344b98455096a 0x34c16686430a46 0x11fc53c45e785de 0x10340198a450966) (w 0x34c2f381cd1942 0xaf416682ef06f2 0x17c01b8135044e 0x87a15ec15f12ae))))) (q (q (q (q (w 0xdcc1b787950886 0x12bc013897709be 0x2c06b80a3096a 0x24c2013c2c504fe) (w 0x24cc45e88bb1ad6 0x29b447740a39182 0x109476e421f91e6 0x14621bcc5190a3a)) (q (w 0xa5c1a7406980d2 0x139e17784e68bcf 0x14641bc821f1db5 0x18560468c0286f3) (w 0x4d415e8e591da1 0x57c4ab805f006e 0x72427380268c2f 0xaf41138f070592))) (q (q (w 0x255c02f8037026a 0x133c76d44e782be 0x3b644928ee506f2 0x139c16682ef081a) (w 0x57c4ab8037026a 0xde630b82bd00be 0x1f1427b8e431009 0x24cc45e894914de)) (q (w 0x311478744e79186 0x14ec1bc8617872e 0x4d415e84e70a46 0x57c4ab805f006e) (w 0xb240988d3486f3 0x252447844e7858a 0x32ba350c8f90fa6 0x87c49389230862)))) (q (q (q (w 0x396427382cd0d42 0x57c4ab8037026a 0xde411382bd00be 0x391427b86e889cf) (w 0x1eac48a89230c52 0x391448c88088d43 0x1c2f3827e8d63 0x89c16282c9039a)) (q (w 0x3b6c350821e8bcf 0x3b6c50b46a18a32 0x133c4878c9d022e 0x3b6449286a11da6) (w 0x179c16682ef081a 0x4d415e837909ce 0x17c4ab815f006e 0x2e046fe8996806f))) (q (q (w 0x215449b8cdf15e6 0x14ec1cb8c45178a 0x214447841359aa2 0x23e447a88eb141e) (w 0x2e6c0e489b8857b 0x8dc025814c86f3 0x139e29d8616881b 0x197c34486d10819)) (q (w 0x30d2206c081129a 0x179e3fc8b9b0066 0x151230bc1991cf1 0x6640af8cf703d2) (w 0x1d9601b82f300be 0x1f443ea858f18c5 0x1f450048558f9e 0x24a4368876710aa)))))))))) (q (q (q (q (q (w 0xaf4596865f152e 0x66c0af85dd197a 0x69411386170eca 0xbcc02f819919ee) (w 0x1fe42574765806e 0x1f44ec80e9186a 0x7a46818b430fa6 0x6641138cf7037e)) (q (w 0x177425b82f30c2e 0xdc3b284cf05e6 0x248a01bc05f02be 0x392202fcc75145a) (w 0x228c2eec08d084a 0xafc6a84765917a 0x3a6c7648da290ab 0x238610f88f09153))) (q (q (w 0x24a43e78caf1231 0xbcc30b49258fa6 0x13dc6a48518926f 0x2d4a4a4c8f7101a) (w 0x25ce1cb8af30906 0xd3a4bbc3970965 0x246be49c79d5e 0xca467b89e1801a)) (q (w 0x14d449b8cf3069e 0x145c46749e58dba 0x247648e8ebc942f 0x2794166892f142d) (w 0x1b742aa863f0c7a 0x33c68c827e93cb 0xb0c0f485c6946f 0x37a51fc227158a)))) (q (q (q (w 0x1a4434e8039031a 0x4a405c84330e56 0x44c08883b108f6 0x21c51b8a3f059a) (w 0x31d454889d900fa 0x1a8c1f285ad01d2 0x1b7201cc41f129a 0x9fc00381cd03d2)) (q (w 0x37e16282c91a32 0x1b7450b8555125d 0xe406f82cd0c7e 0x89c4f28a6f124e) (w 0xe60af80370c7a 0x145c06fc63f193d 0x229201cc0370072 0x2292094c8cb084a))) (q (q (w 0x2c3a0c6c14f011a 0x3bc411943b1865a 0x19fc36886c5046e 0x185428e83cd0ea2) (w 0x3b40fd808d084a 0x22f43b288a301d6 0x10ce0af88271126 0x11ee3a881151285)) (q (w 0x5d4638851d00d6 0x2c6c25a406b9936 0x18f401b4691895e 0x57c31f8f028d3b) (w 0x2e4a395c0e9006e 0x2c2474347659b1a 0x3bfc072494388d2 0x3961948131054e))))) (q (q (q (w 0x134c07283b11725 0xb044a18af30c56 0x1d941cb81031862 0x185c291863f13ba) (w 0x39409a891c81cb 0x39629180e90c2e 0x39417a82f310a9 0x255c0af872b0a46)) (q (w 0x39634e8039006e 0x1aa43a381290a39 0x35c42344131831a 0x2e4a153c0d70bca) (w 0x151c31a83b18caa 0xb1431f82a7096a 0xaa4219862b8592 0x14ec34e803712ae))) (q (q (w 0x228a395c0e50072 0x197242ac8bd1d92 0x67419485a90902 0x179413f8ae508d2) (w 0xca467c45a981ae 0x9c41b45e5833a 0x122424385e50f2a 0x12bc348837306de)) (q (w 0xb240e482c50c2e 0x9c31f85a8804f 0x1a7411382c50e56 0x14ec01b843301ca) (w 0x9e15489570072 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,1188999232510689289),(18,13423141001),(19,4685746708077181467059162739761177),(27,9298028308491600781337),(28,8892199938869990645785),(32,37782621509036969099001885),(39,1425454),(47,41875590720418919977025272420071899158),(52,871585958838908417841310662688),(53,21924977922360123619107969268966207380333575659552),(58,544755279439118145865691332752),(81,76171477310785264599875670),(89,1022435325195247754),(91,106115490029747),(96,6368958896100940936211556945182760),(98,111838108835827811588161620),(100,8117414157133615882380),(105,5111781311528610881154186837541014),(109,8117553796212875042955),(111,16980574297),(114,69822587350199040253222937),(128,118477903405421912725274630),(133,14362787991),(134,1657386792527913033),(144,14631010459),(145,7822338331537795268742),(148,131956026753105),(150,12953493683),(151,18777373889420711876228171802628988962),(152,594277112914786596743905804310),(154,5030636817228700979763500968902807),(163,316950433231964209254878150678),(170,1288059731944095769),(181,4362469405),(189,80273610948643),(194,91819019944070),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,10552519508133482332182),(199,14905419600110310195234),(200,92918531571846),(201,95117554827398),(202,99515601338502),(209,194621209362531),(213,13208413748962376736809),(218,10846928735012546469894),(219,10847144907794660253702),(220,10847144912192706764806),(229,8523413684433464967302),(230,1035923583082487942),(231,1035927981128999046),(235,1441220604597764128),(245,7932933209995214921862),(257,11678351531),(258,11544125578),(261,16616688737389691836617105506075492358),(264,212523165492200682788326650029407069528578917757329434),(271,76171255940783751968784440),(274,71334740793945399885987979),(284,14362787926),(314,282280554095039643588122443794),(318,133053122248883),(319,133052988022930),(323,921139219441970303187357958226),(325,136351656190009),(329,126034796609696959604080660),(339,616567287619954868033512988851),(350,76171477310785264599548024),(360,123617129618052973334986786),(371,127007620407462),(372,2028399433919380983149711151349784),(383,136351858475181),(401,123617277192009961460531234),(402,14362869846),(409,5111711971772919535653629929406612),(435,14794739153262386675778),(438,9298280542513911234761),(444,8929264563804727033994),(448,16617114724944771795730637837180223498),(451,247614002861602096447494873094),(452,199018181902347),(453,12027736550504451858438),(458,1089984369185931345),(472,1139547611365646519),(478,136905372786896),(487,1486230763086635018),(499,1049465169229701263),(502,1026942225236975816),(508,1085492869354692816),(513,616564265785070719723181228206),(518,576486593377075211),(537,39881180819272643219921432998796714009),(539,1026937277300465809),(540,132505044328590),(552,1522263958689046546),(553,1522279351851835410),(570,4237315833064303522959802078134545244209348674),(571,100953275899617767240359950),(573,194074204438542),(574,4722641233236931600406),(605,122408203798455938494070850),(609,114363101438023),(616,2434136767347830231678982132613144),(619,136354006221005),(621,16644776150),(622,21270163250965454835942612282177503264),(627,74962256293718162583183510),(634,15052993575241854238749),(637,1139536064883155144),(638,1026942225773822109),(639,1117027414004408500),(643,1139536064882999453),(645,138553297944732),(646,1585329197147226129),(649,5111783787408652626005323712716967),(651,139104932995265),(657,1982691),(658,1884387),(659,136355079839911),(674,1085495062135767072),(676,119856431489039),(679,1139547610493149365),(690,13282160193960348811304),(691,13282196222757367775272),(692,891425031574052344718489354278),(700,1080992019110232232),(701,70371965788198),(702,1117024664621220008),(717,2535581007851665260734022372622370),(718,13429788193594314162220),(723,138554573168812),(724,42041866003515192701897774070022693014),(725,138554371711148),(750,38689795588188993021542422),(755,73148498539327906527953046),(769,13724918087124272185396),(770,74960116241692341310070841),(771,921139219441970303187357696050),(772,1139547611231748312),(777,1117027414004367540),(778,4169360520861243007008),(779,1089998115766198441),(789,5132066197011972187462708328063126),(805,8215316762599021846871058198102082),(813,66526628151328),(815,3539072),(826,14351864145614343323654),(827,8486466158039661658246),(828,14499438098204019736582),(829,14647012050793696149510),(830,14315123789751604543522),(831,14942159955973048975366),(832,15089733908562725388294),(833,15089887040847405711394),(834,3449143),(835,3023169),(836,3514655),(837,3547451),(838,3383424),(840,1117010919316668566),(841,2203913),(842,3350797),(844,3514641),(845,3547409),(846,8965986915164828852249),(847,2434178864865653283477311055216692),(848,479159448337185398635091688161871363768352),(849,3514649),(850,3416349),(851,10884029392041627942946),(852,3383583),(856,7626810005901326202649757012918300),(857,3547423),(858,14499591230488700059682),(859,12212194965348715659298),(860,14794739135668052885538),(861,14499591248083033849922),(862,3187043),(863,986407080079573139),(864,3186983),(867,3350823),(868,316932297315451575566866841614),(869,270243468587352078),(870,576486593645559822),(872,3547439),(874,2271877479334687806636249575604240),(875,11437526296992653131814),(876,3187015),(877,3383607),(878,139104396050625),(879,1292603467974180896),(882,3547447),(884,9298276032309361516649),(887,576523978249003034),(888,70372771119130),(889,2434166482744992868098160277864488),(890,14362787863),(892,14020088512500852293692),(893,80273610948675),(896,3088705),(897,927808048926761015),(899,3547457),(900,14647165200672710262850),(901,2028448957264014187361744988487686),(902,3318099),(903,14942313105852063088706),(904,810742502202146832),(905,1035908187906162790),(906,15052993570294320398402),(907,1089951383434608754),(909,2069018727022511956627962493747206),(910,3187019),(911,972895730300936330),(913,3383631),(914,3481935),(915,3514703),(918,3187027),(920,1080944184179867760),(922,38688873246482259215908886),(923,3449175),(924,3514711),(926,9187564041576107344045),(928,307039356319737415769300418588),(930,702641815480746012),(933,38690090862199911957856288),(934,563009332418183197),(935,1116972981198831736),(937,1441220604597829680),(939,1085466477988249768),(940,3449191),(941,3481959),(942,297137347494770285183347638311),(946,76473745533050438068535382),(947,3416427),(949,3481963),(954,576509136116858897),(957,1666395090623021111),(958,103915594293390),(961,3416435),(962,3449203),(967,76171477306276165937881288),(969,193519952724033),(970,1026919683100868776),(972,11806492703664302719005),(973,132505983910093),(975,576529479028670524),(976,34714767393885933500583382057903757640672481845282),(978,576496490458251296),(979,1040445877024571527),(980,3121280),(981,3440768),(982,3473536),(983,576509136654090262),(984,544986136809275417),(988,2454431560583041301546289728946210),(989,8855301942176215605295),(1005,80273610948632),(1011,576529477149130781),(1020,1035943925054292115),(1021,127008761258150),(1033,1040455772629557383),(1034,1044962121035997319),(1036,819735405792378934),(1038,864771402066083904),(1040,4722875425365424463904),(1042,927821796849270862),(1044,963869287847886934),(1046,119856566452358),(1048,576529479364116528),(1049,309521584070535900715876286496),(1053,8486488679886492393677),(1055,139104395854029),(1057,184170345349134),(1059,1135006073687965820),(1063,1089990971155439762),(1064,563013182924054570),(1065,9187523509179930837204),(1066,72543445311153196059246624),(1067,1121523315976560841),(1068,114907555758112),(1069,66499000698578623949652111),(1072,38690090848689112069111840),(1076,14351864157160289263626),(1108,594273485178295263392990691360),(1116,14315123807345938333762),(1136,76171477310785256679997496),(1149,12322934004626561294410),(1150,196819561537603),(1151,196819561537571),(1152,125359158403281),(1153,113813011112078),(1154,1360113478899417105),(1155,2629919),(1156,136354877718617),(1157,1035894442332856409),(1158,13208413754460270542886),(1159,136355548889177),(1160,932357836364963985),(1161,38688024556625685391785998),(1162,3449209),(1163,3383599),(1164,13872496542763753201752),(1165,10552519474048621871126),(1167,3088695),(1168,113643749955257344492838937),(1169,576527280542253112),(1170,62478827583202574600534130421159043088),(1171,70374650413088),(1172,1080990364070625361),(1173,576523981134807078),(1174,1035907085977903119),(1175,576527279736946744),(1176,544999334170386520),(1177,16644751449),(1178,100615380738099),(1179,1089998116370178217),(1180,972895730972352647),(1181,8523422700980246069390),(1182,8412692695292820635790),(1183,68727060889680),(1184,4722911480553876881456),(1186,111526358554691710335696904),(1187,11142297321521979711530),(1188,5111766430252064915813651792232480),(1189,96718788444595699400957984),(1190,3506304),(1191,2351232),(1192,1734183115005916004366),(1193,1080949679992610877),(1194,14630445079),(1195,7121267441558278758425),(1196,119857236942909),(1197,96722109052218386317508640),(1198,101167351095319),(1199,108205613165563492789141574),(1200,1585329197147168785),(1201,166029477404686),(1202,911162559004888571988586995760),(1203,124523824041323385426673696),(1204,7637848342013284106256),(1205,981898531575742550),(1206,8892371094903123992721),(1207,981899081869263046),(1208,1711436585998581813),(1209,74055635715979087561023695),(1210,118211527385238),(1211,1040450275608486038),(1212,4722911480553876947000),(1213,166578159304718),(1214,157233853964302),(1215,2629947),(1216,562985691307720746),(1217,136905372827879),(1218,1044962122311065775),(1219,11745460390),(1220,3514721),(1221,1040450275608019079),(1222,3416379),(1223,157783945461786),(1224,14631305345),(1225,1134987379708313724),(1226,2028448957264014187371642338213922),(1227,1040449725382910154),(1228,127005875364010),(1229,3481903),(1230,316932297315451575566598406158),(1231,1396217593001721878),(1232,83021718093838),(1233,2810167),(1234,1292563883072208918),(1235,2810143),(1236,3247018808625516978190),(1237,2066283061724913541134),(1238,4722830383871055749134),(1239,139101174341792),(1240,1040432131183337622),(1241,1117010367546597430),(1242,3416445),(1243,2434136759790973803798492227059736),(1244,824241204979908742),(1245,126451555524632),(1246,2892111),(1247,9298280537558256320614),(1248,130873009199294453656182826),(1249,2951834874649145196561),(1250,2072803),(1251,9335169500119842488440),(1252,1044962120432017583),(1253,1040432130981970062),(1254,138548934615101),(1255,614054529363309102598229131288),(1256,972895731307430035),(1257,9150670557827942875304),(1258,100617059377294),(1259,126454307012635),(1260,70370891841550),(1261,16644964481),(1262,16711983288),(1263,16175014089),(1264,1026919682631073959),(1265,3481969),(1267,131955691233424),(1268,1414199005625425946),(1269,96718788228417968880746513),(1270,981898531508961418),(1271,16174129257),(1272,1035947773276839975),(1273,119861331747017),(1274,138554371571884),(1275,38688024574644483155820570),(1276,626472924366146514227314466984),(1277,2028404385074964498368057458114566),(1278,2028404384168011861222355525255174),(1279,113643749955256794804297784),(1280,166029410222094),(1281,936862532081139847),(1282,13651153631026661179442),(1283,4685796227187843842207020426387478),(1284,136343804387383),(1285,9298028309044847280284),(1286,1135013221318860956),(1287,136351119769643),(1288,1085492868750647503),(1289,119854888067127),(1290,13208332681418425950255),(1292,1414193508939915290),(1293,96218811523207),(1294,1103514963975757970),(1295,106115490046121),(1296,1085481323139809415),(1297,1630366293939535914),(1298,70372771119151),(1299,132506722107501),(1300,56826809262114577292285471615735087170),(1301,8486479672687237652682),(1302,9298248997517256466510),(1303,1080959577744744497),(1304,1630371792168960047),(1305,14020102025498623443004),(1306,136352327213111),(1308,8486470663288824971398),(1309,936862535235461255),(1310,1657393389933035568),(1312,1040449725315760270),(1313,864776898751234109),(1315,1085485721589465289),(1317,968389382498336903),(1318,100616455241779),(1319,1116998273120690314),(1320,113811198886033),(1321,5111783787408652626005325860470984),(1322,1035933475129811008),(1323,8080610766820489085070),(1324,1035926881885814886),(1325,75264635363109006095352008),(1326,12953493664),(1327,9298280542513307254996),(1328,7261870236196289693586831184281622),(1329,16913006721),(1330,544759813907237043329574289551),(1331,9187577545776375972001),(1332,819750799357165583),(1333,1288077324331466777),(1334,563016481593032760),(1335,70374918914080),(1336,1139547609419407541),(1337,1630371792168960074),(1338,16174940265),(1339,113647919311233919278915609),(1341,4722762843619466625046),(1342,4722762843619466625038),(1343,123615875086320927223398406),(1344,157232310493206),(1345,1040449725517127830),(1347,114363102093451),(1348,3210093795282921119769),(1349,72846340947973834312122568),(1350,1657386792527921231),(1351,12987084355169583439904),(1352,70370891874326),(1354,121504625524768),(1355,3408000),(1356,576529477686001693),(1357,1121523865061171369),(1358,1288077325875019790),(1359,576529479565672540),(1361,9298262528113656627335),(1362,8855432564711244300430),(1363,9187577559523492823249),(1364,11806479192864816627729),(1365,76171514204269013099806900),(1366,576509136654090295),(1367,70372099964954),(1368,576491542320398358),(1369,1089937637928304672),(1370,50583440990233),(1371,114363102478471),(1372,932356186828890247),(1373,8486475169637500305608),(1374,8892262992566329548956),(1375,109413756493959),(1376,1121523865061089449),(1377,111225898279994890541080623),(1378,8486331036855090659496),(1379,1288077325875019802),(1380,13208413754460270772294),(1382,950360688727310483),(1383,1121523315976634537),(1384,1040455771153162409),(1385,1121523315976364201),(1386,8560329705974331457736),(1387,1040455772629491847),(1388,70372771053594),(1389,1121530463808970968),(1390,1121523865060548665),(1391,1080992019110232231),(1392,101709188136992),(1394,74962330022141614280065170),(1395,132506990518417),(1396,7302553858654636807934968194465862),(1397,1121523863249158325),(1398,1396163716999209010),(1399,70374918848544),(1400,12953518141),(1401,1040450275608510671),(1402,1612380482799722594),(1403,1288072926284955665),(1404,11745214507),(1405,1121530462130938039),(1406,14020102025498287898653),(1407,1012721393541574235948188811274),(1408,9187573055923462799573),(1409,106114483224733),(1410,37783101295536166142345248),(1411,576496490189815840),(1412,119861331779735),(1413,123616539322239865447612450),(1414,12507189738243388162054),(1416,157239759601690),(1417,2028448957264014187371642271105058),(1418,16616688715104353167133541411229655046),(1419,12952510521),(1420,9187564041576107335884),(1422,12953321533),(1423,8117553797862142460053),(1424,576496490458316832),(1425,69521278372141998269890760),(1426,83021718093850),(1427,118761685827607),(1428,116009685147786),(1429,96218677207186),(1430,66526359715872),(1431,2271889873848535090615370251567138),(1432,846849518089030855946956030024),(1433,12953321529),(1434,124526480584161725298573400),(1435,1657393389933232207),(1436,576508583206920206),(1437,136903694131257),(1438,940909693458729988909940834361),(1439,100066766545042),(1440,68723839205408),(1441,1121523865061171383),(1442,118211594076231),(1443,1932114615060856912),(1444,7627077366491404415415201427030088),(1445,1630366294275317834),(1446,16644776141),(1447,2515296122368525333366585419956258),(1448,1121502422705283232),(1449,8929206035155875692742),(1450,1085494518957547718),(1451,1085494518957662409),(1452,972895730904776839),(1453,139101174235293),(1454,1121523315976626377),(1455,132506990485703),(1456,16175169737),(1457,106115489833105),(1458,1504253408134668358),(1459,8296332496021207130562548075782162),(1460,103375628089503363965288518),(1461,4722780858017976107030),(1462,100061531529270),(1463,130305953980587),(1464,118761685434439),(1465,106115221397649),(1466,199018182058061),(1467,2434149150677748454006948261855266),(1468,12618036865563303231567),(1469,940873120095347681622732800057),(1470,34714232180086052712446159812967899255549509206050),(1471,13577380167729594302541),(1472,8929264583050610270409),(1473,132505110683753),(1474,11806492736650255728672),(1475,132506654998729),(1476,172627352502319),(1477,616566985867709920896671514656),(1478,576522880885055520),(1479,1666395641519685651),(1480,1135007172125237302),(1481,136902151209143),(1482,152227352245898735853438927594917670198367073673498505373524025416),(1483,66499000730108219589451930),(1484,8560329705972183711912),(1485,1089971726278901906),(1487,1540294300318351379),(1488,1085492868750647441),(1489,1121521666105204940),(1490,8412683685340961161351),(1492,623997044361412295409798979800),(1493,11806479223652350337056),(1494,576524531696156754),(1495,136905372786769),(1496,1072082975572320985731284738062),(1497,111229698818183583326920775),(1498,1711436585461579836),(1499,1121529912375042229),(1500,1121523865061097589),(1501,8892262994766426644641),(1502,132506655072457),(1503,1121514518809747640),(1504,14564376781),(1505,100065692762251),(1506,1044962122311327951),(1507,9335174029561080512725),(1508,9187564044322335940742),(1509,8523364151436311453843),(1510,123616834470152191827386402),(1511,13429788193594314154028),(1512,13356379571894910009359),(1513,819750800968704143),(1514,869295894763380881),(1515,297140974714950986839901093940),(1516,127006881923177),(1517,1094493471136735379),(1518,133604354646154),(1520,130305081319584),(1521,113812742193227),(1523,1139516820946329760),(1524,1842008533760172038),(1525,29922832695026112912244742),(1526,114859759342597481028821024),(1527,117269494144196338226946082),(1528,11806492703664101392409),(1529,122105197422654854925770786),(1530,7121294492848293650486),(1531,12214255649),(1532,96218408689799),(1533,1089970077414260850),(1534,1859803),(1535,932356186829086859),(1536,15053101672080754704428),(1538,1049465169229701254),(1539,544755278406032920444406988938),(1540,8523422699330979070151),(1541,1117027414004359348),(1542,7933036814230610911367),(1543,968388282986668167),(1544,68916852369334729495330955),(1545,133056410730662),(1546,1396179110161997846),(1547,1117025214578606253),(1548,73148055835488931839885447),(1549,98416425255046),(1550,14020102025498824507437),(1551,69521315270132641979064454),(1552,120410348683342),(1553,66499000698578074529382538),(1554,1040432681274695830),(1555,788210208669253766),(1556,11806492703663765823505),(1557,968391031765778567),(1558,1040455773166289031),(1560,1040455773166624934),(1561,69823804979453883109982342),(1562,73148498413213370851410054),(1563,2089335797133173826439968242941962),(1565,15369437304),(1566,16980033590),(1567,1878064824006098994),(1568,576487143736950822),(1569,1396179110161997862),(1570,125908511481958),(1571,8412692696942356586638),(1572,1585329197416046624),(1573,199025229127778),(1574,128107534688406),(1576,73148498413213370851410063),(1577,118207567044679),(1578,127008760782983),(1579,113643749973274493660758072),(1580,68723839221802),(1581,1121528813870399654),(1582,16174096465),(1583,1414199006162493482),(1584,119852606349335),(1586,100615380688935),(1587,1049465171377447046),(1588,14020102025498824941628),(1589,1035947225669755014),(1590,1666395641519857714),(1591,1121528814205796553),(1592,113259361722383),(1593,12322888959833724805134),(1594,576504186167099414),(1595,76171181775508936722153504),(1596,12886081569),(1597,113260167282715),(1598,131951865233435),(1599,12987084357369210339357),(1600,1504264403250921486),(1601,65889556564314830814937128),(1602,927847080649941007),(1603,73148498440240468388593832),(1604,103915594236042),(1605,1062963873483456566),(1606,1026919682832433320),(1607,864790096045736000),(1608,138554371612844),(1609,138554640236716),(1610,8523413693231168536710),(1611,12416573609),(1612,1139547061341700269),(1613,131955220938833),(1614,136349911556124),(1615,16644784217),(1616,9150634525731381903510),(1618,7933045822529712865423),(1619,73450730012249808406995078),(1620,968374537145409671),(1621,138553096110173),(1622,5111736709112615321188628100038700),(1623,9298248963432396005392),(1624,1035927977571672118),(1625,136902151053472),(1626,127007485976711),(1627,127008761045127),(1628,11745288327),(1629,9187577558973266985127),(1630,5111783787408652626005323712725159),(1631,959381633421082768),(1632,1441187618913452057),(1633,111225898316026438285582384),(1634,11745443855),(1635,1896078671618916402),(1636,1085482423054246044),(1637,9187564041576107057297),(1638,932346290217803942),(1640,131957033476281),(1641,199018853187631),(1642,1121523315976298665),(1643,16913465473),(1644,9335151509361906786461),(1645,1121502422369714342),(1646,118761685573767),(1647,1117024664621293736),(1648,9150242661980829327447),(1649,16643727447),(1650,106115154387104),(1651,133055068405939),(1652,1103500120501665942),(1653,1103483076057931942),(1654,8597218685024632193230),(1655,133048558100567),(1657,139101174431917),(1658,11745411211),(1659,1089972277175812262),(1661,74962293173675168007315629),(1662,128104850071694),(1664,138555177181353),(1666,16711983318),(1667,1080977172481056822),(1668,927841582420713487),(1669,131957301805227),(1670,1582191371073917348503010435743750),(1671,138548935098401),(1672,8929048386624566739079),(1673,1612351895497400358),(1674,128106460790951),(1675,139101174431925),(1676,139101174423733),(1677,76472970675218251997610152),(1678,1135020365459718225),(1679,927827294809628700),(1680,15906234534),(1681,15906463915),(1683,35738154827808),(1684,76171477306280015704719528),(1685,16980115520),(1686,11745214503),(1688,7121276478999942758446),(1689,1139511873076887718),(1691,13651108582381641228307),(1692,1974501),(1693,132506722099345),(1694,8523413690482456576143),(1695,69521204589668203077222534),(1696,1094501715057696903),(1697,74962293209725405503021223),(1698,101167351849095),(1699,114909770907791),(1701,75264635363083714307678375),(1702,569518312424582741825109966982),(1703,75264635363083714307678358),(1704,9150666051479267508390),(1705,126458535051366),(1706,16644989048),(1707,936862535235526801),(1708,2028374673607142817089751238328326),(1709,1121530463808970936),(1710,6789226069126523469958),(1711,828762948898177171),(1712,9187523484988258820246),(1713,9150675058121249792105),(1714,564555066033151200969620537478),(1716,1116991675178483832),(1718,100065961238662),(1719,128104380047494),(1721,8929273571555952459945),(1722,117661100073106),(1723,76171477310752275358351477),(1724,124806650757288),(1725,74962256293718160435437736),(1727,8412526040113757872262),(1728,1135041812513841332),(1729,9298249016208954138736),(1730,9150404784419448447030),(1731,136902151209129),(1732,13872496542763753201720),(1733,123615100178949695544115210),(1734,9335016377732847435862),(1735,968375087236792467),(1736,114363102224523),(1737,563016481593065532),(1739,76171514217785310546690228),(1740,9298280542513306992820),(1741,1121521114201645228),(1742,16913219699),(1743,98967590600728),(1744,1026919682631098536),(1745,927840490828922958),(1746,8486430115490425069607),(1747,14631010331),(1748,1288149350664634382),(1749,75264524642109965081100456),(1751,65892212823391755988893710),(1752,126458467868771),(1754,28455182449),(1755,1504245711217672239),(1756,1396163716999208998),(1757,3367548648892260790728930442054176270729756678),(1758,157233853997081),(1759,1135043461982658745),(1760,96718788444595699669393440),(1761,14905496164052754554914),(1762,1121523315305357481),(1763,1010270902270517682980094640178),(1764,1288059732145324039),(1765,16711983320),(1766,4722911454162376327200),(1767,1288055334098911249),(1768,15975425339125202829350),(1769,14942425704639981224002),(1770,1441218405574606873),(1771,19940793260981850140194676532354359330),(1772,15053106169082238533698),(1773,828762948831068275),(1774,222109000056931),(1775,411078048925814595148352666896638757109794),(1776,10847144907794660253719),(1777,74962256293718159898493070),(1778,9150548901257060188216),(1779,193528609767489),(1780,114363102445583),(1781,1040445877024596103),(1782,2069053383298060412922936460328966),(1783,109411956112216439707295793),(1784,233653469462570),(1785,113811198918795),(1786,69521167673662056447795350),(1787,7674741843357728882828),(1788,113811735830663),(1789,1427417853996022223111711282926382099625951264),(1791,986402681496150155),(1792,1751936541212762118),(1794,9298280541963551563947),(1795,68727060840490),(1796,4362567736),(1797,487304456093550977346198510397108112375842),(1798,9187573055923462774873),(1799,508942496047685664),(1800,576511335140163601),(1801,1292624905967648790),(1802,7896075762190894997590),(1803,11744403471),(1804,70375321452586),(1805,11745411087),(1806,11745443879),(1807,576523981134839850),(1808,96218408665131),(1809,14351922710002759065615),(1810,12416163905),(1811,563012080190742560),(1812,132505043869801),(1813,767614100285683728870908674075),(1814,247607957051759260403119644678),(1815,316950432678566390093127737378),(1816,76473745672688417816322255),(1817,14942159963120948363279),(1818,20771215905378286088261154794421739554),(1819,127005942538415),(1820,103916131229862),(1821,96722588789187335254712352),(1822,2028404388097315963414624241598479),(1823,8929052894624254124201),(1824,747802228713698135723328405518),(1825,963876433666646102),(1827,9150404801458388541468),(1829,127558851551271),(1830,66497856833793073716871316),(1831,75264229273503114548084790),(1832,188022327369750),(1833,11141234734),(1834,3288653839),(1835,96718788228417968478093329),(1837,66497856824778177679360139),(1838,960671696029278924051612762146),(1839,1121528813870096557),(1840,62266764043574415167062038),(1841,9187527987483609186358),(1842,100948589850123809736286222),(1843,105559089668160),(1844,119860592517137),(1846,136905372598441),(1847,1121528812259319953),(1848,1134975280180830263),(1849,1288072927291637782),(1850,10551929466763308433433),(1851,828762946549137542),(1853,70372771094554),(1854,1693423836756484184),(1855,1121528813870317752),(1856,119861130215447),(1857,1089956880120168541),(1858,14631002247),(1860,309515236398254127623461625862),(1861,4464621008333423632416),(1862,138851822372180542020913183647253517320198),(1863,114852675792881972318511157),(1864,13872496536164938293303),(1865,13208332681419566997542),(1866,122406174399872410482499590),(1867,9150512902143969075257),(1868,576508586361430048),(1869,1080962878159519856),(1870,594245071879327059109264850984),(1871,138554640236733),(1872,156546505898354161178027518096747805097990),(1873,105563585773601),(1874,1085495066498629805),(1875,13208386727914703872047),(1876,157232310493198),(1878,10470162465),(1880,11585690321745607589935),(1881,16913399937),(1883,19193372694),(1884,1572897),(1887,576522880616235025),(1888,1277985),(1889,7600761190282103619606),(1890,6789212565475876470904),(1891,136353266999374),(1892,576522880616620064),(1893,119858848432296),(1897,138555109113945),(1898,9150512881256603811872),(1900,106114483200145),(1901,1135043456009175133),(1903,1135039057962598493),(1904,138552827412569),(1905,1121502421430018193),(1906,106394622792125096169013280),(1907,1179681),(1908,126450683027543),(1910,131951865233441),(1911,1089975026022015142),(1913,62871780148516369492869145),(1914,62566633927904530836750361),(1915,7637528555652408147993),(1916,10552465437450163191830),(1917,981890834323800221),(1921,8043708228032501383190),(1922,9150548901256523014176),(1924,616567892894588970784754426024),(1926,106115221528733),(1929,1135028616763703505),(1933,199026838945839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387278,get4 s2387278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17962528cd10a95 0x1dc395c94f1b51 0x1ac41bced9015e 0xcb432e822306a6) (w 0xdcc2428481001a 0xde457284690886 0x169454a865c80d7 0x67c035845906ea)) (q (w 0x2e046058ecb065a 0x7ac31f82ef0bca 0x148c17a8d510392 0x11ec09f406b85e6) (w 0x326c0ba8c710a3a 0x19741118353106e 0xdbc24584870886 0x12d434883b909fe))) (q (q (w 0x3b2c196806b095e 0x18fc6a881c903d6 0xbcc17a82ef0a46 0x57c1548433004e) (w 0x14ec34e803912ae 0x1d92013c0e5006e 0xd3a035c6170c56 0x185c03584e71b1a)) (q (w 0x16d4497406b8a46 0x22f4460857b124e 0xbcc6a884e7034a 0x9c03582cd05ea) (w 0x148c4ab815f01ca 0x9e01c80370d3a 0x271c25b83b10c6d 0x37a035c4cf0c2e)))) (q (q (q (w 0xdc013806b05ea 0xa6c13f40278d3a 0xb141538df480d7 0x39631f813101d2) (w 0x3a416285a91be9 0x396072863f1e06 0x24bc04685571155 0x3b644678da91196)) (q (w 0x253449386891936 0xbd417988a90c7e 0x215407282cd05de 0x2b14003827e81cb) (w 0x184467b81e9039a 0x11da098cb430c6e 0x10944a680e90e4e 0x24cc763808d18ea))) (q (q (w 0x4c20f5c4b7121e 0x39425b81eb05ea 0xdc4ab815f044e 0x396013869d0072) (w 0x20140d884f1070d 0x16bc721853f0a7a 0x10c42148cd30f8a 0x148421687670eb2)) (q (w 0x2a5c3d5892714de 0x22dc45f88bb117a 0x3c24308827e83d7 0xec465d42a7958a) (w 0x40c153819919ee 0x3b404389d8854f 0x14ac23787150d02 0x17542eb818306ba))))) (q (q (q (q (w 0x1e0c465842d119a 0x2a5c4938a6f081a 0xf7413f80b50c7e 0x32ec5d185f10c22) (w 0xb141648265034a 0x277409881eb054e 0xa9e1fe822702be 0x11e41b9cbe90e29)) (q (w 0x155c49888ff11fa 0x232c4648e7d085a 0x2a444ec8087119e 0x1eac3ac868d0f22) (w 0xde64938a6f07ca 0xc4c19780771b5d 0x2c1ed834f0832 0x292c3488c3506de))) (q (q (w 0x3a416282650b52 0x249c20f863f06f2 0xa9c1fe822703d6 0x21c5f441eb82be) (w 0x12bc0748a9113b2 0x1c543c582870892 0x334c2c583e30e1e 0x2a5c29087670f06)) (q (w 0x227c42088df141e 0xa1e499890911ea 0x132426684cf0262 0x19140af81eb096e) (w 0x25e44644131844e 0xb3431f88cf1196 0xa1a0f5c13105ea 0x12dc26484cd099e)))) (q (q (q (w 0x39409882f503d6 0x57c113869d004e 0xe401b864512ae 0xde32087e8804f) (w 0xe60b1807d1c81 0x396355898d13d1 0x4c64ee8cbd19ed 0x3ada0f5c0330399)) (q (w 0x3b043eb804112ba 0xa1e3f187d90fd6 0x1f5c143811701c9 0xe45b987b281cb) (w 0x253432f86890da2 0x9c3fb81fb01ca 0x23bc6c18c6c8073 0x23a42f98c6881cb))) (q (q (w 0xda143c8e711da 0x6940694037804e 0x7ec36880e9046e 0x1f432f8de513b2) (w 0x3b641a987b302a6 0xbbc6cf832b059a 0xdc3f985f305e6 0xbd401387f50fee)) (q (w 0x166c32540d38072 0x163c4b842a7831e 0x1e743128563054e 0x1a3426384cb0f22) (w 0x17cc06987f114da 0x1fac16680370fe6 0xbd43fa87e30fb2 0xbcc1778d9f040e)))))) (q (q (q (q (q (w 0xde01380390fee 0x1f5c08b83211cf5 0xde01387f7006e 0xdc013863f0fd1) (w 0xde5408806804f 0xe6346874700d1 0x282a034c97b0465 0x13dc68f40d3832e)) (q (w 0xa9e53789271a3a 0xde63f884c11179 0x20121d8cbb51195 0x24c21dcc7d70982) (w 0x25e4398440d8be6 0x35ba219c7130e9e 0x89c3dd447783de 0x13c60be8dc288f7))) (q (q (w 0x35822bdcdcb10a5 0x19c44a545a585e2 0x16be3318b7e8b53 0x274a2f2c6691985) (w 0x14b45bb462b9a72 0x1a462978b4e8c97 0x10234ec66b0e95 0x6044fd404182b2)) (q (w 0x1cf60cf873c8e97 0x32f23b2c19f1995 0x2774289478b93ba 0x1eee0ad8bb08a27) (w 0x2a3a41bc67116f9 0x19c456148538cd6 0x228e3368dcc90ab 0xfe2418c6631061)))) (q (q (q (w 0xdac65f43f99a72 0x23c407288e6916f 0x2476218892481cb 0x3682492c5e51195) (w 0x16842e24943843a 0x3a641bf8a289297 0x1f143e087cd0f86 0x1ce4537892707ca)) (q (w 0xbbc5f347c3929a 0x6641798d7292af 0x339c6fa497b9942 0x3c454049d3858a) (w 0x20a4262892293cb 0x27ee6cf8d771ad2 0x13aa219cce10865 0x29b43744a0b88fe))) (q (q (w 0xbcc4fd4a17925e 0xcac6b449fb859a 0xc9c6b44a29864e 0x39444494a379db2) (w 0x340078432947f 0x13a219c8290012 0xbcc01381991c7e 0x87c3c8891c948b)) (q (w 0xb340a9868d124e 0x1d1c350421f9266 0x54c10f81730d1a 0x247210fc933059a) (w 0x249c3c88edb02e6 0x87c478868d14de 0x35ec0a9834f1266 0x9c0278a450a46))))) (q (q (q (q (w 0x24bc50b8d62843f 0x24764f287f68d43 0x22f43f88c7d14d5 0x25242f9891c942f) (w 0x28c63b86b11262 0x253434487911266 0x54c346879d050e 0x367c77b88a88147)) (q (w 0xc9c19589330d63 0xc4c0a980a31c2a 0x23e476d879e8147 0x23e4478858f1452) (w 0x3bba051c3130146 0x13c05188a9838a 0x87c1a58a45004e 0x24bc2aa85448147))) (q (q (w 0x230459c87f4843f 0x87411f8077043e 0xbbc3158d39191a 0x54c027834f059a) (w 0x9c0518933143e 0x154c2088c948a8b 0x8742918c550b8a 0x8ec1208d39191a)) (q (w 0x13c1a781c505de 0x28c0138a1f0a8a 0x2476694862a8a8b 0x2526506862b0442) (w 0x283605185450696 0xc9c1958e3f1919 0x13c4548d39141a 0x28c2a2834b004e)))) (q (q (q (w 0xd2e63385c68147 0x1a8447c8edb1465 0xc4c34688e10f3a 0xb3410c89991266) (w 0x29741a98355066a 0xd5419589fa8a8b 0x13c2a28a5d06a6 0x23822a2c0a3004e)) (q (w 0x29743ab46a18d42 0x13a3abcce5009e 0x1d5c0cf835319f6 0x28e01380a30a8a) (w 0x2a6449481731011 0x5cc3e94545924e 0x22a6537850d1db6 0x22ec3f789e51011))) (q (q (w 0x1fd44f2880e91c3 0x3bd401c49299182 0xe654c87d7124e 0x54c01c8a991009) (w 0x1f1477987b28073 0x249c28687c3083e 0xe40b9868d0e8e 0x24c447e84dd0bfa)) (q (w 0x1eac3ac81530aae 0x24cc34687911cfa 0x1f0e32088ca8073 0x15160a9854511d9) (w 0x1f0c2a280391151 0x1d1c0a985cb1266 0x230a01cc0a30d1a 0x26841654545897e))))))) (q (q (q (q (q (q (w 0x38dc1798d7b0bd2 0xe40e2824100ee 0x28c013804f02a6 0x10cc103818e8073) (w 0x226446a8a6f1ba6 0x17fc2b18561106a 0xbcc6f2862912f2 0x39f41aa82cd05de)) (q (w 0x3554499868d0f22 0x23b22b0c0390146 0x228447188f909ba 0x24cc05185cb0ac2) (w 0x10ca2b0c0a30f86 0xbcc4bc88d51606 0x24cc1aa82cd05de 0xd4c6728a368867))) (q (q (w 0x10cc3fa89610fa6 0x24cc34687471d82 0x3a6a219c5610072 0x1f3c6728ed914ba) (w 0x10cc3f8816f1dda 0x3222219c0390ac2 0x10cc0e2835319ea 0xe6013804f0072)) (q (w 0x1caa219c949069d 0x8fc5f0807702a6 0xbcc646862b043a 0x158669c843305de) (w 0x24742ffc1e9130d 0x54c10f47c59926 0xd3c16688cf1266 0x1f142b08b030656)))) (q (q (q (w 0xe4013804f0c82 0x3504165421f8146 0x15860e282411972 0x1e5e3cb86b3029d) (w 0x3a43cb8629119d 0x61c13d82cb1266 0x8641a981530ac2 0x81403b8555059a)) (q (w 0x33d412085c31c6e 0x13c0e28d210476 0xe4013821f0c82 0xcac3e240398146) (w 0x28e027834f0866 0x13a10fcaf50585 0x8c1c34797804e 0x2c9a454cac90a7e))) (q (q (w 0x2d142a048d586ee 0x9fc0d282c101ae 0xe1a160c29719ee 0xf9420083a70bfa) (w 0x163c5da893f0c9a 0x15044ec852b003a 0xb0c07481a50a7e 0x124c2ab82c1058a)) (q (w 0x1eac3ac868d0f3a 0x69470545fd8626 0x9ac5d682c308de 0x16542cb852104ca) (w 0x360c0728d930c9a 0x17f447788391136 0x1e743c18759050e 0xc4c3468a970f56))))) (q (q (q (q (w 0x1d64160821e850f 0x23b437485210f56 0x265210fc8f711e6 0x69429f855b0ab2) (w 0x17e45ba81f71dde 0x193432885870bf6 0x14843ce875b0ed6 0x23ac3468db50b1e)) (q (w 0x210444f88df11e2 0xc4c10f828711ea 0xe41aa834f02a6 0xa1e26787f2843f) (w 0x1e4431286a10be6 0x1a842ab8ed30d1a 0x2424487821f059a 0xb0610f82cd0d42))) (q (q (w 0x2dd423c85fb1329 0x17f61908afd0c9a 0x63c39685fb0189 0x2bbc5ba8dd31172) (w 0x54c28684310992 0xcac76c83530fa6 0x156c2ac85fd101e 0x163c46f889f1082)) (q (w 0x1e743a382070a42 0x1e0c6da876b0d1a 0x387429f432b952e 0x1dac2c381f10656) (w 0x36d42c785210eb6 0x23ac3fa82bd1ad2 0xb0447a88f911e2 0x124c10f82ef05e6)))) (q (q (q (w 0x32ac5da421f8072 0x10c43e342bd8626 0x155c49f82bd02e6 0xaf61aa834f0c82) (w 0x54c4718ed309b9 0x1d6447e85cb06aa 0x1e7415e85570f56 0x232215ec21f0d1a)) (q (w 0x87c15e82c18c82 0x1eca15ec21f0f86 0xcae0b984cf0862 0xcac6558afd1939) (w 0x2ed2195c93f0b1e 0xcac1a983130a1e 0x25e449f879d0c82 0xaf4166821f0d1a))) (q (q (w 0x3b4c4bc432b8aae 0xb0415e82cd0656 0x355410f87c3043e 0x115c55d421f843e) (w 0xb060cc8e3e857b 0x4d2195c59b0f41 0x2f1461884e703d2 0x7a62918d7a826b)) (q (w 0x137610f89370f2e 0x38da273c1170619 0x7a60f4859b85e6 0x17a41658cf50165) (w 0x7142cd8d7b09ba 0x87e10f80390f2e 0x204226eccdd0595 0xbcc06945e99d52)))))) (q (q (q (q (q (w 0x2ac2e340d38332 0xafc11f817512f6 0x1f142198d21043a 0xe43cb80d30c56) (w 0x115465240d3843e 0x171c4ba8375088a 0x348411f82bf12f6 0x305c786821d0b46)) (q (w 0x10ce69c86430f8a 0x10ca222c2f30581 0x1e5c01c80d302e6 0x2f843ab40d3843e) (w 0x89c222862b01a6 0x17ba069c21f0f2e 0x25d41ba845719d2 0xafc15d8ca10b8e))) (q (q (w 0xbcc60b85a31a42 0x34c05185250f8a 0x1e5c69c82270072 0x315405040a3843e) (w 0x2f2a069c5231862 0x61c050843388c6 0xd4c05580d30ac2 0x32344a182190b8a)) (q (w 0x33d42cd8e3705de 0x28c0e2823b0482 0xe410f87971a72 0x232449288ce8073) (w 0x1be03783fa8147 0x345c069c6b11051 0x33cc16081531266 0x35a210fc7970072)))) (q (q (q (w 0x23822cdc829097e 0x17f650b892912f2 0x26244bc850d0f99 0x3a72358c933129a) (w 0x27fc2fb89270856 0x23bc3e7855d0abe 0x379449786b111ce 0x157e49987ab122a)) (q (w 0x157c478850d0fa5 0x34c10385fd02e6 0x262434481531266 0xb3417782f3129a) (w 0x87e01c863d043e 0x11146cf815f01a5 0x1e5c10f89af12ae 0x166c01c863d0072))) (q (q (w 0x339401c89af12ae 0x17d445440d3843e 0x2fec2ab89190a42 0x22644ca421f94b2) (w 0x358c2fb85f5106a 0x24bc49189790ac6 0x87c1038cf3059a 0x249c1f28425085a)) (q (w 0x1d6448a8e7d14de 0x18fc467421f8f56 0x157c68c821e8abf 0x1e5c2498153088a) (w 0x1ee2069c03901a6 0x24bc49189ff0bee 0x87e1038cf3059a 0xf9410f8d191d35))))) (q (q (q (q (w 0x1a3453789270f22 0x226c47888e711de 0x1e5c22280d31072 0xe431e81530072) (w 0x155c3468b3481a7 0x339452c8d691d36 0xe40698957135e 0x3a45b8853c81a7)) (q (w 0x32743f98a810a42 0x31942a1421f896e 0x12cc22483770bb2 0x37c01c4563895e) (w 0x111464640d381a6 0x326469c8d190c7a 0x34e01c80d30f2e 0x34c3cb863d03d1))) (q (q (w 0x104405040df8072 0x26bc4a5802d0156 0x32342a98cf50482 0x14d43cb81c51a32) (w 0x18f436e89370a46 0xe601c80d301be 0x249a069c1630a19 0x6ec67a40df9266)) (q (w 0x111613d8d8e83d3 0x315a2cdc0f10fe1 0x243c3c887f30aae 0x1a3426789091da6) (w 0x40c35f45fd8d42 0x2bc03381768d43 0x103444540b18162 0x5de4438889111e)))) (q (q (q (w 0x1fdc3f7840d0fe5 0x5de0bb82e50fe2 0x23cc3f8831b1ba9 0x5dc2fe440d9112) (w 0x1fac2c787a082ef 0x3b4c48788fd11fe 0x187c26784c71212 0x1ddc3ce87590c42)) (q (w 0x1a343d585fd02ee 0xb944bc41778072 0x190446488810fd2 0xe434686fd081a) (w 0x2eac5e6417782ee 0x20dc38a85111682 0x278c37e879d0b5e 0x1f846da831b0d1a))) (q (q (w 0x242c3f587d90fc6 0x131c2658ed3121e 0x5de01c8177099e 0x374c1918bf30f49) (w 0x2e12206ca6f1bb2 0x35c5cd45118c3e 0x133c3f045af8596 0x1ac617287f28bfb)) (q (w 0x30d235fc2e50fd1 0x12bc19247578b96 0x1f6a3d0c4b7097e 0x18fc46547c3819a) (w 0x1e9410a85e49053 0x11e438a8bcd0d06 0x25e449882e305be 0x1ddc2ab88fd11fe)))))))) (q (q (q (q (q (q (q (w 0x1e4473e87ab0eb2 0x10a421688c90d1a 0x18fc64f8b2d14de 0x8560bb80391a56) (w 0x39dc0c881950601 0x17960b28ea28323 0x3ae241bc1651039 0x20a410a88a98072)) (q (w 0x6474a417782ee 0x389c47c4215831e 0x2234478885f0abe 0x233a2afc1770072) (w 0x12ac275482982ee 0x148425b84ed0ac6 0x107c47a892715de 0x19dc20c841d0c82))) (q (q (w 0x1e0c2af809b07ae 0x23ac3d58759152e 0x3b6a2b1c82902ee 0x3a3c1a2485f8c7e) (w 0x2d0418d858f179a 0xdfc5b287410e2a 0x1c9c3ce86fd1d32 0x1d1c6248473129a)) (q (w 0x1d02470cec90d1a 0x16ec2de83e90ab2 0x133474448fd9682 0x276454887f50112) (w 0x237c44f884101d2 0xa5c14c813e91ff 0x23fc32082c513a6 0x223418d8345059a)))) (q (q (q (w 0x22c434686fd0072 0x18fc47c429989da 0x97c3e980670532 0x49c470832511fa) (w 0x3b24624847310be 0x20a42b188b1084a 0x210434687470eee 0xe444688df113e)) (q (w 0xa660bb88f111d6 0x694495864111e9 0x26420d824106ee 0x37c20f84310fa6) (w 0x5dc47888eb0abe 0x3c1445840df9052 0x37e0bb88f101be 0x3640dd829f0601))) (q (q (w 0x9ec23184450596 0x16cc5a545638206 0x23e42758b410792 0x29bc493863f09da) (w 0x233c23084af096e 0x158c47a8103111a 0x23c454b87670072 0x157c14c874f01be)) (q (w 0x24d206fc17711d6 0x2a4470486f101d2 0xe4446880f0632 0x5dc414811f0533) (w 0x36fa2afc0df022a 0xa622b1c5ef0c7a 0x157c3a78829023a 0x59406f811502ee))))) (q (q (q (q (w 0x37e01c8177111a 0x34fa0bbca770fd1 0xa66234836b08fe 0x157e0c081830bb1) (w 0x1032414c091047d 0x2eac31182e30aba 0x1eac48a85f314da 0x5da42fc68d0dfa)) (q (w 0x1eac48a8b2d083e 0x28e2470c0df193e 0xb8c72b42998532 0x20fe41f837491fb) (w 0x32b434182e30c51 0x10d441f48ff8bee 0x84c3dc483f86de 0x2d045d586230c9a))) (q (q (w 0x1bf427785f30636 0xf94346879d0f22 0x38d2485c92714de 0x2d045d58d930996) (w 0x1a3437e831b10be 0xe447088808997 0x22fc42f88c291c3 0x127c51f88bb104e)) (q (w 0x227441e8dfa904f 0x103242fc5f3145a 0x1932206c89d107a 0x161a45dc6231706) (w 0x7ec20f8555144e 0x17f449386230a42 0x17cc54b87910ece 0x221c445888f0d1a)))) (q (q (q (w 0xb9402f490f809e 0x1f8c3ec84ca80bf 0x1fdc3f784cb8fe6 0x1e4473e80e900be) (w 0x7ec511405f8d1a 0x17a48cc8ed11ee 0x3a441384ab082a 0x13ac22487f9186a)) (q (w 0x39f44a68739009e 0x29bc276868d0f22 0x103202fc927083e 0x1e3c17185f3074a) (w 0x171c2aa892f0c46 0x17c1e489191756 0x243c4938e7d083e 0x1a343c886fd01be))) (q (q (w 0x13c4708a970ece 0x1fac265405f8072 0x17c26789091da6 0x37c01c804f121e) (w 0x107c53a862280bf 0x17cc34689270f22 0x103644585fd111e 0x3484293841510bd)) (q (w 0x17142e388bb040e 0xc6c1a282e30f8a 0x249c20f879d0dfa 0x132e34687911cfa) (w 0x37642c481f70d05 0x17cc1d2889d107a 0x188c3c782e30c8e 0xf242e38555125e)))))) (q (q (q (q (q (w 0x107c5d58e7d0996 0x249c37e87910ece 0x132e3468a9714de 0x19dc20c84551421) (w 0x1e3e06b8acc8c8f 0x37c02f84cb0819 0x118419244cb8072 0x26c1bb8993093a)) (q (w 0x11244728647082a 0x1f1410388fe8c8f 0x191c45984230e2a 0x13ac2248bad08f2) (w 0x1484450884511c6 0x1ce4346879111da 0xf9420f84ed129a 0x188c47f8c008c8f))) (q (q (w 0x16142c58555041a 0xf9432383c90b8e 0x14843c88767083e 0x1a3454b8a6f124e) (w 0x23b442288a111ee 0x10342d684cb11c6 0xe406f88e100be 0x19342c6862a841b)) (q (w 0x1bf40f485110636 0x1a840c8868d0f3a 0x83425f8325096e 0x37c470805f081a) (w 0x17e1068ed30072 0x23820c8c7f91869 0x2eb202fc05f0c7e 0x1fcc10f85210c36)))) (q (q (q (w 0x1d644a686891212 0x17a106c4cf0f56 0x105202fc8e10c82 0x13dc3ff421f9422) (w 0x273473d440d911e 0x2a1a265ca6f081a 0x20a449382a7083e 0x17408f84cb009e)) (q (w 0x5ec48542a7822a 0x264c40e86fb0e26 0x17cc45d45118e2e 0x8fc13a80770bd2) (w 0xa0c0ed81f10412 0x1bc43d28ad9068a 0x103420f8e7d139a 0x1bf43c8879d0d12))) (q (q (w 0x1a344a68a6f124e 0x2d408e84cb009e 0x45415482a70a22 0x1e84224820c84eb) (w 0x12fc1928115164a 0xb1a106c11f0072 0x6144c9881d1c4a 0x1a8410687c30312)) (q (w 0x12dc25f84cf064a 0x37c01c864304ea 0x2cac61a420d80be 0x49408a8b2500ba) (w 0x39a43e3427580be 0x107c0bb8880854f 0x1e8434689270f22 0x17c13a80cd01aa))))) (q (q (q (q (w 0x1d202fc03901be 0x18fc02f407582f2 0x17411f405f841a 0x363a0bbc05701ab) (w 0x1904470420d8ac6 0x3a8202fc8a900be 0x17c4674275889e 0x144621e8dfe8997)) (q (w 0x19045cd80290481 0x34422b1c1c3000e 0x1c60c4643800e 0x154466882c68c8f) (w 0x17022f6cc310bda 0x17123e1c5350a6e 0x40c60f47f98b56 0xeee1dd83a0904f))) (q (q (w 0x185a42fc70703ad 0x27a43fe461795a2 0x2c0668c229153 0x238625781071177) (w 0x1fc2472c2db0fd9 0xf6a0b6c7cf02da 0x1f0c58c48ff800a 0x243e6808daa9217)) (q (w 0x17ba48ccaa70cb9 0x1072492c481091a 0x23641ba492987b6 0x32e06580e6926b) (w 0x171249bca3510c5 0xa425949499a42 0x4144164961805a 0x26e42f584dc92eb)))) (q (q (q (w 0x13765ed8975095e 0x17ae330866311e1 0x25d64ec807f0f8d 0x25ee43780ef0fd9) (w 0x1ec24bac9751149 0x22dc78947b18636 0x2666267892e932b 0x268649b888d0fc2)) (q (w 0x1f1a3fccb030ff1 0x1e6c28449d39c22 0x1e6e1de8ced0902 0x3b524f2c63d0b8e) (w 0x13b40a989e519ae 0x22924f2c63d132a 0x31e453184ed13a6 0x142c4f287f90c7a))) (q (q (w 0x38224cac63d132a 0x1e6c4d0831b0516 0x18f42e3855514c6 0x1e6c20f8aee8f37) (w 0x1e6e31e8a6309da 0x1e6c4d0c1651101 0x274e24087648f37 0x233c44087b10fd1)) (q (w 0x33b44e9800c8f63 0x1ec41de8577176e 0x1f0c2e384ed09ba 0x1ec226ec9950f36) (w 0x12042468abb15b6 0x13741f984410a12 0x12064ca863d09da 0x1e541f989250245))))))) (q (q (q (q (q (q (w 0x246bc800d16c2 0x324c0f687f9001e 0x5cc69c8a5d0b56 0x48e31e8ed916e6) (w 0x2654091848111a1 0x232a091c63d0a16 0xc9c5a84481971a 0x1994276848089bb)) (q (w 0x57c3f24481914a 0x1e5658e8bb48a17 0x57c3f8479b8f3a 0x12040af87e88f63) (w 0x48e31e812311a2 0x1fb2240c157100d 0x12dc54a47f982ba 0x220418d83b0924b))) (q (q (w 0x10945a387a2932b 0xfe23d1c8cb132a 0x48c243850907e6 0x1e8c46843f38c7a) (w 0x13b453183f3114a 0x142609184b70c7a 0x12dc2768eb314dd 0x26d43ca450b8a16)) (q (w 0x1ec421285150e92 0x12dc276892502a6 0xfcc759850b11a2 0x48e091863d0a12) (w 0x2dea1f9c2db140d 0x2a5c5378e09136a 0x142e0d786cc8a13 0x1b3621386df15ed)))) (q (q (q (w 0x296a36fc5771581 0xb5466047499b96 0x1e8e16a80c08f2b 0x14cc0cd85351731) (w 0x24964d2814a8f63 0xd0a4cac2df0cf9 0x19ac45849a584a6 0x27963358d6893a7)) (q (w 0x22224f4c66b119d 0x6bc3de495392a6 0x71c5fc49fb8f9a 0x283633288b2940f) (w 0x71e1ce81c70aa5 0x21ca1cec0ef0f65 0x1d2250bc8e7035e 0xcbc5b1448d891a))) (q (q (w 0x288e58482c4943f 0xb2c6548103030d 0xb3413289f6944f 0x27de0e28c250596) (w 0x356c2b585a11b2d 0x145c47b4a299306 0x28b6337866511de 0x2a6a519c23f009d)) (q (w 0x15dc17d8aab0aee 0x17ba51bc5170332 0x2afc20d4a239446 0x29160fd8946947f) (w 0x73a524c15b0f7d 0x2841204a5b8056 0x323253cc1cf19ea 0x8fa542c2fb05f2))))) (q (q (q (q (w 0x53a1f3c23b07ce 0xf444cb4a8780fe 0x235646a8408951f 0x2b6c73f82a11b01) (w 0x132426687149527 0x2a6e15082fc952b 0x41c38c80130715 0x2a8671b804e8717)) (q (w 0x2a9e6e08345059a 0x2aae1788ceb0c6d 0x45c61489070299 0x9de13b8d8e920f) (w 0x22fa4e8c10313a1 0xfa42dd4ac199de 0x10a43a387770a36 0x2b2e0828b589587))) (q (q (w 0x1022566c28711e9 0x168c0374ad1811a 0x8846a385c480df 0x1c5a2d1c77d1e1a) (w 0xfac2214ae38206 0x2b96254863a8887 0x15e2571c10515c5 0x88c09f4af5989a)) (q (w 0x2c3e07586809613 0x42258dc9890a39 0x1c2a58ec0050016 0x8c2385c46f0186) (w 0x7541054b2583aa 0x8cc05d804b003e 0x1b440a7814d046a 0x2a0a105c2890d66)))) (q (q (q (w 0x183c56d4b2788c2 0x2cd60f0864a9657 0xd1a59ccb251bbd 0x82e38383490416) (w 0x3ac08880b90295 0xb3c18a83428173 0x7cc0fc867f031e 0x8d411981a7035a)) (q (w 0x2fea0fcc7070da2 0x1054457434383da 0x2d160af87f29687 0x2b620a8c94f02a1) (w 0xf1401e4b4783e2 0x2d2e0fd8aae878b 0x109428e89bd0811 0x2d3e4cb84d8937b))) (q (q (w 0x23d2482c2551209 0x1272516c66b145a 0x56c3f04b519cce 0x2dde0e2855296b3) (w 0x2dee00680091ac9 0x2646531863f1321 0x2c8a531cd910409 0xef42e3859f0aea)) (q (w 0x1bd42514b238b8a 0x269e4d3849e96fb 0x2e8c63588ff1455 0x3cc43148ff92de) (w 0xa2c49b4b7f8fc2 0x309431889848517 0x39d249bc8e710e6 0x194c3194b8182ba)))))) (q (q (q (q (q (w 0x2b6c67686329707 0x210e4218406971b 0x2b3a5ccc5a118dd 0x18262bb86090a46) (w 0x168466c860f0ec9 0x368c2d089828c1f 0x2b3e56d86110c12 0x14e45678a110779)) (q (w 0x1702567cadb1656 0x130c2c24b839706 0x2a5c3ac87670a7a 0x18f45fd85210f56) (w 0x26442c685a114b2 0x17145c185770aaa 0x148413888708987 0x21d25cec5d30bae))) (q (q (w 0x150429e81af0a42 0x1dc4ec492d925a 0x3b9c03a872a974f 0x2ec64c880770126) (w 0x3b9c03a892d0e55 0x1eac3ac8bb10162 0x13c1bb8459032a 0x2524591896f0922)) (q (w 0x15544c8863f0cae 0xdd414e829f033a 0x73c3e185750b3e 0x184431b82f10aee) (w 0x17145c184c308ee 0x18f431f8b231272 0x26445774075959e 0x1d421e841f18f2)))) (q (q (q (w 0x116629c8e30832b 0xb341898e091101 0x116448c86370c7e 0x1d603a819509da) (w 0x2f2401980051251 0x11de2608926832b 0x12462ea87850f55 0x130e03a863f1149)) (q (w 0x1cae56a83b70a95 0x1f9248cc37d0a79 0x3a5c43e492981e2 0x2c1c4f18964925b) (w 0x57453549398f5a 0x2b3e39c84a292cb 0x2a5a3d4c7a90c99 0x33d40504b23987e))) (q (q (w 0x162a5c1c9d50376 0x1e925d8c17f0306 0x1c943d64bcb9322 0x2f8621e85c497bf) (w 0x19425f2c2510f49 0x1bf42d44be78426 0x2bae14e8aea9803 0x2a6e3198a9b0c75)) (q (w 0x198e2c786630f51 0x1ea611f8a5b0475 0x106420d83d11811 0x10c428d4a5b886e) (w 0x3026212851c9807 0x15a2597c1df165d 0xbfc67942ab8556 0x532605c51705ff))))) (q (q (q (q (w 0x256c4404c19929e 0xf7c1e7495b9322 0x640fb89fc87bf 0x2a440a6830f008e) (w 0x2a5c4c6894d0d12 0x12e425e8714861f 0x29de3c88a76983f 0x1f9a4dec66f1379)) (q (w 0x97c3d247e78cca 0x5a418c8bca9847 0xdfc3d74169866e 0x30a612f8b409797) (w 0x54107828f13f9 0xd2405c811103ba 0x1e7a00ac14f0226 0x17cc54f40b98636))) (q (q (w 0x95c12d89948223 0x22e2089c347068a 0x26420eec42b085e 0xb2c439428f86aa) (w 0x27f60ab87988f3f 0x1fc200ac0150689 0x4143984a9f82ba 0x264454b4c2f8206)) (q (w 0x12062408880986b 0x9c4557495b92b6 0x8c612982309873 0x180a1dfc3bf088d) (w 0xc6c05c864d08f2 0x2152301c68d0f3a 0x38b40a646878d0e 0x3e416782d3062e)))) (q (q (q (w 0x276458387a50d66 0x215619b89910cbe 0x21a418683150cf9 0x380472e4c3f8292) (w 0x1d2c61f8a911562 0xcdc4c8865f0d16 0xb4c04180890e97 0xd1c1a48855062e)) (q (w 0xcdc4c8868d0dfa 0xacc1818344987f 0xcdc4c881d303b6 0x313e4be87f2989b) (w 0x244a343c6871b81 0x26aa489c2d501de 0xfe262bc2d502ba 0x148424843f99202))) (q (q (w 0x318e63688cc8923 0x223a633c9911299 0x110a634c8f304a6 0x148c61843c18782) (w 0x31be25483a28887 0x35a4698866b004d 0x3aa263bc2f305de 0x1bc2644c077129e)) (q (w 0x326e07482c504ca 0x274e4e985171419 0x16f42db858f18d1 0xbf46ad4c699322) (w 0x65c0ce87650c16 0xbc43068d5a85fb 0x18345118bb6993b 0x90213cc2f104f2))))))))) (q (q (q (q (q (q (q (q (w 0x1362306cc9518aa 0x356c73f848913be 0x288e71989d88913 0x94c24488d7031e) (w 0xb340c08493009e 0x3c41a0828303b6 0x27647118a90976f 0xddc42c841a9943)) (q (w 0x219c04c84c10942 0x21cc12f87bd1942 0x38dc436867d0912 0xb340c08493176e) (w 0xd04728828303b6 0x13a42cc0f105aa 0x237c71b818f1446 0xb340c0885910ee))) (q (q (w 0x3c4728828303b6 0xa0e1a082d505ca 0x38dc43b848910e5 0xa0c12c8245009e) (w 0xb3424982e505aa 0x130407984a08507 0x21662548c6a8683 0x3b1467985df0a25)) (q (w 0x353c61281bb0536 0xbd430c82c9058a 0x6ec4c345138072 0x2e9c3be45df991a) (w 0x190429282790bbe 0x54c71b80e913ba 0xe417a834f06aa 0x195415281309447)))) (q (q (q (w 0xd3c5118eef1a96 0x144c01c82f51c6e 0x10741f5841a8a27 0x288e17a835487d7) (w 0x32ea289c5130f2d 0xcb45c946558caa 0x70432a834e8f2f 0xbcc0cc8d3305e6)) (q (w 0x144c4ed85131d66 0x19564ed85128383 0x3acc68c87971d35 0x19bc32a81c10a26) (w 0x38e45c941c18a26 0xa3c5dd834e8a27 0xbd466d85131d8a 0x9c66b81c10c32))) (q (q (w 0xa946ad8ac4851f 0x144e17a8b93052e 0x2b140178e5f1afd 0x10d40ca4655858a) (w 0x321c2e28d450c82 0x3a9472f82211792 0x18645c986551d8a 0x65628982f513ba)) (q (w 0x654289ccd70071 0x6560e0804f051e 0x7360e681eb1475 0xc34403832111a1) (w 0x369c6d486ab131a 0x654680851283d7 0x141432e41958382 0x27a147c4df09fe))))) (q (q (q (q (w 0x1f44d444df98aa 0x19ac3e987f51182 0xf6c26f841d06ee 0x123c4b982251266) (w 0xcbc027865d0c26 0x10d414785070a46 0x168464c894b16c2 0xe431e834f18ee)) (q (w 0x145c0b98153065e 0x346436e85350c7e 0x26bc63b8350844b 0x89628b832f044a) (w 0x33944d7895713c9 0x19ac4e3428f8a2e 0x1b72197c5170072 0x18f419781991ae6))) (q (q (w 0x7040ca851718ee 0xcbc664894a865f 0x145c01c8225051e 0x9a0cac1c1032a) (w 0x704027819513a6 0x65664d8a90804f 0x31ec2aa8f0d1925 0x6943ac81950a7e)) (q (w 0x22bc77787ab0a42 0x54c28b88a50c82 0x22ac5c983131446 0x274c01c82f51c6e) (w 0x902112c1c1004e 0x252c0e285231a7a 0x323466b863d1932 0xbbc17a82f30072)))) (q (q (q (w 0x33cc68d428f9a72 0x33246ab817485df 0xb142ba8afb18de 0x2bac15283270386) (w 0xd541a78e39025a 0xbce289828f1c6e 0xbcc6468f0d1579 0xd541a78d3905de)) (q (w 0x65c2ef428f851e 0x89469c828f0332 0x1272013c1c1004e 0x40c25a42258892) (w 0x221c248888a851f 0xf4420e42ef9322 0x1462179c09d0732 0x2e8c03a432f897e))) (q (q (w 0x14dc4a1435187fa 0x137e51689908923 0x31fa32ac5170985 0x1c41347978cca) (w 0x23063338b84904f 0x300a4a1c6711b81 0x19bc60449578cde 0x17e335805e9353)) (q (w 0x244a4e3c66f1585 0x19b447e491382ba 0xfe669c83f88cdb 0x1b3245dc0d11175) (w 0x35c25746cd82c6 0x241e0ab890691fb 0x1a1a4e9c52d165d 0x199c0a346878ce6)))))) (q (q (q (q (q (w 0x276e3328a98828f 0x17724a0c6691281 0x19c455345dd8cde 0x1c2e1ad870a8ce3) (w 0x294a13ac35b04e9 0x19cc43049e59b96 0x17b62f68a8290c3 0xd1a284c6730a11)) (q (w 0x2162339c3371322 0x186402f48598062 0x19a6334897880bf 0x23f24bcc19d1451) (w 0x198408840cf819e 0x2e633380b88223 0x3b22330c2f113f1 0x264473046678cde))) (q (q (w 0x17b61cb85ec91fb 0x324a4fcc08d009d 0xbf46484a238ad6 0x303a17ec983077a) (w 0x17842564a29886e 0x28b618f8c1c8bc3 0x144c4f4c63f13d1 0x3a40a740398072)) (q (w 0x28ee25786b30a27 0xb0a529c77d06a5 0x186461d8ec513c2 0x1d3254cc03905ea) (w 0x1f9c1dc474d8b1e 0x288a1dcc9271dc2 0x25744a84a239cbe 0x9c04681fb0d96)))) (q (q (q (w 0xd540a98b930626 0x1b2e0d2803905ea 0x2e2437b86891ce5 0x2e4c1aa831302a6) (w 0x3a466d8265004e 0xe417a86cb0592 0xd542d1834e8d97 0xe417a86cb009e)) (q (w 0x1e5c3a245a38382 0x1e5c40247459326 0x1d1c3a28d8f1186 0x54c28b814f0d52) (w 0x351403b81c106aa 0xe417a82c501d2 0x13641b789f48e8b 0x2ac2e287450926))) (q (q (w 0x2bec25b81750122 0x4b457582a50aea 0xd541a78517066a 0xe417a86cb009e) (w 0x2a623a2c5a30382 0x1d145b983271706 0xd3c01383fd1a8a 0xe417a86cb009e)) (q (w 0x10fc05740278b46 0x81458e80551746 0xb1457d83c502ea 0x36840968327054a) (w 0x90411f89d50386 0x186461d85a3004e 0x1b2c0278355069e 0x9e01c82f50382))))) (q (q (q (q (w 0xe63c18c631191 0x1474096c4c10fd1 0x7066de87e482eb 0x21aa152c0ef0fc9) (w 0x50217ac7e901de 0x14e092812100a6 0x282090c3330275 0x2a42092c0070016)) (q (w 0x58c708414181de 0x57c07789d88667 0x222416b88f0887f 0xb5c46045a390e6) (w 0x1d1607787e08d97 0x4ea3cbc08d1159 0x1ee44e9405380a6 0x201612887c68277))) (q (q (w 0x128a0b7c16f124d 0x2a2a461c2b91346 0x8e24aec4871202 0x21f2192c325004e) (w 0x12324d1c889084a 0x3f4540448d890e 0x2a2e51787a493ab 0x146428e84231bb1)) (q (w 0x37645f382609533 0x19f2553c423084a 0x76c3288bed0426 0x84255ec347068a) (w 0xc5c4e04211875a 0x17ba0f9c24503e6 0x2f6c13d84450c5e 0x118c2198525041a)))) (q (q (q (w 0x2ea2106cbdb04f6 0x21f21d6c56b12ba 0x29da222c8030632 0xf741b34a77898a) (w 0x1fa416a88809587 0x1f3c0b0820a95d7 0x235c44d899108f6 0x1fa257dc8891072)) (q (w 0x22d444088cf1242 0x250c2d148b59322 0x202a490c991068a 0x18fc403415782ae) (w 0x1ff401387fe9287 0x1462597c2db05ca 0xd1c1a2851b0422 0x1aa435286fd0e8e))) (q (q (w 0x13d2108c3190d56 0xd1e28d8793097a 0x249a352c007194d 0x2cbc3eb42a7854e) (w 0x2cbe2e5836c8d57 0x2e0e0f081d50a7d 0x2e164c183f50779 0xecc1da89450b79)) (q (w 0x9ec06689b0876b 0x251625f8926819b 0x22225c9c28b14d9 0x350c120416d82da) (w 0x5be213816e9753 0x26443f08eb908ed 0x106c23bc41f004e 0x2ede013881d012e))))))) (q (q (q (q (q (q (w 0x2edc01980311735 0x2ede013887f103a 0x2f725ddc0271d71 0x2edc23b8ab706de) (w 0x2ede013881d10fe 0x2edc1ba83d11101 0x11dc55b841b0722 0x207404b887f110a)) (q (w 0x399c4934391804e 0x107c013899118f2 0x2ede6fc804e88ef 0x26440748b5913b1) (w 0x38b25e4c02716b3 0x223c5128b4b063a 0x2e6c165863d04ca 0x258c1268bc9048e))) (q (q (w 0x206c43d888300fa 0x26443d6899b0026 0x11dc0e642cb804e 0x89c16581c9037e) (w 0x20745db80270f7e 0x9c43f8391004e 0xb2e03e820a837f 0xb2a1c8c08114fd)) (q (w 0xe454b42cb84a2 0x11de03e87ce8073 0x29fe1668a2f160d 0x2592165c2cb0cbd) (w 0x20e45f88bef1c02 0x2f263f8889b11ae 0x2c1c344870704a6 0x9c4c88c670cbe)))) (q (q (q (w 0x29aa5edc04f0026 0x2f9e33e8bdd9c02 0x1c5454883910415 0x271c3f587d90fc6) (w 0x12e425e83790982 0x28fa1c8c68d0cbe 0x9c4c88927083e 0x1f8c5f48c1e947f)) (q (w 0xe444e387eb0fb2 0xe4634683790982 0xce41c88d45147d 0x6fc00980271322) (w 0x13c1928005000e 0x2fc45f343919bf2 0x383c5e487a4947f 0x2f6c1c8865f0e0e))) (q (q (w 0x1400381bf0026 0x13c6338689064a 0xe4601389911bf2 0x6fc1c882cd17b5) (w 0x37e41928005000e 0x235c41c8a3e8723 0x205251fc7f11136 0x2f745f74bc98ad6)) (q (w 0x238c42287f71142 0x19725edc8c1062a 0x1d42d0862f07f2 0x28fc682800917b6) (w 0x16a4189824b048a 0xbc417b8b21160e 0x1c0df8013059a 0x319c3448325000a))))) (q (q (q (q (w 0x197c3838df9009e 0x261fe80271322 0x204a317c43d156d 0x17b43234a3f97fa) (w 0x72400280b31316 0x25c20e40b39026 0xdbc1ed896f088e 0x15c41cd800509b2)) (q (w 0x2f2451f80b3102a 0x1dfc4c48174888f 0x15544c882530b7a 0x1400381bf102a) (w 0x3ae46fc804f064a 0x2f2451f80b3004e 0x5d65e48a3f1196 0x72416185e30c6d))) (q (q (w 0x1e9a223c4471026 0x258a0bac175083e 0x1bf448b817500ee 0x94c22382cd0b52) (w 0x13c0028007037e 0x28fc0598bbb1bf2 0x2f2451f88cb1792 0x2cc29188128167)) (q (w 0xb240148a028167 0x2cc2e38577039a 0x265dd80091bf2 0xb1c09c826503d5) (w 0x9e43188e8501ce 0x213c29285c10c7a 0xf441f783f11776 0xfb403b802b02f2)))) (q (q (q (w 0x303c55b8ba309aa 0x4145258c2b174a 0x1c3e180091596 0x2e8a004c0b3004e) (w 0x2421a8acb1a72 0x1ecc18d8be48167 0x130c19284c11dc2 0x9c4c883fd096e)) (q (w 0x13c5dd8927087a 0x107c05981bf1bf2 0x264400380050012 0x152411a4009804e) (w 0x197c16486d1034a 0x28bc013899108be 0x89c1c881051496 0x10c43e540b38012))) (q (q (w 0x191c1e88375126a 0x30ac20f8ab70166 0xe4456584d5020a 0x9c4c889270012) (w 0x241c88acb096e 0x89c013899114fe 0x295c49a40b38012 0x2c1c4938253083e)) (q (w 0x30ac32384b709aa 0x264456581050732 0x2cc04b8009004e 0xe420bac0090722) (w 0x107c58d41cd8012 0xf6c2d48c0d0e0a 0x28a4002837111b2 0x292c61584b708be)))))) (q (q (q (q (q (w 0x5d40e68acb020a 0x240138991059a 0x4145d241758166 0x27720e6c391012e) (w 0x2405981cd02ea 0x1efa059cdf9009e 0x30ac25b8a291d7e 0x6fc4448acb020a)) (q (w 0x1c00280b3110a 0x2eec00480271322 0x1efc28688888013 0x146028cf48167) (w 0x1ea410c82051926 0x17920bac34f1a02 0x16cc05c41cd804e 0x2cb20f5cb4115de))) (q (q (w 0x3542163c2531272 0x15f20f6c54d03da 0xcaa0f7c3c703de 0xcae16f82e30c42) (w 0x258c4a38e331bb9 0x142c0d1437183f6 0x19f40c786bd1c66 0x28c41b88249049e)) (q (w 0x17845ab424983f6 0x2b6c2e38375076e 0x34e45c28ba31602 0x35e462d424f8ad6) (w 0xbc5d2437193c2 0xbe6188c3317a6 0xaf21c8c3eb06e9 0x207215ec36b09a6)))) (q (q (q (w 0xede4c987311c4e 0xe461cb8c450721 0x180a1e3caf308ae 0x2f342e783ed8f1a) (w 0x163c62f858718b2 0x197c3458db50ed6 0xfb2223c31b0cc6 0x50c15a43ed979a)) (q (w 0xb3c13388c10de2 0xc6c32f86e50e0e 0x2f3421687148287 0x130e0a180b907ca) (w 0x111c2e7869f0b71 0x278c62f858718b2 0x197c3458db50ed6 0xf9418d866308f2))) (q (q (w 0x2c4a26cc58f0172 0xb4c1f284d9075e 0x278c3a988310b72 0x11e432f87071b6a) (w 0x163c05c831b0cc6 0x22c409a832489b3 0x160c2e68405093a 0x10162e587390e4e)) (q (w 0x19fc20480190941 0x29cc06183cf08a2 0x156447584050bb2 0x210438a83ab0766) (w 0x1ce439388df113e 0x1e0c6da876b129a 0x11e42d685eb152e 0x163c05c831b0cc6))))) (q (q (q (q (w 0x1016399872103fe 0xd8c5ba85210c95 0x36d43b585b5080a 0x163c1f68bcd0172) (w 0x9640c785ad0bd6 0xd8e46f825d1082 0x148c1b184c3127d 0xfb42e582711432)) (q (w 0x227c42084d9088e 0x17ac32f868b11be 0xc6c33184790b5a 0x17ac0a1858f0172) (w 0x1ec70041438b5a 0x161a1b1c14f0296 0xf3a202c17f0306 0x1c842798dd910a6))) (q (q (w 0x130e3658874888f 0x1a3a26ccbf11c59 0x392c15b45498cf2 0xd0607982db0682) (w 0x21d22bec63f11ed 0x23426f8027087e 0x197a21fc85d0fe6 0x1f40a786b309be)) (q (w 0x9c43a885d01de 0x317c1244583968a 0x263408c863f11ee 0x2a5c548899b0ed6) (w 0x23bc07784df0f5a 0x21d446d889d107a 0x16a60fd8b45004e 0x1eb44ec876b17a1)))) (q (q (q (w 0x2dcc19383428b83 0x3b642d483531a76 0x21d46de880d02e6 0x1f4426f894f004e) (w 0x22bc466885d0b06 0x4ea1a1c7f3087e 0x83c23c83af0842 0x248c49789270522)) (q (w 0x20f45908ab3160e 0xb940b88991113a 0x22bc3f984cf1116 0x10fe19c80c08277) (w 0x236c21f88c10af9 0x75c2be44cf9116 0x197c383888b02e2 0x23022bec3431322))) (q (q (w 0x18fc47b831b0f46 0x7ec2be82450496 0x1c1c445817111b6 0xd0c4c8865f0d16) (w 0x2f821a1c7f310ba 0xd0c466457d8b1a 0x18dc067806a8687 0x1bca035ce7f158a)) (q (w 0x33e0f083b30c42 0x3bc54883050569 0x16220f0c65f0dca 0x10641e4858395f2) (w 0xd0c2d4c7d10132 0x178e16d82b68bc3 0xb3416b8e3710e9 0xc6c26f83431642)))))))) (q (q (q (q (q (q (w 0x2d1c11f45eb91ee 0x203408b83210686 0x54c64488f709be 0x1c5a2f6c80d09be) (w 0x2b62301c11d023e 0x1fca310c88b0636 0x137c01388750282 0x23320a0c4df0c42)) (q (w 0x1a3e47b86218c7e 0x65c2ff41418282 0x199c2128e648bff 0xef42b5872a8d3f) (w 0x107403089ec8d7b 0x1d4e5878a948de7 0xc8c331828d1641 0x39343d44323979a))) (q (q (w 0x2a8c5fd83130c06 0xbec24788bf0cc6 0x297c67785f10542 0x159c29d86330c76) (w 0x13b425b83430c32 0x15543f3880d119a 0x222c0138dd30ec2 0x249c1d98dd90646)) (q (w 0x24fc0ef889d15de 0x23dc3468777147a 0x236c5a284df0c42 0x2d144938acd107a) (w 0x2d14460456789be 0x1e8e2b58e048eff 0x15041d4801d1d11 0x20f410e85c30aaa)))) (q (q (q (w 0x9040d288db113a 0x1dc11f81f10282 0x10fa3d3cb450686 0x23045a08a2d03b6) (w 0x9c1d4888b17ae 0xa040e785410552 0x324c5fd8a1b0aaa 0x6943d188e90f4e)) (q (w 0x1dc11f824103e2 0x1bf43ac88db113a 0x2a5c4c6868d0f3a 0x11cc2798d010c32) (w 0x23bc1a187ab124e 0x2bbc31088f70ace 0x10fa3d3c4df168a 0x17c432681db0426))) (q (q (w 0x18dc18d88c11682 0xaa401382f11116 0x8140028cf5039e 0x2d141a188db17f6) (w 0x2634346879d0dfa 0x2b0221fc1f1152e 0x6942a083770e3e 0x12dc26f87ab0eb2)) (q (w 0x2d1424c8ba68e3f 0x2b8c5088a788f87 0x12cc256845512c2 0x23741bb87c3117e) (w 0x2ae0558343096e 0x22bc508840f163d 0x1c7c12080ab0812 0x170c09e813f0aaa))))) (q (q (q (q (w 0x864100821b0b8a 0x50408a843f043a 0x1eb439288dd03e2 0x203468084ed096e) (w 0x23bc1a189270fce 0x188447b88cd0ace 0x1e9c26f8b4515de 0x15fc26740ab91d2)) (q (w 0x14fc2f88a2d0c9a 0xb3406781db0c6e 0x222c18d88c11682 0x1ea40d282a9004e) (w 0x227447480ab0476 0x1e7437e875911b6 0x12dc54b898d0d1a 0x249c23984f31a02))) (q (q (w 0x159c47783430f56 0x2bbc31088f7119a 0x2c22055c4df168a 0x180c74f8c93091e) (w 0x15ac4c18adb06ea 0xdb40558b85196e 0x249c27684b711ba 0x148c1a1856711de)) (q (w 0x23dc46687e7101a 0x137c5a28aef0c42 0x137c5a28927159a 0x1bf40eb88f68157) (w 0x18845a284df0d1a 0x5062e388ee819f 0xa1c31488610aaa 0x137c3d58915168a)))) (q (q (q (w 0x23d435880ab083e 0xddc1ff8b42850f 0x1f421b6c3c9083e 0x109421888af14a2) (w 0x107c1a1894911de 0x22bc6ab87d087ff 0x107c1a184250862 0x2e8c1bf88be881f)) (q (w 0x177c4b78a71115e 0x18fc2e285a10b3e 0x15041bb840f11de 0xffc0d281c511d2) (w 0x1eac3ac834311ba 0xffe055841f09be 0xdb42a081a51291 0x23a43d481f10b12))) (q (q (w 0x39b42e283bd0b1a 0x1dac3d587590686 0x2ac20f84df0f5a 0x16a445743ff87fe) (w 0x23bc21284310b66 0x1eb43b5834307fe 0xffe055841f09be 0xffc2aa85b50281)) (q (w 0x33c055841f050e 0x374c23a8a6e8283 0x95c217842b031e 0x124404c82810fa2) (w 0x6940e9823b0482 0x2d1446d889d107a 0x23dc26f868d0f3a 0x163473686190282)))))) (q (q (q (q (q (w 0x107c06783430b8a 0x10ac1b942878156 0x2c6401087d108d6 0xfbc5d38b110132) (w 0xddc1d384150836 0x227441e82870a82 0x1d645a288dd11b6 0x137c4a686890f56)) (q (w 0x15541de88e90b8a 0x2ac20f83430b8e 0x12d423088cc850f 0x25438b89d901d2) (w 0x137c5a283430122 0xdfc20088bf0b06 0x1eb43b5837706da 0x16341de88e909be))) (q (q (w 0x22bc20f83430b8a 0xdb60558287072a 0x1a0410786d3154d 0x13400f8beb0cea) (w 0x1c5c05a814d13b2 0x102c24880950502 0x395411d8cf50482 0x150429e81a503a6)) (q (w 0x22bc1ca842706da 0x171c4748555050e 0x20f473683bd0b8a 0x2d1411388db113a) (w 0x1a343ce87ab0eb2 0x253434487ad0e4a 0x33c055841f09be 0xa1e1a1814111ee)))) (q (q (q (w 0xcdc1a180990275 0x4ee14388f50b5a 0x374c38784c714dd 0x95c217842b031e) (w 0x1a3437e8bab0cda 0x70c0e2805e86db 0x4ec12084c30387 0x1f4434686fd0686)) (q (w 0x23dc14388f506da 0x137c05580cf0282 0x20f444e88db168a 0xb3c2f583ec8277) (w 0x23a40e2877f10ea 0x26412081a50a82 0x103c45787d106ee 0x109421885b30b6a))) (q (q (w 0x50447b813b11de 0xd0c46d883d019e 0x1bf43d58759168a 0x33e05584df0d1a) (w 0x2a1452e8b730bd9 0x17141f3821d0922 0x23742e38e6d077a 0x178209dc0270686)) (q (w 0x23bc21288af0b1e 0x1eb43b587d10276 0x222c055841f09be 0x17b209dc645019e) (w 0x2a1452e834f064e 0x17141f3821d0922 0x23bc2e38e6d077a 0x2374322813b0862))))) (q (q (w 0x9c055841f0686 0x4ee34780cf1116 0xd3c16689990fe5 0x137c2d08bfb0652) (w 0x15542e2813b11ea 0x107c067888b0b8e 0x3a0c55941418156 0x33c4458b4502e6)) (q (w 0x2fea143c13b11ea 0xa1c52e83530442 0x17141ca814111ee 0x222c457842511de) (w 0x506055841f019e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,136903090692231),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,239478555724340992991440336951216474191485872852090890),(11,1188999232510689289),(18,13423141001),(19,1581239),(23,571997215260460429914624344232),(27,1288149350664634390),(28,8929260079445076508722),(32,4612136414677364391965),(39,1425454),(41,66498963705985443386523794),(47,126456119214201),(52,1771099123350495248398),(53,5050919227134030653212254285447336),(55,72845898136035275971076235),(58,76473745654660274002067534),(81,111230326070596813047300144),(85,16241279056),(88,7674710305515752218760),(89,106394327428013047157358624),(91,106115490029747),(92,68726725247041),(96,6368958896100940936211556945182760),(98,111838108835827811588161620),(100,8117414157133615882380),(101,116562393989269),(102,8966158051953823932563),(103,16241279041),(105,193521630511121),(106,96217670467723),(109,8117553796212875042955),(111,9150666050926625734784),(114,916151800548492188689950965810),(128,118477903405421912725274630),(133,14362787991),(134,1657386792527913033),(136,563016481593196636),(137,64474048483590812123112580156039102481),(144,623988277804270923362629533844),(145,1094496220117393614),(146,113259563843727),(148,131956026753105),(150,14630461527),(151,18777373889420711876228171802628988962),(152,623997044361407791257462694068),(154,74962330121229603585056975),(157,16712089714),(160,133054732763250),(161,9150148076491640414263),(163,37783174906858880702349334),(168,70370489188366),(170,1288059731944095769),(171,1080949679992610849),(180,35737349365777),(181,4362469405),(182,1080969473349779489),(183,576509136116850705),(186,623997044324469246772804763823),(187,11745321099),(189,80273610948643),(194,91819019944070),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,10552519508133482332182),(199,14905419600110310195234),(200,73148498539319109830754438),(201,95117554827398),(202,6789226048229694767130),(209,194621209362531),(213,13208413748962376736809),(218,10846928735012546469894),(219,10847144907794660253702),(220,10847144912192706764806),(223,7896138809285666750528),(224,1288142748360564765),(225,100617059360889),(227,1040455773166362759),(229,8523413684433464967302),(230,12282200097),(231,1035927981128999046),(235,1441220604597764128),(238,14315123807346273828881),(240,4722641233236931641369),(244,100617059377291),(245,4722929494951648043040),(246,9150666051479267647654),(247,136355549880457),(249,15975709130773584273453),(252,589390329183402365469957920360253899292686),(257,11678351531),(258,11544125578),(261,71947061667895796566125446952206467086),(262,1094492920844050579),(264,47688650744828939940428505385850347546),(266,16616688715104353277841031299877453839),(271,8892357580805170086086),(274,1540347076943732806),(280,11142342363015744405542),(284,14362787926),(292,33069842131382000011881873328176626794827920719890),(295,1121529914053157079),(314,2332724718724998253256490438705158),(315,968375087236817043),(316,9187573047676252905653),(318,133053122248883),(319,133052988022930),(321,56829182271844811085889124122635739154),(325,136352328237113),(327,968389381894627475),(329,126034796609696959604080660),(332,599232500292500697545736077446),(338,113254932602903),(339,8043708236834030682144),(341,59822521210098784730594229708680224808),(350,9187573049875075080398),(352,1089972277175771305),(355,38690090848684714022527008),(357,316942875637810693649788567569),(360,123617129618052973334986786),(371,127007620407462),(372,2028399433919380983149711151349784),(375,8929260065150619615282),(377,8080642292017880490119),(378,14631223319),(382,623997044398305783554801844369),(383,1139547058120081581),(391,21269676336945240125109269758652661778),(401,67959377742452257081412158862372651040),(402,1753174),(405,284383374490720373382679385148133515967118628992000034),(407,12987084355170455969824),(409,70374918840337),(416,846844687182549890033487634457),(417,16241770610),(419,67797767510154071318724898694191382557),(421,8892366589104003539078),(424,626472924403031012219519860928),(433,117578587792389118355488785),(435,14794739153262386675778),(440,75264524642111064458494120),(444,131955757547609),(448,16617114724944771795730637837180223498),(451,247614002861602096447494873094),(452,199018181902347),(453,970600002496104893035108171847),(456,69823399137573463825432678),(462,79168528375824),(470,623997044361412295409798979784),(472,14020606479784984936508),(474,2596428230617843604473831256891406),(475,623994322433215862025000181792),(476,9298122869240368857120),(477,1049465170840576134),(478,136905372786896),(479,1080983221607956624),(480,1080992017700995275),(482,119308287025286),(483,601708682528739386011101020262),(487,1486230763086635018),(495,1486232412488294410),(499,1049465169229766826),(501,113813212414094),(505,4685796227187843842207020359032854),(508,16175046873),(513,616564265785070719723181228206),(514,24294293539),(518,1135012669683376192),(537,8966158069548157690003),(539,1026937277300465809),(540,132505044328590),(545,1089998117846769830),(546,927847086824210493),(547,67797767502732778423239491507437436938),(552,1522263958689046546),(553,1522279351851835410),(556,9335174032310597722319),(571,1080943082922696719),(573,1080969473349263407),(574,4722641233236931600406),(576,119859653607457),(580,1121528813870301368),(582,9187559539076595622088),(584,130304208887976),(605,122408203798455938494070850),(613,9150621008333282263168),(616,2434136767347830231678982132613144),(619,136354006221005),(620,3568293472953451970429802359976174214271148038),(621,16644776150),(622,1121502422235349149),(623,16241401970),(627,172627352502301),(632,1819518574713471015),(634,15052993575241854238749),(637,1139536064883155144),(638,1026942225773822109),(639,1117027414004408500),(643,1139536064882999453),(644,4612231004564197179424),(645,4722830383870988599310),(646,1585329197147226129),(648,1085487920612253835),(649,157240296472590),(651,139104932995265),(657,1982691),(658,1884387),(659,136355079839911),(674,1135024762164027481),(676,9777071615334374522886),(679,1139547610493149365),(687,203417369329699),(688,1094501715326394503),(689,120408805597319),(690,13282160193960348811304),(692,891425031574052344718489354278),(700,1080992019110232232),(701,1121523865262686420),(702,132505043869805),(717,131948912238615),(718,13429788193594314162220),(721,9150666030035837517881),(722,1121523862846480534),(723,138554573168812),(725,138554371711148),(727,1089987120582672534),(736,62871780148527361589248022),(750,4169360520859430944790),(751,1026921332435443884),(753,11437526291493953937430),(754,12886179873),(755,73148498539327906527953046),(756,10552672603038189617166),(766,105561237168192),(767,15637799081),(770,74960116241692341310070841),(771,921139219441970303187357696050),(772,9335174030110903435433),(774,8523413693231168610470),(775,76473745654651475627057297),(777,1117027414004367540),(778,4169360520861243007008),(779,1089998118584770729),(789,1117025214578606248),(791,1085481323206942855),(801,1089971726882881671),(803,8929206034605582499975),(805,297137347494716228791800496162),(810,1139547611097399374),(813,66526628151328),(815,3539072),(816,76473745650164369345388712),(817,68727262289980),(819,62128313196576),(820,544997684231733304),(822,11806461178465904492561),(824,96722588789153246367678496),(825,1441187618913386528),(826,14351864145614343323654),(827,8486466158039661658246),(828,14499438098204019736582),(829,14647012050793696149510),(830,14315123789751604543522),(831,14942159955973048975366),(832,15089733908562725388294),(833,15089887040847405711394),(834,3449143),(835,34156139256653304165687328),(836,3514655),(837,3547451),(838,3383424),(840,307042983687456028022492430370),(841,2203913),(842,3350797),(844,3514641),(845,3547409),(846,4464634531778367258656),(847,100949475293838794884833294),(848,986407080079843475),(849,3514649),(850,8966153565948462940307),(851,10884029392041627942946),(852,3383583),(853,85770027606044),(857,3547423),(858,14499591230488700059682),(859,12212194965348715659298),(860,14794739135668052885538),(861,14499591248083033849922),(862,9187564043226314358990),(863,119854888132665),(864,3186983),(867,3350823),(868,316932297315451575566866841614),(869,11806479223652350353440),(870,576511335140114449),(872,3547439),(874,2271877479334687806636249575604240),(875,11437526296992653131814),(876,3187015),(877,3383607),(878,139104396050625),(879,1121528812863414441),(882,3547447),(884,9298276032309361516649),(887,576523978249003034),(888,70372771119130),(889,981898531509198990),(890,14362787863),(892,14020088512500852293692),(893,80273610948675),(896,3088705),(897,927808048926761015),(899,3547457),(900,14647165200672710262850),(901,2028471242300489109506482273075206),(902,3318099),(903,14942313105852063088706),(904,810742502202146832),(905,1035908187906162790),(906,15052993570294320398402),(909,2069018727022511956627962493747206),(910,3187019),(913,3383631),(914,3481935),(915,3514703),(917,8560329705974331482318),(918,3187027),(920,1080944184179867760),(922,38688873246482259215908886),(923,3449175),(924,3514711),(926,1121528812595183789),(928,307039356319737415769300418588),(930,105557411684375),(932,9187577558973267247304),(933,136123914217833421882641177194563043934214),(934,563012081197252637),(935,1116972981198831736),(937,2028461336664185536115473922473990),(939,69519986919880963575038067),(940,3449191),(941,3481959),(942,297137347494770285183347638311),(946,1121528812594897041),(947,3416427),(949,3481963),(954,576509136116858897),(957,1666395090623021111),(958,103915594293390),(961,3416435),(962,3449203),(965,623997044361407791257462669479),(967,116010826260627),(969,193519952724033),(970,1441187618913443865),(971,1080977167783157775),(972,11806492703664302719005),(973,15200986399434072793180),(975,8855238887383789076534),(976,945861484931391577),(977,1135044011470151851),(978,576496490458251296),(980,1035927981598785704),(981,3440768),(982,3473536),(983,576509136654090262),(984,127008962429102),(988,2454431560583041301546289728946210),(989,130869503854043088608698382),(994,9298276038363789516972),(1005,80273610948632),(1020,15368462369),(1021,127008761258150),(1026,981863887966445615),(1033,1040455772629557383),(1034,1044962121035997319),(1036,819735405792378934),(1038,864771402066083904),(1040,4722875425365424463904),(1042,927821796849270862),(1043,8486488680436113793171),(1044,96218677125259),(1046,119856566452358),(1048,68727060693040),(1049,309521584070535900715876286496),(1051,864771402066083873),(1053,8486488679886492393677),(1055,9335137994165448188104),(1057,2951834876848168452110),(1059,1135006073687965820),(1064,563013182924054570),(1065,1585333594590093344),(1066,247607957531424150313515614222),(1067,1121523315976560841),(1068,126458401448087),(1069,66499000698578623949652111),(1071,1950127362490630176),(1072,4464621020978478514208),(1076,14351864157160289263626),(1105,544971292731113504),(1108,94907392157221485462020122),(1114,13873068555998300995700),(1115,117112015798416),(1116,14315123807345938333762),(1117,8117553794013985955987),(1120,1441220604597829664),(1121,26297162157928486757777430),(1130,100953275899579284265820174),(1136,4462672395830501794839656777826438),(1138,125902202019895),(1149,12322934004626561294410),(1150,7600923345158597246998),(1151,616563661211444419718603727052),(1152,125359158403281),(1153,113813011112078),(1154,1360149213027319825),(1155,4722659243235649658894),(1156,136354877718617),(1157,9187564032779745878220),(1158,13208413754460270542886),(1159,76171514199764864320585902),(1160,932357836364963985),(1161,4722659247085215490062),(1162,3449209),(1163,3383599),(1164,13208337187768711700553),(1165,10552519474048621871126),(1166,9298276038363789492392),(1167,3088695),(1168,6490985163970653630572395663581216),(1169,576527280542253112),(1170,2066283055127843782678),(1171,70374650413088),(1172,113255536771095),(1173,576523981134807078),(1174,9150512907648506642489),(1175,576527279736946744),(1176,544999334170386520),(1177,16644751449),(1178,1080980472493310064),(1179,5050914270840438401461761145094198),(1180,316949224232465717916732882976),(1181,8523422700980246069390),(1182,8412692695292820635790),(1183,68727060889680),(1184,544997684231667760),(1185,16979820572),(1186,576527278596030496),(1188,132505111224486),(1189,139104395853997),(1190,3506304),(1192,1734183115005916004366),(1193,1080969474155085885),(1194,14630445079),(1195,1585329197415661585),(1196,119857236942909),(1197,1441271740412166200),(1198,8892375604000712237256),(1199,108205613165563492789141574),(1200,118761685377159),(1201,166029477404686),(1202,1288077326546059289),(1203,124523824041323385426673696),(1204,7637848342013284106256),(1205,981898531575742550),(1206,8892371094903123992721),(1208,1711436585998581813),(1209,74055635715979087561023695),(1210,8043708236834030223382),(1211,1040450275608486038),(1212,9187568552323835166893),(1213,15369420823),(1214,157233853964302),(1215,2629947),(1216,562985691307720746),(1217,136905372827879),(1218,1044962122311065775),(1219,11745460390),(1220,3514721),(1221,1040450275608019079),(1223,157783945461786),(1224,1572993),(1225,1134987379708313724),(1226,960678044181140015910979174434),(1227,1040449725382910154),(1229,3481903),(1230,316932297315451575566598406158),(1231,1396217593001721878),(1232,14631305249),(1233,1080977173152145472),(1234,96718788444595699669467183),(1235,1292581477406097430),(1236,1585329197147611168),(1237,2066283061724913541134),(1238,4722830383871055749134),(1239,139101174341792),(1240,1040432131183337622),(1241,1117010367546597430),(1242,3416445),(1243,2434136759790973803798492227059736),(1244,824241204979908742),(1245,126451555524632),(1246,4169360520860974448654),(1247,9298280537558256320614),(1248,130873009199294453656182826),(1249,2951834874649145196561),(1250,2072803),(1251,1855545174051389472),(1252,1044962120432017583),(1253,1040432130981970062),(1254,138548934615101),(1255,614054529363309102598229131288),(1256,972895731307700371),(1257,277330306866150144393750085666),(1258,1288077325875019805),(1259,126454307012635),(1260,70370891841550),(1261,68725382578205),(1263,16175014089),(1264,1026919682631073959),(1265,3481969),(1266,623997044361407791259610415304),(1267,131955691233424),(1268,16980574337),(1269,96718788228417968880746513),(1270,981898531508961418),(1271,16174129257),(1272,1035947773276839975),(1273,119861331747017),(1274,138554371571884),(1275,4685689757393953524971057843535898),(1276,11677589519),(1277,8486322008206566809616),(1278,1441222253865271325),(1279,113643749955256794804297784),(1280,166029410222094),(1282,13651153631026661179442),(1283,127005338247303),(1284,136343804387383),(1285,8117553800061904306330),(1286,138552290582606),(1287,136351119769643),(1288,1085492868750647503),(1289,119854888067127),(1290,13208332681418425950255),(1291,8855473083357954695207),(1292,1414193508939915290),(1293,96218811523207),(1294,1103514963975757970),(1295,139101174210705),(1296,1085481323139809415),(1297,1135044011470151869),(1298,70372771119151),(1299,64986515114354248252702858),(1300,8412683688093565460615),(1301,8486479672687237652682),(1302,1711438235534524461),(1305,11409670190),(1306,136352327213111),(1307,1121529364297031849),(1308,8486470663288824971398),(1309,15975853263563576836110),(1312,1040449725315760270),(1313,864776898751234109),(1314,1360143716006101039),(1315,1085485721589465289),(1316,864770297587572761),(1318,100616455241779),(1319,1116998273120690314),(1320,113811198886033),(1321,869290946961080462),(1322,1035933475129811008),(1324,1035926881885814886),(1325,69823878784447326914224270),(1326,12953493664),(1327,9298280542513307254996),(1328,7261870236196289693586831184281622),(1329,114363102232747),(1330,544759813907237043329574289551),(1331,9187577545776375972001),(1332,819750799357165583),(1333,1288077324331466777),(1334,563016481593032760),(1335,70374918914080),(1337,1630371792168960074),(1338,16174940265),(1339,124528251687765581784162329),(1341,4722762843619466625046),(1342,4722762843619466625038),(1344,157232310493206),(1345,1040449725517127830),(1346,9187505475537685831852),(1347,1288072926284922897),(1348,3210093795282921119769),(1349,72541969292404120854429728),(1350,1657386792527921231),(1351,8523382168583667310797),(1352,70370891874326),(1353,76171514204273961841918163),(1354,15052993573043099418649),(1355,3408000),(1356,8276094666767776804778915037462560),(1357,9187523502581048852648),(1358,1288077325875019790),(1359,131948912058401),(1360,127005942538286),(1362,8855432564711244300430),(1364,11806479192864816627729),(1365,1121515066753458342),(1366,576509136654090295),(1367,70372099964954),(1368,576491542320398358),(1370,50583440990233),(1371,114363102478471),(1372,932356186828890247),(1373,8486475169637500305608),(1374,528181378281784302400333540721769660563488),(1375,109413756493959),(1377,14795212040019890470978),(1379,1288077325875019802),(1380,13208413754460270772294),(1381,972895730905047175),(1383,1932092074401251350),(1384,1504246261309030447),(1385,1121523315976364201),(1386,8560329705974331457736),(1387,1040455772629491847),(1388,70372771053594),(1389,1121530463808970968),(1390,1121523865060548665),(1391,1080992019110232231),(1392,101709188136992),(1394,9187523502031762817175),(1395,132506990518417),(1396,7302553858654636807934968194465862),(1397,119859652796471),(1398,1396163716999209010),(1399,70374918848544),(1400,12953518141),(1401,1040450275608510671),(1402,8855486620552029077654),(1403,1288072926284955665),(1404,11745214507),(1405,130875075275209289555632142),(1406,14020102025498287898653),(1407,1012721393541574235948188811274),(1408,9187573055923462799573),(1409,106114483224733),(1410,37783101295536166142345248),(1411,576496490189815840),(1413,123616539322239865447612450),(1414,12507189738243388162054),(1418,16616688715104353167133541411229655046),(1419,12952510521),(1420,9187564041576107335884),(1422,14362534027),(1424,576496490458316832),(1425,576524531696025650),(1426,11142090152090762821673),(1427,8523382168583599734931),(1428,116009685147786),(1429,9335174030110903435477),(1430,66526359715872),(1431,9298280541962477576307),(1432,846849518089030855946956030024),(1433,12953321529),(1434,297137347494716231541116469282),(1435,1657393389933232207),(1436,411078048925822023393198867443441444667426),(1437,136903694131257),(1438,940909693458729988909940834361),(1439,100066766545042),(1440,68723839205408),(1444,7627077366491404415415201427030088),(1445,70372100005914),(1446,16644776141),(1447,69823472924550308889706696),(1448,12618437685380047749184),(1449,8929206035155875692742),(1450,1085494518957547718),(1451,1085494518957662409),(1452,864774145878138894),(1453,139101174235293),(1454,1121523315976626377),(1455,132506990485703),(1456,16175169737),(1457,106115489833105),(1458,1504253408134668358),(1459,8296332496021207130562548075782162),(1460,103375628089503363965288518),(1461,4722780858017976107030),(1462,100061531529270),(1463,130305953980587),(1464,118761685434439),(1465,106115221397649),(1466,199018182058061),(1467,1040455772025577647),(1468,12618036865563303231567),(1469,8412526041763293757582),(1470,12618536816798987862086),(1471,864791189852258327),(1472,10551929466764516515865),(1473,1612345298024603689),(1474,136905372786893),(1475,132506654998729),(1476,172627352502319),(1477,616566985867709920896671514656),(1478,75264635367604908268863694),(1479,1666395641519685651),(1480,1135007172125237302),(1481,74960485185555173078884440),(1482,152227352245898735853438927594917670198367073673498505373524025416),(1483,66499000730108219589451930),(1484,9335174030109359808685),(1485,1089971726278901906),(1486,13651626542522707107922),(1487,1540294300318351379),(1488,1085492868750647441),(1489,1121521666105204940),(1490,8412683685340961161351),(1491,78623671582742),(1492,74962293209725405503021198),(1493,11806479223652350337056),(1494,576524531696156754),(1495,136905372786769),(1496,24294015011),(1497,111229698818183583326920775),(1498,1711436585461579836),(1499,113811735502894),(1500,1121523865061097589),(1502,132506655072457),(1503,1121514518809747640),(1504,14564376781),(1505,100065692762251),(1506,1044962122311327951),(1507,9335174029561080512725),(1509,4722830402015615115286),(1510,123616834470152191827386402),(1511,13429788193594314154028),(1514,869295894763380881),(1516,127006881923177),(1518,963203791970159024952223932422),(1519,2744448),(1520,132506990534801),(1521,113812742193227),(1524,1842008533760172038),(1527,117269494144196338226946082),(1528,11806492703664101392409),(1529,122105197422654854925770786),(1530,7121294492848293650486),(1531,12214255649),(1532,96218408689799),(1535,932356186829086859),(1536,15200626059232449781792),(1538,1049465169229701254),(1539,544755278406032920444406988938),(1541,1139543209829384365),(1544,68916852369334729495330955),(1545,133056410730662),(1546,1396179110161997846),(1547,1117025214578606253),(1548,70370891874318),(1549,98416425255046),(1551,15052993573043837698114),(1552,120410348683342),(1553,4722875425365692776465),(1555,788210208669253766),(1556,563012080190619665),(1558,1040455773166289031),(1559,8855405529915917942896),(1560,1040455773166624934),(1561,69823804979453883109982342),(1562,3408064),(1563,2089335797133173826439968242941962),(1564,576523977913352218),(1565,15369437304),(1566,16980033590),(1567,247611886577276425851256455200),(1568,576487143736950822),(1569,1396179110161997862),(1571,8412692696942356586638),(1572,1585329197416046624),(1573,199025229127778),(1574,792375319291987964199147216928),(1575,1288162541985783822),(1576,73148498413213370851410063),(1577,118207567044679),(1578,127008760782983),(1579,292764215704494094),(1580,68723839221802),(1581,1121528813870399654),(1582,16174096465),(1584,119852606349335),(1586,100615380688935),(1587,3506368),(1588,911200040095977512602188775471),(1589,1035947225669755014),(1590,1666395641519857714),(1592,113259361722383),(1593,12322888959833724805134),(1594,576504186167099414),(1596,12886081569),(1597,113260167282715),(1598,131951865233435),(1600,1504264403250921486),(1601,65889556564314830814937128),(1602,927847080649941007),(1605,1062963873483456566),(1606,1026919682832433320),(1607,864790096045736000),(1609,138554640236716),(1610,8523413693231168536710),(1611,12416573609),(1612,1139547061341700269),(1614,9187573055923462529205),(1615,16644784217),(1621,138553096110173),(1623,9298248963432396005392),(1624,1035927977571672118),(1625,136902151053472),(1626,127007485976711),(1628,11745288327),(1634,11745443855),(1635,1896078671618916402),(1638,932346290217803942),(1640,131957033476281),(1641,199018853187631),(1642,1121523315976298665),(1643,16913465473),(1644,9335151509361906786461),(1646,118761685573767),(1647,1117024664621293736),(1649,16643727447),(1657,139101174431917),(1658,11745411211),(1662,128104850071694),(1664,138555177181353),(1667,1080977172481056822),(1668,927841582420713487),(1669,131957301805227),(1670,1582191371073917348503010435743750),(1671,138548935098401),(1673,1612351895497400358),(1674,128106460790951),(1680,15906234534),(1681,15906463915),(1683,35738154827808),(1685,16980115520),(1686,11745214503),(1691,13651108582381641228307),(1692,1974501),(1693,132506722099345),(1702,569518312424582741825109966982),(1703,75264635363083714307678358),(1704,9150666051479267508390),(1705,126458535051366),(1708,2028374673607142817089751238328326),(1709,1121530463808970936),(1710,6789226069126523469958),(1711,828762948898177171),(1718,100065961238662),(1722,117661100073106),(1725,74962256293718160435437736),(1728,1135041812513841332),(1729,9298249016208954138736),(1730,9150404784419448447030),(1731,136902151209129),(1732,13872496542763753201720),(1733,123615100178949695544115210),(1735,968375087236792467),(1736,114363102224523),(1737,563016481593065532),(1740,9298280542513306992820),(1741,1121521114201645228),(1742,16913219699),(1745,927840490828922958),(1746,8486430115490425069607),(1747,14631010331),(1749,75264524642109965081100456),(1752,126458467868771),(1755,1504245711217672239),(1756,1396163716999208998),(1757,3367548648892260790728930442054176270729756678),(1758,157233853997081),(1762,1121523315305357481),(1763,1010270902270517682980094640178),(1764,1288059732145324039),(1767,1288055334098911249),(1768,15975425339125202829350),(1769,14942425704639981224002),(1771,19940793260981850140194676532354359330),(1772,15053106169082238533698),(1773,828762948831068275),(1776,10847144907794660253719),(1777,74962256293718159898493070),(1779,193528609767489),(1780,114363102445583),(1781,1040445877024596103),(1782,2069053383298060412922936460328966),(1783,109411956112216439707295793),(1784,233653469462570),(1785,113811198918795),(1787,7674741843357728882828),(1788,113811735830663),(1792,1751936541212762118),(1795,68727060840490),(1796,4362567736),(1798,9187573055923462774873),(1799,508942496047685664),(1801,1292624905967648790),(1803,11744403471),(1804,70375321452586),(1805,11745411087),(1807,576523981134839850),(1808,96218408665131),(1811,563012080190742560),(1812,132505043869801),(1813,767614100285683728870908674075),(1814,247607957051759260403119644678),(1815,316950432678566390093127737378),(1817,14942159963120948363279),(1819,127005942538415),(1821,96722588789187335254712352),(1822,2028404388097315963414624241598479),(1827,9150404801458388541468),(1831,75264229273503114548084790),(1832,188022327369750),(1833,11141234734),(1834,3288653839),(1837,66497856824778177679360139),(1839,1121528813870096557),(1841,9187527987483609186358),(1846,136905372598441),(1847,1121528812259319953),(1848,1134975280180830263),(1849,1288072927291637782),(1851,828762946549137542),(1853,70372771094554),(1854,1693423836756484184),(1855,1121528813870317752),(1856,119861130215447),(1861,4464621008333423632416),(1862,138851822372180542020913183647253517320198),(1864,13872496536164938293303),(1865,13208332681419566997542),(1869,1080962878159519856),(1870,594245071879327059109264850984),(1871,138554640236733),(1875,13208386727914703872047),(1876,157232310493198),(1878,10470162465),(1880,11585690321745607589935),(1881,16913399937),(1883,19193372694),(1884,1572897),(1888,1277985),(1889,7600761190282103619606),(1893,119858848432296),(1897,138555109113945),(1900,106114483200145),(1901,1135043456009175133),(1903,1135039057962598493),(1904,138552827412569),(1905,1121502421430018193),(1906,106394622792125096169013280),(1907,1179681),(1908,126450683027543),(1910,131951865233441),(1916,10552465437450163191830),(1917,981890834323800221),(1926,106115221528733),(1933,199026838945839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387278 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33f4143c077189d 0x109447785c70282 0x25343448343115e 0x9c43a841f09be) (w 0x50605580cf1116 0xe5c45f83410fe5 0x171c477890d11d2 0x106c0d283770a4e)) (q (w 0x1a141a180990482 0x137c3d587590e6e 0x222c0138875083e 0x2ac09d88f5019e) (w 0x345420d413b8282 0x171c14383418482 0x4ec3e8843111de 0x222c01388750282))) (q (q (w 0x1a24055841f019e 0x2ae26f8343129a 0x152a067c3410b8d 0x4ee1de856b0822) (w 0x2c820a0c31b0ce1 0xcdc4c88a9108fa 0x264430e8b20850f 0x29441cf4341866e)) (q (w 0xd0e50389c9038a 0xc021b6c15b029d 0x9c4258e37052a 0x325435088808603) (w 0xdce013884b038a 0x1efc43f80f106d9 0x1acc1b980991862 0xc0431887e10cbe)))) (q (q (q (w 0x1dc4c281c51322 0x212c71b852318aa 0x31541028193004e 0x64e291861700b2) (w 0x902180c15b150d 0x9c42581c50326 0xdb60138a4e8327 0x32544ec80991491)) (q (w 0x90467a8077144e 0x3a40e289910fc2 0x64c5bb89b10062 0x8ec013884b0a46) (w 0xc6013884b038a 0x207413d8b591361 0x212c018809d0136 0x158440e4193804e))) (q (q (w 0xc442581c519ea 0x1efc0c98125004e 0x212c0e28241004e 0x212c0e28e1b004e) (w 0x4dc2f24125804e 0x1db4359814f02a6 0x2224447858f0b0e 0x86410d89830c7a)) (q (w 0xdb41788d9b0922 0x33403b81f11c6e 0x147c4d880c701d2 0x207413d8a27192a) (w 0x26411d8cf50062 0x49450381c50482 0x38dc64b80271096 0x1762066c0271096))))) (q (q (q (q (w 0x19d4384826d089a 0x1674348876f0ee2 0x7410981df0b62 0x8dc62083ab0092) (w 0x1d6c32f86d11a26 0xf8c54b87830f5a 0x2aa092c5211c32 0x17cc33141378c82)) (q (w 0x97c0b08b408327 0xc6c59e88c08437 0x1fc46a8a8684db 0x12dc54d8ce286e7) (w 0xfb631e80aa872b 0x9c462182290615 0xffe1388c5887df 0x9c4133826f0491))) (q (q (w 0x1eb471786d10ed6 0x145c3f842498cbe 0x9be335866f0fea 0xd5452e8c971919) (w 0x2ac1388e2f0fba 0x1fdc33286411db2 0x1fac3f187d90c7e 0x9c3ef81530fda)) (q (w 0x3b0477381650fc2 0x199413787f6881f 0x103e20787e884df 0x10fe3de807f10cd) (w 0x11363e9807f1161 0x21ca23ac66f1195 0x147223ec7f101e6 0x199442344c38cd6)))) (q (q (q (w 0x137e33288ec899f 0x2642293c6650fa9 0x199443c426f84de 0x9f229fc991004e) (w 0x884267427d8b96 0x28342938e6f17c2 0x158666b808d00fa 0xddc1ba8e0d0941)) (q (w 0x15460d2855105ce 0x5cc2b3c6651021 0x249403e81170a4e 0xb3413780ef12a2) (w 0x26441a9834f02a6 0x14fc0d781fb0a7e 0x1cdc2a88db88a4f 0x1db43b482cd0dca))) (q (q (w 0x161c11c86f50912 0x148c5c2858d049e 0x1ec42e185c70a3e 0x2644013856b121e) (w 0x15840af89508aa3 0x154426f8527035e 0x3bc11381fb19ae 0x36f22b0c53f04de)) (q (w 0xc9c2b38117131e 0xc9e189853f1322 0x137c293826f0ac2 0x7ec66b853f0aa2) (w 0x9c17f4527844e 0x145c4f442ff8a2e 0x11d2293c5271322 0x154629384758c7e)))))) (q (q (q (q (q (w 0x149e2a885271d65 0x133a2a8c66511a1 0xbe64c882fb05f2 0x26444f4851708e9) (w 0x1ea22b0ccd708eb 0x65c64945679cbe 0x11d401383e70f52 0xf9e4c88527009e)) (q (w 0xadc1668a23069d 0x3bc0a786ad0d0a 0x15840a983e704de 0x8fc03b823b034a) (w 0x14fc4c88527009e 0x159c17c43e788ea 0xf9c1aa83531966 0x26442b08475004e))) (q (q (w 0x11d47598527009e 0x159e23a8eb287cf 0xd541a982191509 0x264469c83e70ac2) (w 0x15422c1c527009e 0x344a2a8c0ab0c82 0x26ac3ad80771a5a 0x54c60a82710dc2)) (q (w 0x137c2e18555059a 0x9bc077821d1306 0x13c1f38219069e 0x160c29f89910a4e) (w 0x11d42a884750ac2 0xbe424481748433 0x149c02780270432 0x159c2b084751322)))) (q (q (q (w 0x93c17c817489bf 0x9c26f8eb30432 0x11d44c88527009e 0xc9c26741758ac2) (w 0x7c40ba8a3704de 0x86417c834f07ce 0x3acc2b084751322 0x8665d3817588ea)) (q (w 0x1b94137c1750cbd 0xc9e35280aa85f3 0x22244a981570f49 0x23460c43e782ea) (w 0x133e452847582ea 0x1f8226fc16516fd 0x5d44d2452782ca 0x15460ba894c8a7f))) (q (q (w 0x23443e3821b1195 0x5660ac874c8ac3 0x159e1eb84fd01b5 0x23468481c11005) (w 0x9c4a6868909ba 0x3bc76141c182ea 0x54c0b9808d0fca 0x5d40138d090382)) (q (w 0x117c05541c198e2 0x9fe2e5827e88bf 0x184a26ec5ef0155 0x172c29145838b96) (w 0x16a62ed80aa8a47 0x11a21a4c1750691 0x5d428e44698b96 0x14660ba85188a3b))))) (q (q (q (q (w 0x18a22d9c1750c4d 0x5d431145db82ea 0x17ae0ba86248bc3 0x2aa22bc4570155) (w 0x172c233445d88ba 0x118e23180aa88cf 0x16da2ddc1750b75 0x5d432845b782ea)) (q (w 0x16e60ba85b88bdb 0x146a2f7c1750c99 0x5d428a451b82ea 0x180e0ba864e8a2b) (w 0x2aa305c60b0155 0x5d41a2427b84f6 0x16f60ba85bc868b 0x2872309c17513b1))) (q (q (w 0x172c27f46218b96 0x188e0ba89fe89ff 0x297a312c1750e69 0x5d453746278b96) (w 0x18f60ba87748c53 0x29ea320c1751561 0x5d4556464d82ea 0x19462e58b528c9f)) (q (w 0x1a3232fcb010155 0x5d4491466582ea 0x19be0ba8b488cd7 0x2a5a346c1750f55) (w 0x5d43d6468f82ea 0x1ac60ba8aae8d4b 0x2fc2370c1751521 0x5d4364470982ea)))) (q (q (q (w 0x1c5e2e58b9a8d93 0x279238fc175124d 0x172c62847358b96 0x1da60ba892a8e9b) (w 0x2eb23b6c5cb0f15 0x172c657477182ea 0x1dfe0ba8aee8eeb 0x360a3c5c17516d5)) (q (w 0x5d437847a58b96 0x1e9e0ba8a248de3 0x31023d5c1751c3d 0x5d473e47ad82ea) (w 0x1f0e0ba89ea8f63 0x31d23e5c1751359 0x5d456c47d182ea 0x1f9e0ba8ee48fbb))) (q (q (w 0x1bba3f6c1751339 0x172c09846ef82ea 0x4d62e581348263 0x25ca2f3c5cb0bcd) (w 0x172c07247f38b96 0x1fd60ba892e81cb 0xb02406c17515f9 0x5d406f42c18b96)) (q (w 0x6462e5819081bf 0x191a2d7c5cb0b5d 0x172c14c46478b96 0x132e0ba84ca8533) (w 0x27da30bc5cb0c2d 0x5d4366483d82ea 0x48e09180aa8d9b 0xfca285c1750a15))))))) (q (q (q (q (q (q (w 0x5d44ba43f382ea 0x213e2e58a929097 0x82a42ec5cb12f1 0x5d4583420b82ea) (w 0x7e60ba81f890eb 0x27f243fc5cb1b01 0x5d4483488582ea 0x22760ba8c389117)) (q (w 0x244a187c175061d 0x5d43cc48af82ea 0x560ba80148f33 0x44a45fc1751271) (w 0x5d45e5411382ea 0x236e0ba8e18919b 0x542197c175065d 0x5d43d7415182ea))) (q (q (w 0x237664e80aa8f5f 0x366217ec2fd0155 0x5d40ca48e98b96 0xbbe2e582ee832b) (w 0x2c8a1dcc1750771 0x172c22148ef82ea 0x23d60ba8a2c8887 0x2aa13cc2790155)) (q (w 0x5d453e44338866 0xa9e0ba82a691ef 0x308a483c1751515 0x5d4590491382ea) (w 0x24960ba8b4a9247 0xd1a493c1751531 0x834055434782ea 0xed60ba83b4841b)))) (q (q (q (w 0x2af2108c1750421 0x5d4165492b82ea 0xeb62e583ac8597 0x2082497c1751cf5) (w 0x5d40f5482182ea 0xcce0ba833283d7 0xe2163c175058d 0x190a01cc5cb02ea)) (q (w 0xf1c05546438b96 0x1ae2e5806a878f 0x2aa26cc17509b1 0x5d40b7424f849e) (w 0x2ae15e80aa82df 0x78215ec1750b81 0x5d419141e182ea 0xc62e580308647))) (q (q (w 0x4922e0c1751289 0x5d4136412582ea 0x24e60ba8bde84db 0x9224a2c1751c5d) (w 0x172c609417582ea 0x232c0fd82308493 0x251e332879c8b97 0x310a4a6c2d51245)) (q (w 0x9c432042f985f2 0x25be02e8e5a929f 0x25ce35285211be1 0x1a943b58db10b0d) (w 0x25e625f88ce92eb 0x7c44bac58d12e9 0x33d46028c92931b 0x17ba4c7c005004e))))) (q (q (q (q (w 0x221c62c831b0b9e 0x161c29088ed131e 0x1994352879d0ed6 0x18fc10282030b4e) (w 0x8740f8858d131a 0x26360e282408b9f 0x264610e820300b2 0xc2a4ccc6d104dd)) (q (w 0x1b943458c43162e 0xffe1ff8876933b 0xc6c332879d0bdd 0x9ba1ffc3ff0be6) (w 0x21e447c82711ba2 0x267413743ff87fe 0x267643c888f04e2 0xc2c1668af11119))) (q (q (w 0x26961388c43140a 0x218c2f58b170bdd 0x1e744d28d8510ee 0x1b9434589150f0a) (w 0x2674137868d0cca 0x155467a81a507fe 0x264422487a31926 0x36742d585a709d6)) (q (w 0x173c5b781f10b1a 0x17610e820300ba 0xd3c16682f910d5 0x220402e86590c7e) (w 0x33402e863f034a 0x87410182270b9e 0x1b9416b8c4285f3 0xffe13788cf10d6)))) (q (q (q (w 0x69402e863f05f2 0x8741018d21038a 0x2e8c39542f98b9e 0xbe42b583bd15b6) (w 0x173c29185370b3e 0xa9a17cc05d0ca6 0xf144b780af0bca 0x18cc542829f096e)) (q (w 0x15400285370c6a 0x194c32c863f00b2 0x173c2918cd50922 0x17432b821d0406) (w 0xa9e17c8d0b07ea 0xa9c68a81070969 0x342c1b78469000a 0x2c02e863f05f2))) (q (q (w 0x87410185cf038a 0x9c407e82b8820f 0x9bc372886b054f 0x6940e28107064a) (w 0x18fc10e82030b9e 0x8741018d2100ba 0xf161ff8880820f 0xd3c1668c4310d5)) (q (w 0x71413786e5078a 0xbe40838de3034a 0x80c02c85cf0a46 0x17432c863f043a) (w 0x1f7202ec21d040a 0x234440383211b4e 0x124414e829f12de 0x16ac10181f1192e)))))) (q (q (q (q (q (w 0x4dc1f6821d040a 0x38dc48e410780ba 0x169c101820503d2 0xc9214ec21d07da) (w 0x12dc074829f8966 0x1d542ed82b70976 0x68c2aa81a51a2a 0x1f1429d8c931a42)) (q (w 0x1e44372876b0b0e 0x21ac332826f0d4a 0x7c42c68895118a 0x27d41ee85a70406) (w 0xa7409b83ed043a 0x21aa083c05d020e 0x41c166829d1426 0x4dc467805d026e))) (q (q (w 0x149413c410780ba 0x1e8c08341a391ba 0x1741f6821d0b4e 0xa740e78d20853b) (w 0x12440d18205000a 0x27d41fa82031cda 0x8741f685a7020e 0x298a02ec05d026e)) (q (w 0x17410e89f5086a 0x21ac54487e8820f 0x29040e283251102 0x10741bb841f0c7e) (w 0x16fc36e8d2300b2 0x81402e8d9119ea 0xa7610e81070406 0x25aa17cc7691011)))) (q (q (q (w 0xa7433b84930ed2 0x10741bb8cf5034a 0x80c691800500b2 0x41c1f6863f040a) (w 0x298a02cc05d043a 0x17402c8d0b07ea 0x19943bb4059843a 0x2e2414888ee80bb)) (q (w 0x41e137868b04d6 0x9bc3458af11711 0x18fc1f6886b04e2 0x9c450986408407) (w 0x18fc1f688cf10d6 0x33d41b6823a843b 0x33d46ae429d857e 0x23242ab8d13034a))) (q (q (w 0x232c65c829d1c6e 0xfb446786a50eb6 0xa76074821d0c7e 0x1142908d37186d) (w 0x9946a889251192 0x376c16183150332 0x225429181f31382 0x6943478783118a)) (q (w 0x220412982330b96 0x232c074821d004e 0x1b4414e804f03f6 0x7ce31f83ed04de) (w 0x2b241d385f51905 0x25040d48d890b22 0x28c18b83150a42 0xb340f6853f1192))))) (q (q (q (q (w 0x172c12981a503e6 0x9c440829d009e 0x232c29180e9043a 0x278c13786d10e0e) (w 0x1a3448a86a50eb6 0x28e31f83ed119e 0x12642ec8a4d0439 0xddc2598325092a)) (q (w 0x14843348ac9096e 0x232c29181ed1192 0x1a3c3c186a50eb6 0x28c31f83ed119e) (w 0x155c68941a9859a 0x13c6bd88c903db 0x21ac01388810b96 0x6a40d281e51886))) (q (q (w 0x1b444658523059a 0x1a943ad826f0dca 0x6a631f83ed119e 0x71444085cb009d) (w 0x310a0f9c1a5004e 0x7cc435829d9426 0x232c0d281ed1192 0x1d6c13786e50da2)) (q (w 0x18fc1f688cf0d4a 0x9bc372829c8643 0xc84164886b119e 0x18fc1f681a90146) (w 0xa7e1bb829e853b 0x2b242ec84b7092e 0xdb61f685210cd2 0xc5c1298b1503f1)))) (q (q (q (w 0x24945c488810176 0x17ac02785f70406 0x15340e885550bfe 0xabc1b688c91aa2) (w 0x874138829d003e 0x6a419082c910d6 0x1d6c3c189150146 0x1a94347868d0d16)) (q (w 0xfb429188cf04de 0x232c462882b112a 0xaa417a40a38c7e 0x1b9413882b50c7e) (w 0x22020d4c3ed04de 0xa041678ecb19e6 0xca476541d1859a 0x7e631f8cf3069e))) (q (q (w 0xfb42918cd515d6 0x2492101c2cd0c7e 0x80c0278a010292 0x9bc3688271055e) (w 0x164c716420387da 0x20ac44a8e550b72 0x87635289e3118a 0x258c129834f1101)) (q (w 0x2e241898289043a 0x1a2c36881ad124a 0x1b9415c81d5059a 0xce4185421d84de) (w 0x7e411d888103e2 0x21520fcc2cd0c7e 0xd3c440833b0036 0x181c2bf830b0626)))))))) (q (q (q (q (q (q (q (w 0x1a0c360878d036e 0x7e42dc85930cfa 0x15cc10e804f03a2 0x6940ea854d0aaa) (w 0x6a416682030572 0x225429186450a76 0x186446588c51056 0x1a2c37282710146)) (q (w 0x1e0c35289e304de 0x6a631f83ed0d1e 0x3a9c2bc85ff009d 0x18d431b85550786) (w 0x17c4352875b0146 0x9c40d488c918da 0xfb431f868f0f06 0x14f424d832483a3))) (q (q (w 0x7e6074855515ea 0xddc24d84b50649 0x1cba101c0e90892 0xc942288ba31586) (w 0x14f42ac8c61043b 0x325c0fc86330406 0xad44f880bf009e 0x11c40e882cd1886)) (q (w 0x148463685d90be2 0x1d6c3c181a91192 0x9bc352868f0dca 0x231c1f682a904e2) (w 0x18fc46588c5112a 0x2f346e341a98146 0x1fa44d083490e12 0x31b42f88635059a)))) (q (q (q (w 0x1864462882b0c8a 0xfb429080271102 0x37bc49141d18c7e 0x7e6352876b0692) (w 0x80e013863f1341 0xf9423784f50e81 0x1bac1758ab50e3e 0x3b2c10386b90d06)) (q (w 0x1dc42e5804f0582 0x376c25b85f1034a 0x7e4166863b0c6a 0x153c0e8826b0406) (w 0x19142aa855b0ab2 0x232c462882b112a 0x9c44080a30c32 0x1bf429081a910d6))) (q (q (w 0x1e0c13786d10cca 0x74631f83ed0d1e 0x35620fcc1990cc1 0x1c241a4882103a6) (w 0x3b2c3f489a1040e 0x7e46ed82cd05ee 0x344c29e81a50046 0x1a9437e875b03a2)) (q (w 0xfb429d86650a42 0x28c46588c51056 0x6a443580271102 0x336440341d18c7e) (w 0x208418c804f1a42 0x1fec316863f1246 0xb3444088cb0a9a 0x232430b82f11d96))))) (q (q (q (q (w 0x26841f6852303a2 0x28c0d4886b004e 0x300402741f98c7e 0x7e40f981c5122e) (w 0x220446582cd1342 0x23240d4886b004e 0x7ca0fcc63f03a2 0x23240d4886b1332)) (q (w 0xc920f9c63f03a2 0x2aac25b84a90f5e 0xb246ed837701d2 0x23240fc81f30aa6) (w 0x28c0d4886b03a2 0x7461f685230c7e 0xbba097c42d025d 0x218a0f9c86304e2))) (q (q (w 0x219a0fcc8871d4e 0x81e43982038cce 0x1fc443982d5129d 0x9c4492429d9112) (w 0x59e0b389da855f 0x21e2164c4b70c51 0x12dc0b382eb987a 0x1d1a0b3c7df0ffa)) (q (w 0x18fc43c43218cca 0x12dc5c988768653 0xb2627682c88677 0x2d6c43c8b3314d9) (w 0x21dc0b384b710c6 0x147c09a832486db 0x1c5423787711662 0xc5c35a86830e32)))) (q (q (q (w 0x16d443888670ce6 0x21b443989311352 0x1d1c37e8865102e 0xf942a887390cca) (w 0xb7c1d784b70c52 0xf0e43b861d05c6 0x1e4443b828b0bb5 0xf1633284b7066e)) (q (w 0x1c5418b8b0b10e9 0x17d42fb83410c3a 0x19ac2e383c28683 0xf142aa83af0682) (w 0x1e4c314841f07ca 0x19943a3836d02ca 0x219440b886d10ee 0x199c6454341896e))) (q (q (w 0xdb625b871f083e 0x248a1e1c13710d5 0x2fdc43c83c58636 0x3a44bb86f487eb) (w 0x1aa4391837287ff 0x1bfc4da85ee88d3 0x125622085c88923 0x305436d87911169)) (q (w 0x18fc154823909be 0x3ab224bc153135e 0x160c1ba8cd915ce 0x126e2d0819f033a) (w 0x26bc2d08cd90bc9 0x2d8424b85f102a6 0x277c66c44978b42 0x12a60ce84ff0b42)))))) (q (q (q (q (q (w 0x120224bc49707d9 0xcb631f832d0662 0x179403880c900a5 0x13fc24787f3116e) (w 0x14e0a9819d0cba 0x126c02985050bc9 0xfb44a58b611932 0x125c19689af0b42)) (q (w 0x28d2029c1530c7e 0x14e0298153135e 0x18fc02985170901 0x183c2ba849480e3) (w 0x5c429340c98b42 0x1c40648c7882e3 0x1c7a029c0530a2e 0x9c401c4071883e))) (q (q (w 0xfb432e85f11306 0xe631f83310b42 0xe40cf8b990a0d 0x107c276877e8193) (w 0xe601c80530192 0x2d7c5aa40c98952 0xcb40cf8506865b 0x1902196c5a10a46)) (q (w 0x12bc0748271146a 0x107c25f869c8903 0x14c44082d70b8a 0x19742f882ff0c7e) (w 0x123e2d08331065a 0xaa424784810471 0x160c24180c905fe 0xcb432e8039033a)))) (q (q (q (w 0x18fc46785a10662 0xe601c8c990072 0x1a92064c07d0f95 0xe41f642ff8eb6) (w 0xcb61548c0a8073 0xe449183191285 0xcb4154828b00a6 0x14e31f832d1102)) (q (w 0x2202198c2011be5 0x9bc345830b12b2 0x65c3d481f104e2 0x260c19680390c7e) (w 0x168415483ed00a6 0x23243ac8ea68073 0x155401c804f0d1a 0x14c4c1863f0b86))) (q (q (w 0x181a01cc5a107da 0x1a0c3c487630556 0x14e16782d30d72 0xb5c2f587010689) (w 0xad46f082b28557 0x167c21a85c4865b 0x123e25f86688903 0x53a19ec33d07dd)) (q (w 0xb3446043ef934e 0x25cc5a78870892b 0xdbc1b481fb0b1e 0x125e1e888791092) (w 0x10d4487899709ad 0x13ac08e88188937 0x126c41d84a50ace 0x10d410f8ab70a46))))) (q (q (q (q (w 0xda41b7850107a2 0x178224dc16710de 0x21dc6c284a994ea 0x245425b886f1746) (w 0x7ec3d544bb8d1a 0x21c425d8a2b0792 0x126e32282270936 0x1c3c26bc7610cdd)) (q (w 0x13bc48a85e1075e 0x18a4346871f07ca 0x14ec48788771b0a 0x12dc5fb886510da) (w 0x137e29188730c8a 0x21cc26f80710935 0x126e11384b717ee 0x13d625b8bf700e1))) (q (q (w 0x173453583070cc5 0x13ac1e48a730b12 0x37ac5988819023a 0x1a2427a858f0a76) (w 0x1a3c3b385510e72 0x22e436c84310f7a 0x1c7c1f284ef085a 0x2e8c11c886510da)) (q (w 0xdd423f85670fbe 0x18a4276816710de 0x13fe1fe8bf7096e 0x25cc2c281ff079d) (w 0x13fc282c8711962 0x1c7434787670b1e 0xf94277842d1172 0x12dc5fb871f0c52)))) (q (q (q (w 0x13fe432886d07fa 0x21cc38e858f0a09 0xe9442b890b1172 0x219c432886d06d6) (w 0x2f7445c45058a46 0x32c429e837d070a 0x171c2aa856b1cc6 0x219c28284ff10e6)) (q (w 0x13d4432881710da 0x1a343ac871f07ca 0x1544344868f0ece 0x21bc3ef8ba30472) (w 0x12dc435862909de 0x32c4574437d97ee 0x1d64436887106fe 0x108c21282390d1a))) (q (q (w 0xef425b8bf70e3e 0x21bc5d1861909ea 0x1c3c3b0842510e6 0x2194436837d0846) (w 0x1c7c31483e509de 0xef21bec4b717ee 0xdf443c81d109ea 0x112c23c877089ff)) (q (w 0x141e1d789188a0b 0x21c465885050e82 0x2e8c11c837d09fe 0x49c437886510da) (w 0x1c7c31483e502ce 0x1a343ac84b717ee 0x374c6c284d686fb 0x135e43b886510da))))))) (q (q (q (q (q (q (w 0x15542918bc509b5 0x12dc4338d850bc2 0xdf443b868d122a 0xebc3a044ff85d6) (w 0xcec14586230fea 0x59c093886510da 0x1c7c1f2868d122a 0x21dc5fb84b70c52)) (q (w 0x11e423787708677 0x13fc65884bb0e82 0x10c4213842f10e6 0xd0419d81730f7a) (w 0x59c093886510da 0x1c7c1f2837d09ea 0x136c5fb84b70c52 0xd065e0833b86fa))) (q (q (w 0xdb21becb4d0675 0x2fdc21288730b3e 0x125c101436d8676 0xbac43586450676) (w 0x12dc5fb871f083e 0xbac26f8cb08407 0x2e54438446f8406 0x1d641be861909be)) (q (w 0x1a3c3b3868d0f0a 0x1cbc6e9876108de 0x126c433842306ce 0x1c7c43588490406) (w 0x12dc31484ef10da 0xcec1ee82eb17ee 0x2cdc731420390ca 0x2e1443942eb8aaa)))) (q (q (q (w 0x20621b3c867084a 0xd9a237c11d023e 0x21e21b3c41f151e 0x20c1b68681124e) (w 0x4c17980eb10ce 0x454237814d0296 0x59c432881710da 0xd043ef82030676)) (q (w 0x12dc5fb871f10d6 0x154434486650e8e 0x8f401280ae8297 0x1cc04a8765040a) (w 0x5bc33387bd10e6 0xda400282f310ce 0x1c7c20f87df06de 0x73c4a4402597ee))) (q (q (w 0xf4448840959cda 0x254439866710ce 0x2e5c20a409597ee 0x1ef4213886707a2) (w 0xd9c0a58025012a 0x21ac280871f083e 0x59c5fb84b70682 0x961be82030676)) (q (w 0x81a04ac29704f9 0x1e14346414b97ee 0x80e16b834482cf 0x223a103cacf0aa1) (w 0x2ed211ec9cd1486 0x37e402f433b928e 0xb5c25f88608683 0xdb6082864286cf))))) (q (q (q (q (w 0x7421bec1050c8d 0x4346ec44979a72 0x20bc294858f0646 0x66c647825d112e) (w 0x34e446c819f0342 0x236464781eb03ae 0x66c24b88471a72 0x1ddc3fc81a1033e)) (q (w 0x323c52c86650dfa 0x126e0d0819f0336 0x236402787f91c4d 0x323c24b88471a72) (w 0x125e0cf81a10336 0xacc16686350c09 0x323c29c826f0dca 0x6940d0819f0336))) (q (q (w 0x21bc29985350a9a 0x125c4c2886f04e2 0x66e24d85350a66 0x66c0cfc137118d) (w 0xb344728c3a8337 0x6860cd802710de 0x21bc0d0897b1829 0x9c0cf826f0dca)) (q (w 0x954064419b8336 0x31e404988368193 0x18dc15f8442833f 0x10dc20b41a18e92) (w 0x57430944178126 0x1dc049881d0fb6 0x9c06880e9083a 0x184a24bc4a71596)))) (q (q (q (w 0x125c01380e918f2 0x3a4309449780ee 0x184a25dc0770937 0x125c20e44db80fa) (w 0x441eb87c6892f 0xb9c1e344df89b6 0x137a173c53b0886 0x2b2c24b802718f2)) (q (w 0xf1e07480d1094e 0x2b2c6138061047d 0xf1c02780d1094e 0x8ec04f43c7892e) (w 0xf1c02d8b29030e 0x125c2538acb01a2 0x13c4108c2e830f 0xb3420d8c27087a))) (q (q (w 0x129c5658027103a 0x1f6c0ae821901a2 0x9c06880e9103a 0x8660c384a71596) (w 0xb9c24187490995 0x106c21b843d0876 0x24c15f84a71596 0x125c10c83d7030e)) (q (w 0x155463442198336 0x37c5e386391196 0xb9c02786650eee 0x129c56580270486) (w 0x132a121c483083e 0x4d2173cadf0c72 0x2b2c12182e70342 0x115c2918483094e)))))) (q (q (q (q (q (w 0x106c21b843d0876 0xf5c0c380930432 0x39dc0cd849700c2 0x3442538acb0432) (w 0x1cdc499849e830f 0x42400483250d1a 0x61c068844901d2 0x61e0cd84168213)) (q (w 0x34408484ab1ae9 0x1ef475387cc8213 0x8662a288f88343 0x42a121c5c11119) (w 0x14843bd42e78212 0x112401488190e26 0x1a343c2841d01a2 0x148c0848b291862))) (q (q (w 0xa617384ab08be 0x15543b88bb90fa5 0x3240d0852103da 0x3260d7868d0eb2) (w 0x1f3c23b8163029d 0x6bc4cf80c88343 0x136a064c26f0dca 0x184a0b1c7cd02c6)) (q (w 0x58c0648bf714d2 0x30cc2a886890342 0x140c38bff009e 0x1124074821f0052) (w 0x115425584a70212 0x66c173845f0a46 0x42459f402989ca 0x3445e140c981a2)))) (q (q (q (w 0x9c466341638212 0x206438985210d1a 0x11240b183db1572 0x12ac328836f01a2) (w 0x3246188029094e 0x326084852305ce 0x3b9c309807713d9 0x58c01484ab01d2)) (q (w 0x32422b8a2905ce 0x344416819b05ce 0x142a014c1630052 0x119c09b40c983f6) (w 0x338c24f410988ca 0x61e29284dc82c7 0x24120d0c0271785 0x862173ca170452))) (q (q (w 0xf1e2f585db0be6 0x13ea1bac19b06e9 0x66c49e44178336 0x3e0cd800e8877) (w 0x2c62006c19b0019 0x66c5d144578336 0x11960cd890088bf 0x3042241c19b09f9)) (q (w 0x66c5d244978336 0x136e0cd893a894f 0x284226ec19b188d 0x66c64644df8336) (w 0x87e0cd821e89eb 0x2e8227dc19b107d 0x66c5bd44fd8336 0x14060cd88fe89ff))))) (q (q (q (q (w 0x177a21bc19b086d 0x66c4f0451f8336 0xd460cd83508a4f 0x296a294c19b12b9) (w 0x66c1d645338336 0xbe0cd802e875b 0x2ea21b8c19b06e1 0x66c2b345358336)) (q (w 0x66e0cd821c8a6f 0x178a10ec271026d 0x325c27a40f381e6 0x73a1aaca5d06aa) (w 0x9c28b8d010f46 0x30c58684528a73 0xdfc466820708da 0x184c37080450112))) (q (q (w 0x349c23c8dd68187 0xcee331833b1246 0x192236c4a518d5 0x1a24053814d0256) (w 0x1a542a880658d32 0x14bc2c985910e2a 0x9541da84730b76 0x2ec2a480168257)) (q (w 0x534054817d003e 0x1a6c3dd8235029e 0x4ac3c086d10d66 0xc8412a850d0a36) (w 0x1b3c34c80a68257 0x7f403489050086 0x1a4c01d404384aa 0x85c0f1810f00ca)))) (q (q (q (w 0x143428d85bb0b7a 0x1ddc05380a9029e 0x245c34c86891312 0x19201dc2550d9e) (w 0x146c08780170d26 0x1a244c4814f0a1a 0x7d42a886990152 0xd7c01d8235120a)) (q (w 0x95409583610002 0x236a000c0770086 0xd741ac804f03f6 0x1dc20f80ce802f) (w 0x3f41548a9d0c4a 0x10e58183548077 0x54c01d84c10fc5 0xd5c75b88010086))) (q (q (w 0x3f4728873b0d66 0x2bcc01489768077 0x117c1f9889e80cb 0x13ac09b83d10a46) (w 0xa43f18d6d112a 0x12dc1cb82a901d2 0x2c9c44a406980ca 0x1a426d809b0df6)) (q (w 0xec449806507f2 0x3314205403b996a 0x154446d872703e2 0x5c01d889100d3) (w 0xee1ae835906ae 0xd741ac835700d1 0x319c3938db680d3 0x1a4027835906ae))))))))) (q (q (q (q (q (q (q (q (w 0x192034c8910076 0xc1457640a788be 0x1f8c16a879512ca 0x1cec38386b30dca) (w 0xec43d80fd1ca2 0x24542ed889e8153 0x95c356824f13a6 0x25f43e0826704e2)) (q (w 0x1dc04c8c57115e 0x14ec2d6835f103e 0xb5403284b7002e 0x1a405488930fc6) (w 0x2002087c03b10f6 0x5e408a8117180e 0x122c20f843d0c9a 0xfac20d8497090e))) (q (q (w 0xe5c08784dd0876 0x3bc44a8065096e 0x2a444987e302ba 0xee01d887b00d2) (w 0x59c1ad835d0ef5 0x2a60b0887480d3 0x1dac29e89ef0b09 0xd5c34686a50eb2)) (q (w 0xec44c835d06b2 0x43e0b385d88077 0x1dac53983ed1141 0xd741ac80690d4a) (w 0x145201dc03b1136 0x4dc44a406989da 0x58649c840a8257 0x4ac1ad835d021d)))) (q (q (q (w 0x4ae18c84e6821f 0x21ec0b283051a4d 0xec4328027021e 0x8b4120884c82cf) (w 0x1dc2a181a502ce 0x1a3430986e10eb2 0x21ec0b2835d06ae 0x226401d8865004e)) (q (w 0x1d644af416781d2 0x59c087868d04ca 0x21941ae83571132 0x11944cb41678076) (w 0x89c00b41e380ca 0x26c425d89ca802f 0x43c46d826503e2 0x21ec0b2835d06b2))) (q (q (w 0x59c01d8865004e 0x53a00bc017109a 0x362a01dc6b31c36 0x236a087c01701d6) (w 0x13f42e2416794aa 0xeac026871a83eb 0x26f447b80bb0042 0x109404686150bba)) (q (w 0x97c0544021802e 0xddc22484b08153 0x274a0fec53d0bb2 0x85e2ed85b30bee) (w 0x27e2116c2e50fed 0x8d603b8825184e 0xddc1cb864f0471 0x99e0818b2684ab))))) (q (q (q (q (w 0xf2427584610ced 0x1c29d852111b6 0x199437e89208643 0x22b4496882086ab) (w 0xcdc145882086af 0x22c042867486b3 0xc0c11b4085802e 0x2f41428bef010a)) (q (w 0x168c15b82b31146 0x20e44398a1711e2 0x1a141ab835911ae 0xd54352899b0d1a) (w 0x6cc5304085866e 0xea42f0408b81f2 0x13aa142c55d0a7a 0x14ac29e43558b5e))) (q (q (w 0x3a4c41a43598a5a 0x130a1adc17d0306 0x1acc137435d897e 0xd8600b838086bf) (w 0xc921c0cd5f1bb5 0xa3e1bb8385051e 0x19d43af81130ad1 0x6942a1828f0cf2)) (q (w 0x5c05a878f0702 0x12b404983be851f 0x319a1c2c41d082a 0xc3a1dacad10e4e) (w 0xf9c44281db0e12 0x21cc013888912a6 0x1b8413780ef0e0e 0x5c40588d71072)))) (q (q (q (w 0x22244a98922877f 0x10ee31f88f287e7 0x8240ed82151d51 0xfcc1f3868904d6) (w 0x154437086f10fba 0x254c40588d71072 0x55e00b888902ae 0x45405a8027026e)) (q (w 0x5543f84215823a 0x202c08a85510d12 0x55610a8873023a 0x19cc1a281db0181) (w 0x772060c7070d16 0x1c7a0eec01706c6 0xde410ac7af0802 0x22f43f880f10c26))) (q (q (w 0xd3c14e43e782ca 0x25413e847d052a 0x102a1f9c8bd026e 0x353c1b082bb1c36) (w 0x17e447885950b02 0x2d430186f90bda 0x2c60d88d71072 0x9c444831b000e)) (q (w 0x1d2407242bb83fe 0xda41cf8b771782 0xaec27684eb07b2 0x148c0e888f318b2) (w 0x1a3c3ce87270f06 0x9940aa86650aa2 0x4dc06b80070016 0x9c44488bd115a)))))) (q (q (q (q (q (w 0x1a245c042bb87e6 0x222415d804f18ce 0x22f43f883f3004e 0x24dc6bd42bb915a) (w 0x185c62c81fb009e 0x14ec0e8852311e6 0x9c41386a11112 0x306c13281370552)) (q (w 0x1fc21b0c0070016 0x744479831b0f2a 0xd3c44443f390e6 0xa5433286fd07e6) (w 0xaec1b0809504fa 0x1a42754295826e 0x117c29e83d1075e 0x39425b819b06ee))) (q (q (w 0x2d40e884af096a 0x19943a3849311ae 0x176423886a50eb6 0x2c9c47385210baa) (w 0xa54347878304ca 0x2c60d80d702aa 0x1a600b8137000e 0xae427881b30cfd)) (q (w 0x66e00b80fd15da 0x2d40abcc7d02ad 0x120c42d42bb826e 0x2ddc6bd85710482) (w 0x148c30b8985038a 0xb3454f892287e7 0x1a3c3c180e51a9e 0x13c15d813707e6)))) (q (q (q (w 0x994444831b0f4e 0x23cc003800b1836 0x35c0aa829503a2 0x2a74709898688fb) (w 0x3f403b809902da 0x674102823f033a 0x13c23e887304fa 0x4dc444831b0f4e)) (q (w 0x22f414a800b04ca 0x1a60e888f300d2 0x9c04a80b704f9 0x902034c13700d2) (w 0x2565bb81c50826 0x1fc40ad837907dd 0x69446140b7917a 0x3f420e83770482))) (q (q (w 0x26c4439827102b7 0x1c03b84e50cee 0x22f406b8449026e 0x21ca14ac0d108c2) (w 0x139433b89b102b6 0x22f406b8449000e 0x874003c0d108c2 0x5b421b841a82b7)) (q (w 0x1a243b4814d06ee 0xc842a881a50612 0x9c4d888e70482 0x1384003815b10e6) (w 0x55406b845b026e 0x184a003c29501a2 0x22f4013816d0b36 0x1c04c829508c2))))) (q (q (q (q (w 0xa5422480b682b7 0x3f400380990f9e 0x118445e815b10e6 0x1c23b804e800f) (w 0x13c4cc8962816f 0x1c027847b02b7 0x1c0ad416d816e 0x6b4700415b816e)) (q (w 0x1a9433e899b1402 0x91c1268107055e 0x5b4013887302b6 0x235c41c87cf016e) (w 0x4dc003804f0892 0x3f43cf40b7802e 0xddc50084a3034a 0x139420c841500ee))) (q (q (w 0x38f43d641078892 0x5c352899b1402 0x1ce44cd810682b7 0x35c06885510d4a) (w 0x1c0278461117a 0x1e22d80b7086e 0x235c41c80b502b5 0x7444798c5904d6)) (q (w 0x2de09b80271112 0x3461668eb91181 0x99405b81a50586 0x22240e888f318b2) (w 0x1bf402781fb004e 0x251421d40b78cca 0x9c400b88d71072 0x4dc02780b710e6)))) (q (q (q (w 0x3bc0ae8146816f 0x1a414d827c81af 0xb5406b4069826e 0x4dc44487f101af) (w 0x4da083c63f11e6 0x51e3f880ef129e 0x3a6c6c381331965 0xb3416d88f11e1a)) (q (w 0x36407087f1028e 0xaa4034800702aa 0x104c11f40d9820e 0x13ac1e8845f095a) (w 0x2efc7868483040a 0x1fc408582db11e2 0xaa40aa80070016 0xb3406c80b7020e))) (q (q (w 0x4dc06c80e9129e 0x1fc463e83be81b3 0x36605a80d91dda 0x36443980270575) (w 0x8fc625841c81c3 0x1da43e783770132 0x333408d81a5051e 0x248c0ed82cd032a)) (q (w 0xc6c46b88391a4e 0x1bf429080271112 0x74447988e70cca 0xfcc352876b0eb6) (w 0x2dc06c887301c2 0x2a7c09b8155000e 0x36443980271112 0xd841f38888800f))))))) (q (q (q (q (q (q (w 0x1c4568069004e 0xd7c10a897c80d3 0x57c444802710e6 0x1fc41f3837901e2) (w 0x1dfa05bc8bd115a 0x6dc210837f16ca 0x19fc34086c5183e 0x184c08d8089042a)) (q (w 0x154439387d10dc2 0x1c05b40d9802e 0x363c06888f281c3 0x1a401388890c7e) (w 0x1a633286fd01c2 0x202c3e782cd16e5 0x36f41808641053a 0x154434487f101de))) (q (q (w 0x22b4034887304e2 0xcf2034c137000e 0x38c60340d1867e 0x38e00b867a81c3) (w 0x19fa001c0170005 0x5c3404107802e 0x4ce00b8afe8217 0x1c3a0a3c0170e81)) (q (w 0x5c45c4155802e 0x5b600b871482bb 0x19d20d6c0170d75 0x5c33c421d802e) (w 0xa3e00b8b6684fb 0x30da14ac01717d1 0x5c3dc429b802e 0xaee00b8dd2853b)))) (q (q (q (w 0x3762161c0171b75 0x5c0204301802e 0xc8600b8e328083 0x380219ec01710d1) (w 0x5c105433f802e 0xd8600b8a948417 0x1d2a187c017061d 0x5c00a43bf802e)) (q (w 0xf9e00b8c3e802b 0x307a1f7c01709a1 0x5c68643f3802e 0x4be00b812e8827) (w 0xd1a21dc017124d 0x5c1084347802e 0xb2e00b82ca8423 0x1362195c0170655))) (q (q (w 0x5c223445b802e 0xd8e00b8362888f 0x4920bac01702e9 0x5c3a94125802e) (w 0x11f600b894488ef 0x2fd200bc0170185 0x2c0d040c3804e 0xd4628b83508343)) (q (w 0x1e8224bca1b130d 0x52450044a3804e 0x71418d804f125e 0x18fc38b88f3034a) (w 0x1a944cd80271112 0x1dc0498afa894b 0xddc5ff841d009e 0x9c1eb84a50f5e))))) (q (q (q (q (w 0x129645e826f000e 0xd403b809715f5 0x190c00481ef009e 0x1cc40e4839b102a) (w 0x9bc0038027094a 0x3aa201acb1d06f2 0x8ca0f7c7ff06be 0xe6e3398379860e)) (q (w 0x1a2438386d1029a 0x33d2252cc6704de 0x213c06d44b1838a 0x14741d6840d096e) (w 0x262455482430efe 0x31e413787070aa2 0x1064520841f064a 0x4dc01383d71206))) (q (q (w 0x25c417440db8a22 0x17842f5858d098a 0x10442aa85f30b8a 0x154c2a6888d064a) (w 0x5f409d88831862 0x944123824d034a 0x36c03b82331402 0x7ec09b80270552)) (q (w 0x1e4413786d1009e 0x36e25886650f3a 0x8641bb82250a6d 0x154c3fd8c5b064a) (w 0x1eb440881a50886 0x36c447825102d2 0x9c0fd85510e72 0x148c258804f026e)))) (q (q (q (w 0x112410340db826e 0x8c00f83250a6e 0x41c61887fb0f6a 0x28045f981a5022e) (w 0x1edc01f807712c6 0x9bc36885110f92 0x2fcc25e82ba8047 0x31e4339877f0e3e)) (q (w 0x107420c8969083e 0x1bf413582730046 0xc6c33287a7125e 0x1efc3ea87b70f92) (w 0x14ec288802701b6 0x4dc29184b1009e 0x67c0a7402387ae 0x15443448077004e))) (q (q (w 0x19dc04d875701d2 0xf5c00580050926 0x3a43a640db826e 0x15443448c79029e) (w 0x9c00580770136 0x4ee0118511026e 0x1aa0b4c4b70a39 0xd1436f82cd02ee)) (q (w 0x13b42068edb09d6 0x9c002805f0efe 0x26240b4826f0e0e 0x9c11e84550aa2) (w 0x137c22a85371d5a 0x144409b8419083e 0x8c06d8325148e 0x13a011c13b07ae)))))) (q (q (q (q (q (w 0x9c11e8177125e 0x383c0f7406b822a 0x222c3e740db804e 0x11ec06d88891016) (w 0x1dc049809b009e 0x9c11e81cd0046 0x106420f883081b7 0x8f423d8e0f111e)) (q (w 0xbc4572413b804e 0x45c3ee41698b4a 0x7c467a81a505f2 0x2ffc2588df306ee) (w 0x22220cfc13707ae 0x67c027813b120e 0x8f40e6802307ae 0x1dfa09dc0db004e))) (q (q (w 0xd420f8e0f081a 0x4dc1eb8a410832 0x13c013823d039a 0x19da01ac0db0046) (w 0x37a0cfc3d7000a 0x73622a84eb091a 0x67c4818419086e 0x8c1eb8005006a)) (q (w 0xd609d806b01b6 0xf5c00281cd033d 0x244448184b106ea 0x1ac06d813b006a) (w 0x37a01ac02307ae 0x67c23684550e6a 0x14dc01485af038a 0x1404d8bff1206)))) (q (q (q (w 0xd4011813707ae 0xda41c6838480d7 0x64206dc3d70a6e 0x4dc00280db0052) (w 0x67c58e874c8277 0x4ee09b800b0276 0x215c20a8cdf0a95 0x1dc5004191871e)) (q (w 0x12743198ce2833f 0x67c20e83770a8e 0x18842d7847f034a 0x14dc224802908ce) (w 0x9bc39c86d10322 0xc9429186170aa2 0x13c09b83d70016 0x8c01a806b0276))) (q (q (w 0x4f414b827e8323 0x2f146688179058a 0x24c02880290a46 0x290403281e301b6) (w 0x47c035813b0322 0x9c1eb800b006a 0x8e31f8023026e 0x35201ac197039d)) (q (w 0x54c3bf406b8136 0x279c27580ad09da 0x15420c841f08aa 0x345464981cf03ce) (w 0x80431f8bff19ea 0x29040358005047e 0x156011809b07ae 0x3b9c28e87691211))))) (q (q (q (q (w 0x15444c48055086e 0x7940cc8c930eda 0x33d40d281cf1a2a 0x4dc31f823f0402) (w 0x107c5ff8377000a 0x26c1eb8a410832 0x56443c40558046 0x10c19a406b8ffa)) (q (w 0x294c021c35314ba 0x2b604d863f02a6 0x279c552810909d5 0xf5c04d84190016) (w 0xee206ac17700aa 0x354198804302e6 0xf5c31f8419083e 0x2b605680550136))) (q (q (w 0x33d41988d151925 0x18fc5ff8023015a 0x119450540ad87ae 0x1bd41ca87ae81ab) (w 0x345405683770472 0x33d40de8bff0046 0xf5c00280550cee 0x24143d240558136)) (q (w 0x2b448288f0815b 0x2b43ba87d2815b 0x1bd41038238815b 0x2b45ce40db8892) (w 0x1b443c2806303e2 0x9bc346873507ee 0x115426e84df06ea 0x18fc02a804f1482)))) (q (q (q (w 0x4dc1eb89030832 0xddc06d84490046 0x18e01183d7083a 0x14dc2768ead0efd) (w 0x106420f806309d6 0x3bb2031c3d71206 0x54c2f28d0f0f36 0x106420f86650efe)) (q (w 0x13ac31f853709da 0x2b6031851107ae 0x115439c8b7d0471 0x10641bb84370aa2) (w 0x18c01183d7083a 0xf5c48180ad0892 0x18c0498ee680c7 0x1c841e78588815b))) (q (q (w 0x5f4114801f0216 0x184c0a680bb1402 0x1a3c3b385510d12 0x36e13786d112c6) (w 0x24c0cf82e713f5 0x16341ee80da8213 0x137c52385c506ea 0x9bc36889630212)) (q (w 0xff422a85231866 0x13c011803f000a 0x2b4031807700aa 0x12ba06dc3d7026e) (w 0x258c08483f90a26 0x154413786890da2 0xf5c06d84eb03c6 0x1dc02a804f0046)))))))) (q (q (q (q (q (q (w 0xd2a06dc0ad00c6 0x299c0b1413b8822 0xee409f81390dea 0x112431084e1090a) (w 0x4dc2a887390c7e 0x13b428d41538472 0x35420f815309d6 0x42409d821f082a)) (q (w 0x9bc4c486d112c6 0xf5c00580050aa2 0x14403b8055009e 0x8c06d80ad00c6) (w 0x72c20885c480a3 0x8c002805500a2 0x35603181370a46 0x1ef443984310001))) (q (q (w 0x13c2a88689153a 0x442000c09300ee 0x21dc0998589088e 0x205c436887903f6) (w 0x15444c48689153a 0x3542c6868f0ece 0x148c0288001121e 0x13c01f863f026e)) (q (w 0x2b4031807700aa 0x601180db0472 0x1a240a682af14d1 0xca2028c04f0aa2) (w 0x1a2c08f81151152 0x13c011800104de 0x45409b82af00aa 0x60008055009e)))) (q (q (q (w 0x2d9425e84b9028d 0x1a94392877f0f26 0x13a011c6650e8e 0x83c4e940558fa2) (w 0x382443a84230522 0x5942e0866b0fea 0x24e629840880c7 0x344a04ec09d094d)) (q (w 0x3b8438f40ad85fe 0xf9438540d5884e 0x174415a40db874e 0x184a084c2d70b66) (w 0x714528413b842a 0x5660e2894882a7 0xa4a0b1c3cd0711 0xb7c30080dd04d2))) (q (q (w 0x9f40d686b5062a 0x319206ec1b50d86 0xc5414d417781d2 0x5dc49287a70176) (w 0xc2c025830c8177 0x1bc415686e082ef 0x1d6c3c280528323 0x1a3443a8521062e)) (q (w 0x228c5a08d270d4a 0x22c20cbc83911ae 0x87433e41998e06 0x1dc0d28236836b) (w 0x2ddc027841d0aa6 0x81401a8240837b 0x5861bf8160806b 0x2cd20e5c27110e5))))) (q (q (q (q (w 0xd244d482890766 0x73637e87470ce6 0x73e5c2845f15b5 0x78e2b5885d1925) (w 0x79e5c2845f1cfd 0x79e0f382a1039d 0x80a0f7c0470825 0xaca100ca1912fe)) (q (w 0xd3c11d82cd034a 0x2864188831303e2 0x81e13886e30dee 0x108420383e10efd) (w 0x2a8210ac5510e4e 0x3ac083421997e6 0x8a64e4804e843f 0x1b52080c27d0201))) (q (q (w 0x1b5c18a831703a6 0x13a11dc2031146 0x724616424788ea 0x936105826e8393) (w 0x103a128c2fb0699 0xe4c1ba415f82be 0x9fe18d87d484d3 0xa46230811d09d5)) (q (w 0x23e2149c4b700c9 0x3a44a741438286 0x61e3058186852f 0x5b2150c099009d) (w 0x24c33342ad8d06 0x2bc02b813e8127 0x14005803d01ce 0x15e129824c8017)))) (q (q (q (w 0x93625984dd0969 0xace0d28bd90fe9 0xfcc25083a70a39 0x902173c4f30602) (w 0xa52174ccdd12c2 0x34b415c42f98112 0x184c372807705f7 0x31743fa42ff84de)) (q (w 0x743b4430d8e3e 0x13446d43118036 0x76c592404b8096 0x3dc24c828e8653) (w 0x20ac00b88c8851f 0xcd618d894c802f 0x2ce200ac0450029 0xc5c339434b862e))) (q (q (w 0x1cdc084849e869b 0x532084c9150d0a 0x208c06d404b8096 0x4ec314871f114e) (w 0x1b843098045003a 0x36e2a88739093e 0x1a8c34486fd0029 0x1994370861315d6)) (q (w 0x2314440886b0aa2 0x36c25040159056 0x5721a9c5510e72 0x108c5b483698e5a) (w 0x1cdc3928b6509de 0x1a3435286290e3e 0x5340268160870b 0x108c5bc82750106)))))) (q (q (q (q (w 0x1acc39b872516ca 0x1a94314871f01f6 0xdfc466826f0d1a 0xe3608386c48713) (w 0x46c0a8438f836e 0x6dc361827d0106 0x9c460a82b905b2 0x44a0a8c26f0dca)) (q (w 0x41c10e818f062e 0x1acc336814f01f6 0x46408d87510e0e 0x1ef4213863d0986) (w 0x219c40b886d087e 0x6de30b8d7a8227 0x15542ed891f1885 0xe56034873085b3))) (q (q (w 0x3f440b838910cd 0x239a1d3c0fd10da 0xc921d6c8ab0cce 0x13c40f643d792f2) (w 0x554465848f1262 0x1d6429085050a0e 0x18a438f83e50d1a 0xd4e1d3835282ab)) (q (w 0x14f410e852d02b9 0xf3463985210112 0x23ec2128b65173e 0xe9e1ad8c4906fe) (w 0x6944b989ef0159 0x5f411b43cd83e2 0xc6c19d423782fe 0x26cc08988768677)))) (q (q (q (w 0x193a089c32510c6 0x2a7422684bf01b6 0x1544344811301fa 0x113454e40db864a) (w 0x1a2406d8bab10ee 0xc9413787070aa2 0x1efc213824281b7 0x36e19280db10fa)) (q (w 0x21b440b833b10e5 0x1a9c196411390c6 0xfde14783f287bb 0x9bc1fcc2450181) (w 0x2fba206cb4103f6 0x1ec446f440f9756 0x201c18c8200882b 0x26344358881119e))) (q (q (w 0x13c344814d00ee 0x369c2f284750aa2 0xb3411e89228403 0x89c0668e3707da) (w 0x1c1c18c8202886f 0x9bc44088cf100e 0x91a221c5e510d6 0x369c1008443086e)) (q (w 0x1dc4c642018bca 0x91e2a88689029a 0x51a0acc41f02b1 0x2cb432d84c716ca) (w 0x148c5bb837702b2 0x214c46287270c8a 0xacc5511312 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14698537099),(1,1805962143481282566),(3,1080984320984899696),(4,136903090692231),(5,299483711651550578519818312163206815121547),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,65893541538425107330048022),(11,69521277921715506488016918),(16,2292172283451744102246786865053728),(17,2515266405157752620117274894008348),(18,119309226369078),(19,1581239),(20,14161666199),(23,69823804979453883109982376),(24,1040432126954569774),(26,69519950030907960386994310),(27,1288149350664634390),(28,139104395567159),(29,1950154857059188758),(32,563004932358422557),(33,1135013220714905760),(37,1288083371645321227),(39,1425454),(40,6715398548337994235930),(41,276899572657911084732245871725231149004965029429477410),(42,95662813478934),(43,34155844045687832680071182),(44,1941675),(46,369),(47,126456119214201),(49,2454448891441507465465814298591266),(50,127008090284239),(52,131956093378672),(53,9297978754051286368310),(55,72845898136035275971076235),(56,14026473504),(58,76473745654660274002067534),(66,614090803521155609590000640032),(69,886458769066929894236673728519),(73,827008931539970482807280762894),(74,8523413689382676652207),(78,968387731083411591),(81,16980574448),(83,1121523315238363340),(84,62126769504273),(85,9187514494833447780466),(86,63228898762790),(88,7674710305515752218760),(89,106394327428013047157358624),(91,131955758317680),(92,68726725247041),(93,3711936003341892254707662173954058),(96,8782565638935674197612815825846304),(97,869298643206905910),(98,111838108835827811588161620),(100,56628540203022),(101,116562393989269),(102,127005874454574),(103,8892267506062165663886),(104,777520040665282847566524178465),(105,193521630511121),(106,9298122851644894085137),(107,563013179702435865),(108,2028456385809763551136459853578258),(109,614082944617821348572825624608),(110,312047499297970129331924016660392214184135655245824006),(111,1117024664419754118),(112,4462657536921223530864991035064458),(113,1787947744971800582),(114,916151800548483175985420566578),(121,11437526309087280939033),(128,212942008510136900825406062598),(131,1823976541990764550),(132,1042382087327481035551121268758),(133,1841990940500246534),(134,1657386792527913033),(135,1841990940970115082),(136,563016481593196636),(137,594269254011501892914012143648),(144,623988277804270923362629533844),(145,995415378846400626),(146,20605366681672678065844336154296762402),(148,131956026753105),(149,172627688046621),(150,14630461527),(151,279804675123404139547209375778),(152,623997044287575753677516210291),(153,123623216985037856403734538),(154,74962256293718162583183475),(155,1794162),(157,396364601266274326),(160,96722588789159846658711584),(161,9298275971835483398199),(163,37480390175749196260900892),(165,1080977172481114166),(168,20106906165914918848272833110343827462),(169,1040445325658415249),(170,39881261738457322176122266954806689824),(171,8855301932278665314322),(172,344405803003139161231083776434176658767900),(173,247607654820317868644488200210),(174,1747451636638908488),(175,33),(176,463918595677175822),(177,199018181943307),(179,8486367028261734055978),(180,9187523502031762809013),(181,4362469405),(182,1837523629186318408),(183,48383813427217),(184,12885434401),(186,4612194980164553531426),(187,172627352502283),(189,80273610948643),(194,91819019944070),(195,9187514493733734596722),(196,98416089710726),(197,124804368777350),(198,10552519508133482332182),(199,14905419600110310195234),(200,270247317414871066),(201,563016481593237564),(202,828762940776906778),(203,594245979606831031550730436640),(204,1117005962520502327),(205,51509958133631061579194132508990128138),(207,166035852746790),(208,12953247883),(209,9187564036076602826866),(212,16980508727),(213,13208413748962376736809),(214,1769969634775760968),(218,247603725516224686323537100806),(219,74962256293718160435437683),(220,10847144912192706764806),(222,747785607533313108377456795690),(223,7896138809285666750528),(224,9187406396345614196751),(225,100617059360889),(227,1040455773166362759),(228,1040455773166428295),(229,1080963973845483571),(230,560805281397815644977146876414283504435232),(231,1121530463808970967),(232,2072816),(235,1441220604597764128),(238,708131928716145697618533728273),(240,274750367286427673),(241,9298280541963484070003),(243,1121528813870309557),(244,100617059377291),(245,563012082002829344),(246,13208413755560453529638),(247,193132550362018013742803050502),(249,8486367065098192576576),(250,132506990575761),(252,886434588447329560670866243631),(254,61484056442545548688442607980019204146),(256,9150625511933513793615),(257,11806461178467179749408),(258,11544125578),(259,15791282218038444089370),(261,1072086299564922611997169942542),(262,968387731620257906),(264,710607809089792305753646931994),(266,43435876941838),(267,511804786755282129721090455014657052999714),(268,8194665463790764357961313002332194),(269,68727060570129),(270,1751918947952836614),(271,14942015835837506338822),(274,1540347076943732806),(276,1044962120432017454),(278,1134975283938992185),(280,11142342363015744405542),(282,927821796849270799),(283,166029410197518),(284,14362787926),(285,3568541202006726980070526003906363196805742608),(286,138551351279677),(289,9150449799522517778464),(291,1040432130980839450),(292,127006881923187),(294,968387732626915470),(295,1121528813870309490),(296,1121502422705184928),(298,8523328116590300037175),(307,8523382168583600005267),(308,1040449725651321031),(310,940931153109909574209830920224),(311,432),(314,2332724718724998253256490438705158),(315,968375087236817043),(316,9187496482082192269426),(317,100617327632498),(318,1769933346462318598),(319,1134986275297140752),(321,56829182271844811085889124122635739154),(322,113652235457531251960594505),(323,292764765795909654),(325,136352328237113),(327,1012735900725291188677219991575),(328,8117553798961654112403),(329,127008023109721),(330,224852409802758),(331,83020845875255),(332,569518312461471699435135221875),(333,255045873156951779398740230154),(334,299613227610234533879222730786),(335,118757322833991),(336,113809185431598),(338,113254932602903),(339,1396179112242372646),(341,36574286156377732552253472),(342,247613398103517349159771635746),(343,63225609969690),(345,8523287541306391724071),(349,1824026575273435208),(350,7674777839162485899286),(352,828762948495548531),(353,411077715827796721407849408258558233034758),(355,4464621016580431929376),(356,14832836640),(357,3689641574558494621713),(360,123617129618052973334986786),(364,70424393622580326555901990),(371,8276094731445308154164325199904790),(372,118761685639303),(373,911199133143313355199035858998),(375,8486367028814241333298),(377,8080642292017880490119),(378,14631223319),(380,1842015680585752591),(381,11437769533703728807958),(382,623997044324473749822541799538),(383,788160174715306006),(384,1837537374155546696),(390,1085434036555808800),(391,247606143663011820762178994194),(392,63228830932999),(400,1823983689890152463),(401,8295815047059198594152083151405088),(402,1753174),(403,8486470661086043594866),(404,1360118426701742121),(405,34714767393886764328940354632340517085829843591202),(406,767611684168065468537604784168),(407,1585333595462623264),(408,113811198943371),(409,6174662673),(410,562985691240464409),(413,309521281802300118143636619296),(414,1751930493898776586),(415,213857293524998),(416,1035941726031044729),(417,70126220897290829648224401),(418,1441187618913452064),(419,1010265461218737063579378515997),(420,1441187618644951072),(421,3367551376800496292246586264113355109792301090),(422,1441187618108055584),(424,9335174030109829619916),(425,62266394842966820676886560),(426,544759813427500077683198574707),(427,5030631855191235327246594361122848),(428,196819494412358),(429,1612415116274950179),(430,1585333595127021600),(431,287),(432,1837523629521862681),(433,14352854937533304455185),(435,4464621020428722692128),(436,1526775254897754184),(438,968374536943755379),(440,9187564043223227007144),(441,827030392408698227366784401425),(442,14228750536),(444,11142108166489272180750),(446,8043748803868984664179),(448,828762947891388531),(450,309519467896949264999437090848),(451,247614002861602096447494873094),(452,284757342565237719271223869472),(453,970600002496104893035108171847),(454,1328580582980009990),(455,252553672137058329290067755014),(456,69823399137573463825432678),(458,1080984316354281584),(461,792372901440317208643156271118),(462,79168528375824),(467,32705024531995672066387165878907675810757480087584),(470,8855473096551423475744),(472,14020606479784984936508),(474,864735114222420015),(475,623994322433215862025000181792),(476,1135024764311175200),(477,1049465170840576134),(478,136905372786896),(479,16616668440122389751175401861950816262),(480,1080992017700995275),(481,12214747190),(482,68723839270944),(483,931007081019790585770514645048),(486,1085461529648586855),(487,1486230763086635018),(491,136354073329753),(494,421967084667289578646179748031015021772834),(495,1486232412488294410),(499,30226060368693591047159840),(501,113813212414094),(502,2072690),(503,297135835857889432578000748568),(505,1837523629521952844),(506,1135007166018027574),(507,6774572422529324577879092353056791),(508,71946777714161043026844189994447618080),(511,1040450275071410199),(513,616564265785070719723181228206),(514,24294293539),(518,309519467896845667362922684448),(519,64474048476163171887400292460202836000),(521,193132550029904561722414415878),(522,206724829847640),(523,139103053766856),(537,8523364149785433104498),(540,132505044328590),(541,123323420671525002253295648),(543,927841588460568591),(546,927847086824210493),(552,1522263958689046546),(553,1522279351851835410),(555,1121528812595175628),(556,9335174032310597722319),(557,53171148233302504850202539672243216390),(558,117112149532786),(559,136903762043084),(561,118211661160562),(564,124829560836968210466340881),(567,8080493645739030790198),(570,43433863675930),(571,247614909260620715815583432710),(573,1080969473349263407),(574,4612136408630050545698),(576,139104395845837),(577,121510733349021),(580,1121528813870301368),(584,1445724207648178236),(586,1441253593973268512),(587,11745460359),(589,10133700622),(593,945856537129066585),(594,7083842484671680348174),(596,13873037025297109516376),(613,1117019166056308870),(615,981897971618807834),(619,511825889608668849076150633834767496839222),(621,1040449725315334286),(623,132505379938511),(632,1819518574713471015),(634,98967791960232),(637,1139543210769096904),(638,132505379938449),(639,810744151738220686),(640,75264118755188602257924300),(644,4612231004564197179424),(645,463901001343385614),(646,1585329197147226129),(652,193520221224992),(653,193520221159456),(654,193519952724000),(655,100617394970796),(657,1859699),(658,1884387),(659,98967590600871),(660,1085495068377948360),(665,8523382166934332252302),(666,9150670557824788324494),(668,9187564022331902058630),(679,1139547610493149365),(680,428),(687,203417369329699),(688,1135039062123610177),(689,120408805597319),(690,13282160193960348811304),(701,1121523865262686420),(702,132505043869805),(718,13429788193594314162220),(721,9150666030035837517881),(722,1121523862846480534),(723,138554573168812),(724,16443531378),(727,950360137830416499),(731,1657386792527921232),(732,1657386792527921200),(734,1657386792259289136),(736,66526292607008),(749,1693419987324829752),(752,1693419988130267224),(755,69521020050157225815228531),(756,10552672603038189617166),(757,1693419988130267192),(759,1711436585663037500),(766,105561237168192),(769,1711436585662906428),(771,921139219441970303187357696050),(772,9335174030110903435433),(773,136905641074802),(774,8523413693231168610470),(777,2147663886),(787,9298280537014675341427),(788,6174736416),(789,1117025214578606248),(791,1085481323206942855),(800,30790016974870),(801,824254949143666803),(805,297137347494716228791800496162),(808,8043753311868605218931),(810,1139547611097399374),(815,9187564043225643262066),(817,68727262289980),(818,413),(819,62128313196576),(824,96722588789153246367678496),(827,8486466158039661658246),(830,14315123789751604543522),(833,15089887040847405711394),(834,3449143),(835,34156139256653304165687328),(836,3514655),(837,3547451),(838,420),(839,416),(840,307042983687456028022492430370),(847,100949475293838794884833294),(848,986407080079843475),(852,3383583),(853,85770027606044),(856,3355787290),(857,3547423),(859,12212194965348715659298),(862,9187564043226314358990),(863,119854888132665),(864,3186983),(867,3350823),(868,19647258394225192691040270),(869,11806479223652350353440),(870,50582836690961),(872,3547439),(874,2271877479334687806636249575604240),(875,11437526296992653131814),(876,3187015),(877,3383607),(880,2147696662),(882,3547447),(884,9298276032309361516649),(887,63225945579546),(888,4026941466),(889,981898531509198990),(890,14362787863),(899,3547457),(900,1441187618443493401),(901,2028471242300489109506482273075206),(902,3318099),(904,810742502202146832),(905,1035908187906162790),(907,824250001341431923),(911,5906235424),(913,3383631),(914,3481935),(915,3514703),(917,8560329705974331482318),(918,3187027),(920,1080944184179867760),(924,3514711),(926,1121528812595183789),(930,105557411684375),(935,1116972981198831736),(940,3449191),(942,297137347494770285183347638311),(946,1121528812594897041),(947,3416427),(948,63228831383590),(952,63779392733266),(958,103915594293390),(959,6174670880),(961,3416435),(962,3449203),(965,414375148330893334),(967,116010826260627),(970,1441187618913443865),(971,1080977167783157775),(972,1441187618644819997),(979,4026941487),(980,1035927981598785704),(981,63228831416362),(982,26391433527334),(983,48384350666774),(993,11806208971939372072977),(1000,43433863675926),(1006,4026875930),(1011,12987624852554332733472),(1014,19647258394225192422604814),(1021,127008761258150),(1026,981863887966445615),(1030,1711436585126035485),(1033,1040455772629557383),(1036,819735405792378934),(1038,864771402066083904),(1040,508942495779250208),(1042,927821796849270862),(1043,8486488680436113793171),(1044,96218677125259),(1046,119856566452358),(1049,309521584070535900715876286496),(1053,8486488679886492393677),(1054,571983612963129057768741535770),(1057,2951834876848168452110),(1061,981897978128367638),(1064,563013182924054570),(1065,1585333594590093344),(1067,1121523315976560841),(1068,126458401448087),(1071,1950127362490630176),(1072,4464621020978478514208),(1082,35737886392352),(1087,1135041810433212531),(1090,175926222979101),(1102,63225609928730),(1105,544971292731113504),(1115,117112015798416),(1117,8117553794013985955987),(1119,36574175408367542557081632),(1120,1441220604597829664),(1130,100953275899579284265820174),(1133,6577274922),(1136,4462672395830501794839656777826438),(1140,9298280537012527595635),(1146,208915598835757),(1147,396360749821411342),(1150,7600923345158597246998),(1158,13208413754460270542886),(1159,76171514199764864320585902),(1161,508942496047562769),(1163,3383599),(1165,10552519474048621871126),(1169,35738154893344),(1170,3355828250),(1172,113255536771095),(1173,64475265903537215234865257122017591328),(1174,9150512907648506642489),(1175,4026916890),(1178,1080980472493310064),(1183,68727060889680),(1188,132505111224486),(1191,63225677144086),(1192,1734183115005916004366),(1194,14630445079),(1195,1585329197415661585),(1197,1441271740412166200),(1201,166029477404686),(1203,124523824041323385426673696),(1206,8892371094903123992721),(1208,1711436585998581813),(1209,63229167198250),(1210,1067479570154676266),(1212,136354072305751),(1216,562985691307720746),(1217,136905372827879),(1218,1044962122311065775),(1219,11745460390),(1220,3514721),(1221,1040450275608019079),(1222,127005875363982),(1223,76171219002299194923122827),(1225,1134987379708313724),(1226,960678044181140015910979174434),(1227,1040449725382910154),(1232,14631305249),(1233,1080977173152145472),(1236,1585329197147611168),(1240,1040432131183337622),(1241,1117010367546597430),(1242,3416445),(1243,2434136759790973803798492227059736),(1244,824241204979908742),(1245,126451555524632),(1246,4169360520860974448654),(1247,9298280537558256320614),(1249,2951834874649145196561),(1250,2072803),(1251,1855545174051389472),(1253,1040432130981970062),(1255,614054529363309102598229131288),(1256,972895731307700371),(1258,1288077325875019805),(1259,126454307012635),(1270,981898531508961418),(1272,1035947773276839975),(1273,119861331747017),(1277,8486322008206566809616),(1280,166029410222094),(1284,136343804387383),(1287,136351119769643),(1290,13208332681418425950255),(1292,1414193508939915290),(1295,139101174210705),(1296,1085481323139809415),(1305,11409670190),(1308,8486470663288824971398),(1309,15975853263563576836110),(1314,1360143716006101039),(1322,1035933475129811008),(1330,544759813907237043329574289551),(1332,819750799357165583),(1337,1630371792168960074),(1339,124528251687765581784162329),(1344,157232310493206),(1345,1040449725517127830),(1350,1657386792527921231),(1358,1288077325875019790),(1364,11806479192864816627729),(1373,8486475169637500305608),(1375,109413756493959),(1379,1288077325875019802),(1384,1504246261309030447),(1385,1121523315976364201),(1386,8560329705974331457736),(1387,1040455772629491847),(1389,1121530463808970968),(1390,1121523865060548665),(1392,101709188136992),(1395,132506990518417),(1397,119859652796471),(1398,1396163716999209010),(1403,1288072926284955665),(1404,11745214507),(1410,37783101295536166142345248),(1427,8523382168583599734931),(1429,9335174030110903435477),(1431,9298280541962477576307),(1432,846849518089030855946956030024),(1435,1657393389933232207),(1436,411078048925822023393198867443441444667426),(1437,136903694131257),(1440,68723839205408),(1448,12618437685380047749184),(1451,1085494518957662409),(1454,1121523315976626377),(1457,106115489833105),(1458,1504253408134668358),(1462,100061531529270),(1464,118761685434439),(1465,106115221397649),(1466,199018182058061),(1467,1040455772025577647),(1473,1612345298024603689),(1474,136905372786893),(1475,132506654998729),(1476,172627352502319),(1477,616566985867709920896671514656),(1478,75264635367604908268863694),(1479,1666395641519685651),(1480,1135007172125237302),(1487,1540294300318351379),(1493,11806479223652350337056),(1495,136905372786769),(1496,24294015011),(1497,111229698818183583326920775),(1498,1711436585461579836),(1499,113811735502894),(1502,132506655072457),(1506,1044962122311327951),(1507,9335174029561080512725),(1510,123616834470152191827386402),(1511,13429788193594314154028),(1514,869295894763380881),(1520,132506990534801),(1521,113812742193227),(1527,117269494144196338226946082),(1529,122105197422654854925770786),(1531,12214255649),(1532,96218408689799),(1538,1049465169229701254),(1546,1396179110161997846),(1547,1117025214578606253),(1552,120410348683342),(1555,788210208669253766),(1556,563012080190619665),(1560,1040455773166624934),(1562,3408064),(1566,16980033590),(1569,1396179110161997862),(1572,1585329197416046624),(1574,792375319291987964199147216928),(1578,127008760782983),(1580,68723839221802),(1581,1121528813870399654),(1587,3506368),(1590,1666395641519857714),(1592,113259361722383),(1597,113260167282715),(1598,131951865233435),(1600,1504264403250921486),(1601,65889556564314830814937128),(1602,927847080649941007),(1609,138554640236716),(1611,12416573609),(1615,16644784217),(1621,138553096110173),(1624,1035927977571672118),(1641,199018853187631),(1642,1121523315976298665),(1646,118761685573767),(1658,11745411211),(1662,128104850071694),(1664,138555177181353),(1667,1080977172481056822),(1668,927841582420713487),(1673,1612351895497400358),(1680,15906234534),(1683,35738154827808),(1685,16980115520),(1693,132506722099345),(1702,569518312424582741825109966982),(1705,126458535051366),(1709,1121530463808970936),(1735,968375087236792467),(1737,563016481593065532),(1742,16913219699),(1745,927840490828922958),(1746,8486430115490425069607),(1747,14631010331),(1749,75264524642109965081100456),(1762,1121523315305357481),(1764,1288059732145324039),(1767,1288055334098911249),(1779,193528609767489),(1780,114363102445583),(1782,2069053383298060412922936460328966),(1787,7674741843357728882828),(1788,113811735830663),(1795,68727060840490),(1796,4362567736),(1799,508942496047685664),(1803,11744403471),(1805,11745411087),(1808,96218408665131),(1811,563012080190742560),(1812,132505043869801),(1813,767614100285683728870908674075),(1819,127005942538415),(1821,96722588789187335254712352),(1827,9150404801458388541468),(1831,75264229273503114548084790),(1833,11141234734),(1839,1121528813870096557),(1846,136905372598441),(1848,1134975280180830263),(1849,1288072927291637782),(1851,828762946549137542),(1855,1121528813870317752),(1856,119861130215447),(1861,4464621008333423632416),(1862,138851822372180542020913183647253517320198),(1864,13872496536164938293303),(1870,594245071879327059109264850984),(1871,138554640236733),(1876,157232310493198),(1880,11585690321745607589935),(1883,19193372694),(1884,1572897),(1897,138555109113945),(1900,106114483200145),(1903,1135039057962598493),(1904,138552827412569),(1905,1121502421430018193),(1908,126450683027543),(1916,10552465437450163191830),(1917,981890834323800221),(1933,199026838945839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387278 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233c0ac8e3b11a1 0x89c13787070062 0x10de138823a82b3 0x109c1b9c4b706e5) (w 0x253c11d82171d02 0x214c1388203041e 0x233c43583e705ae 0x56441588c51102)) (q (w 0x80409385ad0a76 0x15444c487270d12 0x1e4413786e50e0e 0x5660af82270cca) (w 0x17d418a82ab0371 0x5b45f786c30aca 0x42c10e827d0ec6 0x2804100c24b003e))) (q (q (w 0xe6c08d81190557 0x214c10a8475031a 0x23144d08881119e 0x564027808d046e) (w 0x1a244c487070da2 0x16b429d855104de 0x8620acc3ed07fa 0x2eac166886b0576)) (q (w 0x3824101850910a6 0x2d0418d89890e0e 0x564468855104de 0x23144d08881119e) (w 0x33d43a741599056 0x71441e81050206 0x23e418d8a18820b 0x20ca10cc88d10ee)))) (q (q (q (w 0x233c3f48c9f05ca 0xa4e14983248577 0x22c443386cb1165 0x61461842e590fa) (w 0x26c37989ca8737 0x33d413d81888887 0x71401d80e91362 0x2ddc221818a8313)) (q (w 0x25b43e344439bf2 0x148c5bb804f0596 0x111e462882b072e 0x348429a84111291) (w 0x11360e2852316ee 0x154c20d81a5033d 0x10f453b87e8833f 0x13c33282cb0f8e))) (q (q (w 0x20ac2238325089a 0x22944678881118a 0xaea223c3ed02b2 0x110a15dc8d10636) (w 0x2cc2219c3970866 0x1b6439680f708a6 0x10bc277815d03ba 0x25e41ae832f0856)) (q (w 0xc9446788c51056 0x1d4437e86a90866 0xb340c483450e76 0x54c71b8df90f8e) (w 0xaec468831b0a76 0x103402740f7914a 0x234418d82bb01ee 0x56446282a9088e))))) (q (q (q (q (w 0x69416c40f79102 0x1946188bc5096e 0xd741d7821682a7 0xb5c41589791d22) (w 0x80c1a48317119e 0x1b6c4c486fd0f22 0x54c1928aed0dc6 0x22942d6853b0a46)) (q (w 0x220446782d702b2 0xfb407b886b04e2 0x5641e288d082b3 0x233c07b886b05ae) (w 0x13a07bceb91102 0x7ec59c4159848e 0x56623a81588313 0x23420eecc9f0ccd))) (q (q (w 0x232c338831b0146 0x259a051c26f0e0e 0x218210bc25f0862 0x21ac1b382d70526) (w 0x232a149c8cf1196 0x7342de42bb81ee 0x77445241cd884a 0x14bc2dc41dd8576)) (q (w 0x3dc05142bb8a5a 0xb664d988608147 0x3dc0ee80a30525 0x146a051ceb91102) (w 0x10ea07bc42109e6 0x3dc16e868306c2 0x6e45f987ec83bb 0x10ea149c2e105ba)))) (q (q (q (w 0x262407b835d88ee 0x1b0c14988c10e0a 0x3b4087827d020e 0x7744e7427d8636) (w 0x125447c429384d6 0x2d021b3c63f1c6e 0x208c459833f081e 0xf160468087114e)) (q (w 0x10365a088a310f1 0xdca207c33d06c5 0x154438f86b30e4e 0x109c06d837384de) (w 0x7363bb81cc81b7 0x1b8405f85f5171d 0x1a0c19f821d02da 0x20418b87830cfa))) (q (q (w 0xb8c214842d010e 0x15c7078c3505be 0xb1a05fc821058e 0xcac43c42c7884a) (w 0xb5c30f886d102e 0xc5412e83dc8657 0xcfc4ca442b862e 0x1b4420a823700c6)) (q (w 0x3ec12582450f22 0x11d4252866504de 0x18e25f808d0276 0x1d1c14a80f707e5) (w 0x4ec33286e10112 0x199c031442f8c26 0x2241df4063897e 0x184c12c825d0106)))))) (q (q (q (q (q (w 0xd340e6443187ce 0x3f408441cd8dfa 0x46404481508213 0x22cc04685e8869b) (w 0x38dc0278eb11b26 0x248c344868b059a 0x18fc11e855104de 0x203a219c4ed0146)) (q (w 0x18a419789b313aa 0x19942a887470d12 0x364c43c4443864a 0x391c08b8a190432) (w 0x111e13789230d16 0x1ff220bc417047a 0x157c4078803069a 0x3adc37086131df2))) (q (q (w 0x12cc25680e90892 0x1a343c285510d12 0xd341c98416869b 0x110c3a38519096e) (w 0x28c29d84330cca 0x234500434d89da 0x1d1c368832f1162 0x694027866504de)) (q (w 0x15b43fd8325130a 0x10ba1c9c52316ae 0x210443b88f901fa 0x1d1c172832f11be) (w 0xe4c19286650dfa 0x1f9a1c9c52316ae 0x120c1c986650e8e 0x13b4051834d0a06)))) (q (q (q (w 0x18fc051434d82ca 0x105e00f81008727 0xd9a219c4ab0b5d 0xf2420587290e0e) (w 0xddc70d843309d6 0x4145bb81c5022a 0x1d1c0ee88c0820b 0x9f420b43678dfa)) (q (w 0x13c04687d11402 0xc6c08d8119020a 0x210445888f902b2 0xaa4291853b11be) (w 0x416249826f0da2 0x16c0508ae707b1 0x10cc2758d210482 0x91c5bb81c3022a))) (q (q (w 0x6e2050c5230392 0xe360e9801f071a 0x46c08c8963046e 0x56404687d11402) (w 0x9bc36882a90a76 0x102e00f861287b3 0x9cc1e2833f02b6 0x2eac62c87dd17de)) (q (w 0x22cc0fd831b1682 0x1bf41ec88a71046 0x28402743c58cca 0xd3431f8105078a) (w 0xfcc21d40a18146 0x46c0a48133020b 0x23e40ac842f01ee 0x1d1c46f88411162))))) (q (q (q (q (w 0xd362a886890cca 0xb345bb8abf073d 0xd341e283c7009e 0x2841928ad50aaa) (w 0x148c31f86650f22 0x1cac5c340a18146 0x148c0508b570ada 0x203c138812a8143)) (q (w 0x80c5c8412b90ee 0x199437e823d088e 0x4ae137868b0256 0x7dc36a80a501b5) (w 0x1e9c62c81db059e 0x9c41f3831b1182 0x237c420887711f2 0x199437e82e50b5a))) (q (q (w 0x109c1b940db8142 0x21144718436869b 0xb8c36a437390f2 0x2eac47a886d102e) (w 0xdcc2f986cb1182 0x14ac1b280c486e7 0xc100872f0a62 0x85400f811b0232)) (q (w 0x1f445008475046e 0x214c1a68373011a 0x19943ce87470dfa 0x1b4434687850d0a) (w 0x36c206849304de 0x28c29d863f05ca 0x28433286fd0b5a 0x17042138372803f)))) (q (q (q (w 0x19943ce86fd00c6 0x36c206868d0d0a 0x7c192863f05ca 0x16b405086650dfa) (w 0x8ca00fc0a30a76 0x23412981cd122e 0x210445888f1141e 0x235c1554063809e)) (q (w 0x85408d811904a6 0x1f4442984a5046e 0x1b4429d808d02b2 0x286332874704de) (w 0x229c41180bf1159 0x6dc02780630142 0x18e00f85230a76 0x21dc478863f0285))) (q (q (w 0xcfc23a832c8143 0x3e40e9867d0d82 0xa1c6218317062a 0x168c0e588a30406) (w 0x22b441c88d710e6 0x1a3434286650dfa 0xfa45d98b64817f 0x14b42978a8c818b)) (q (w 0x49c460814681b7 0x36c31f812b0656 0x31243338473018a 0x1bf429180a310a6) (w 0x19943ce87770e8e 0x14ec05f85510e4e 0xd24138842a818b 0x24b443383571c12))))))) (q (q (q (q (q (q (w 0x1bf406288a71046 0x2fc34686850cca 0x7c03180a10a76 0x280200fceb90146) (w 0x46c08c8963071a 0xc40ac8c850fa2 0x21f440d853b0552 0x10ea031c26f0da2)) (q (w 0x3dc429816d098e 0x310c0ec832c817f 0x2fc36382d10bd6 0x9c42f988f508fa) (w 0x3141c9888e818b 0x1a34342806310c6 0x19943a387910f3a 0x206c441888d10fa))) (q (q (w 0x20c19e40c58a76 0x51c0ae8ea91502 0x3ae400f80c48257 0x9ac14189ce803f) (w 0x38dc02787a7048a 0x2d0446082cd03b6 0x1ce431f88f90636 0xc9433285510dfa)) (q (w 0x204c3a780b504ce 0x28c00085230552 0x3a4593874e818b 0x69401782b915ae) (w 0x45e28c310ade 0x7dc185402f90ee 0xb4c1df83170287 0x2a74576811b0036)))) (q (q (q (w 0xbc19282a7158e 0x9c434486850d16 0x21dc2a8868d04de 0x28c46f8841018a) (w 0x1b140dc402f8a46 0x31604383210586 0x461882670309 0x31469341b99026)) (q (w 0x89427540c5894a 0x91c04a8377022a 0x2562a8873916ee 0xb7c0628e8d02b5) (w 0x51a062c1fb05c6 0x23043cc83c7075e 0x316442241cb87ca 0x112c0e580c50302))) (q (q (w 0x2e7c3d7849d01f6 0x13c0cf81fb06ee 0x107c276863f012a 0x12fc2e0832f082a) (w 0x9bc36887070a76 0x1ce433287910e8e 0xc9401782a90aa2 0x28c291801f0372)) (q (w 0x9416b8152812b 0xebc2f040c580ca 0x18fc43c85f309ae 0x170419784bf0212) (w 0x1d1c34685ad0a76 0x31419286650f22 0x28c01780950a46 0x283c1a5402f803e))))) (q (q (q (q (w 0xa2402788df1082 0xddc225849c812b 0x10b420a841b028e 0xcbc25f89c7083e) (w 0x19943c887470b82 0x1dc062c5510e72 0x25471384a50632 0x13c41082531c1e)) (q (w 0xaa440981b7072a 0xc9405180010a76 0xbc09a826f0da2 0x31204ac523003e) (w 0x11ac09781d702d6 0x12fc20a86fd0a66 0x3162e086650f22 0x1dc04c8057009d))) (q (q (w 0x85c16f87bd018a 0x42440b887305b2 0x1e4434684bf082a 0xc9404a80a10cca) (w 0x148c051802f026a 0xe0473b402f803e 0x3ae40174095838a 0x223c2f984a8805f)) (q (w 0x12fc3c8841f0c7e 0x6e419286650b82 0xa2c0a940a18a46 0x107c12a8de8818b) (w 0xc9412184bf153a 0x148c13786b3018a 0xbc431888d003e 0x2234051801f0142)))) (q (q (q (w 0x532050ceb9005e 0x3ec13a80810236 0x67c1bb84a1093a 0x90c20f842d0852) (w 0x223425f88831036 0x3ae401885510e72 0x9bc35986d10a46 0x69412440319112)) (q (w 0xc44318255054e 0xc9413784bf0dca 0xbc44680a1026a 0x28c09b8523003e) (w 0xc640c88884803f 0xbe33286fd022e 0xc60be82311071 0x28630982f90dc1))) (q (q (w 0x28407c80f50215 0x31604680568147 0x22ca084c33f17dd 0x4d63cb808d1c4e) (w 0x54e33286fd12b5 0x5ae23a8445125d 0x13c321878f0531 0x12bc0a982cd02d6)) (q (w 0x1a2401b80e91b4e 0xdb402f41538aa2 0x634467804f02d7 0x132c32185e68323) (w 0x17120cfc4b3095e 0x190c02781fb12ea 0x12dc38f841f0996 0x1a240c880e9033e)))))) (q (q (q (q (q (w 0xe2445241918aa2 0x23141eb882b1192 0x7c0c8801f064a 0x4aa0c8c63f10d6) (w 0x17d403f8333042a 0x2324636823b10a6 0x1bf441588c5119e 0x154434486650e8e)) (q (w 0x9c434687850d0a 0x232404680c88257 0x32600f88a50256 0x16b432281910c7e) (w 0xe642e083248257 0xf6c20c841d083e 0x6460028a2109f6 0x1dc04b88050949))) (q (q (w 0x17c6fc804f0322 0x21ac095801f119e 0x4ae710804e812f 0x31b4290861b03f9) (w 0xc3419284b71192 0x1d643c280e901fa 0xb5c138868d050e 0x18fc04b801f119e)) (q (w 0x229416388ca812f 0xc9409485c08323 0xcfc462867c833f 0x72e041814c836f) (w 0x97407c83151bd9 0x10c410186d704b2 0x20d443882711146 0x199437e88ab11a6)))) (q (q (q (w 0x13a0ecc68d0d0a 0x233c0cf816b0322 0x21ca0c8c097003e 0x32604b86450192) (w 0x5b406e833d0141 0x14f45ba838302ba 0x5f412c825d02c6 0x22fc26385570a42)) (q (w 0x199c62481d903da 0x214c06480db084a 0x64404288a5119e 0x1d6433287770e8e) (w 0x25c61a87670d1a 0x164c0aa4085803e 0x148466988cf1196 0xc9446288c907ae))) (q (q (w 0x37c6fc837d009e 0x7c04b8c350ece 0x532064c86b010a 0x3d40db889d03de) (w 0x97418a817d01f2 0x80c36b82b504b2 0x9c445182d71d16 0x233c46582170192)) (q (w 0x199437e808507fa 0x1a3434285510d12 0x622042c63f012e 0x1f5204bc8d3106a) (w 0x70c0b58bf901aa 0xcfc33e40c980be 0xd0406488b281ab 0x1dbc122859c8193))))) (q (q (q (q (w 0x11d4046833f094a 0x37431788b281bb 0x236c3ea83e30792 0x13c0fd82cb19a6) (w 0x16b402f80130192 0x23b4290884511c6 0x1142064cc350ece 0x3d423886830e66)) (q (w 0x17642ea8315062e 0x80c0d5864115da 0x32443c827105ae 0x1c1c37287590f0a) (w 0x211413785210d1a 0x21447688f911c6 0xa4c2ea40c9803e 0x37642088df11ea))) (q (q (w 0x37e0fb85970b0d 0x3740ee85fb139d 0xb9a06ec84111be 0x273c341832501e2) (w 0x180c132826b1b1e 0xb3442088df0baa 0x3b41b141558552 0x19f436a830f067e)) (q (w 0x2d40aa85fb139e 0x237c1138df90e9e 0x76c34687851082 0xa6c0ad41558552) (w 0x1e9c08d811904d6 0x237c0278a0f125e 0x40aa416b9082 0x1e1415480dd1162)))) (q (q (q (w 0xc6c49181db0d1a 0x103c36a40dd9682 0x864167811b0cfa 0x5ac11380dd10ee) (w 0x1a2c3b381db01be 0x1a2439c89890f3a 0x30d45a088cf1246 0x1544332852104de)) (q (w 0x16b446f884111d6 0x7c04280c90636 0x70c60b898681bb 0x4640c081b482ab) (w 0x13c49787a70236 0x1634297821302aa 0x1e7416f82e30bde 0x4c3328b411246))) (q (q (w 0xab20aac31b00be 0x21c44368817050a 0xb7c17188f51962 0x1d6427984ef05ae) (w 0x142449187910f3a 0x17cc18d86650d1a 0x32406e85f302aa 0x8b42ed40c9803e)) (q (w 0x23cc37488f91da6 0xc0206ec6650f22 0xc8c2c78155821a 0x23ac4788bb502d7) (w 0x1e743bb88df1082 0x148414241898cca 0x84c0c988e71d3a 0x14242f784f309de)))))))) (q (q (q (q (q (q (q (w 0x76c0c485f31756 0x37418d8b411182 0x1bf43c8879d0eb2 0x7c06486650d1a) (w 0x2f3c46d4085810a 0x1e3430383030b0e 0xc5418b86830ee6 0x161a064c68d0f0a)) (q (w 0x2b206ec1f70426 0x21d406481df03a6 0x41a0c4c5211246 0x53446d80190092) (w 0x9cc18283030dc2 0x1a0c0c7878d0c0e 0x15443448315062e 0x5320c8c68d0f0a))) (q (q (w 0x3ac22d810700f2 0x19f436a836301da 0x12441a24193831e 0xb740c9419f8b1a) (w 0x34ac447419383b6 0x2f4135830e8357 0x6aa0e1c6e10de2 0x17f42f041d9810a)) (q (w 0x13cc277831f053a 0x206c08885ef12e2 0x19943ce87910be6 0xc143858d928223) (w 0x13bc14e41ed8236 0x3a425185190bc2 0x165400981ed0dc2 0x220c40d811100be)))) (q (q (q (w 0x23d43c88747110e 0x9ac332879d0be6 0x1e4414281f30892 0x1dc4443868d0eb2) (w 0x19942f982ef14aa 0x7c042888d03b2 0x7e1f688d08027 0x17e00981370026)) (q (w 0x20c12e8259077d 0xb340ca408587ce 0x65604e804e8223 0x248a0ecc6bf1245) (w 0x76446741118222 0x4c09b805f0636 0x4e009813680bf 0x766298852f0bdd))) (q (q (w 0x22020f6c2110299 0x4e75c801300be 0x5b42c883e50b6d 0x117c595837480bf) (w 0x36740098b5d170a 0x7be00985230d7a 0x1caa100c3bd0025 0x15ac56d824f0b52)) (q (w 0x80e00981ef0402 0x2ef4108cb8506e9 0x4c10088b70406 0x32ac11e8b8a8407) (w 0x4fc08a84ce8427 0x88c02788d10426 0x260c6498e9f0686 0x121c24583ed05fa))))) (q (q (q (q (w 0x13f4220865f09a6 0x15ac0f782030402 0x8dc10541ef8026 0x148c30642018da2) (w 0x85427c4203838a 0x17406d420b8e86 0x84e0f781d080bb 0x53a10bc25d0691)) (q (w 0x46c14a810f0112 0x23440a088ca8433 0x6da0a0c6650dfa 0x97412c80f9059e) (w 0x1bbc1f384311246 0x234418d882b10d6 0x50446588a500ba 0x5020dbc1ef0426))) (q (q (w 0x5060f781b707da 0x37220dbc2d3042d 0x20ac21842138112 0x21ac17a88cb118a) (w 0x5060a081ef114a 0x13d20f7c2f104ed 0x1c4210bce6d0eca 0x68c10b8e6d0e7a)) (q (w 0x89c0c987e8842f 0x88e462882b0b5a 0x334c13582150d21 0x9bc345808d1712) (w 0x894111804e844b 0x2e0c0648d2701ba 0x16b430c85210312 0x1bf445288c51056)))) (q (q (q (w 0x1d642a886890cca 0x1fa2111c8c90d1a 0x19146ce422583ba 0x4c61a87670446) (w 0x109c10b42238282 0x13f410b422d883e 0x379c23442178f8e 0x75c42f86fd0ea2)) (q (w 0x40e08183268463 0x48608a81211b4d 0xf8437e87091905 0x1b34354837b0992) (w 0x5344e188f71086 0x95c12d80e70242 0x29403f81790462 0x23443f4822d042e))) (q (q (w 0x892073c0130346 0xd72090c8c51056 0x46c0d88101052a 0x6340a68a01017a) (w 0x260437e86a9122e 0x1d4407b81211182 0x1b2412582450182 0x39c027808d03f6)) (q (w 0x124c09180ab0206 0x231441588c90552 0xfb4468831b114a 0x2ae00981410446) (w 0x9b40b6850f051d 0x12dc25e84b901ee 0x1bf43a3879d0e4e 0xdfc3328551070a)))))) (q (q (q (q (q (w 0x23440558325002e 0x2314452822307da 0x4c0a088c91056 0xe845e38650802f) (w 0x23144688147074a 0x23042aa8adc8157 0x2f618d893f0cc6 0xdb40a981270155)) (q (w 0x12f41d340ab8026 0x2dd405e80ab064a 0x1d9c062804f0a42 0x11cc39387390eb2) (w 0x30d437e8747096e 0x1c7c3bf85510d1a 0x4a445288cb0cca 0x504464882b118a))) (q (q (w 0x53a055c0170026 0x1c8c3a886b311aa 0xcec46840c18e8e 0x2314465861907da) (w 0x5c05580131056 0x3d400a87e8802f 0x124c5c68451096e 0x66a00ac44910d6)) (q (w 0x1ccc00a8325089e 0x176405185f108e2 0x14840b180dd18da 0x229443583e704e2) (w 0x1a14464882b118a 0x30d43b3868d0f0a 0x15640fe40158026 0x3a474080fd07de)))) (q (q (q (w 0x148425b847316ea 0x1dfc138843101de 0x229443588cb0e3e 0x232441588c50252) (w 0x1d643c28767002a 0x4c30c868d186a 0x1fa200ac0170282 0x21ac1f688d1066a)) (q (w 0x12ba00ac017002a 0x2e140e7845f10fe 0x5a447482bf002f 0x148c2a58c5b0c7e) (w 0x13b427540ab8ad6 0x37629186bc818b 0x2ae00980150156 0x2304073c2cd03c5))) (q (q (w 0x4860f6880a8207 0x18fc00a412398fa 0x238c10087808253 0x2341298b050b7a) (w 0x1a467a87308283 0x28ec3944153838a 0x10944de8409096e 0xddc21981531c36)) (q (w 0x148c0e2836d16ee 0x13b4241812282a7 0x482091c8d71072 0x235c41c8c7d1dbe) (w 0x58e0e483948243 0x169c110819d0015 0x13ac22a893507f6 0x19c08f80af00b6))))) (q (q (q (q (w 0x154a002c005007a 0x3ac13e400b8866 0x2c0d2895100cf 0x1fc400283c109d6) (w 0x4840b1803f023e 0xc6c364847b0246 0x20e446b89bf03f6 0x148c569853b0552)) (q (w 0x13c04680130ae2 0x54055812902a6 0x142128140800b 0x542aa8153009e) (w 0xd9a002c1290156 0x92c1228e730d52 0xc6c01f86c900ce 0x7ec47981630fe2))) (q (q (w 0x14ec154883911ae 0x100a005c08d0a46 0x2b444d48377096e 0x14b410087290ea2) (w 0x2c21282530282 0x148c4c2804f011a 0x540098129000a 0x80c02a40058156)) (q (w 0x199c06d80230932 0x1ddc32280b7084a 0x412005c3250cca 0x10bc07b80fb052a) (w 0x15641c88d711e6 0x51c1e583e90b11 0x12e425e831b060e 0x199c3388c4901b6)))) (q (q (q (w 0x1d1c37e800b00aa 0x56408b86650eee 0x1461a8767064a 0x17ec09740058156) (w 0xc6c610400b89de 0x22b433286fd0ce2 0x4dc00a80ab000a 0x275c0f64005802a)) (q (w 0x15646988351012 0x1c4c414805903e9 0x2cbc55d40678f9a 0x13b42708629096e) (w 0x11542698aba8157 0x4e415180ca815f 0x47c03684eb027a 0x13dc404406d87aa))) (q (q (w 0x5e4036405580aa 0x2bc0338375014a 0x1354597406d8e26 0x19c03f8054816f) (w 0x4c05788ed00da 0x16942aa80ac80ab 0x1c7c20f806f001a 0x6940dd83d5096e)) (q (w 0x3a438b89b90966 0x2c2006c36d0c26 0x76c0ee406789fa 0x14845a088c101be) (w 0x1f543e487b70f66 0x8d40f4803d00ce 0xd343b3800d00ee 0x199437e8747186a))))))) (q (q (q (q (q (q (w 0xdb405583a100aa 0x2dc0578375104e 0x4c00a80050c7e 0x1c5c0d28a00801b) (w 0x9bc3e886d101d2 0x209c006804f011a 0x238a006c015000a 0x18a425b83f304da)) (q (w 0x156332879d0dfa 0x1b6469810511d9 0x1da41e481a506a9 0x13b4036837f02c2) (w 0x3ec08a829500aa 0x854309814d01d2 0x154434486650e8e 0x1b6346875906b6))) (q (q (w 0x100402a8b9f0215 0x154439c877f0842 0x44202ac0830112 0x23b418d842f0292) (w 0x1a343ac835b11a6 0x1fe1f9838880df 0x2d945cf810b06b2 0x20c02a806f06fe)) (q (w 0x1ce4393806d0112 0x1a343ac835b0aa2 0x5431f800d064a 0xb02006c0050026) (w 0x192c02f405585ee 0x1fbc38484cd179a 0x3124239825d04b2 0x20d447383ad039a)))) (q (q (q (w 0x1d1c37e861911a6 0x1da202fc6650eee 0x1b631484b716e2 0xdec0ef828d1d39) (w 0x230427780df0ba6 0x14843b480ad1682 0x1e1433286fd11e6 0x1094049406f8d1a)) (q (w 0x11240d2806d00de 0x184c0748a390e2e 0x15443938827042a 0xcfc088406d86da) (w 0x235c479831b1256 0x1d1c37e8c491072 0x1b4a037c6650f3a 0x4440ed8261067e))) (q (q (w 0xc6c5a088c101be 0x1bf441c88f30a42 0x2841b040938cca 0x2dd442287f708ee) (w 0x36c25b8521017a 0xd3404984250cce 0x1bc33287770dfa 0x4a403680890106)) (q (w 0x17c61a8767044e 0x4c00a8005001a 0x1fc4076845a80bf 0x94c125824511ae) (w 0x11d43e88237094a 0x1b4402f804f011a 0x34332826f0dfa 0x1c9c34f861280bf))))) (q (q (q (q (w 0x3ba41d6406d8aa2 0xa5446b807e80df 0x184c0a6806d01f6 0x24e2a88689042a) (w 0x1fc09384210045 0xdfc5cf88d702ae 0x8a055c5510e72 0x2ac21280db068e)) (q (w 0xdfc33287770e8e 0x3dc0ec807e8047 0x20c08580230636 0xdfc5cf80930112) (w 0x1ce4332879d0e8e 0x1d641ad806f0aa2 0x3402f83250d1a 0x37c0c9400d800a))) (q (q (w 0x1f945a088c10a42 0x229c113863f1166 0x1a2433286fd1046 0x2802011c5ad0aa2) (w 0x9bc36888a70176 0x534122811b009e 0x15443448613094a 0x30d43b38023009e)) (q (w 0x9ac084405f9156 0x2d041158c590fba 0x21c31f88b30636 0x22ac011804f00be) (w 0x30d43b38823114e 0x17e49486128047 0xb12011c0230029 0x1764132830515c2)))) (q (q (q (w 0x5340748a390892 0x1e142a886890c26 0x464209406f8d1a 0x22cc18d821b0222) (w 0x148403783110c7e 0x89c1b68825007e 0x209c45688231156 0x63c10f86e080df)) (q (w 0xb8418a831708b6 0x383c3f280870102 0x1bc02780571042 0x1bf441188a7002a) (w 0x1be01188ad0cca 0x46c08c83110825 0x22cc18d821b0222 0x208c113805f0252))) (q (q (w 0xc9401188ad1156 0x17e002800d00de 0x13c02b863f0269 0x208c01188ad00be) (w 0x1400a800d114e 0x260a002c015026e 0xc6c16685f1033e 0x9443c8e7f15b6)) (q (w 0x5c1668296801b 0x18fc00681e303ce 0x5e00980dd0026 0x181a011c9fb1401) (w 0xb3c3c680d90a56 0x2bb4050811903aa 0x9c407e8ac7054e 0x1e1434285510d12)))))) (q (q (q (q (q (w 0xa0436a405f8d1a 0x37c5c187651c9e 0x1ef465886271682 0x205c012887907ea) (w 0x1d642d6887110da 0x1b52037c2270d1a 0x37c0ed8089859e 0x1edc5a088c10a42)) (q (w 0x1bf43ea87cd0f92 0x7dc02940938cca 0x238c4b985210312 0x1a343c2875911da) (w 0x82404440ab880a 0x230462c81d903b6 0x1014055831b1682 0x9c404981f50b1a))) (q (q (w 0x1bf42d6861900de 0x1be11386650f3a 0x15dc1dd802d1bed 0x1ff431384b300e6) (w 0x3164476402d804a 0x9c40fd850b00e7 0x3a401184fd005a 0x11d43e8808d022e)) (q (w 0x1b441a6806f009e 0x2dc057837504de 0x22cc06b87e48047 0x8e0118867005b) (w 0x17c18d81d9085d 0x17e332879d01fa 0x3ec14a81cb0215 0x3dc21783f3173e)))) (q (q (q (w 0x21b443c835306fe 0x1d1c1ad805f10e2 0x154439c86890cca 0x4aa037c68d0eb2) (w 0x316403b81a51b4a 0x22cc1388a9d054e 0x8c192806f10ce 0x1a2434287670252)) (q (w 0x5c2a8868d186a 0x1400a80130c32 0xf9c0e688d6802f 0xa540a640238cca) (w 0x15443448213010a 0x21c18b83be80df 0xabc02b8e0f0236 0x15e33286fd036e))) (q (q (w 0x2261f7810f0141 0x21403784730415 0x1d1c02e86671892 0x1a24109802f0cca) (w 0x13bc3ae402f8aa2 0x1fb42cc8c490766 0x94c34380c10042 0xc6c249808d0282)) (q (w 0xdd422a88e08043 0x2cec2f7406f8906 0x1de438389b51182 0x189c2aa8b370f02) (w 0x1bc1b7858f0636 0x148c5ae81c700d6 0x21cc6838021009e 0x219c40b802510f2))))) (q (q (q (q (w 0x4a400b80150c32 0x8600980050a76 0xb3c10481190369 0x3164377817705a6) (w 0x23cc011831b1182 0x199437e883911ae 0x1a24109826f0d16 0xba011c2710aa2)) (q (w 0x109433286fd017a 0x60c7038844805f 0x12dc017406b82fe 0x8c017c66700d6) (w 0x4a4010853b0c32 0x840168013002e 0x3dc1fb40218252 0x21e40a58d07085e))) (q (q (w 0x1d1c433886d102e 0x8e2a887270cca 0x1a14153817d00bd 0x6c209402d8d1a) (w 0x4d408c831b1226 0x208c45988ad054e 0x2a745638045005a 0x1a3434486850046)) (q (w 0x186401083250aa2 0x4a400b80050026 0x21cc68380bc8043 0x199437e802510f2) (w 0xb3c10480d48047 0x230462c86ef05a6 0x235c47983e70636 0x84c33286fd1072)))) (q (q (q (w 0xbc13885510d12 0xc8c0aa402d8046 0x2d040db816a805f 0x22cc456805f83d6) (w 0xb445588a71046 0x19943bb86fd0046 0x5c09480210047 0x5200bc0050026)) (q (w 0x8600b8015826e 0xb60ea817d071d 0x1f1c5b18ee31df5 0x212c0528037806e) (w 0xbd2037c5510d12 0x1be0378085804e 0x2843a380bf003d 0x2294462882b0cca))) (q (q (w 0x72a049c06f119e 0x234405f80a3052a 0x1d1c467882b118a 0xfb42a886890cca) (w 0x24c03788a501f2 0x542049c02710d6 0x229408c882b0036 0x1b840c682b9119e)) (q (w 0x1a142a886890c26 0x9c17a82710d1a 0x1be03780930a76 0x341a049c02710d5) (w 0x2ae013841f077a 0x532037c06f0125 0x1544344889d1c2e 0x17e447c40ad809e))))))))) (q (q (q (q (q (q (q (q (w 0x14c4211815d0bea 0x157c2eb8409067e 0x12bc259844906ee 0x1a343c285510e4e) (w 0x175c2fa88f88163 0xa54385830102da 0x18a420a84230fb2 0x85405884b70e3e)) (q (w 0x18fc056811b0292 0x9c407780f901d2 0x1a343c286650f22 0x312423984f8815b) (w 0x98c02e81750cce 0x28044b181a7041e 0xcfc3a186d30f4e 0x11d410a8ea9052a))) (q (q (w 0x2b402ec08d046e 0xd343a386890da2 0x9c4332855104de 0x9a2046c0f9066e) (w 0x2b625784b308aa 0x1bc07e808d0649 0x1dc17d804e811b 0x1a3430987d10d0a)) (q (w 0xa94046c08d04e2 0x2c40cc86408163 0x1ba046c08d04e2 0x10a046c08d026e) (w 0x10e3d981731db2 0x1fac3ec80410fad 0x10631f80430fee 0x9c4020805d009d)))) (q (q (q (w 0x1b443328747066e 0x1544344821304de 0x3f40778325069a 0xb415c404180de) (w 0xb61388c150232 0x184c37087d10106 0x1a2429d82130082 0x10634686850aa2)) (q (w 0xc4c12881c11b45 0x8bc5ea81730616 0xb3400d802d18e2 0x305415c804518f6) (w 0x9c415286130dc2 0x9bc342868b0082 0x4dc046853b0d1a 0x43c3ef404180de))) (q (q (w 0x21b431f8879017e 0x206401f8027102e 0x219c4c584af08c2 0x19943a38877004a) (w 0x1bc37a80e9004e 0x21e201fc041004e 0x10fc05f87fd143e 0xfc30980a11502)) (q (w 0x19942a887470d12 0x205c436886710ee 0x33d201fc0270082 0x21e2021c57b0a8e) (w 0x1ddc31f857b05d6 0x10c0278ad10e46 0xdbc1bb84611032 0x262c05684b3095e))))) (q (q (q (q (w 0x2ac01388670a76 0xa3c5b2816c8087 0x1c9c25c84bd0932 0xc942a8877f0e3e) (w 0x219c03780e90086 0x2ac012881710da 0x1760208027007e 0x1e2a046c0c316c5)) (q (w 0x4fa050c11709ee 0x31c14888bb07e2 0x30c24181a11032 0x2d7405087fd08de) (w 0x18fc29182e910f2 0x9c0128dc50156 0x6b4230838a8143 0xddc1d483e1095a))) (q (q (w 0x1c942398ad1080e 0x304357851b0a3a 0x2840278d091ce6 0x1bc29d84930086) (w 0x2ac012886d10ce 0x1740208027007e 0xc945b6813a807f 0x104433805d007e)) (q (w 0xfe0378137004e 0x922020c18b0735 0x459380410056 0xc941cb84db010a) (w 0xae01f80e901fa 0x184c03b80710835 0x19425b83970083 0x9c417f4043807e)))) (q (q (q (w 0x1be12a804080bb 0xbb202ec02b00b9 0xca419082890dda 0x4640fd88410f4e) (w 0x12fc2608271182a 0x1a14368806f064a 0x1a3413786130dc2 0x10c01f8027066e)) (q (w 0x10e02e804f0056 0xe42042c9c707e5 0x28629d806509a6 0xa2410e86e705d9) (w 0xa9c3d3817d03aa 0x21c1388c150232 0x1bc260805d009e 0x148c42b80a1064a))) (q (q (w 0x184c3708077008a 0x186434686850056 0xfc01383370086 0xfc01283fe8057) (w 0x102021c02b004e 0x1f7c26087af06ee 0x9403283250086 0xae01f80270056)) (q (w 0x4da020c0270786 0x95415940438056 0x1fa426280f305b6 0xfc467868d0d0a) (w 0x10419280270086 0x315478d804e808b 0xf2402d882d013a 0x136c541899708c6)))))) (q (q (q (q (q (w 0x1c7c3b380e9083e 0xac013868f00de 0x19425b80430082 0x1ba015c03f008a) (w 0x9c19280fd025a 0x1060218041007e 0xfac03b82f50c25 0x9c0218397014e)) (q (w 0x57c01f802b0082 0xfe0a283788057 0x21e2020c8c502e9 0x32c443981fb1c0e) (w 0x234c23e88ec8087 0xabc715817d035e 0x1a140fd804304e2 0x18fc13786d10d1a))) (q (q (w 0x38aa021c0270056 0x24c13882af13e2 0x9bc34286d10086 0x7ec01580270d1a) (w 0x11602781370087 0x20ac020405b8126 0x16c1f688cb11a2 0x106022804f0086)) (q (w 0x17645da84490189 0x29cc18483070792 0x4544388cb110a2 0x1e7443981370087) (w 0x1d9c34687850cca 0x9c43c802b0d1e 0x10457c8850808b 0xac013887310e2)))) (q (q (q (w 0x1140a6813700ee 0x9c2a8868910f2 0x116013886b0c7e 0x114202dc02b0fdd) (w 0x1762ec85d508e2 0xa54399805b0a42 0x1e1407e80f901de 0x1ac13881190d1a)) (q (w 0x164c0fb897280b7 0xb429085d509e2 0x305415c801b020e 0x89c035805b0c26) (w 0x46c34687850d0a 0xa02dc2710232 0x11c4228872f0116 0x17642ea819b0be2))) (q (q (w 0x23cc072852101be 0x9c402d88e71072 0x1a343c287590d0a 0x46c015868f0ece) (w 0x11402081370232 0x1144279836880b7 0xc1c238819b176a 0x214463685d901be)) (q (w 0x1a143ce82710a42 0x1a3c3b3868d0f0a 0x231441581190236 0x19943bb858f021a) (w 0xc1c1ef858880df 0xc041d8877f1892 0x19943ce87470e42 0x163c462868f0ece))))) (q (q (q (q (w 0xdc48688ce810f 0x6cc309807b003a 0x434043829501f2 0x232c468882b0b1e) (w 0x1ddc08d805b1192 0x1d642a886890cca 0x7601580450d1a 0x1cbc01bc9bb00b9)) (q (w 0x22740bf81ff0006 0x1a343c2813704e2 0x16e17a86e08007 0xc046248957011d) (w 0x1ee071810b0d2e 0x1ec02480470b11 0x1d1c2c7810d118a 0x1a3c3b386650eee))) (q (q (w 0x1fdc2a88689029a 0x3e407a822700d6 0x232446586e101de 0x3d407c80ef0006) (w 0x10400e8ac70dc2 0xac02285510d12 0xf8c1e7400383a2 0xe0af8002803b)) (q (w 0x1f6414a8733006d 0xac07e80f901de 0x1e1417f811904e2 0x1ac201bc2710d1a) (w 0x53403b823f03e2 0x9c401b82070d12 0x5bc10c8360806f 0x21b4433843f042a)))) (q (q (q (w 0x154434487bd102e 0x25cc00e88da8083 0x1c84399805d0612 0x1a343c280f1021e) (w 0x236a00ec1190236 0xd40f8803317c6 0x184c03b823f0482 0x1041fe8001003a)) (q (w 0x205c438886b0fbe 0x7601580271962 0xf8c1d58499070d 0x1da4689871f08d6) (w 0x107c26f897311b6 0x90406781f1034a 0x1dc00c843f047e 0x74370814d15ee))) (q (q (w 0x154434686890eb2 0x21c44368cb10f7a 0xc0158027006e 0x9c09b82f48033) (w 0x8141f6898e803b 0xadc166834f0efa 0x1dc11f8241034a 0xac34686850c26)) (q (w 0xce0018019003a 0xd3c66e86310c55 0x170c1898c0519fa 0x9040f880590fba) (w 0x5341928077047e 0x1544370868901fa 0xf0a01ac02b004e 0x640198041804e))))))) (q (q (q (q (q (q (w 0x2dcc64b808c8033 0x9041e6823e8067 0xcc3fe8ea900ee 0xdc43885510d12) (w 0x203a019c02b004e 0x1df435584970a72 0xadc166834f16e6 0x1dc120823f034a)) (q (w 0xde34686130d0a 0x11621e8099019d 0xd408b801d006d 0xc00c80330082) (w 0x234c23e8d528033 0x38ac0be89f1035e 0x7ec01382af04e2 0x9bc368868d0d0a))) (q (q (w 0x142c464401d8056 0x246a019c149026e 0x1a240fd8033026e 0x13c00e802b0aa2) (w 0x373c1ce86e0806b 0x13c2a88689006a 0x39cc09b88a4806b 0x7401985510d12)) (q (w 0xaf201bc02b03f6 0xdc21e8be10b1a 0x7401581fb0066 0x15041bb824c8067) (w 0x98c0ef88c9114a 0x1eb409b86d3041e 0xc9403b8081067a 0x5340c082b101d2)))) (q (q (q (w 0x11d449786e1158e 0xd40528033124a 0x1a343448759003a 0xac2d683370aa2) (w 0x1e9a00ec04f03f6 0x29a2019c26b063a 0x28046898d091c52 0x40201ac04f004e)) (q (w 0x1f4421d807f08ee 0x1c8431f83cf10f2 0x46c08c886b052a 0x19943a3881710da) (w 0x7ec438897307c6 0x219a01bc02b004e 0xdc23a805117c2 0x1d6436880350362))) (q (q (w 0x1a3413788db0b1a 0x13c0fd8cb112e6 0x9c015801d10e2 0x9c00e8040804f) (w 0xe0af80030032 0x20c0a6804d1901 0x334c0928a148033 0x9e27b880c803b)) (q (w 0x9a015cad70e61 0x89c04f40278b1e 0xde0e2804e806b 0x13a020c09b009d) (w 0x309c02740478122 0x1361138daa8093 0x13a028c22711f9 0x89c48740598ac6))))) (q (q (q (q (w 0x1ee66a804e80bb 0x13a03fc4ff009d 0x1ea402740839362 0x22e28f804e810f) (w 0x13a046c2f3009d 0x261c027408f8662 0xee01d804e8123 0x13a049c2ff009d)) (q (w 0x1540274045808a 0x2664c6804e80ab 0x13a04ac095009d 0xc009402b8056) (w 0x26e3a28c14809f 0x276298852b0ba9 0x2b1c00d817d01a9 0x232a04fca9d054e))) (q (q (w 0x2bc1ba40a59c4e 0x2202053c45f165e 0x7843ca40ab8006 0x199437e87f705aa) (w 0x74c0be83dc815b 0x21d46218317062a 0x27413786e51246 0x2be138868d0f0a)) (q (w 0x2c633286fd0205 0x9bc35980190145 0x12b205dc5510e4e 0xe64046802908be) (w 0x5ec02f4029832a 0x20744c987130e62 0x17e33287770dfa 0x2d0405c802f0fdd)))) (q (q (q (w 0x6dc056858f066a 0x27433287770dfa 0x1ac346878504e2 0x1f840778092805f) (w 0x74402f8007005e 0xc0148271013a 0x4027868d0f0a 0x17ec0ea867c800f)) (q (w 0x2b1c1538aed067e 0x223c52a81f301be 0x1b9435982a91036 0x274347876704de) (w 0xa6346878504e2 0xefc29080df0c0d 0x46c01682cf0f0e 0x2a745638aed067e))) (q (q (w 0x9bc37286b301fa 0x9c404e868f0ece 0x6dc017c68d0f0a 0x17e33286fd00d6) (w 0x65c62c8c4d005d 0x17c41c88e711e6 0x1b9433286fd0052 0x24a014c27104de)) (q (w 0x9c40e8802901fe 0xaa400180070472 0x34aa003c04f0c32 0x55462440298006) (w 0x222443e858f0176 0x1d1c40d8887111e 0x8a017c6650eee 0x744017804f0552)))))) (q (q (q (q (q (w 0x1a343c28271013a 0x248a003c0070006 0x1864290819115d6 0x1a343c28271013a) (w 0x199437e81b70c8a 0x232c41580031192 0x8e003804f0052 0xaa402d806f11a1)) (q (w 0x8c00388cb1192 0x1f32003c0031d72 0x334a011c8ed1852 0x29540fc8a450b62) (w 0xbe15488871112 0x6bc52283391885 0xba02dc2710f4e 0x1d6413786d10006))) (q (q (w 0x1c34787670d1a 0x7ec02d8072805f 0xbc0e8805f84e2 0x9bc36886e5000e) (w 0x12dc15080b2800f 0xb2017c0650142 0x2a74563811b0036 0x8e400dc2a701fa)) (q (w 0x14ec50480ae805b 0xa8428687b280df 0x19405084b70fe2 0xecc180406596ba) (w 0x26a462480190146 0x1d1c017887d151a 0x9bc35986650eee 0x222440d85510e4e)))) (q (q (q (w 0x4c00d823916ba 0xc44788890b1e 0x1c29d85230552 0x9bc37286b303a2) (w 0x1a343c28271013a 0x8600180208037 0xaa401080650059 0x1acc33287470a46)) (q (w 0x2bc16a826f0dca 0x1c00d806f0a76 0x4034802a800f 0x1e0af80068037) (w 0x22240ba81d1111d 0x1c001881b1106 0x27403580568057 0xb6346878504e2))) (q (q (w 0xc2017c47d11e5 0xb4017403182fe 0xc40e88271013a 0x1e1413786d10056) (w 0x1e9a016c0070d1a 0x1b4401682af007e 0x344003827104de 0x1b94345802d0056)) (q (w 0x2202003c00704de 0xb6001802b826e 0xbe00180070055 0xcea01fc1a9015a) (w 0x1e740ec861900d6 0xcd43f8831b0cca 0xfc02781a9000e 0x5c40174007805e))))) (q (q (q (q (w 0x242003c0070006 0x117c244402f834a 0x1342cf860903ca 0xfe2b5854d1306) (w 0x622026cbaf0e3d 0x1b9462180af02fa 0x274347876704de 0x15e346878504e2)) (q (w 0x310a029c14300a5 0x9bc3728039005e 0x324029402f800e 0x1d64137868b0a42) (w 0x9c404e868f0ece 0x14e169868d0f0a 0x186432285ad0fde 0xbc16a8007009e))) (q (q (w 0xa401782d50fb2 0xb346ad402f87da 0xdc40d286111886 0xe4291807b0a9a) (w 0x1b9401783ed0ad6 0xbe027800704de 0x29540fd81af0039 0x1d9c3ac881b110e)) (q (w 0x1e14138809d0d1e 0x18fc464401d8d1a 0x9bc3728c43035e 0x1b4402d4039805e) (w 0xb543f7826f0dca 0x1914001801d0072 0xfa01cc3ed005e 0xaa40178039138a)))) (q (q (q (w 0x12a017c04f000e 0xe613786b300f2 0x1c34370811908a1 0x26dc04f818f01de) (w 0x37c2ec809b1706 0x295444785f90bf6 0x1acc40d82ef110e 0x1d9c3ac826f0dca)) (q (w 0x9c404e86190d1e 0x15a01fc68d0f0a 0x12e33286fd1182 0x14e422805311d9) (w 0x31640f88d01010d 0xaa401f804b00a6 0x13c13886190b5a 0xfe0018007005e))) (q (q (w 0x743d3864919a5 0x1a3c3b382ef14aa 0x1b9401f805f04e2 0xbc001826f0da2) (w 0xfe016801d82be 0x12e01f802f0159 0x74001813715d5 0x12c33286fd1182)) (q (w 0x20ec22b401d807e 0x3ae400e403f89be 0x39c621401d8006 0x1b942918c5b034a) (w 0x74027802b04de 0xae001802f000e 0x2ba025c3d10831 0x14ec01780b11ce2)))))))) (q (q (q (q (w 0x13c00e80070056 0x93c770405382be 0x7400388c1009a 0x1bf4029802b009e) (w 0x842026c02f0cca 0x39fc6ad8bbd0c16 0x13c0268057859a 0x594029801d000e)) (q (w 0xbf43ea404d8056 0x17429188c10f86 0xc02b86650dfa 0x13402e85230056) (w 0xaa400e802f000e 0xac0018171009e 0x158200ec86b000f 0x644693402b8542))) (q (q (w 0xbe2c2855b0b62 0x70a026c0071879 0xfd418d80431706 0x218c0268879003a) (w 0x21cc43688170006 0x21c4332879d1962 0x1a343c28759000e 0x106200ec68f0ece)) (q (w 0x12dc22f83d100e2 0x2400080490d42 0x7446ce801d009e 0x1a841648a648087) (w 0xac440404d88c2 0x3a408a89b9009a 0x1dc0208613029a 0x1acc00480030086)))) (w 0x13c00e81d104de 0x87 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14698537099),(1,193),(2,927847088636043296),(3,55),(4,136903090692231),(5,20771560760823302639370857688104050722),(6,5111783787106088913473427139379232),(7,98967590600851),(8,657604719695413264),(9,2031808),(10,927847084005531680),(11,927847084072640544),(12,12323713132859117273099),(13,72544072590573730496643118),(14,1080990366620868640),(15,14630748274),(16,13824958496),(17,76170812786576019994189856),(18,119309226369078),(19,208915598811165),(20,2072640),(21,76171182054775546408607790),(22,933952),(23,33067857354168633489655298937249944360530261327904),(24,1360219033223684131),(25,68727194689583),(26,648596970684858415),(27,127005875298350),(28,53878217383947),(29,1950149901203800086),(31,75264524637602519310827727),(32,113809051181102),(33,72544035647539383932141600),(34,1085481321864765486),(35,79724190720046),(36,657603620183785518),(37,986402681496641678),(39,248),(40,7600923284684316868630),(42,1121496923871535150),(44,120408805269550),(46,76171514199764864320585775),(49,69823067006094944661667872),(51,72845602916039513204678792),(53,16912359459),(54,508954591950536718),(58,76473745654660274002067534),(63,810742502202130478),(65,1040432131183132718),(66,1020185906974168608247900405792),(67,1035927981263224878),(68,4560665745252789777623767330758668033391329290),(69,100617394946094),(71,113811064447022),(74,69822255308798567058923566),(75,6125857183550587315178940731351084),(76,127005875093550),(82,8855419008823190741024),(83,5111783787106052186673450977951859),(84,62126769504273),(85,1785920),(88,623997044324473712984405319712),(91,9298280541962410467443),(94,792356888744470838525288783904),(102,127005874454574),(105,193521630511121),(111,199019994038317),(112,4462657536921223530864991035064458),(134,1657386792527913033),(137,594269254011501892914012143648),(152,623997044287575753677516210291),(153,123623216985037856403734538),(155,1794162),(170,1010270297844469834767580037213),(173,247607654820317868644488200210),(175,33),(179,8486367028261734055978),(194,91819019944070),(195,9187514493733734596722),(200,20605468108575070027442318021306368032),(209,9187564036076602826866),(213,12885917760),(220,8523413695980551921847),(222,747785607533313108377456795690),(223,7896138809285666750528),(232,2072816),(235,1441220604597764128),(236,208915598712892),(245,563012082002829344),(247,1121514516997644435),(258,11544125578),(262,968387731620257906),(266,43435876941838),(276,1044962120432017454),(311,432),(316,9187496482082192269426),(317,100617327632498),(319,1134986275297140752),(330,224852409802758),(333,255045873156951779398740230154),(335,118757322833991),(336,113809185431598),(349,202317723639856),(357,3689641574558494621713),(384,1837537374155546696),(400,1823983689890152463),(402,1753174),(404,1360118426701742121),(413,309521281802300118143636619296),(415,213857293524998),(421,3367551376800496292246586264113355109792301090),(422,118202801848337),(424,9335174030109829619916),(431,287),(442,14228750536),(452,284757342565237719271223869472),(458,1080984316354281584),(467,32705024531995672066387165878907675810757480087584),(474,864735114222420015),(475,623994322433215862025000181792),(476,1135024764311175200),(478,136905372786896),(481,12214747190),(487,1486230763086635018),(501,113813212414094),(502,2072690),(506,1135007166018027574),(508,71946777714161043026844189994447618080),(517,21442624339975),(540,132505044328590),(541,123323420671525002253295648),(555,1121528812595175628),(556,9335174032310597722319),(558,117112149532786),(559,136903762043084),(570,43433863675930),(571,247614909260620715815583432710),(576,139104395845837),(577,121510733349021),(589,10133700622),(594,7083842484671680348174),(623,132505379938511),(640,75264118755188602257924300),(657,1859699),(658,1884387),(659,98967590600871),(660,1085495068377948360),(679,1139547610493149365),(680,428),(702,132505043869805),(777,2147663886),(788,6174736416),(810,1139547611097399374),(817,68727262289980),(818,413),(819,62128313196576),(827,8486466158039661658246),(836,3514655),(837,3547451),(838,420),(839,416),(857,3547423),(859,12212194965348715659298),(872,3547439),(901,2028471242300489109506482273075206),(905,1035908187906162790),(907,824250001341431923),(911,5906235424),(915,3514703),(924,3514711),(926,1121528812595183789),(940,3449191),(947,3416427),(959,6174670880),(961,3416435),(981,63228831416362),(982,26391433527334),(1038,864771402066083904),(1040,508942495779250208),(1043,8486488680436113793171),(1046,119856566452358),(1064,563013182924054570),(1067,1121523315976560841),(1068,126458401448087),(1120,1441220604597829664),(1169,35738154893344),(1170,3355828250),(1175,4026916890),(1194,14630445079),(1195,1585329197415661585),(1209,63229167198250),(1220,3514721),(1225,1134987379708313724),(1233,1080977173152145472),(1242,3416445),(1244,824241204979908742),(1256,972895731307700371),(1270,981898531508961418),(1273,119861331747017),(1280,166029410222094),(1305,11409670190),(1322,1035933475129811008),(1337,1630371792168960074),(1364,11806479192864816627729),(1385,1121523315976364201),(1440,68723839205408),(1448,12618437685380047749184),(1466,199018182058061),(1496,24294015011),(1499,113811735502894),(1520,132506990534801),(1527,117269494144196338226946082),(1529,122105197422654854925770786),(1531,12214255649),(1562,3408064),(1581,1121528813870399654),(1587,3506368),(1602,927847080649941007),(1624,1035927977571672118),(1664,138555177181353),(1673,1612351895497400358),(1693,132506722099345),(1702,569518312424582741825109966982),(1742,16913219699),(1799,508942496047685664),(1811,563012080190742560),(1833,11141234734),(1839,1121528813870096557),(1846,136905372598441),(1876,157232310493198),(1884,1572897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387278 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1364478a5514e5 0x28cc102819d0261 0x199437e88c1059a 0x344c290802e80a7) (w 0x13402988e311da 0xe54729806b034a 0x2430c80030002 0x1a3c3b3868d0eb2)) (q (w 0x2433b83c91b3a 0x10c027801d03a2 0xf3c2798956805f 0x136447804d0f7e) (w 0x1f5412f808501a5 0x552029c74711c6 0x163c18d81eb03b2 0x1c84026802300a6))) (q (q (w 0x1ddc3a3806b0266 0x1a3c3b386650f3a 0x9bc359814d0236 0x8c1ca88ca8047) (w 0xbc03b82a10082 0xff40018043064a 0x13c00e81d10012 0x44a011c3ed003b)) (q (w 0x21e400e804f0c32 0x8e00380030046 0x124017c08f0115 0x2409b8279041a) (w 0x8c027801d0a4a 0xcec18d81d88087 0x2ec4332879d11a2 0x2ac465868f0ece)))) (q (q (q (w 0x4dc02186770792 0x8c1f680090c32 0x20b2011c04f003a 0xac05540438082) (w 0x741f68023026e 0x2f40058662803b 0x21e418d8b4103d6 0x205c33286fd0c7e)) (q (w 0x21ac012887310da 0x13c003800310c6 0x248c054827e8017 0x2541668d9d0036) (w 0x148c04c82a10082 0x2c00480cd03a2 0xfb4005c04f003a 0x6c08988788037))) (q (q (w 0x13c00580030c32 0x7404c801b800e 0x3a401d826e8047 0x8c021827b0106) (w 0xdc00581370012 0x57c00e801b009e 0x6e6a689ec8017 0x1ada00ec955029d)) (q (w 0xc2c2ca83cf04d6 0x8e06f89730b16 0x340401181f1010d 0x1d9c0eb831b03b6) (w 0x1bf443c83f50d16 0x1954137868f0072 0x218c0128cb10cca 0x1c438886d102e))))) (q (q (q (q (w 0x1ef41e180030026 0x1c00583fd008a 0x9432a800c8047 0x218c00583fd0026) (w 0xf0c01180070006 0x27441ba400d800e 0x28ca011c0b708be 0x2edc33b801b00c2)) (q (w 0x7bc4dc401b8c7e 0x106442c807f07a6 0x134c21a83eb0e7a 0x2edc005801b06a2) (w 0xc941af801c8037 0x6c03b863f06a2 0xff4005800300ea 0x1204006804f00aa))) (q (q (w 0x3841dc401b8016 0x106c20f843d02f2 0x19dc1d184e309d2 0x10e400184570046) (w 0x6c6ce80010092 0x345db800b009e 0x7421a804a803b 0x76005801b1b3a)) (q (w 0x2edc0c2849b0e2d 0x3400d8d9d0002 0x120c070402b80ee 0x1f5a01cc36b023a) (w 0x184c34480f11d52 0x5e419280390aa2 0x400184570046 0x1cf40f7800e8073)))) (q (q (q (w 0xe41b78435007e 0x7403b82a10056 0x13c00d8d9d00aa 0x61a00dc00d0016) (w 0x39b4007401d88ba 0x9ec00e84df0e7a 0xbc41681370346 0x13c00481370346)) (q (w 0x3e006800b0036 0x8a472984110779 0x3c01b804f0ad6 0x2e0af800b001a) (w 0x208436883150695 0x36129826f1c1e 0x1b44194400f83f6 0x9bc70788210322))) (q (q (w 0x2fdc43688171962 0x218c027861907da 0x2c0fd88730006 0x3200dc00710f2) (w 0x7ec713801b0a76 0x2fdc436881710c6 0x2c00388730006 0xb2c5f087bc801b)) (q (w 0x21b440b89730b1a 0x218c1e1887117ee 0x1c00581fb0006 0x148c32a805c8037) (w 0xff400d83c3004a 0x3402780070016 0x7ec42881aa801b 0xe540058003110e)))))) (q (q (q (q (q (w 0x4006804f0012 0x7ec14d87ac8037 0x2d404088e3003b 0x129418b8e27012e) (w 0x20843688289076e 0x1c001826f1c1e 0x6c31f800b04a6 0x340278009072a)) (q (w 0x96055801b8002 0x1ddc15d80810039 0x464492401d8cca 0x25a015c00b04e6) (w 0x12941448317003a 0xc1298e0f1042 0x9bc368800b000e 0x6c012802b1196))) (q (q (w 0x2ac052801e8037 0x6e00d800b026e 0x13ac1bb844916a1 0xf24241811d037a) (w 0x163c01385890ffe 0xc9431f81bf111e 0x2ac42b81b90002 0x222400d800d0a46)) (q (w 0x30d44da876703f6 0x1b442a887390006 0xb4027800b04de 0x94c15d800e803b) (w 0x1c0008395001f 0x19943bb853b0012 0x2c13786d10062 0x1c007401f809e)))) (q (q (q (w 0x19943bb853b0016 0x1b44018801f1196 0x6c00e800b04de 0x1402007c15f001a) (w 0x12dc38f841f0902 0x13c007800300ea 0x19da00dc63f07fa 0x10f421a80350046)) (q (w 0x16342e2801d8012 0x59c40e89730792 0x7e0008009110e 0x464c98aa90021) (w 0x1eac4768aa90f99 0x10f4008801d0792 0x25ca00ec1fb0012 0x1bf438980110afa))) (q (q (w 0x1712008c1fb0cca 0x8e0fd89730b1a 0x24bc190840b067d 0xc6c5f9815b17de) (w 0x20d446980331682 0x4405a802311da 0x1bf40fd801f003a 0x3400480030cca)) (q (w 0x6c005804f001e 0x15f43e340018002 0x23444648aa912e6 0x3c33286fd03f6) (w 0x6c00580010156 0x397c22c865c8003 0x2b4c29385a1077a 0x27cc294852318b6))))) (q (q (q (q (w 0xff403a854f0c7e 0x34ec3df40098ad6 0x2c0018a0100fa 0x1f52008c26f0da2) (w 0x211447182cb1a76 0x69400580110162 0x13c2b5852318b6 0x13c00180010012)) (q (w 0xfe2000c00f001a 0x234418d8b4103b2 0x30d413789b503f6 0x4dc00380030156) (w 0x57c005800107da 0x2600a88628003 0x1c001801710c5 0xc004400b8002))) (q (q (w 0xa7a004c001000e 0xed403680e9096e 0x321443e80510cce 0xc02006c0010006) (w 0x163c08683a70112 0x11cc00c8029111e 0x1ce43b3875916ea 0x1a343bf86890e4e)) (q (w 0x1c7c3a38777186a 0x221c52a86650aa2 0x2224441881b019a 0x186400089a310fa) (w 0x268c00680030026 0x400580031112 0x4001800b000a 0x4002802c8017)))) (q (q (q (w 0x2c002c0090006 0x82004c0031d72 0x11c033400b8002 0x1efc40e836f007a) (w 0xd3441380a7016e 0x4dc02a863f00b2 0x24000887d1102 0x13c003800310c6)) (q (w 0xc9426083888013 0x206c44081370012 0x43f0887d1106 0x260058003110e) (w 0x1c2c23c8a550ba5 0x18a421d84f90846 0x11dc09b873f0e3e 0x220419f82950f06))) (q (q (w 0x2624076811b022e 0x14423a8c35042a 0x21f4441881b18ce 0xc3f08001190a) (w 0x218a004c0090016 0xc000800700c6 0x3ae4002800b0012 0x6)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h29 h31 h45 h48 h53 h55 h59 h61 h76 h79 h88 h95 h97 h112 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2387278 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3947,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1052,Z1965,Z2981⟩,⟨⟨(R u15 Z314 15),(R Z4069 u45 45),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1288,(R u98 Z2148 98),Z3327⟩,⟨Z536,(R Z1446 u76 76),Z2364,Z3616⟩,⟨(R u18 (R u1 Z838 1) 18),Z1764,(R u53 Z2710 53),Z3832⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),(R u48 Z2013 48),Z3091⟩,⟨⟨(R Z348 u79 79),Z4101,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1329 82),(R (R Z2195 u47 47) u59 59),Z3434⟩,⟨(R (R Z667 u79 79) u93 93),(R u29 Z1510 29),(R u53 Z2499 53),Z3670⟩,⟨(R u82 Z914 82),(R Z1795 u97 97),Z2794,Z3875⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4013,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2056,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u1 Z423 1),Z4122,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1381,(R u48 Z2230 48),Z3498⟩,⟨Z723,Z1624,(R (R Z2619 u55 55) u59 59),Z3745⟩,⟨Z952,(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z3904⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4033,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1205,Z2103,(R u63 Z3265 63)⟩,⟨⟨Z491,Z4150,Z491,Z491⟩,Z1411,(R u125 Z2308 125),Z3577⟩,⟨(R u15 Z785 15),(R u34 Z1715 34),Z2664,Z3799⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),Z2946,(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),(R (R Z1983 u47 47) u55 55),Z2992⟩,⟨⟨(R u15 Z318 15),Z4075,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u18 Z1299 18),(R u98 Z2157 98),Z3337⟩,⟨(R (R Z560 u76 76) u79 79),(R u29 Z1464 29),(R Z2376 u112 112),Z3620⟩,⟨(R u82 (R u65 Z864 65) 82),Z1769,(R (R (R u53 Z2724 53) u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3996,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1130,(R u48 Z2025 48),(R Z3096 u59 59)⟩,⟨⟨Z378,Z4107,Z378,Z378⟩,Z1341,Z2205,Z3460⟩,⟨Z678,Z1539,Z2541,Z3688⟩,⟨Z924,(R u34 Z1801 34),(R Z2802 u117 117),Z3882⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4017,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1186,Z2064,Z3195⟩,⟨⟨(R u65 Z437 65),(R Z4127 u45 45),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1392 u95 95) u123 123),(R u48 Z2236 48),Z3536⟩,⟨(R u15 Z735 15),(R Z1631 u31 31),Z2636,Z3759⟩,⟨Z963,Z1852,(R (R Z2911 u88 88) u128 128),Z3910⟩⟩,⟨⟨⟨Z276,Z4039,Z276,Z276⟩,(R u29 Z1241 29),(R Z2115 u97 97),(R u63 Z3269 63)⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,Z1415,(R u125 Z2322 125),Z3582⟩,⟨Z791,(R u98 Z1735 98),Z2673,Z3805⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),(R u125 Z2956 125),(R (R Z3930 u45 45) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3960,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1088 18),Z1991,Z3004⟩,⟨⟨Z329,Z4079,Z329,Z329⟩,(R u18 Z1306 18),Z2166,Z3353⟩,⟨Z588,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u48 Z2448 48),Z3637⟩,⟨(R u82 Z901 82),Z1779,(R u53 Z2756 53),Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2031 48),Z3117⟩,⟨⟨(R Z404 u88 88),Z4112,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1355,(R Z2220 u123 123),Z3465⟩,⟨Z700,Z1546,(R u34 (R u18 Z2561 18) 34),Z3704⟩,⟨Z936,(R u34 Z1812 34),Z2872,Z3886⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4023,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1190,(R Z2086 u45 45),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z447 65),(R Z4132 u45 45),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1398,Z2247,Z3543⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1655 u95 95) u128 128),(R (R Z2645 u119 119) u123 123),Z3764⟩,⟨Z970,Z1880,Z2922,Z3915⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,(R u29 Z1248 29),(R u34 Z2125 34),(R u63 Z3273 63)⟩,⟨⟨(R u15 Z519 15),Z4163,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1424,(R u48 Z2342 48),Z3591⟩,⟨(R u48 Z796 48),(R u98 Z1740 98),Z2681,Z3813⟩,⟨Z1023,(R u98 Z1938 98),Z2965,(R Z3936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),Z3071⟩,⟨⟨Z336,Z4091,Z336,Z336⟩,(R u82 Z1322 82),Z2179,Z3397⟩,⟨(R u29 (R u15 Z630 15) 29),(R u29 Z1503 29),(R u48 (R Z2458 u47 47) 48),Z3644⟩,⟨(R u82 Z907 82),Z1790,Z2767,Z3866⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4009,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1176 u88 88) u95 95),Z2043,(R Z3121 u123 123)⟩,⟨⟨(R u1 Z411 1),Z4117,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2224 48),Z3491⟩,⟨Z719,Z1617,(R u98 (R u82 Z2587 82) 98),Z3722⟩,⟨Z941,(R u98 Z1827 98),(R Z2881 u55 55),Z3899⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4028,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1197,Z2094,(R u125 Z3212 125)⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,Z1403,(R (R Z2271 u76 76) u112 112),Z3564⟩,⟨(R u48 (R u15 Z781 15) 48),(R u34 (R u1 Z1666 1) 34),Z2653,Z3787⟩,⟨(R u18 Z974 18),(R (R Z1901 u97 97) u117 117),(R (R Z2938 u59 59) u61 61),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4049,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1265,(R u34 Z2134 34),Z3319⟩,⟨⟨(R u15 Z529 15),Z4167,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1433,(R Z2354 u45 45),Z3596⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),Z1751,Z2696,Z3827⟩,⟨(R u29 Z1037 29),(R u98 Z1948 98),Z2971,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3949,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1071 u93 93) u117 117),Z1971,Z2989⟩,⟨⟨(R u15 Z315 15),Z4071,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u18 Z1290 18),(R u98 Z2151 98),Z3328⟩,⟨Z554,(R u29 Z1452 29),Z2365,Z3617⟩,⟨(R u18 (R u1 Z840 1) 18),Z1765,(R u53 Z2719 53),Z3835⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3993,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),(R u48 Z2016 48),(R Z3092 u59 59)⟩,⟨⟨(R Z352 u79 79),Z4103,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u82 Z1331 82),(R (R Z2196 u47 47) u59 59),Z3437⟩,⟨(R (R Z668 u79 79) u93 93),Z1513,Z2512,Z3680⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1796 u97 97),Z2795,Z3878⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4014,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2058 u112 112),(R u125 (R (R Z3175 u93 93) u117 117) 125)⟩,⟨⟨(R u1 Z424 1),Z4123,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1389 u95 95) u123 123),Z2231,Z3500⟩,⟨(R u15 Z725 15),(R Z1628 u31 31),(R (R Z2620 u55 55) u59 59),Z3749⟩,⟨Z960,(R u98 Z1839 98),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3906⟩⟩,⟨⟨⟨Z244,Z4035,Z244,Z244⟩,Z1208,Z2106,(R u63 Z3266 63)⟩,⟨⟨Z492,Z4151,Z492,Z492⟩,Z1412,(R u125 Z2310 125),Z3578⟩,⟨(R u48 (R u15 Z786 15) 48),(R u34 Z1719 34),Z2665,Z3800⟩,⟨(R u18 Z986 18),(R u34 Z1911 34),Z2947,(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3957,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),(R (R Z1984 u47 47) u55 55),Z2994⟩,⟨⟨Z319,Z4076,Z319,Z319⟩,(R u18 Z1302 18),(R u98 Z2158 98),Z3339⟩,⟨(R (R Z561 u76 76) u79 79),(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2378 u112 112),Z3632⟩,⟨(R u82 (R u65 Z866 65) 82),Z1770,(R (R (R u53 Z2726 53) u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3997 u45 45),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1132,(R u48 Z2026 48),Z3111⟩,⟨⟨Z388,Z4108,Z388,Z388⟩,Z1343,Z2211,Z3462⟩,⟨Z680,Z1540,(R u34 (R u18 Z2551 18) 34),Z3691⟩,⟨Z926,(R u34 Z1802 34),(R Z2804 u117 117),Z3883⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4019,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1187,Z2067,(R Z3198 u61 61)⟩,⟨⟨(R u65 Z441 65),(R Z4129 u45 45),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2240 48),Z3538⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1644,(R (R Z2641 u119 119) u123 123),Z3760⟩,⟨Z964,(R u53 Z1855 53),Z2912,Z3911⟩⟩,⟨⟨⟨Z281,(R Z4040 u45 45),Z281,Z281⟩,(R u29 Z1242 29),Z2117,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u15 Z513 15),Z4156,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1418,(R Z2324 u111 111),Z3585⟩,⟨(R u48 Z793 48),(R u98 Z1736 98),Z2678,Z3806⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),(R u125 Z2957 125),(R Z3932 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3981,Z88,Z88⟩,(R u18 Z1089 18),Z1997,Z3015⟩,⟨⟨Z330,Z4081,Z330,Z330⟩,Z1311,Z2170,Z3375⟩,⟨Z590,Z1500,(R u48 Z2450 48),Z3639⟩,⟨(R u82 Z902 82),Z1780,(R u53 Z2757 53),Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1153 u31 31) u55 55),Z2034,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z405 u88 88),Z4113,(R Z405 u88 88),(R Z405 u88 88)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3467⟩,⟨Z709,(R Z1548 u93 93),(R u98 (R u82 Z2577 82) 98),Z3706⟩,⟨Z937,(R u34 Z1813 34),Z2875,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4024 u45 45),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1191,(R Z2089 u45 45),(R u125 Z3208 125)⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1399,Z2252,Z3545⟩,⟨Z777,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R Z2646 u119 119) u123 123),Z3765⟩,⟨(R u18 Z971 18),Z1882,(R (R Z2933 u59 59) u61 61),Z3916⟩⟩,⟨⟨⟨Z288,Z4046,Z288,Z288⟩,(R u29 Z1254 29),(R u34 Z2128 34),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z522,Z4164,Z522,Z522⟩,Z1425,(R u48 Z2343 48),Z3593⟩,⟨Z817,(R u98 Z1742 98),Z2682,Z3817⟩,⟨(R u29 Z1025 29),(R u98 Z1942 98),Z2966,(R Z3937 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3987,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1108 82),(R (R Z2009 u111 111) u119 119),Z3085⟩,⟨⟨Z342,Z4095,Z342,Z342⟩,(R u82 Z1323 82),Z2185,Z3399⟩,⟨(R u29 (R u15 Z632 15) 29),(R u29 Z1504 29),(R u48 (R Z2459 u47 47) 48),Z3651⟩,⟨(R u82 Z909 82),Z1791,Z2768,Z3868⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4010,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2044,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4118,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1369,Z2226,Z3493⟩,⟨Z720,Z1618,Z2594,Z3724⟩,⟨Z948,(R u98 Z1828 98),(R Z2883 u55 55),Z3900⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4030,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1199,Z2097,Z3221⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,Z1404,(R (R Z2272 u76 76) u112 112),Z3572⟩,⟨(R u15 Z782 15),(R u34 (R u1 Z1668 1) 34),Z2654,Z3789⟩,⟨(R u18 Z981 18),(R (R Z1903 u97 97) u117 117),(R u125 Z2943 125),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4065,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1277,(R u34 Z2135 34),Z3321⟩,⟨(R u15 Z530 15),Z1438,Z2361,Z3613⟩,⟨Z830,Z1752,Z2697,Z3829⟩,⟨(R u53 (R u29 Z1038 29) 53),Z1955,Z2972,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3950,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1074 u93 93) u117 117),(R (R Z1979 u47 47) u55 55),Z2990⟩,⟨⟨Z316,Z4072,Z316,Z316⟩,(R u18 Z1293 18),(R u98 Z2152 98),Z3333⟩,⟨Z558,(R u29 Z1453 29),Z2374,Z3618⟩,⟨(R u82 (R u65 Z859 65) 82),Z1766,(R (R (R u53 Z2721 53) u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3994,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1126 u88 88),(R u48 Z2019 48),(R Z3093 u59 59)⟩,⟨⟨Z353,(R Z4104 u45 45),Z353,Z353⟩,(R u82 Z1332 82),Z2198,Z3452⟩,⟨(R (R Z670 u79 79) u93 93),Z1515,(R (R Z2537 u97 97) u117 117),Z3684⟩,⟨Z917,Z1799,Z2799,Z3880⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4015,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1184,(R Z2059 u112 112),Z3177⟩,⟨⟨(R u1 Z426 1),(R Z4125 u45 45),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1390 u95 95) u123 123),Z2233,Z3505⟩,⟨(R u15 Z726 15),(R Z1629 u31 31),Z2624,Z3756⟩,⟨Z961,(R u98 Z1840 98),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3907⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4036,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1235,(R Z2112 u97 97),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4152,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1413,(R u125 Z2319 125),Z3579⟩,⟨(R u48 (R u15 Z787 15) 48),(R u34 Z1726 34),Z2670,Z3801⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),Z2948,(R Z3928 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3958,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),Z1985,Z2995⟩,⟨⟨(R u15 Z320 15),Z4077,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3341⟩,⟨(R (R Z563 u76 76) u79 79),(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2379 u112 112),Z3633⟩,⟨(R u18 Z891 18),Z1777,Z2753,Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3998 u45 45),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1135,(R u48 Z2028 48),Z3112⟩,⟨⟨(R Z400 u88 88),Z4110,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1344,(R (R Z2217 u111 111) u123 123),Z3463⟩,⟨Z694,Z1541,(R u34 (R u18 Z2557 18) 34),Z3697⟩,⟨Z934,(R u34 Z1810 34),Z2859,Z3884⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4020,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1188,Z2074,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z443 65),(R Z4130 u45 45),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1394,(R u48 Z2241 48),Z3540⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R Z1653 u88 88) u95 95),(R (R Z2642 u119 119) u123 123),Z3762⟩,⟨Z966,(R u53 Z1868 53),Z2920,Z3912⟩⟩,⟨⟨⟨Z282,Z4042,Z282,Z282⟩,Z1245,(R u34 Z2119 34),(R u63 Z3271 63)⟩,⟨⟨(R u15 Z517 15),Z4157,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1420,Z2329,Z3586⟩,⟨Z794,(R u98 Z1737 98),Z2679,Z3809⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),Z2958,(R Z3933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3982,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),Z3016⟩,⟨⟨Z332,(R Z4083 u45 45),Z332,Z332⟩,(R u82 Z1316 82),Z2172,Z3380⟩,⟨Z618,(R u29 Z1501 29),(R u48 (R Z2456 u47 47) 48),Z3641⟩,⟨(R u82 Z903 82),Z1781,(R u53 Z2761 53),Z3861⟩⟩,⟨⟨⟨Z139,Z4005,Z139,Z139⟩,(R (R Z1154 u31 31) u55 55),Z2040,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z406,(R Z4114 u45 45),Z406,Z406⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3488⟩,⟨Z711,(R Z1551 u93 93),(R u98 (R u82 Z2583 82) 98),Z3716⟩,⟨Z938,(R u34 Z1814 34),Z2878,Z3896⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4026,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1192,Z2091,(R u125 Z3210 125)⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1400,Z2257,Z3546⟩,⟨(R u15 Z778 15),(R (R (R Z1657 u88 88) u95 95) u128 128),Z2647,Z3773⟩,⟨(R u18 Z972 18),Z1887,(R (R Z2934 u59 59) u61 61),Z3917⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4047,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1259,(R u34 Z2131 34),Z3317⟩,⟨⟨(R u15 Z524 15),Z4165,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1427,(R u48 Z2344 48),Z3594⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2690,Z3823⟩,⟨(R u53 Z1027 53),(R u98 Z1943 98),Z2968,(R Z3938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3988,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),Z3086⟩,⟨⟨Z345,Z4097,Z345,Z345⟩,(R u82 Z1325 82),(R (R Z2191 u47 47) u59 59),Z3415⟩,⟨Z651,(R u29 Z1507 29),(R u48 (R Z2460 u47 47) 48),Z3661⟩,⟨(R u82 Z910 82),Z1792,Z2779,Z3873⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4011,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R (R Z1178 u88 88) u119 119),Z2047,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u1 Z420 1),Z4120,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1370,(R u48 Z2228 48),Z3495⟩,⟨Z721,Z1620,(R (R Z2615 u55 55) u59 59),Z3726⟩,⟨Z950,(R u98 Z1829 98),(R Z2884 u55 55),Z3901⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4031,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1200,Z2100,(R Z3229 u128 128)⟩,⟨⟨Z469,Z4148,Z469,Z469⟩,Z1406,(R (R Z2274 u76 76) u112 112),Z3574⟩,⟨(R u15 Z783 15),(R u34 (R u1 Z1669 1) 34),Z2655,Z3793⟩,⟨(R u18 Z982 18),Z1905,(R u125 Z2944 125),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4067,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1283 u93 93),(R u34 Z2137 34),Z3323⟩,⟨(R u15 Z531 15),(R Z1441 u76 76),Z2362,Z3614⟩,⟨(R u18 (R u1 Z833 1) 18),Z1754,Z2699,Z3830⟩,⟨(R u53 Z1039 53),Z1958,Z2977,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3951 u45 45),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R (R Z1982 u47 47) u55 55),Z2991⟩,⟨⟨(R u15 Z317 15),Z4073,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u18 Z1297 18),(R u98 Z2154 98),Z3335⟩,⟨(R (R Z559 u76 76) u79 79),(R u29 Z1455 29),Z2375,Z3619⟩,⟨(R u82 (R u65 Z862 65) 82),Z1768,(R (R (R u53 Z2722 53) u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R u48 Z2020 48),(R Z3094 u59 59)⟩,⟨⟨Z377,Z4106,Z377,Z377⟩,Z1337,Z2200,Z3456⟩,⟨Z671,Z1538,(R (R Z2539 u97 97) u117 117),Z3686⟩,⟨Z922,(R u34 Z1800 34),(R Z2801 u117 117),Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4016,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1185,(R Z2063 u112 112),Z3194⟩,⟨⟨(R u65 Z434 65),(R Z4126 u45 45),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1391 u123 123),(R u48 Z2235 48),Z3506⟩,⟨(R u15 Z729 15),(R Z1630 u31 31),Z2630,Z3758⟩,⟨Z962,(R u98 Z1841 98),(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z3908 u45 45)⟩⟩,⟨⟨⟨Z275,Z4038,Z275,Z275⟩,(R u29 Z1236 29),(R Z2114 u97 97),(R u63 Z3268 63)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4154,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1414,(R u125 Z2321 125),Z3581⟩,⟨(R u48 Z790 48),(R u34 (R Z1729 u2 2) 34),Z2671,Z3803⟩,⟨(R u82 Z999 82),(R u34 Z1918 34),(R u125 Z2955 125),(R Z3929 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3959,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1087 18),Z1988,Z3003⟩,⟨⟨Z323,Z4078,Z323,Z323⟩,(R u18 Z1305 18),(R u98 Z2163 98),Z3352⟩,⟨Z574,(R (R (R u29 Z1471 29) u31 31) u61 61),(R u48 Z2446 48),Z3635⟩,⟨(R u18 (R Z900 u2 2) 18),Z1778,(R u53 Z2755 53),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1141,(R u48 Z2029 48),Z3113⟩,⟨⟨(R Z402 u88 88),Z4111,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1349,(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨Z695,Z1542,(R u34 (R u18 Z2560 18) 34),Z3703⟩,⟨Z935,(R u34 Z1811 34),Z2871,Z3885⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4022,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1189,Z2080,(R Z3200 u61 61)⟩,⟨⟨(R u65 Z446 65),(R Z4131 u45 45),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1395,(R u48 Z2242 48),Z3542⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R Z1654 u88 88) u95 95) u128 128),(R Z2644 u123 123),Z3763⟩,⟨Z967,(R Z1874 u45 45),Z2921,Z3914⟩⟩,⟨⟨⟨Z283,Z4043,Z283,Z283⟩,(R u29 Z1247 29),(R u34 Z2122 34),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u15 Z518 15),Z4162,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1421,(R u48 Z2341 48),Z3589⟩,⟨(R u48 Z795 48),(R u98 Z1739 98),Z2680,Z3810⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R Z2962 u123 123),(R Z3934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1095 18),(R Z2006 u111 111),Z3017⟩,⟨⟨Z333,Z4088,Z333,Z333⟩,(R u82 Z1319 82),Z2174,Z3385⟩,⟨(R u29 (R u15 Z621 15) 29),(R u29 Z1502 29),(R u48 (R Z2457 u47 47) 48),Z3642⟩,⟨(R u82 Z906 82),Z1789,(R u53 Z2762 53),Z3864⟩⟩,⟨⟨⟨Z158,Z4006,Z158,Z158⟩,(R (R Z1155 u31 31) u55 55),Z2041,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4116,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1366 u31 31) u59 59),Z2223,Z3489⟩,⟨Z718,Z1606,(R u98 (R u82 Z2586 82) 98),Z3719⟩,⟨Z940,(R u98 Z1826 98),(R Z2880 u55 55),Z3898⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4027,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1196,Z2093,(R u125 Z3211 125)⟩,⟨⟨(R u65 Z452 65),Z4145,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1401,(R Z2270 u112 112),Z3553⟩,⟨(R u15 Z780 15),(R u34 (R u1 Z1663 1) 34),Z2652,Z3786⟩,⟨(R u18 Z973 18),Z1893,(R (R Z2935 u59 59) u61 61),(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z300,Z4048,Z300,Z300⟩,Z1264,(R u34 Z2132 34),Z3318⟩,⟨⟨(R u15 Z525 15),Z4166,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1429,(R u48 Z2345 48),Z3595⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1746,Z2691,Z3826⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u98 Z1944 98),Z2969,(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3989,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),Z2011,Z3087⟩,⟨⟨(R Z347 u79 79),Z4099,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u82 Z1328 82),(R (R Z2193 u47 47) u59 59),Z3424⟩,⟨Z653,(R u29 Z1509 29),Z2488,Z3665⟩,⟨(R u82 Z912 82),(R Z1794 u97 97),Z2793,Z3874⟩⟩,⟨⟨⟨Z194,Z4012,Z194,Z194⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2053,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u1 Z421 1),Z4121,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1375,(R u48 Z2229 48),Z3496⟩,⟨Z722,Z1623,(R (R Z2616 u55 55) u59 59),Z3742⟩,⟨Z951,(R u98 Z1836 98),Z2897,Z3903⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4032,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1202,Z2102,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z484 u2 2),Z4149,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1407,(R (R Z2275 u76 76) u112 112),Z3575⟩,⟨(R u48 (R u15 Z784 15) 48),(R u34 Z1714 34),Z2656,Z3794⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),(R u125 Z2945 125),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4068,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1286 u93 93),(R u98 Z2145 98),Z3325⟩,⟨Z532,(R Z1444 u76 76),Z2363,Z3615⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,(R u53 Z2707 53),Z3831⟩,⟨(R u53 (R u29 Z1043 29) 53),Z1959,Z2978,Z3946⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
