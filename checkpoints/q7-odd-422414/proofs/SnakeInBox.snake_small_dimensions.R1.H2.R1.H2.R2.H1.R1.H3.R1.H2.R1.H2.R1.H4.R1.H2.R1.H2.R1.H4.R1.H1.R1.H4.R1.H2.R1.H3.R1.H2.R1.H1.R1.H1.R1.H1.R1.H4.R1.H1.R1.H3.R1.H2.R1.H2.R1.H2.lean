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
private def s2387278 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241279043) (lf 90119) (lf 90119)) (lf 96218677297294) (lf 5973385299) (lf 3449251)) (node (lf 96216999387275) (lf 35737953558581) (lf 6241820701) (lf 3227973)) (node (lf 10470252682) (lf 1679561) (lf 9150666052578913616040) (lf 3277173)) (node (lf 56628003266567) (lf 7315496973) (lf 68727597867061) (lf 131951865233436))) (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 16443416725) (lf 3359007)) (node (lf 936836693155217544) (lf 136901614297257) (lf 1859683) (lf 3408215)) (node (lf 19193315342) (lf 118211393167559) (lf 139104396091597) (lf 3408255)) (node (lf 1384489) (lf 1504246261309063238) (lf 66528305946681) (lf 1335397))) (node (node (node (lf 5033287691) (lf 133057014022256) (lf 5033287691) (lf 5033287691)) (lf 4094074931) (lf 118761685827734) (lf 3408175)) (node (lf 1220629) (lf 8389140541) (lf 56631493189671) (lf 3473761)) (node (lf 4362346513) (lf 5973352521) (lf 132507057856721) (lf 126453501706256)) (node (lf 368683) (lf 62127843434513) (lf 2072701) (lf 11677769774))) (node (node (lf 112710479126669) (lf 31339772796951) (lf 119311374647496) (lf 3391803)) (node (lf 5838659591) (lf 35738222010417) (lf 62129454243881) (lf 3457387)) (node (lf 1384611) (lf 647243) (lf 16443662515) (lf 15435874328)) (node (lf 12684992683) (lf 1080978823225868432) (lf 1056893) (lf 136351656640566)))) (node (node (node (node (lf 1204359) (lf 13825253454) (lf 1204359) (lf 1204359)) (lf 35737416622125) (lf 7852466261) (lf 3383707)) (node (lf 113811198713999) (lf 66524279136281) (lf 139103053652125) (lf 3162439)) (node (lf 103914654638235) (lf 1876173) (lf 199018853187626) (lf 3375481)) (node (lf 88859811120682653817520134) (lf 13758980237) (lf 112434676557187076642734132) (lf 11677319203))) (node (node (node (lf 10134610055) (lf 16107044965) (lf 10134610055) (lf 10134610055)) (lf 63225475784723) (lf 48934106488855) (lf 3490079)) (node (lf 3422740499) (lf 1116994424628740264) (lf 133056209641634) (lf 3539287)) (node (lf 2214797329) (lf 118210990497927) (lf 1135039063399366828) (lf 3539327)) (node (lf 3825606697) (lf 114912858300615) (lf 13872528070710125068344) (lf 16107462768))) (node (node (node (lf 13624254603) (lf 138554706460786) (lf 13624254603) (lf 13624254603)) (lf 7852204085) (lf 5973401673) (lf 3162419)) (node (lf 98966516703378) (lf 68723839311925) (lf 1612345298024710182) (lf 3162467)) (node (lf 12886220944) (lf 14564270279) (lf 16175136976) (lf 138548129792016)) (node (lf 96218878664843) (lf 5436416017) (lf 14020102025498287898684) (lf 133052584837166))) (node (node (lf 1140973579) (lf 1396146674501730326) (lf 6241804363) (lf 3522875)) (node (lf 118209782145159) (lf 11806492703664302850080) (lf 108807456308923179341512744) (lf 3244397)) (node (lf 1482921) (lf 113813212455051) (lf 16309313747) (lf 16912449560)) (node (lf 15906349229) (lf 63227623530515) (lf 8658034753) (lf 117660629778496)))) (node (node (node (node (lf 1335443) (lf 133054732320846) (lf 1335443) (lf 1335443)) (lf 35737416622097) (lf 14564368595) (lf 3490065)) (node (lf 927820697673220230) (lf 66524816023593) (lf 6241853473) (lf 3440975)) (node (lf 8117414157133615939732) (lf 56630151028807) (lf 8389533805) (lf 3187075)) (node (lf 127005875314855) (lf 15906611405) (lf 139104933028053) (lf 12885426211))) (node (node (node (lf 13355901063) (lf 16643981413) (lf 13355901063) (lf 13355901063)) (lf 92487031301390908245950482) (lf 1540278906820018198) (lf 3227941)) (node (lf 10403094675) (lf 172627352502314) (lf 893029) (lf 3440987)) (node (lf 270353) (lf 127008023044231) (lf 62129722695761) (lf 10939924496)) (node (lf 11342766217) (lf 114363102478478) (lf 136905641107641) (lf 16644333688))) (node (node (lf 11476885643) (lf 12685058227) (lf 8120901717) (lf 3359031)) (node (lf 1677910023) (lf 139101174472885) (lf 127558852821190) (lf 3506535)) (node (lf 811043) (lf 15638077641) (lf 64329148424243) (lf 11677319192)) (node (lf 3288703019) (lf 114912858316945) (lf 16980484317) (lf 12214362166))) (node (node (lf 3154239499) (lf 101717107859607) (lf 23220338762) (lf 3375425)) (node (lf 117659959222406) (lf 106115490054304) (lf 132506789404873) (lf 3375473)) (node (lf 1876149) (lf 5436448843) (lf 1099011914909499570) (lf 100066027552796)) (node (lf 26941189349415) (lf 102158438002440724053245970) (lf 3162371) (lf 131954281152576)))) (node (node (node (node (lf 2617368583) (lf 15369683030) (lf 2617368583) (lf 2617368583)) (lf 35737416572945) (lf 14832836821) (lf 3277079)) (node (lf 114909770817679) (lf 106115288719541) (lf 1585317652275527712) (lf 3244369)) (node (lf 2214780943) (lf 56630687883271) (lf 8389500973) (lf 3416479)) (node (lf 127005875298439) (lf 44535523139655) (lf 9298276040562678857908) (lf 13825761358))) (node (node (node (lf 1138699) (lf 131956831289446) (lf 1138699) (lf 1138699)) (lf 819754100241744018) (lf 118211661586583) (lf 3162407)) (node (lf 12013756563) (lf 1548349) (lf 1941733) (lf 3318163)) (node (lf 2214830097) (lf 1646665) (lf 13577380161132188991568) (lf 113259361976336)) (node (lf 15637749897) (lf 5436465229) (lf 136905573990584) (lf 105564793733166))) (node (node (lf 9887797121270329483274) (lf 16443187381) (lf 8120901657) (lf 3506487)) (node (lf 3691175955) (lf 139100905971869) (lf 127008761233574) (lf 3342697)) (node (lf 1859747) (lf 1663051) (lf 1666395641519685682) (lf 13825064984)) (node (lf 3288702989) (lf 132505178579089) (lf 1139544861982818492) (lf 15369420854))) (node (node (lf 5301723143) (lf 828762948696850582) (lf 1024093) (lf 3522881)) (node (lf 48932092911641) (lf 614467) (lf 136905372803273) (lf 3539313)) (node (lf 56628003282983) (lf 7315529805) (lf 66528306159669) (lf 117658213859356)) (node (lf 1360113478899417102) (lf 133055269994707) (lf 3260675) (lf 14362001475))))) (node (node (node (node (node (lf 155655) (lf 16643981379) (lf 155655) (lf 155655)) (lf 11745443982) (lf 6241820755) (lf 3482023)) (node (lf 113809185431691) (lf 35737953558569) (lf 8389369933) (lf 3260741)) (node (lf 10403070090) (lf 1745097) (lf 7315677259) (lf 3309941)) (node (lf 56628540137479) (lf 14027432139) (lf 66528305913909) (lf 133051376877596))) (node (node (node (lf 10134560903) (lf 138552827412566) (lf 10134560903) (lf 10134560903)) (lf 3691421747) (lf 9003002018649834406036) (lf 3408159)) (node (lf 1204243) (lf 136902151184565) (lf 7718363235) (lf 3424599)) (node (lf 1318945) (lf 127007486189767) (lf 139104396091565) (lf 3441023)) (node (lf 3288670247) (lf 1504246261309063182) (lf 66527500640313) (lf 15435874339))) (node (node (node (lf 5033517067) (lf 136355548954736) (lf 5033517067) (lf 5033517067)) (lf 7852171315) (lf 118211594469526) (lf 3457327)) (node (lf 46732801122323) (lf 8389107765) (lf 1612345848116297798) (lf 3490145)) (node (lf 106113677893777) (lf 7047094345) (lf 132506990739664) (lf 131951059927056)) (node (lf 3154468875) (lf 7583965261) (lf 14020102025498824900700) (lf 15369355310))) (node (node (lf 112711552966797) (lf 30239992635415) (lf 136354006221012) (lf 3440955)) (node (lf 5838921751) (lf 11806492703664571351088) (lf 66527500755017) (lf 3506539)) (node (lf 1417379) (lf 5302214667) (lf 134706483716307) (lf 16107044888)) (node (lf 11611234445) (lf 1728595) (lf 8658067521) (lf 138550679928886)))) (node (node (node (node (lf 1335431) (lf 15369617486) (lf 1335431) (lf 1335431)) (lf 62125695688749) (lf 5973385237) (lf 3244301)) (node (lf 113811198697611) (lf 35737953542169) (lf 138553297895628) (lf 3211591)) (node (lf 103914654638221) (lf 1876181) (lf 199018852991018) (lf 3424633)) (node (lf 100617059377319) (lf 14832771277) (lf 139104933028083) (lf 11678277678))) (node (node (node (lf 11208351879) (lf 16108003440) (lf 11208351879) (lf 11208351879)) (lf 3691405331) (lf 1540279456911474758) (lf 3522847)) (node (lf 5570224147) (lf 1116998273120764072) (lf 1876069) (lf 3211609)) (node (lf 4362346521) (lf 127008023109831) (lf 1080994217999302828) (lf 9663873040)) (node (lf 7046832169) (lf 114912858267791) (lf 13872528070709319761976) (lf 16241279011))) (node (node (node (lf 10403045515) (lf 138555109113976) (lf 10403045515) (lf 10403045515)) (lf 7852236853) (lf 8120901719) (lf 3277107)) (node (lf 116560313360530) (lf 68723839311917) (lf 128108608643239) (lf 3309923)) (node (lf 319523) (lf 15638012103) (lf 132506990739664) (lf 10469212184)) (node (lf 95669055742114) (lf 7583965201) (lf 16980549869) (lf 136351119769646))) (node (node (lf 3154255887) (lf 1396146124410372118) (lf 190221686292554) (lf 3178813)) (node (lf 100065692762246) (lf 106115557171361) (lf 108807751456828358694338600) (lf 3309933)) (node (lf 1876137) (lf 113263389532298) (lf 16309313715) (lf 10469269532)) (node (lf 15906218125) (lf 7718232147) (lf 1056881) (lf 12885729344)))) (node (node (node (node (lf 89070240874630) (lf 136353267253326) (lf 89070240874630) (lf 89070240874630)) (lf 62126769446959) (lf 14832804051) (lf 3277077)) (node (lf 927837190347636870) (lf 66524816023577) (lf 8657805393) (lf 3457359)) (node (lf 8117414157133615939724) (lf 56630687899719) (lf 7584194637) (lf 3219847)) (node (lf 100617059360903) (lf 15906480269) (lf 139104933028021) (lf 12886237248))) (node (node (node (lf 13356032135) (lf 16644874360) (lf 13356032135) (lf 13356032135)) (lf 100617462112403) (lf 119311441748167) (lf 3260709)) (node (lf 10403111059) (lf 21072674866) (lf 958565) (lf 3473755)) (node (lf 532513) (lf 963883583378350214) (lf 62129722695729) (lf 95667175669776)) (node (lf 15637749927) (lf 114363102445710) (lf 136904835801273) (lf 16912449571))) (node (node (lf 13624369291) (lf 16443154611) (lf 5973385241) (lf 3408183)) (node (lf 3691192343) (lf 106115557073053) (lf 127558852821158) (lf 3178857)) (node (lf 1368227) (lf 15638143177) (lf 63228563054643) (lf 12214255640)) (node (lf 4094009387) (lf 132505178595529) (lf 16980484285) (lf 113261912113206))) (node (node (lf 5301723147) (lf 100617327796375) (lf 1810525) (lf 3408193)) (node (lf 48930482233367) (lf 12953551008) (lf 132506789404841) (lf 3457393)) (node (lf 1026919682631073954) (lf 6241755211) (lf 2007157) (lf 105563585773596)) (node (lf 26941189349391) (lf 133605092925651) (lf 3187075) (lf 133053792796736)))) (node (node (node (node (lf 4764852231) (lf 126458199326806) (lf 4764852231) (lf 4764852231)) (lf 62126769446953) (lf 16443449557) (lf 3375385)) (node (lf 7674566190327676371080) (lf 136901614297269) (lf 1585337443753328672) (lf 3162451)) (node (lf 19193397270) (lf 98530627489893313900199942) (lf 68727060930637) (lf 3539325)) (node (lf 6715398561535624495238) (lf 44535523139599) (lf 2039929) (lf 14362001443))) (node (node (node (lf 1006739467) (lf 133056342933606) (lf 1006739467) (lf 1006739467)) (lf 1089970077883973778) (lf 118761685926086) (lf 3211559)) (node (lf 14161240211) (lf 4362575925) (lf 2007269) (lf 3375457)) (node (lf 4362346525) (lf 5436416071) (lf 13577380161132188991536) (lf 117657408552976)) (node (lf 1044936279962468488) (lf 5436465225) (lf 136904768684216) (lf 11677491246))) (node (node (lf 86321394720907) (lf 16443220149) (lf 103972048106303450790821912) (lf 3522871)) (node (lf 5838659603) (lf 139100905906333) (lf 1908841) (lf 3359083)) (node (lf 434217) (lf 5302231115) (lf 1666395090623021106) (lf 14362001432)) (node (lf 7315267629) (lf 132505178546321) (lf 3129472) (lf 126456051843126))) (node (node (lf 43433863536647) (lf 101167352037526) (lf 761885) (lf 3547567)) (node (lf 48932092846089) (lf 680003) (lf 136905372803241) (lf 3391859)) (node (lf 56628540153895) (lf 5436448781) (lf 68727329415253) (lf 10469810204)) (node (lf 1360113478899384334) (lf 117661972979858) (lf 3293443) (lf 1876035))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449603) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745411214) (lf 7852433491) (lf 3514795)) (node (lf 96216999387271) (lf 35737953558553) (lf 8389369885) (lf 3293509)) (node (lf 10478164998020239958036) (lf 1876169) (lf 7315480619) (lf 3342709)) (node (lf 88858040197222780681601030) (lf 14832738507) (lf 112434528969722038816768052) (lf 136349911810076))) (node (node (node (lf 11208302727) (lf 15435874405) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 1761367) (lf 3440927)) (node (lf 1543675923) (lf 136902151184553) (lf 106994141352965631956762658) (lf 3473751)) (node (lf 2214830105) (lf 113812943986823) (lf 132507057627309) (lf 3473791)) (node (lf 3825541159) (lf 1504246261309030414) (lf 13872528070710125199448) (lf 15436374118))) (node (node (node (lf 10403029131) (lf 138554572243056) (lf 10403029131) (lf 10403029131)) (lf 4094107701) (lf 1777753) (lf 3522863)) (node (lf 10182981059645284720658) (lf 8389107757) (lf 1612345848116297766) (lf 3514795)) (node (lf 10805805200) (lf 7047159881) (lf 16175169768) (lf 133050571571216)) (node (lf 385067) (lf 5436448785) (lf 14020102025498824900668) (lf 126455514972206))) (node (node (lf 918828892453707914) (lf 1396146674501828646) (lf 136354006221000) (lf 3473723)) (node (lf 84023517546404981246148614) (lf 11806492703664571351072) (lf 66527500754985) (lf 3539307)) (node (lf 1482915) (lf 5302214667) (lf 134706483716275) (lf 16241279000)) (node (lf 15906218155) (lf 5839167571) (lf 8658034801) (lf 12885450816)))) (node (node (node (node (lf 1204363) (lf 126457662455886) (lf 1204363) (lf 1204363)) (lf 35737416622121) (lf 7852499029) (lf 3162383)) (node (lf 113811198697607) (lf 66524816023605) (lf 121510263619740) (lf 3359055)) (node (lf 6936696433977169445004) (lf 125358554317000) (lf 199018181902378) (lf 3449251)) (node (lf 127005338443943) (lf 15906513101) (lf 136905641320661) (lf 12214255651))) (node (node (node (lf 13355835527) (lf 16241279077) (lf 13355835527) (lf 13355835527)) (lf 7717969971) (lf 1540279456911474710) (lf 3178789)) (node (lf 5570453523) (lf 4094058539) (lf 827491) (lf 3359067)) (node (lf 270361) (lf 118211393151111) (lf 1135037413527748780) (lf 85771570872336)) (node (lf 7046897705) (lf 114363102478534) (lf 136905641238745) (lf 16241680498))) (node (node (lf 11476787339) (lf 93091568025198314593337364) (lf 5973401625) (lf 3309875)) (node (lf 1237015) (lf 95509714830349899516968988) (lf 128108608413863) (lf 3424615)) (node (lf 352291) (lf 13490512009) (lf 1990771) (lf 286744)) (node (lf 94569476931722) (lf 101553901283135817486237712) (lf 16980549853) (lf 138550143057966))) (node (node (lf 5301739535) (lf 101717107957927) (lf 23220420690) (lf 3309885)) (node (lf 117657878806662) (lf 106115490054304) (lf 108807751488355205353373736) (lf 3342701)) (node (lf 1482925) (lf 13691871370) (lf 16309182643) (lf 10940022812)) (node (lf 1062952877763674252) (lf 5839151123) (lf 8657969217) (lf 15369502784)))) (node (node (node (node (lf 1105927) (lf 138552290541646) (lf 1105927) (lf 1105927)) (lf 62125695688721) (lf 16443416787) (lf 3162391)) (node (lf 1187857) (lf 94298575369917379513745432) (lf 5973352481) (lf 3490127)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 7584194605) (lf 3375485)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 9150688575524852891828) (lf 1335363))) (node (node (node (lf 92918464454791) (lf 16912449637) (lf 92918464454791) (lf 92918464454791)) (lf 133602945179827) (lf 119311441748119) (lf 3309861)) (node (lf 12013723795) (lf 21072674858) (lf 1876195) (lf 3490139)) (node (lf 35736342732825) (lf 1035941177416278150) (lf 62129722499121) (lf 100065222246416)) (node (lf 12416524425) (lf 113813011087502) (lf 136905574121688) (lf 16912769148))) (node (node (lf 13624500363) (lf 12685090997) (lf 8120901705) (lf 3424567)) (node (lf 5838675991) (lf 139101174472877) (lf 1044962122311188646) (lf 3211625)) (node (lf 1400995) (lf 14564270217) (lf 1666395641519816786) (lf 12885426200)) (node (lf 7315234859) (lf 114912858284177) (lf 16980353213) (lf 117659958689846))) (node (node (lf 43433863536651) (lf 101167352135846) (lf 761941) (lf 3473729)) (node (lf 48932092846103) (lf 12953518240) (lf 136904835915977) (lf 3482023)) (node (lf 1368103) (lf 7315497035) (lf 68727597867123) (lf 10469531676)) (node (lf 26941189316623) (lf 118211795902611) (lf 3195139) (lf 136352327729216)))) (node (node (node (node (lf 2617434119) (lf 131955757547606) (lf 2617434119) (lf 2617434119)) (lf 62126769446929) (lf 14564368533) (lf 3490077)) (node (lf 936828446616682632) (lf 106115288719529) (lf 1585337443753263136) (lf 3342675)) (node (lf 19193397262) (lf 98531217785703672605851654) (lf 68727060930605) (lf 3359103)) (node (lf 8486285992611741450374) (lf 44535523106831) (lf 66528306077785) (lf 14362632278))) (node (node (node (lf 2885787659) (lf 136354877866086) (lf 2885787659) (lf 2885787659)) (lf 1482805) (lf 118761685926038) (lf 3309863)) (node (lf 14161436819) (lf 4362575917) (lf 1892455) (lf 3408225)) (node (lf 2214797329) (lf 5973286983) (lf 13577380161132188794928) (lf 9664503824)) (node (lf 1400875) (lf 7583965263) (lf 2072819) (lf 113261375242286))) (node (node (lf 95118293049483) (lf 1499191) (lf 136903762043093) (lf 3211577)) (node (lf 47832446984211) (lf 1135011022027194524) (lf 66528037642343) (lf 3391851)) (node (lf 827433) (lf 5302231115) (lf 16443662563) (lf 827416)) (node (lf 7315365933) (lf 1080978823360118984) (lf 8658067577) (lf 131953610063926))) (node (node (lf 5301985295) (lf 100617260679318) (lf 8389369885) (lf 3178821)) (node (lf 84628054252200188107210772) (lf 811075) (lf 8855486620552901755048) (lf 3424627)) (node (lf 30239724199943) (lf 7315628109) (lf 68727329415221) (lf 15369207836)) (node (lf 1360112928808026126) (lf 133055135768722) (lf 3326211) (lf 15435874371))))) (node (node (node (node (node (lf 1138823) (lf 117661569302606) (lf 1138823) (lf 1138823)) (lf 96218677297294) (lf 6241853525) (lf 3547567)) (node (lf 113809185431687) (lf 66524816023607) (lf 139103053717661) (lf 3342661)) (node (lf 10478164998020239958028) (lf 1745101) (lf 199018853187658) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 15906480331) (lf 112434676543674628493180980) (lf 138548935098396))) (node (node (node (lf 13355786375) (lf 15436914790) (lf 13355786375) (lf 13355786375)) (lf 7717953587) (lf 48934106587159) (lf 3473695)) (node (lf 5570207763) (lf 864792845495992488) (lf 126459139874978) (lf 3490135)) (node (lf 270365) (lf 127008023060679) (lf 139104127393965) (lf 3506559)) (node (lf 7046766631) (lf 1504245711217672206) (lf 13872528070710125199416) (lf 16107044899))) (node (node (node (lf 11476770955) (lf 136355683172466) (lf 11476770955) (lf 11476770955)) (lf 3825639445) (lf 5973401685) (lf 3178801)) (node (lf 117110136348821) (lf 8389107741) (lf 1612345848116068390) (lf 3539297)) (node (lf 12886220956) (lf 14027399367) (lf 16175169744) (lf 136349106503696)) (node (lf 352267) (lf 7583965257) (lf 14020102025498824769596) (lf 131953073193006))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 136354006204616) (lf 3506491)) (node (lf 118209782145171) (lf 11806492703664571285536) (lf 66528037642281) (lf 3178861)) (node (lf 1417385) (lf 614411) (lf 134706483585203) (lf 16643981336)) (node (lf 12684992653) (lf 7718215763) (lf 1056889) (lf 113262583201856)))) (node (node (node (node (lf 1335435) (lf 131955220676686) (lf 1335435) (lf 1335435)) (lf 62125695688745) (lf 7852433429) (lf 3244303)) (node (lf 783705509597364358) (lf 35737953443865) (lf 6241853521) (lf 3408207)) (node (lf 8117288054694580748428) (lf 1630279) (lf 1941613) (lf 3539321)) (node (lf 100616656707719) (lf 14027432077) (lf 136905641320629) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 16242221170) (lf 11208417415) (lf 11208417415)) (lf 7717937171) (lf 1540279456911376406) (lf 3195173)) (node (lf 10134659219) (lf 172627352502314) (lf 860261) (lf 3391835)) (node (lf 4362346513) (lf 127007486173319) (lf 1974385) (lf 9663963152)) (node (lf 12416524455) (lf 936862535504150670) (lf 136905641238713) (lf 16643981347))) (node (node (lf 13624270987) (lf 12416622771) (lf 66526426882073) (lf 3391797)) (node (lf 1677910035) (lf 106115557138589) (lf 127008828350631) (lf 3457383)) (node (lf 417827) (lf 14564335817) (lf 64329148555347) (lf 1335320)) (node (lf 1417261) (lf 132505178595533) (lf 16980549821) (lf 105565330604086))) (node (node (lf 43433863553039) (lf 101717107957911) (lf 23220420682) (lf 3350935)) (node (lf 117659959222418) (lf 12953551032) (lf 136905372803303) (lf 3285391)) (node (lf 1876141) (lf 1679437) (lf 133605898215603) (lf 95667980976156)) (node (lf 1433647) (lf 7718199315) (lf 1056833) (lf 126456722931776)))) (node (node (node (node (lf 1543626759) (lf 14362124374) (lf 1543626759) (lf 1543626759)) (lf 62126769446957) (lf 14295916693) (lf 3211543)) (node (lf 82209907429036952849055752) (lf 94300641405253634983526424) (lf 1585337443753328720) (lf 3539279)) (node (lf 8117414157133615890572) (lf 56630151012359) (lf 8389501005) (lf 3391869)) (node (lf 127005338427527) (lf 1695823) (lf 9298262528114529304756) (lf 13825064995))) (node (node (node (lf 109962438189190) (lf 16913309820) (lf 109962438189190) (lf 109962438189190)) (lf 133602945163411) (lf 119311441649815) (lf 3326245)) (node (lf 14161207443) (lf 21072592938) (lf 1908965) (lf 3539291)) (node (lf 2214830105) (lf 1035945575462789254) (lf 62129454063665) (lf 105562780467216)) (node (lf 15637881001) (lf 1712209) (lf 136905574121656) (lf 100067235512366))) (node (node (lf 7453250302387237781643) (lf 12416622741) (lf 5973286937) (lf 3473719)) (node (lf 47832447000599) (lf 139101174472861) (lf 127558852591782) (lf 3309929)) (node (lf 1466531) (lf 15638012041) (lf 1666395641519816754) (lf 548888)) (node (lf 4094042157) (lf 132505178595473) (lf 139104664527037) (lf 12214640694))) (node (node (lf 3154239495) (lf 101167352135830) (lf 761933) (lf 3506497)) (node (lf 48932092846101) (lf 581699) (lf 136904835915945) (lf 3506545)) (node (lf 30239724216359) (lf 6241787981) (lf 66528306159701) (lf 113260167282716)) (node (lf 1360113478899417126) (lf 133605092909203) (lf 3227907) (lf 138551351017536)))) (node (node (node (node (lf 4764917767) (lf 133055269191766) (lf 4764917767) (lf 4764917767)) (lf 91882494649641645356941328) (lf 16443482325) (lf 3522845)) (node (lf 936836693155233928) (lf 136902151184567) (lf 1585337443484827680) (lf 3359063)) (node (lf 157232310435854) (lf 98531217821732469624815622) (lf 110016824881924623227781164) (lf 3383707)) (node (lf 8486322021408760414342) (lf 43435743043599) (lf 66528306077753) (lf 1876003))) (node (node (node (lf 2885804043) (lf 138553901154406) (lf 2885804043) (lf 2885804043)) (lf 3825639475) (lf 972895731106496662) (lf 3359023)) (node (lf 7748434236364146507923) (lf 4362575901) (lf 57731273482311) (lf 3440993)) (node (lf 4362346521) (lf 7047028807) (lf 13577380161131920359472) (lf 15369109520)) (node (lf 3154485291) (lf 5436465169) (lf 2064626) (lf 117659421818926))) (node (node (lf 95118293082253) (lf 31339772796967) (lf 136903762043081) (lf 3359035)) (node (lf 3691175943) (lf 1581121) (lf 62129454243913) (lf 3441003)) (node (lf 10773348927599370633250) (lf 630859) (lf 16443662547) (lf 1875992)) (node (lf 7315234829) (lf 941365585509941392) (lf 8658067569) (lf 133053121708086))) (node (node (lf 81605370723237347941498886) (lf 1515577) (lf 8389369941) (lf 3195205)) (node (lf 10470252690) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 3178869)) (node (lf 56628540203047) (lf 6241755149) (lf 68727597867093) (lf 126454307012636)) (node (lf 11745444006) (lf 1744981) (lf 3350935) (lf 16107044931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213610a821d0f71 0x213439982130e6d 0x213e1de83a0909b 0x130a428c8431026) (w 0x1312429c2f705fa 0xc3242ac14b02a2 0xd1c1d84857869e 0xc3c21d4859876a)) (q (w 0x1c7c310485b8986 0x46c42ec6710c43 0x218622c876090bf 0x1c7c338486389ba) (w 0x210c22c876290cb 0x21a6099811a90cf 0x20f233cc6070cf1 0x1c34385486190c2))) (q (q (w 0x18fe38f863e90d7 0x127c385870d0d7d 0x4cc24f470b8b52 0x21be26e85a490db) (w 0x47c438c6210d75 0x182438e85da90e7 0x21d638f86ba8c13 0x1aec43bc71f0e39)) (q (w 0x21ee24f88798bb6 0x1d0232fc71f0cbd 0x1b3a43ec8390796 0x2206264887f8c06) (w 0x1c223a0c06b0e81 0x220e2ed887790ee 0x11643ad488590de 0x222613f8276910f)))) (q (q (q (w 0xeca445c1b30a01 0xe0c42b488d8052 0x1bc2448c3b3111f 0x14fc449c71d0e3e) (w 0xc041b648958bb6 0xf441ea830c912f 0x18ae303862a9133 0x176c394889b823a)) (q (w 0x18463628610913b 0x1bc244fc17f03ed 0x84c17448a18c7e 0x229623d87809147) (w 0x1814453c7270bb5 0x1bd431348a98c52 0xafc3c048ab8c86 0x22be18783b2915b))) (q (q (w 0x127a458c0cd04ed 0x472459c3cb027a 0x22441da48b58266 0x22de0e281f89123) (w 0x127c45cc5a30a7d 0x19c435d86f105d2 0x18b438886489177 0x992324c15f0462)) (q (w 0x133427f48bd850e 0x9642cc48bf8696 0x160416185c484b3 0xe342a245998bba) (w 0x9401b48c18a92 0xd1c1a78440804b 0xcc193819c9187 0xcd41e7830c918b))))) (q (q (q (q (w 0x22ac08e48c7868e 0x4b4069811e9193 0x8e612782389197 0x1512466c65f0ce1) (w 0x104444748cf89de 0x23460ca84d2911f 0x1ee43e787ef09de 0x1b0a469c7f50fe2)) (q (w 0x235e33b88d58d8a 0x1bd434948d9893a 0x236e2f787548d27 0x195234ac6c50d29) (w 0x21c424e46018c02 0x1c5c38c86728cab 0x1ab638f86ac91bb 0x181433348df8d76))) (q (q (w 0x238e38c866091c3 0x238435a48e58c46 0x239e356871491c3 0x4a474c8d905cd) (w 0x1e4c00948eb8f6a 0x184c37786328f27 0x1a1a062c0c502be 0x184e31b82ff0bfe)) (q (w 0x176a476c32b0759 0x6540ff47238e46 0x23c6301864291df 0x3fe080800d01fd) (w 0x1962080c71f0ca1 0x18a413486518c0a 0x1a8e38686a291e7 0x1a7a47ac42f0c4a)))) (q (q (q (w 0x1804312469f8e3e 0x1e3e3c7801291ef 0x190c47cc6f50e49 0x181c32246438bb6) (w 0x23ee35186908c8b 0x9f247ec2d505e5 0x112c3f048ff832a 0x1a7c35d49018faa)) (q (w 0x241638c87169207 0x5ca302c6050c51 0x1c4c31746298366 0x5ca483c15f0cba) (w 0xbfa3cec8190f3a 0x1ed40b949098cfa 0x17fc31b47b5906e 0x162c2dc45ff82be))) (q (q (w 0x12ec2c786288c6f 0x18a60a985b90b76 0x9f246bc8d705cd 0x1a32485c15302ae) (w 0x243635d868d8e3e 0x1a84487c7190d5d 0x244e2c585b49223 0x206a48ac6930c4d)) (q (w 0x1fd248bc81d09de 0x1f8248cc5ef0bce 0x13c047491b8bce 0x47a48ec3b3075a) (w 0x1c34348491f91ea 0x24860ca84d68d23 0x1e1a491c3eb1075 0x1c72492c2c1057e)))))) (q (q (q (q (q (w 0x21962ed82e710ca 0x1e0a493c2bf0efd 0x13742634929857e 0x20c448382969257) (w 0x1e2e3c58012852f 0x4a483c90b0025 0x179c41e47998f32 0x231e46385489217)) (q (w 0x13fa0cec1530339 0x24b62a3854506a2 0x1c9a497c18b0409 0x22a408f47278d8a) (w 0x17ac2f388429263 0x12dc25d85b69267 0xd3c1a98548926b 0xd3c1c183e0926f))) (q (q (w 0x1bca49cc3b3076a 0xc1c1f0493b8c06 0x1c7c36d493d8606 0x24fe19783b28db7) (w 0xb1c4a0c1c50569 0x59c0b682a89287 0x251610882e88553 0x1bf24a3c8a10a75)) (q (w 0xe0c1b646fd8e1a 0x252e1d983b51293 0x16aa4a6c7190ca5 0xedc1d9494f8e12) (w 0x254e25c852c92a3 0xaca4aac67105c9 0x1d6a4abc2e5119a 0x1c442f84959827e)))) (q (q (q (w 0x57c002862d12b7 0x257e2bb85a892bb 0x7f237dc7190df5 0x17c40024961838a) (w 0xd1c19b45f18be6 0x258e01883b28be7 0x17ce1da85f30761 0x1984320c7190c81)) (q (w 0xa14143876692cb 0x25a646682b492cf 0x59c0b482dd05dd 0x25b60e287ca92d7) (w 0x19a24b7c3d30619 0x15d42e346078c0e 0x25c60bf84c88cd3 0x253a4b9c6030cad))) (q (q (w 0x180c33a494f89ba 0x16742aa46038de6 0x1bce4a381f88ceb 0x1b824a3c41b0b29) (w 0x1bd633286e18dea 0x1b3a4bac1e10405 0x8b4159497392e6 0x25e60e2850a92ef)) (q (w 0x194c4bdc7190db9 0x25fe14e82ee92fb 0x14324c0c3d30765 0x181c15849838946) (w 0x228645081f8930b 0x1a6a320c6410db9 0x1b7633e869b8e22 0x21343e382110e85))))) (q (q (q (q (w 0x261e28885c8909b 0x1fd24c4c22104ed 0xd2419a498b8512 0x263e221843d131b) (w 0x14f24c8c02b0765 0x1c3436649938a22 0x6740d782768e1b 0x265e19583b4932b)) (q (w 0x266601780330885 0x230c21e84190619 0x223c220499b8716 0x26761968442911f) (w 0x9f24a6c94d0d5d 0x59c155499f8442 0x268e209830c9343 0x13f24d2c4a30fdd))) (q (q (w 0x269e2da85b9036e 0x9f24d4c6e10a15 0x1d3c0094995932a 0xbd412a82f28e9f) (w 0x144ad867c9357 0x8ac4ae467d85fe 0x584009495b8446 0x184e309815e82c3)) (q (w 0x1fda253c4b5094d 0xcca4d6c5e10bde 0x235c24d49af8692 0x26c61e5849e91af) (w 0x16e24d9c6c50ded 0x1cd24dac5b5036e 0x126a4dbc7b700d6 0x26ee08d89b990e2)))) (q (q (q (w 0x188a4dec0d50235 0x21dc2d449bf8e32 0x27062ba88778bb6 0x1c824e1c8790935) (w 0x176c23589c5921e 0x27262f08479138f 0x8b4236894d04cd 0xd8c33e494d87d6)) (q (w 0xd1c26b435b86b6 0x239415a436386a2 0x99c47b811e9397 0x14b61c8852c939b) (w 0xda4e7c5110a0d 0x6d4013c027069a 0x27462778548836b 0x46c357c9bf0d5d))) (q (q (w 0xf9433e49bf88de 0x136c2a443e587da 0x5ca4e9c2930b56 0x65c0c680130392) (w 0x1514292830c93ab 0x21c424f49d7926e 0x110a4edc11d13b3 0x11e423749dd8656)) (q (w 0xecc015891c93bf 0x14c02583b093c3 0x11b446f849a93c7 0x1b0e4d986c293cb) (w 0x26ce26f83c70a71 0x1a9a4f3c12d0ea1 0x23dc13346518ca2 0x46a4f4c11b11ef))))))) (q (q (q (q (q (q (w 0xef429c49d993b2 0x38c47a811a93d7 0x64427984d291eb 0x27be1dd849e93db) (w 0x126a454c8a90235 0x11cc4e149f188b2 0x176c39386a693e7 0x176a4fac42f0e4f)) (q (w 0x12144e149f78e42 0x27ee23c89c293f3 0x1d424fec0d50ea1 0x1c6439049ff88b2) (w 0x1c862ed87178e2e 0x1a1c17f4a018b86 0x280e09f87508d0f 0x130c2ed88f90d9d))) (q (q (w 0x1722367c7c709ba 0xedc24e48dd91ba 0x16d247cc3b10d76 0x21d424b4a058a82) (w 0x11343a848758e3a 0x1a9e36286a6940f 0x1722504c0e313e9 0x1ca238bc5db0e2e)) (q (w 0x282e2ed82b70c0e 0x1ca432dc67b0cb5 0x1ee2506c5db04ce 0xc421e4a0f93a6) (w 0x4fc4e14a118876 0xec401683ac9427 0x285e50387be942b 0x176a50cc0290769)))) (q (q (q (w 0xcd421d47258e4a 0x285419b4a1b9422 0x21c408e4a1d875a 0xcc018827a943f) (w 0x288e15085ba9443 0x9d413b802f0339 0x289e38684c2944b 0x46a514c8df0939)) (q (w 0x224c2ed4a2b81c6 0x28b614987509127 0x161c34286b90e05 0x13742614a2f85fe) (w 0x28ce14e82749463 0x13dc26981af0b75 0x28de0c884d2946b 0x1a0417f4a3989ee))) (q (q (w 0x134c01983328d03 0xcbc26c4a3b89a2 0x134444584d8947b 0x198438c89f69117) (w 0x16d251fc2b50cc3 0x279c24e4a4189de 0x1c7438f86bb1487 0x1c7e23c871d8bb6)) (q (w 0x13f2522c5bd0f99 0x119c21d4a478366 0x292e233843c9493 0x151a342c68505fd) (w 0x69c2764a4d87b2 0x176a527c4c30992 0x279c4e1487590ea 0x1b7636e82fe94a3))))) (q (q (q (q (w 0x1f1a35ac6c50d69 0x1b3c3e24a53910a 0x294e52987c48d9f 0xaca516ca2d0f71) (w 0x1a4436646618cc2 0x1b3643c849c8d23 0xae41774a5588e6 0x176c4e2846c94af)) (q (w 0x296618a83a0938b 0x10ea52dc315109d 0x13bc2a14a5d8656 0x29860ba84c494bf) (w 0xe92531c06d0239 0xa7c2dc4a65861e 0x960d8802494cf 0x8ea0d8c159094d))) (q (q (w 0x54c0cd423b82ae 0x129e25d85948337 0x12a22cac4bb0b2d 0x5540e544a982b2) (w 0x7360aa81cc8397 0x22fa0cfc153033d 0x12ec12c4597896e 0x14ae25c852a84b3)) (q (w 0x140227ec4b709f9 0x12e42944501896e 0x13fe25b84fe8a53 0x213211cc1570471) (w 0x12ec4a3484d85be 0x23160a988c4917f 0x13a2437c5e510dd 0x12cc2c344e9895e)))) (q (q (q (w 0x21b62f7886c8b0f 0x13aa18fc2f7063d 0x12bc27644eb895e 0x1626259858889db) (w 0x8c22c2c4b30b09 0x52c0c24231829e 0x147e258851e830b 0x6221f8c2fb07e1)) (q (w 0x52c0c341898296 0xc7617b831c830f 0x129218dc2f70635 0x17ac45944a582a2) (w 0x251e2f589b09167 0xa5a324c14f0c91 0x5544ea42978f5e 0xd6e17c835a9363))) (q (q (w 0xf9246bc5ef11ad 0x17a445d43e585f6 0x17ee2fd80049177 0x122fec5fd0009) (w 0x17dc00245f58bea 0x162fc80048bef 0x57a2fcc62d02bd 0x18c40af462d8c5e)) (q (w 0x18c6319815e8c5f 0x9320afc63502bd 0x19fc17f424d8c9e 0xbfe34182fe8c67) (w 0x9322edc7290bb5 0x1b1430e424d8e32 0x187e33d861e8c3b 0x1a2231ac7110d91)))))) (q (q (q (q (q (w 0x1c44306464f8e22 0x185638886148c1b 0x17d231cc7110c71 0x1c4c31645f58e26) (w 0x18ce38986328c5b 0x18ba2fbc7070bed 0x1c1c340462f8e0e 0x1637780048cf7)) (q (w 0xbfa318c6ef0c61 0x1ae42fd42ff8dde 0x19fe35c86848bf7 0x4a2fec66f0bf9) (w 0x594009415382a6 0x5660ac801282cb 0x4a0aac1550025 0x58c009415782ae))) (q (q (w 0x19be3ca801282c7 0x4a340c7a10025 0x1eb400946838f4a 0x1a263d480128d0b) (w 0x4a35cc76d0025 0x1cc400946c58f62 0x2e00581728027 0x5ca007c00f02e5)) (q (w 0xbf425240118022 0x12d42544173895a 0x12a60d98596894b 0xeb22cbc5e113f5) (w 0x243c23846c9861e 0x2962383c9f70ddf 0x243c347471186c2 0x59c27f85488e27)))) (q (q (q (w 0x1ca62a3871992a6 0x1cc6007800b02ad 0x184a3b6c361138d 0xbc43dc47958682) (w 0x138c27286128f43 0x2405b89948f4b 0x1eb630486708f53 0x151a3d8c43504ed)) (q (w 0x245408e49c78a42 0xdb24fdc3a713ab 0xecc1d68a59809e 0x273c370872494d3) (w 0x36c2fe49cf8f8e 0xb2e16585fe94d7 0xbca536c58d1481 0x144438b4a6f85a6))) (q (q (w 0x224c29c4a718f8e 0x29ce3d682e89127 0xfea46ec8dd05cd 0x6ac2ff4a75816e) (w 0x44005878a94ef 0x19c08e4a79801e 0x2226110888894f7 0x110a52bc27f14ad)) (q (w 0xae41794a7d8662 0x2a061f7835a94ff 0xe82389c71308d5 0x1ad43684a83861e) (w 0xa8c1528a788da3 0x1eb41724a858f86 0x1c19b83b2950f 0x2a2650e836d009e))))) (q (q (q (q (w 0x27a2545c5510b8d 0x3344544a8d845a 0x2a4613f82ee951f 0x10b2549c0cd0881) (w 0x8844584a9581ae 0x2a5e2b985549163 0xd6a54cc67f0dad 0x1b542744a9b81b6)) (q (w 0x1a9254fc62d153b 0x128c21585070dc2 0x2a861f58361062a 0x22ba551c04f0f15) (w 0x184a457c42f00ce 0xbd228ec51d0a36 0x2a9638485ab04fe 0x24c2553c5110a71))) (q (q (w 0xf8c21e4aa981aa 0x9fc2b985b89557 0xb044324aad8b8e 0xba4301853e955f) (w 0x2ac614f85ba8c07 0x1ac23d4c0bd0f51 0x2c406546b18dfa 0x110a559c1170226)) (q (w 0x136c2a14ab5861e 0x141c0ea851e956f 0x29e255dc50d1573 0x4ec46b4a798f86) (w 0x1b7636e83f0957b 0x243c55fc36108e1 0xe6424b4ac193ee 0x243c46a842b08d6)))) (q (q (q (w 0x1c8c4fb88a70d46 0xc7e00d831e8733 0x2b0e1de83a3109e 0x13a243ac3bd10e9) (w 0x13a643b85a5035a 0x1c8c43584a30a9e 0x19ec36a86e91576 0xd843b683e70c66)) (q (w 0x151a562c9f712f6 0x128c2834ac7876e 0xe62564c50f06c2 0x1224186439987d6) (w 0x12fc29c4acb890e 0x1bc42838ac3109e 0x229c304897b0d2a 0xc1c23344bf93ee))) (q (q (w 0x2b3e2ff86ec959b 0x19f2560c3eb1581 0x71c23883e707de 0xc4429c850d0a26) (w 0x222c3e284dd0946 0x213c1d1830f0036 0x1f043e187c7077a 0xd843e587890f76)) (q (w 0x2b4e1b0846e95a3 0xc7a56ac9f7121e 0x18cc1d183a10d16 0x152256bc455091e) (w 0xe842798ad9876e 0x10ec063830f14f2 0xf8c2384adb8846 0x2b6c56087be95bb)))))))) (q (q (q (q (q (q (q (w 0x2b5423d876f15ba 0x148c564830d0f8a 0x1f0c2e585d10a42 0x1c9449d8ad106c2) (w 0x243c4bd88a70d2a 0x16f43e484a513ee 0xc3c56383a09583 0x280c1724adb8876)) (q (w 0xae416b87b9145a 0xd8456e8ada9407 0x229c34a89f7121e 0x2b6e1f58470945b) (w 0x2b045164add8f7e 0x1a54392893b15a2 0x2b74252897b114e 0x1f241b089f7121e))) (q (q (w 0xa4c3d04a2d8b7a 0x11c42a7887704fe 0x143c2e985070ea2 0x1f244fb897b121e) (w 0x2b122a7c4450b7a 0x1e8624b83bb0772 0x1762560c13f05c9 0x1dbc233841b1406)) (q (w 0x153c3d0847308f6 0x2b442978a2d088a 0x25ec34a88d51276 0x229c3928679121e) (w 0x12941b085db13ee 0x1f043e685bd0f92 0x1ef42a7c7cb0f76 0x15d428885c29407)))) (q (q (q (w 0x28b64fb890508f2 0x2b163e589ff10e9 0x153e3e58a2d0a9d 0x28b609189ff093d) (w 0xc3c568c3e30875 0x17f41f7847095bb 0xc5c251850d007e 0xd8442783a315ae)) (q (w 0x1ad434a87890896 0x11dc34389f712f6 0x153c19c87bb0f82 0xef445388d5145a) (w 0x2b5e56284750f96 0x14fc2bc81a302bd 0x1374251886f098a 0xef425f8ac30a2a))) (q (q (w 0x24ec391886b0e1a 0x2b5c1b08adb0e4a 0x11d4319867f0d16 0x153c19c8ac508ee) (w 0x1a5435a88d5145a 0x1eec3e083bd114e 0xff225fc7cb0f12 0x153e220843b016e)) (q (w 0xc9c516c4f109a1 0x2b164ff87ca9587 0x9140d6851902bd 0x19fc2d285c30b8e) (w 0x1e841f385751382 0x125c1dd83b90eda 0x23544358905158a 0x1f04453872313ee))))) (q (q (q (q (w 0x12fc3e587890f76 0x2b5e16b82f28f43 0x4fc09b87b90ede 0x283c3a84adf8246) (w 0xedc1df87330286 0x2b0c5018123093e 0xe5c56484a50f8a 0x1f2c45388d50a9a)) (q (w 0x2b7c563849e9407 0x23543e68a030ea2 0xfac55f4a03914e 0x25ec50187bf141f) (w 0x1c8c4fb86b510d6 0x11e423d876f114e 0x2b1425f87c70f42 0x1e8619384d0897f))) (q (q (w 0x280e1a583470a85 0xd462a383510a89 0xc7e1d1831f0741 0x161a564c90f08dd) (w 0x2b862d285ab0492 0x291656a84791489 0xe8225fc4bf0f92 0x17f2571c37706e6)) (q (w 0xe941d08041002e 0xdae1c3836a95cb 0xbca573c3bb0cfd 0x1b542744ae98286) (w 0x50c17a4aeb8c66 0x26e1c4809a95db 0x119a53ec0e914f9 0xc3c2204aef8692)))) (q (q (q (w 0xdf41b9850695e3 0x13641a584d286e7 0x2ade55b84c295e7 0x110255ec2bf1579) (w 0xc045664af58662 0x2bde32a811a959b 0x10aa57cc0e106b5 0x16842e34afb862a)) (q (w 0xa4410d82e295fb 0x171c2c0857f0a3a 0x146c29c42e38b92 0xc0c1a3854e8a37) (w 0xc0c193854e8a3b 0x2bfe16082e48b03 0x2aaa278c4f10a91 0x24541d14b01819a))) (q (q (w 0x2c1613f82e49607 0x9fc583c5730b6d 0x19e448282e50b8e 0xedc24e86c70d7a) (w 0x1562584c4ef13a2 0x2a642754b0b845e 0x2c3614f82ee89d7 0x134c26880330335)) (q (w 0x9ec127823a961f 0x11142dc4b1184fa 0x9fc1744b1384fe 0x2c5e27c830c962b) (w 0x2c6622f845d0619 0x1e8258dc4f509a1 0x3a457a47a189ea 0x13441a48a3a963b)))))) (q (q (q (q (q (w 0x2c5633c8b14963f 0x215a590c0d513b1 0x13aa42bc4190716 0xb0417344eb8356) (w 0x15f411385569647 0x2c963c487c10bfe 0x1a1c23f857b0b85 0x14f40e884e1164a)) (q (w 0xd744d985090a72 0x1f1c4e783bd0a22 0x1bc425187bb0f82 0x1c8c37e86090e2a) (w 0x16da1aec9f712f6 0x1a1a4e7c5930536 0x11145284b258806 0x2ca601780ea964f))) (q (q (w 0x1552595c0670139 0x1342596c7230dfa 0xa6c2dc4b2f89b6 0x2cce51a8a789663) (w 0x11c259ac4f71445 0x1ad44ef4b3786b2 0x1f3459cc361114e 0xb6416d8a789677)) (q (w 0x17642c8854e967b 0x1dbc56d87bf167a 0xc3c3e4847308f6 0x14e4287846f167f) (w 0x13dc3e383bd109e 0x2cec1b084bf09de 0x1a5430486f109b6 0x17f25a0c8a70d6a)))) (q (q (q (w 0x1a1c23881c707de 0x1eec3e0847708ea 0x1db25a1c50d0f12 0xc443df8b4315a2) (w 0x130c1878315062e 0x25ec5a087c50946 0x1c8c4fb86b50e1a 0x136c1b087c9114e)) (q (w 0x2cce2918b329683 0x14f429c833f09d5 0x2ccc3e383bd109e 0x166c3dd87c10a1e) (w 0xedc54144eb897a 0x1352541c54309a2 0x213c1878b3f035e 0x164c2758a830f8e))) (q (q (w 0x11d423b85b50b76 0x1d4456087b889ab 0xab411687b7053e 0x16ec2b9827f0aae) (w 0x1f14251850d0b6a 0x1ad437e897b09aa 0x27dc33886f10d2a 0x1f2430488a70e46)) (q (w 0x12fc59d8361094a 0x2a0226acad51682 0xf642a444eb87ce 0x1d442cb813d0e66) (w 0x1f1c3df84ef1632 0x12fc3e188750732 0x11e426a84450f92 0x2a06066811a8733))))) (q (q (q (q (w 0x2a0e22184cd04f5 0x1dbc56acb3d0bb1 0x14e4239847b0a1e 0x1f1c37883bd10ea) (w 0x16b427784f70c12 0x1f3426a844509b6 0x1f1a1ccc4bf0732 0xc3c42783a115b2)) (q (w 0x1294453869509a2 0x126a1ccc3610732 0xfac57d44bf95be 0xc445a184be909f) (w 0x128c3e684c3062e 0x1aec26d8b3906c2 0x1c8c38686b50c12 0x229c3a889f712f6))) (q (q (w 0x1f2422283990f8a 0xedc2a5487589aa 0x1aec23c835d092e 0x21d426a84450c12) (w 0x25ec25185070a1e 0xe643e287c913ee 0x1aec25f435d86c2 0x135422287510c12)) (q (w 0x2d0a1aec35d0f9a 0x128c1b083170622 0xeec00c8b428623 0xc441d083a70992) (w 0x25ec1b084a306ba 0x27dc34a86b50e1a 0xe643e288a70e46 0x1c9c42743118f92)))) (q (q (q (w 0xe662c78b3086bb 0x13c225fc2c11611 0x34c08d44d5869e 0xc04183846089e3) (w 0x1d4409685968e4f 0x2a9e1de8aa690eb 0x3aa188ca450621 0xd643644a45800e)) (q (w 0x2b7e19584d08d93 0x28761d683491439 0x130a57dc3eb1389 0x2c2618787c50946) (w 0x10ea598c3ad11da 0x2c261f18a5d1612 0x1ef4599ca7b0761 0xd644ef4b398622))) (q (q (w 0x2ce424a871e9677 0x229c35a86051676 0x2234220449590ea 0x12543e6471f865a) (w 0x21d62c889a6892b 0x2cc41ac8b0908d5 0x29e40e785fe88d7 0x1edc26f82a10d0e)) (q (w 0x150c113822d0f8e 0x1e243dd87c10b96 0xf9c1b7859309b6 0x15542ab830d034e) (w 0x128c18783210992 0x15cc2c887c50a9e 0x136c2da85bb15be 0x1ef43e184a508d6))))))) (q (q (q (q (q (q (w 0x229c35a84950622 0x1f2439186fd0e1a 0x11ae1818874834f 0x2c9c0d383b70e39) (w 0x13ec277819c834f 0x156c1218588892b 0x2bec3e4471d8aaa 0x2a520d3c1a70f7e)) (q (w 0x2a8c1d94875889a 0x223619588ed0e3e 0x10b4215801f0639 0x223405b8440863b) (w 0x153a446ca5d0656 0x1e2a54ac3030642 0x39c4ee4aa38e3e 0x2c9e4ff8a509613))) (q (q (w 0x145429d81d10a11 0x131433f81a502be 0xf0c2bb85790b56 0x1f1c52984dd078e) (w 0x128c3c487bb0f82 0x1c3430487090de2 0x1f144fb897b0e46 0x1a2e319868a94a7)) (q (w 0x2cc616a82d114f1 0x2ce610b821b0bfd 0x2cee272817b0989 0x69e0d38b270f95) (w 0xbc259fc3590761 0x1c0c2c24b418286 0xedc5214b458cfe 0x111443c8a17111a)))) (q (q (q (w 0x2d12446c3110f7a 0x170c237840906be 0x1bc438a86b51366 0x29c430488a70586) (w 0x15343dd87c10a22 0x22343e287cd0f8e 0x92c2048b448587 0xfdc073843c911b)) (q (w 0x172444685c29487 0x69c1618a50911b 0x29444ff81a70b7a 0x27fe1c385428587) (w 0x25ba538c3691665 0x158c56f496f879e 0x2d1e2778a4114ba 0x10f42dc826f0ae1))) (q (q (w 0x2a8a5a4c3f30b1a 0x1522538c3cf14e2 0x2a8e18683d309f2 0x22340568505056d) (w 0x127420083410dba 0x241435d846d08de 0x188c31088e3121e 0x20c3998131023a)) (q (w 0xda41b783b100ce 0x290c5a4878b1546 0x15343dd87c10f86 0x1f2c5a381b1084a) (w 0x1ef4222871f0f9a 0x140c42d47338622 0x136c53889df07ee 0xd04446850f0a86))))) (q (q (q (q (w 0x15343dd87c1093a 0x181430487150d76 0x1c8c38688a70d6a 0x1f2c2228b470f8a) (w 0x279c1b783110f7a 0x15c405a82388f17 0x163411cc43d0b72 0x1ccc3c58aa307e6)) (q (w 0x2d1c0d887cd0f86 0xc443de87cb088a 0x16345a482388e67 0x1ccc1e78aa307e6) (w 0x1ef43e18b470362 0x285c22287cb0622 0x16f416181a714a2 0x29641d941a7834e))) (q (q (w 0x29a211cc32b11da 0xe1c38c42c38642 0x1cce0f482f28e33 0xed238cc7190a8d) (w 0x13cc2a2478b86b2 0x29a41a5854890b7 0x69a446c3d30602 0xe144d141a7964e)) (q (w 0x220e44185aa870b 0x127a4d1c67f0e05 0x2b7a50bc5390d86 0xcbc1da4a5189de) (w 0x29465288ac494b3 0x127c2d2834315d5 0x1432538c6bb0e12 0x11e43e64aa3838e)))) (q (q (q (w 0x66451e4aeb834e 0x66419784d6947b 0x2d1e53d83b2964f 0x1aec302849f076e) (w 0xc443de8609114e 0x2d2e20883fc9693 0xc443de832b1691 0x110405b8a5c9693)) (q (w 0x2d243df4b4d8656 0x131401084c29693 0x11a42838b430a62 0x17042518a530e3a) (w 0x25ec45386b50f8a 0x1c8c38689f70df6 0x1f1c1e3867f0e06 0x11dc23a87bb0f82))) (q (q (w 0x182435d849f034e 0x842fe4a5395d6 0x131426186ed07de 0x136c28f8471038e) (w 0x141c286854303aa 0xeb453483590a42 0x11dc2e087890f76 0x2cca5a7c4a30a5e)) (q (w 0x143c2838b5186b2 0xc3c26184db0a86 0x1c3424f83b7169e 0x1aec30286b512f6) (w 0x182445389f70e46 0x2d243e28a530946 0x1ef40d38aeb0f92 0x9c42dc4a538622)))))) (q (q (q (q (q (w 0x222c0d9802f0336 0x29442a78441082a 0x29742c084d909a2 0x294622287c30656) (w 0x15541f18a810879 0x1f2c26d85b50ae6 0x128c22286cf0986 0x27dc37d88a70c0a)) (q (w 0x1b3e3e287230e1a 0x131426e8ad10e39 0x193c381831b0042 0xc3c19e89090cfe) (w 0x1eec3e087c70d9e 0x11d423b8aeb0b82 0x111418887bf034e 0x1c344fb86fb0946))) (q (q (w 0x2b52367c7c50e46 0x2b142c889b5140a 0x2d3c1e783d3061a 0x11ec3b784730f86) (w 0x11a455d4ac5888a 0x1bac527859d0aaa 0x130c1a2867f0dae 0x1b3c2978ac5061e)) (q (w 0x1ad44bd86fb0e1a 0x128c45389f70e46 0x294c2528a510f8a 0x1ef43dd87c10f7e) (w 0x11dc57585c10622 0x16760d387c908ea 0x1b3e26883531115 0xf1c484864f0639)))) (q (q (q (w 0x229c35d86a7093e 0x1eec3e087c70c12 0x2b6424f46d78622 0xc3c21586a30d7e) (w 0x11c235fc4ef09a2 0x17642b98a710d5a 0x13cc2908359167a 0x1f042688a69075a)) (q (w 0x14bc25e84a50f76 0x2d442384a518f96 0x1aa4350862b121e 0x11cc528830f0856) (w 0x1b5c35f847b0ede 0x69c23b8475097a 0x16743e483eb094a 0xc4618887bd15d6))) (q (q (w 0x1aec34f89fd0859 0xfac18883b7093e 0x17f2188c7c90b3a 0x2a43438b4306ce) (w 0x10ac2ad801f0626 0x1ad44bd86fb085a 0x128c45389f70d4e 0x1eec3e083110f8a)) (q (w 0x69c23a84770f12 0x281c3e4859d07d6 0xc8c58d41a78b3a 0xc8e1db887a8623) (w 0xc322cec9a30e39 0x14dc174469f871a 0x21ac338849f0b56 0x229c391860911aa))))) (q (q (q (q (w 0x1afe361853e8d43 0x279c57585bd034d 0x1b0e1f5842c834f 0x253a36bc3eb0855) (w 0x238415a476f8c12 0x1eee06689308f13 0x29a23e0c22104e9 0xbba470c3010692)) (q (w 0x253e29185d3150a 0x151a4f3c5930b71 0x2cc417749fd929e 0x253c2a285b309f6) (w 0x11cc06989be940f 0xa7c2ec87b70ea2 0xbcc17781230b5e 0xd844a784fb1662))) (q (q (w 0x1ee44a785450f7a 0x1f1c2f387cb0bde 0x1ef62f087cd0bd6 0x273246fc8df0931) (w 0x1c4c38849cd81a6 0x1a54371471386c2 0x1ef63de81a694a3 0x294e18683910a85)) (q (w 0x1f2c2f78a070f71 0x1f1c2f087cd0bce 0x2cc42ec4a078bd6 0x130a4a7c94f136a) (w 0xc3c133897392e6 0x266e4cd843b019a 0x1efc4a6c0d71299 0x1edc3a8822d1336)))) (q (q (q (w 0x136c13f829f0946 0x16f42da85b90f92 0x253c20984730f86 0xc342c88a410f8a) (w 0x281c4fe83cf07a6 0x1ee43e587c70f9a 0x17bc2f385eb0bc2 0x69e3de81a70f86)) (q (w 0x16ea3dec4ef09a1 0x16b42a147c3854a 0x1f1e20d85948f8b 0x96c2db47cd8b6e) (w 0x266e35f849e929f 0x54a4fec2c70b91 0x1102503c02f016e 0x29c0624a71865a))) (q (q (w 0x76407b840b048e 0x41c082846d0352 0x187c35682e505ce 0xafc36386bb0cf2) (w 0x31614987e0814f 0x2c8a07bca650881 0xdb20ecc47911b2 0x80a123c3b507a2)) (q (w 0x104444843d1837a 0x102e4ce832d0882 0xec246cc4591385 0xb241724a658116) (w 0x9242e34abb851a 0x17e2562c2c905ca 0x147a568c209041a 0x11ec55e4ad586f2))))))))) (q (q (q (q (q (q (q (q (w 0xaec14582e4957b 0x824106815e95b3 0x44007878e95d7 0xa442ff4b1b8fb2) (w 0x2cf623d89e49663 0x1d4a58dc00b1635 0x2141024b43825a 0x2d2606a8752810b)) (q (w 0x7fa5a7c08b0769 0x35448f4b51839a 0x29d62088a74923f 0x244623889110855) (w 0x11925a9c90d0745 0x2b82231c4630606 0x1f6458d44659346 0x2c6e2f788a69347))) (q (q (w 0x268a5aac0890409 0x45a5abc2d3059e 0x67a058c1130162 0x165c3f14b598366) (w 0x2d7620a84a696b7 0x2d7e1968087075d 0xeca55bc87f156d 0x13125b0c32d010e)) (q (w 0x11025b1c6df0e1a 0x99a5b2c43b140e 0x59c4964b67845a 0x2d8e0ba8b6296d3) (w 0x22864c981c51141 0x11024b4c96905cd 0x264e196899d1696 0xeca5b5c0b502ad)))) (q (q (q (w 0x223c1d949499292 0x2db628c85c4911f 0x9ea5b7c1d312b9 0x54c1034b71832a) (w 0x6cc0cd420782aa 0x11020cdc4d109b2 0x2dce196899d0822 0x13624b2c9650561)) (q (w 0xcac0cd4b758656 0x6bc11d82768337 0x2dde588819d02d2 0x2de60c0817912b9) (w 0xc6a5bdc9351065 0x156218dc2f70d16 0x19140fb468b8df6 0x2dfe116826496fb))) (q (q (w 0x12d425b8adf104d 0x265c44789dc9703 0x10cc448488f8656 0xd2c2204b838822) (w 0x182c02c4b8586a6 0xb44c640598bee 0x2c42305c443087a 0x7f24c6cb770056)) (q (w 0xb426c496592ca 0x15d42d34b878056 0xc0446182c29713 0x2cfe1db8b3e8587) (w 0x7dc15881750f81 0xc9619289808f83 0x14224c0c4ef09a5 0x267a5c5c1c50946))))) (q (q (q (q (w 0x14442e2499f82ea 0x2e3e1a48336971b 0x150a5c8c4a30aad 0x84c3794b9389f2) (w 0x1ac39c46f38bda 0xc541d24b9580fa 0xf061e0853e972f 0x285a5ccc64303f9)) (q (w 0x24c250bc5eb077a 0x2d4c24f4b9b80fa 0x1e025a9c5eb077a 0x10b25cec84513f2) (w 0x4c439b4b9f81c6 0x2e8e242849a9743 0x176a4f5c5eb13d5 0x1f43f34985930a))) (q (q (w 0x3c0058684974b 0x7840e64ba7905e 0x151c3ee4ba983fe 0x5540a981fe9757) (w 0x2eb6008800f0016 0x2c00780110f25 0xe344a94baf8fda 0x2ece2a285491763)) (q (w 0x1fa25dacaf30665 0x7fa5dbc7ef062a 0x11041fd4bb9835e 0x2eee2918b6887f7) (w 0x2ef61df83cb101d 0x2efe23c847b0f0d 0x2f063c284590e95 0xe825c2cb8509fd)))) (q (q (q (w 0xd841d14bc386c2 0x2f1e0c9827c978b 0xc0418383fd1495 0x1d242ba87449497) (w 0x2f2e25187da9793 0x12d418284b71475 0x2f3e15282f4979b 0x2f46014802f0409)) (q (w 0x16dc2dc8353148d 0xc0c52385ba97a7 0x16565e985950836 0x6a412283770f29) (w 0x17142e1853903ae 0xf7a2e1c5df0a76 0xef424e4795860e 0x81402681cc948f))) (q (q (w 0x2f560d781671772 0x84c5ebc4dd0a75 0x10ac47d83a097b3 0x10ae03382028743) (w 0x284a5edc6fd0ab5 0xf5c0a24a138bde 0x2f7e1ed830c97bb 0xcd25f0cbdd0a8d)) (q (w 0x2f8e1fe854f0012 0x224e2ef85111125 0x16cc0db83530a01 0x2f9e0e2850897cb) (w 0x40a5f4c4f709a5 0x179c4254beb80a6 0x21c424c4bed8bc2 0x2fbe226847b137a)))))) (q (q (q (q (q (w 0x2fc656582db0bb1 0x29ca5f9c29f04e9 0x2fd609f85ef050a 0x220625188810e49) (w 0x2fde003803316c9 0x2fe63a7844f0d89 0x2fee225844d0ecd 0x8ea5fec29d05e9)) (q (w 0x159e1298567017a 0x221e5fd88871041 0x2fee21d834b1435 0x54a5ffc44d0ec9) (w 0xb541774c01801e 0x301602681fe9807 0x9ec13a80b50475 0x302629585d8980f))) (q (q (w 0x7a40ff81951259 0x812605c16703c2 0x6cc1024c05980a 0xc041b68858981b) (w 0x304627d8bb2981f 0x16ea609c12509e1 0x16d21a5c43b0696 0x12ec18584b708c2)) (q (w 0xef43e94305860a 0x2d243ea4c158fba 0x1a1c03885fc9693 0xafc09d88e8982f) (w 0x29d621a8a7491d3 0x2e82296c4b90a59 0x178c5914ba18266 0x1cc600887309647)))) (q (q (q (w 0x261a334c5dd0cd1 0x5bc5dd4c198bbe 0x2f1e0748bc69777 0x238228ec34f0a39) (w 0x177455d48e1869e 0x291e2f58a469577 0x2b025ecc5e517b1 0x117c1a54c1b8bde)) (q (w 0x1b7617d86dc8697 0x2d12235c30b08d5 0x17ac5534b458966 0x2f4e49a8bd2954f) (w 0x2fc2092c12517dd 0x59c6084bef82de 0x22162f2888497e3 0x275a4e0c5dd1381))) (q (q (w 0x178c56249d782de 0x2de60a58b78958b 0x2a923d2c4af0f49 0x17a44e94aa58bca) (w 0x3bc00480f093a7 0x3c62f589b281df 0x2da24d9c45f1529 0x17bc0ec4a9582de)) (q (w 0x2abe2f18aae83b3 0x12fa450c5df1141 0xafc43244bf8bde 0x30460f2852a96d3) (w 0x30762fb860f00fd 0x184a60fc1931621 0x128c2624c2183ba 0x309615482ee9847))))) (q (q (q (q (w 0x309e01984cd16b1 0x612614c8d50935 0xb441774c2b8042 0x2eb4617c299185b) (w 0x20541df87489863 0x1cb41df87769867 0x30de0f281cc986b 0x301461b4c3980aa)) (q (w 0xa645d64c3783fe 0xc044a94c3b853a 0x30fe18a84c6987b 0x19c620c1750409) (w 0xa7414c8a789887 0x311e1f1898e988b 0x672624c5bd180d 0x312e603823b0012))) (q (q (w 0x313625b84b90a89 0x1362627c5d30a89 0xcd42204c518756 0x31562b58b8698a7) (w 0x13fa62bc02904f5 0x2640a24c3d987a 0x1af44828c1898b3 0x31760ca8bd298b7)) (q (w 0x17ca62fcc0f066d 0x317413d4c6180aa 0xc3c1ac891098c7 0x4dc3b949118762) (w 0x134c579850098cb 0x18b432e82948a03 0x20fc26e884a852b 0x319e04483b28cbb)))) (q (q (q (w 0xf92634c4ef0b6d 0x8cc13a4c6b8626 0x20ec26e884698db 0x31c6008820698df) (w 0x2c00780110d89 0x136263ac83318e7 0x15d44114bb5976a 0xd842864c77903e)) (q (w 0x31ee1db872898f3 0x2c0a63ec4150879 0xd5c01b4b0386c2 0x31fe22e8a6686af) (w 0x272032c39300c9 0xfac2aa43938112 0x32060d98c068aab 0x20cc4178575106d))) (q (q (w 0x23ac2ba8ba6906f 0x2c00780110d8a 0x440ac4837906e 0x320e25a800b001e) (w 0x54a642c1950a01 0x32260078c878022 0x322e42285751081 0x28c2646c47d0f09)) (q (w 0x23452c4c8f8946 0x324601983b294b3 0x1a1a649c0d10bf9 0xac62b4c959672) (w 0x30f661e8bb298af 0x9d264bc0e704ed 0x1541d84c99832a 0x1c843344c9b809a))))))) (q (q (q (q (q (q (w 0x1f1c2dd46698bba 0xa6c1508c828f8f 0x327e2a685be993b 0x1d7c00780110e9d) (w 0x552650c75f0016 0x1e62651c0110016 0x202c008800f0016 0x20340bf87d28f33)) (q (w 0x329e2778b0e994b 0x13142ab84db160d 0x128c0bf887f0dfa 0xac434186650cc6) (w 0x9740f781c5194e 0x7fc53c4665845a 0x55415c8665160f 0x54c64185bd174e))) (q (q (w 0x2dec008800f0016 0xbbc16882d50b36 0x199413a89a28ccb 0x1cc4008800b02a6) (w 0xb542cd8b7b001e 0xac2332c2ef05a2 0x188c4718ca9838a 0x1512656c11d1957)) (q (w 0xbbc27d85b70bae 0x25f413245d78cca 0x26fa332c17f17ce 0x1bd415b497d86c2) (w 0x2eb454281c517ce 0x13bc34184a3045a 0x1a1414f89a30a1e 0x16f400780110016)))) (q (q (q (w 0xa8c15285230972 0x54c58346f58bae 0x44007800b02aa 0xa9415184b90a46) (w 0x128c3324a858bae 0x2c3c3418665845a 0x1a1437a8a8503de 0x3c008800b0b7a)) (q (w 0x143c29189a31906 0xa7c151827f0972 0x2a6237ac5d7054a 0x6ac2768375080a) (w 0x14342ad8557067e 0x19940fb84c50992 0x21fc47884a3038a 0x194c37d86570dc2))) (q (q (w 0x2a160bf822d04ca 0x1a0c54cc5bd174e 0x166c29786810cde 0xa9414f89a304fe) (w 0x2a62337c5d70546 0x268c13f859b0a5e 0x175c15182a5053e 0x2c25587fb104e)) (q (w 0x175c15282a30cde 0x1fec54c88268cdf 0x14bc337800f0956 0xa7c4d1827f0b36) (w 0x19be2eb82a3054a 0x209c2de8a85105d 0x19bc00884ab0ff6 0x268c13f859b0a5e))))) (q (q (q (q (w 0x175c14f82a50546 0x320c14f81ef194e 0x19be2eb82a3054a 0x29e454ccc4d1759) (w 0x175c15282a30cde 0x2fbc62c82048cdf 0x301253cc009033e 0x206a583c163033e)) (q (w 0x104c5838a11129a 0x2fbc3ed8473091a 0x21d24a6c83b0ec2 0xfac5b386590d4e) (w 0x6f40ff4caf81ae 0x238c26282b702ea 0x194e32b865310fe 0x128c32980d304cd))) (q (q (w 0x237c2364653845a 0x194c3ea83eb089a 0x11b4358855a8ca7 0x1d6c1f5822d0946) (w 0x207a329c6530ea6 0x237e3c18765024a 0xc342098a110ca6 0x5bc4a68b0717de)) (q (w 0xedc2a284db06a2 0x29e42a3838b08e6 0x17640d382f30246 0x151c2d784ef0b66) (w 0xa7c13f854506a2 0xb542de85d7054a 0x1d6a329c6f50cde 0x2a124a6c0e301a6)))) (q (q (q (w 0x284640d87f9102e 0x1d5c3b0875d1509 0x1c4a508ca11195e 0x1f6c3ea87d307d6) (w 0x104c50d88df1422 0x14bc0a183d7091a 0x5141c583b708e6 0xbcc27785b317de)) (q (w 0x17342a283510a8e 0x175c14f827f0b36 0x1bd433782d50b7a 0x16bc2a2448d8ca6) (w 0x19bc16a848d0bb2 0x1b32246c5d70dea 0x2a1441e45cd8bce 0xa6458785d78fc2))) (q (q (w 0x211c401883118e6 0x194e13f84a50a5e 0x19be3b285e711b1 0x116437ac5e710f5) (w 0x19943a947139942 0x218422c86658eca 0x1c4c14c8b0f0dea 0x48c13f84a50ca6)) (q (w 0x2a143f04653834e 0x116442388031062 0x175a332c8610cca 0x1bd442388031062) (w 0xa740d784d30cca 0x129429781a70ca6 0x13c22ebc12304fe 0x8b413286590c0a)))))) (q (q (q (q (q (w 0x48c42387670fc2 0x194e091827f0dea 0x1d4c5bf865b0bb5 0x19962f384590eca) (w 0x2b7c1878bc31025 0x2fdc0cf471389a2 0x2dfc32b86930e26 0x221c33288470fc2)) (q (w 0x9fc2528653088a 0x734101465382ea 0x1996003802b0caf 0x30ec5ea8653186d) (w 0x175e28784b90bae 0x2d22329c06d0749 0x2f143e94713929a 0xbcc1db85d691b3))) (q (q (w 0x12342a285230a92 0x23240fc45d78b7a 0x237e00780129193 0x3c008800b0d05) (w 0x175a508c827129b 0x313c17745d7989e 0xb4417845d78bae 0x2b7e0088ba694f3)) (q (w 0x2322583c2211449 0x2df42ed4b4980d6 0x1ac098811c96fb 0x30ee1eb8548974f) (w 0x9a2639c5df0e49 0xfc5b74caf81c6 0x9625b7c1fb03ee 0x84c1734cb18836)))) (q (q (q (w 0x2b061428ac09967 0x246265ac4f70f85 0x16d265bc9ad0b26 0x2f9a65cc4bb096e) (w 0xa1c5394cbb8a22 0x26860b689a0997b 0x208a65fc78908dd 0x1de433c8acb1646)) (q (w 0x11cc24e88e90d8e 0x472474c5ef1032 0x7145a44b2380d6 0x33061498c1a9693) (w 0x1d6a164c2c90595 0xb2e2ed86791982 0x14fc29d83c31841 0x146e1e1851a9987))) (q (q (w 0x331622884550cfd 0x161c663cb390e09 0x16ac2d384510496 0x144c6624cc985ca) (w 0x1c9449d85390dea 0x120c23f8686998b 0x92466385849997 0x27be22a89ee8b0b)) (q (w 0x5ca663c54d180d 0x640c446cb8d96 0x61a666c1f703f2 0x15dc2d2401d803a) (w 0x2cc2661ccc308a2 0xb9c45182bd0576 0x30342804b318426 0x18e46664ccf89a6))))) (q (q (q (q (w 0x10344374cd18bf2 0x114431c89c3199a 0x176c34385f90c8a 0xb9c0e28b31057a) (w 0x2cc64518291051a 0x1312666c087127d 0x30ae26e8a311856 0x61e2fc8639030d)) (q (w 0x14224d0c9a10399 0x11e424e4cd38dc2 0x335e045820299ab 0x336604681930409) (w 0x336e0ff8c051341 0x33763388ac10eb5 0x2fa266fc7131151 0x182466e418d831a))) (q (q (w 0x2fa616085e30faa 0x337646781e51765 0x33862888cd318e5 0x1312671c133150d) (w 0x196c5bf4ce58f4a 0x33a62228a6c99cf 0xf025f4cbe90fd1 0x141423743c1843a)) (q (w 0x1c4c08d45058b92 0x33b6169879c99d7 0x47415a806707a1 0x33c6033820499df) (w 0x33ba679c17503fd 0x33be2ed862b0c0e 0x33ac31585e10bb5 0x33b61678cec99d7)))) (q (q (q (w 0x33ac67ac12d0eb5 0x177c1e58cd499ef 0x33e606f85f099ab 0x19f2100c1bd0401) (w 0x103c05280170682 0x12742e3837b0076 0x41408e811b0936 0x181446a8715020e)) (q (w 0xacc333865f0c3a 0xee2f082c7090a 0x2962f0847915ed 0x416128824f05dd) (w 0x2d621bdc3c31929 0x16f4411440f8056 0x11ec236461d99ee 0x1016202858899f7))) (q (q (w 0x4722c4c6390bf1 0x282c30281bd0856 0x148c3ce442b914e 0x1874546881e99fb) (w 0x1f543ad8713050a 0x18763f489590fd2 0x198267fc5bd103d 0x2f5467e4d01845a)) (q (w 0x207c116842a99fb 0x208c3ea8cf50b7a 0x340e41085e719ee 0x30a6333847b1851) (w 0x123440e85eb19bd 0x208c6818cdf99ea 0x1b3267ac61d19ee 0xb543ce4cf788f6)))))))) (q (q (q (q (q (q (q (w 0x16ec20d89d69a07 0x207448b8c691766 0x84c55749179036 0x2fa65f4882293af) (w 0x1314264833f09d9 0x24dc1c8830c9a0b 0x232c3ad43918a8e 0x232e2f088a70c0a)) (q (w 0x1ac39d814314fd 0x250416387791196 0x2fa467a87bf0faa 0x208c2f085db0c0e) (w 0x25060e28a0a9197 0x256a53fc0d919f1 0x6fc0e1817d02ee 0x5f623c85c682ef))) (q (q (w 0x338a2e3c1c51309 0x148418649858bde 0x338e2c8896e97d3 0x10162ab84050ab5) (w 0x17ea67cc2d11a05 0x282a681c07700e2 0x71440f822d0bce 0x1efc3ea88210b7a)) (q (w 0x232c66f88cb19ea 0x10641c8461d8c3a 0xb042f782ca8723 0x1e72165c8231042) (w 0x116a3eac29b0542 0x2c5a22dc6330d56 0x14962a385490a4a 0x1494355c3d917bd)))) (q (q (q (w 0x17bc13f8a869197 0x2daa58bc8230582 0x2dc413a8c0517a2 0x17bc6774b6b832a) (w 0x2f7e41187bf0582 0x171a66fc4a319c1 0x2fc448b84bd160e 0xb042f7881d162e)) (q (w 0x7bc30e82cb1046 0x2f7c41189d717be 0x94c2ca42cb8fd2 0x2564165491797a6) (w 0xc8c4e942cb8fd2 0x1c24410875b110e 0x156a583c5ef0c12 0x30145a84b178946))) (q (q (w 0x1fa4583881c96a3 0x235423d849c97bf 0x1de415f82e50cee 0xd442d783b717de) (w 0x1f5467e85450a8e 0x18742f7827f0536 0x33d615c886499df 0x17bc21588b11151)) (q (w 0x2f7c40e8cef0c3a 0xba2215c2cb0fd2 0x19c43848bdf9992 0x65466d4cc98bde) (w 0x16246154cdb8c3a 0x128c10d82170576 0x332438682e905ca 0x137430487230ce2))))) (q (q (q (q (w 0x9743cd88171036 0x30ae41085ef0c3a 0x17043f4827f19b6 0x33263df842b0596) (w 0x22ec1e38cc319fd 0xf4415a4cc390ca 0x33141de88070112 0x874170815f0e76)) (q (w 0x1e6c40b87f9042e 0xa3414884dd0f7e 0x330c2f785db0c0e 0xa4414686f10e12) (w 0x206c61584dd0c12 0x17bc3cd88170ff2 0x1292615c8210b82 0x2dac30e4cc38b7a))) (q (q (w 0xb2c3f48cc91856 0x17ea615c7bf0856 0xd9c26284c30042 0xab4284850d0a66) (w 0x57c3828405045e 0xb9456c821b1672 0x25ec37d870d05d2 0x18244fb87230ce2)) (q (w 0x206c2de881f0946 0x17bc3cd88170ff2 0x1d6c13f859b0b82 0x1d6e30e87d5039e) (w 0x1cec10e83cb11d1 0x16bc5da85d90112 0x12944688af3170e 0x7fc61b81e10b7a)))) (q (q (q (w 0x1f543ad8195040a 0xd4c2dc475b8c3a 0x23a64e7859309fa 0x21ec4e183c31649) (w 0x16ec11384450bfe 0x13840e78557165a 0x1e742b984db09be 0x5d40c58bd3098a)) (q (w 0x1e6c40b87f9180e 0x1bec40f861d0a5e 0x206c391870d13ee 0x2bcc0b488e895e7) (w 0x206c2de881f0946 0x1d6c5b5852f0c3a 0x18743df842b1856 0x10ae16587e90bde))) (q (q (w 0x228a3adc1b7146d 0x10242c347bf8f5a 0x147a2c3c5a70b56 0xf1c5984a37959e) (w 0x207410988bb0786 0x18243388709160e 0x9743cd88170ff2 0x2b3e41085ef0c3a)) (q (w 0x1434579c3750a3d 0x2c12583c97b17ce 0xd437281bb0cf2 0xd8c19984a117ce) (w 0x30ec26984d70a1e 0x13cc0c885450a92 0x10ac56787e8806b 0xdd40bc8a368377)))))) (q (q (q (q (q (w 0x23c45f3850d03ee 0x128c4fb872512f6 0xaf415d85bd103e 0x17043cd881710ca) (w 0x147a567c1c50a5e 0x14342ff83750dda 0x171c4bd822717ce 0x16f440f84a313ee)) (q (w 0x14bc2e0879b102e 0x2b3c104820d038a 0x128c58389f6960b 0x17fc2de86ed103e) (w 0x8341048b050576 0x205c40d81c5159e 0x14bc2e085ef0f36 0x148c01a879c959f))) (q (q (w 0x219410888cf0e76 0xd630e84ef139e 0x280c51d8ce317dd 0x13443ce852314be) (w 0x1de42de84a51472 0x13bc4e78035057e 0x18742f78819159e 0x2b3e2f78864806b)) (q (w 0x2c1610985ef19e9 0x17fc11787050809 0x7dc0d2804116f2 0x23c4174850d116e) (w 0x1c94338897b0df6 0x207c251860913ee 0x7143cd88170ff2 0x219415e82bb0b7a)))) (q (q (q (w 0x84c2cd85c11036 0x197c3e04b07903a 0x17bc17386710c7e 0x18743ea81c50426) (w 0x19c1d888068f83 0x1bcc50b838d070e 0x11142ec850f0a56 0x136c27a85b91596)) (q (w 0x28e43ce89cf0b26 0xafc3bc85bd094a 0x71440c87d50f82 0xd440e8b05160e) (w 0x2b3a379c5ef0c3a 0xd2423047c18426 0x9fc2db85bb0b22 0x7dc31f867105d2))) (q (q (w 0x17bc26984d102ea 0x1f5601a881d0426 0x201c1d980671191 0x1bc429f83b7077a) (w 0x5d426681f70c7e 0x13d45f785af180e 0x18742f787d509b6 0x5b401a881d0426)) (q (w 0x17bc32147d58b7a 0x1be458a8c068c87 0x5d426984db0a76 0x1f54287864303ee) (w 0xafc3bc85bd094a 0x2c1c379816d0f82 0xd440e8213038a 0x17bc30e842b0376))))) (q (q (q (q (w 0x225201ac2cb0fd2 0x25ec28641bb89ba 0x10ae25182cb93ee 0xd63f489590069) (w 0x190e128825504e9 0x25e2379c07d0239 0x62c60346f986c2 0x5d4066827a8fab)) (q (w 0x2c8a4acc1fd023e 0x25e62f084791372 0xe0401e81df00b1 0xad42e480cf01a2) (w 0x181c482811b020e 0x1b1c35e862b0c3e 0x33b4179403d858e 0xbd430e8035053a))) (q (q (w 0x15d43c34059806a 0x165c3fb41078f06 0xe0623c884a83bf 0x30ea30fc873093d) (w 0x22ac0fe46bd89e6 0x17ec57548ab823e 0x285e10281a69373 0xa0c582c21905d1)) (q (w 0x38c47b8a2a960f 0x2c961e58844962b 0x233a598c0470229 0xef43a14c2b83d2) (w 0x1d525decbbd0e72 0x13ec2a44cc5889a 0x1d4a66dc3d71993 0x1d52062c967018a)))) (q (q (q (w 0x1cc24c5c9671316 0x1f408f4cef8542 0x328e0078ca299eb 0x33f635a842708d9) (w 0x10041b88077182d 0x11b4237811d07de 0x270c48783410c56 0x11ec4fb86cd0bb6)) (q (w 0x33fe18786d6982f 0x341e39a83cb0fb9 0x270c4538cfd1151 0x342623d89ba99fb) (w 0xdaa56fc82f15bd 0x54c13a436b80aa 0x1f9c03787369a17 0x1f41b089fa9a1b))) (q (q (w 0x344623c87489a1f 0x1fa2689c5f10dcd 0x6446034d158bde 0x34660e28a3e9a2f) (w 0x28fc30281f30239 0x7ce16088a7155e 0x346e25984af0b49 0x11ba68ec4ef0b75)) (q (w 0x1b344878d1f86e2 0x237a690c47713ee 0x40a46fc00b0022 0x2d22691c0070012) (w 0x55c6854b498422 0x349623c8cfc9a17 0x1ffc4dc4d279096 0x3924dcc2131052))))))) (q (q (q (q (q (q (w 0xbe44fd46178c2e 0x84c65e4d2985ee 0x36c4544d2b8bd2 0x178c0f94d2d9a06) (w 0x11bc275846c83e7 0x34be288880e89d7 0x34c63e982871025 0x34ce4d1828718e9)) (q (w 0x3c00580110d71 0x11241dd887a9a6b 0x2c00886889a6f 0xfac2ad4d39801e) (w 0x4ec5b44d3b845a 0x1ffc3094b698bde 0x1a1a69ec7a71052 0x7a45d94d3f88ea))) (q (q (w 0x2cbc4f54d418a8a 0x8844a04b2f861e 0x10b4635842e9a87 0x1a1c2718ae098d7) (w 0x34b42fe84750e06 0x46406d85971386 0x112c03b807118d6 0x1c8c35186090e12)) (q (w 0x11dc68f84968233 0x27dc35d890f0232 0x1dca08cc44b0c12 0x71415b4497824e) (w 0x31ae23d877295c3 0x11c268fc1e90a89 0x5fc6114d2d86ce 0x11ec32a811c9a8b)))) (q (q (q (w 0x49c098872c9a8f 0xb541688c748e5b 0x212c4a187849a93 0x17ac2f088449a97) (w 0x25960e289649a9b 0x353e40782150e71 0x46a6a8c3bd1a8d 0x4c44bc4d53824e)) (q (w 0x1d8c09f87f092f3 0x4cc09687549aab 0x356606a88a89aaf 0x1d2a6adc3cb10f5) (w 0x34e26aec12d024e 0x11644094d399056 0x1f46a84d5f8eb2 0x35861de887a9aa3))) (q (q (w 0x31d26b1c6f31abd 0x1caa6b2cca108b2 0x357c1df874708b2 0x279a6b3c49b093a) (w 0x1cfc46f49e78536 0x328409b8d348e7f 0x1da422c884a91bf 0x35a65df89c29a6b)) (q (w 0x127c24d84791865 0x20543cb803c9867 0x1b1c31586f30eee 0x34d26b6c2fb1ad7) (w 0x208a6b3cd6708f2 0x212a6b7c769089a 0x359c6194d71991a 0x35ce0a18bce9acf))))) (q (q (q (q (w 0x12746af83bd10cd 0x4b43954d758936 0x4dc3c04d778262 0x4dc3be4d798ec6) (w 0x301a46fc8df1942 0x68c0c44d7b8c86 0x35fe3578ad29afb 0x11e44dd4d81823a)) (q (w 0x360e1698ae89377 0x22ba6c2cb7b0e61 0x35439189310d46 0x187a457c87b076e) (w 0x2d026c3cb95177a 0x10342324d8985ae 0x22141e3837710d6 0x1bd44e1872309ba))) (q (q (w 0x362e09688a888cb 0xb4c3bc4d8d81aa 0x1fe440b803b05de 0x363e3ce88230f36) (w 0x9ec2218033131d 0xf2c10a88a09b23 0x50c02c421580d6 0x22866bf86f280b3)) (q (w 0x35fe411880708f2 0x299c2db845f09f9 0x18ac08d4d93853e 0xb4c1774d958d8e) (w 0x2740f382ee9b2f 0x36666cb814483cf 0x366e3da8479137d 0x7b6169805d03d9)))) (q (q (q (w 0x35d435d86ad08d9 0x1aec6b34d9d977e 0x367e5ca811d0c42 0x368e08b8da18286) (w 0x366a6d2c0a51a69 0x26fa6cdc79906c2 0x122c08a4da786b2 0x1aec4f88d4a9b53)) (q (w 0x2efc311862111c6 0x27c46b189e493e3 0x27926a5c12d177e 0x1ed463a847908b2) (w 0xe946a74dab825a 0x2e544398d669a9f 0x20546af89ba9acf 0xb4c1678d9a9377))) (q (q (w 0x3346b3814305da 0x353c0fd42ed84ee 0x2d026a7cb95177a 0x4b46cf4b4185a6) (w 0x15b43d88a669b3f 0x132c2b8455f8abe 0x366417a47b18b6e 0x10ec2d684d09b33)) (q (w 0x10dc2668ab09b5b 0x2fcc3d8855d1b5a 0x13623d8c55f04ee 0x16dc5418273086e) (w 0x1ec42b5856114ce 0x1bcc4dd47b18abe 0x9dc17680cd13e2 0x27c408f42ed825a)))))) (q (q (q (q (q (w 0x359c4dd8aed00fa 0xbba541c12d019a 0x1746d14d1f9a3e 0x1ac6b54da385a6) (w 0x35d46b5c2fb023a 0x368c5df8d9d13e2 0x107420c87311a3e 0xc9c26684670616)) (q (w 0x9ec221843d120e 0x8dc2b68a7d1506 0x35fc3d882ed046a 0x1362176c12d1b1a) (w 0x2302541c2710872 0x119c1868441099a 0x2826d6c16f1586 0x1a341878d4f0286))) (q (q (w 0x1aec44580250c8a 0xe2c6ba83010d8e 0x36b46d184730916 0x5d40cc815300ba) (w 0x32c0b78a8304fa 0xfcc2b48d4b1b56 0x36346bf83e307ee 0xbb414f8299025a)) (q (w 0x47c6c189f0804b 0x359c4dd8d9b00fa 0x106c2b840a1825a 0x10f419384cf08ce) (w 0x35fc012827d0886 0x284066812d1b1a 0x961768299053e 0xc9e1698da105e5)))) (q (q (q (w 0x27c46a58d6b0935 0x11143988327177e 0x9b4269843d096e 0x334012856b0ada) (w 0xbb414c829f0142 0x960968d8d1afe 0xbbc16988cb0289 0x299c6c9845d05ea)) (q (w 0x289411a85611b0a 0x7bc2cd829f126a 0x940968d8d1afe 0x2840668d9084db) (w 0x7bc51282350ada 0x940968d8d1afe 0x50c6cf42ed84da 0x352c6d582d305e6))) (q (q (w 0x9f44ca899907c6 0x4b46c68d7f03de 0xa6405080cd004a 0x352a193c26d05da) (w 0x7a408a8bbf1ada 0x24b424f809503d6 0x4b439483b707be 0x36746b68d74899f)) (q (w 0x25404f8143177e 0x1cc42678d9f07ba 0xc2c183841d0832 0xca42228d2308ce) (w 0x10f44c7860b004e 0x334193856d0886 0x9b417682990142 0x4b46c68d7f004a))))) (q (q (q (q (w 0x25ac5768d66804b 0x64413d80cd0f62 0x159c2db40a1853a 0x9dc13d8d910366) (w 0x11145f88d8684db 0x157c1a583350876 0x35cc13680cd01d2 0x9b6050829d12d6)) (q (w 0x3642176caed12d5 0x359c06682770ada 0xa74050826d05da 0x36340968d7f004a) (w 0x114c22b86dc804b 0x2b84236849b015a 0xdc4471890f0d76 0x26fc05286230c42))) (q (q (w 0x28623c812d0236 0x9dc11082351b1d 0x208c40b80a1019a 0x2c92136c54d025a) (w 0x127c24d8d1108f2 0x1b1c3038ae0864f 0x2f821a5c3270653 0x157e16984cf83d2)) (q (w 0x15846c98b0d05ea 0x1ec451282350e62 0x1d1a305c1ef126a 0x34d422c8867042a) (w 0x28210ac12d0696 0x1cc43da87298956 0x26666a98bc08f63 0x26ee5df89f11386)))) (q (q (q (w 0xbba541c7b11682 0x2943da4b25859e 0x2c9417782d317c3 0x369c1da4b25876e) (w 0x2efc4f8811f00ce 0x27845928d4b825a 0x7bc51282750656 0x946c6826d025a)) (q (w 0x223427f8d1e964b 0x15ac3d88b75042a 0x2c94110823504e6 0x3634136860b0a9a) (w 0x151a10ac0cd004a 0x8e447687b1870e 0x30026a7c3d7164b 0x2d040a182f1059e))) (q (q (w 0x12840e2850c9683 0xd641ea86db1116 0x126c1da83b30d76 0x27c408f899900ce) (w 0x2e046a78b41177e 0x289413a84bd0656 0x3a4066812d03de 0x8d454143d581ce)) (q (w 0x4b4305821507aa 0x3634012826d0a9a 0x1ac6884215819a 0x182e66a874687ab) (w 0x1b6e69a845910ce 0x26724ccc56d13b9 0x9ec4cc819d0ada 0x1b3c22049f184ee)))))))))) (q (q (q (q (w 0x9b410a89f09507 0x8560128d8d03de 0x9b641188170141 0x353c48e83b713b1) (w 0x15a452e844517ca 0x7bc1958b7509ae 0x3a410a8271025a 0x153401280cd04da)) (q (w 0x5bc4b749f19b1a 0x2d061f183f31b56 0x15241db8da513b1 0x334096888d09fe) (w 0xe0c6d444ff853e 0xe2c2454beb97d6 0x2fac1da804b022a 0x32c169816300ba))) (q (q (w 0x352c1db893d17c2 0xe2e09681ef123a 0x3c3da86810141 0x247609689ba8917) (w 0x176169805d0229 0x24f4245816313c6 0x12ec12c8421083e 0x9b41c584390ae2)) (q (w 0x122a1c5c54d019a 0xe2c6c187b50e52 0x27c40d884ff123a 0x9bc13680e901ce) (w 0xa642a68d8d019a 0x9be0128215053e 0x1cec01e8d830ef1 0x221c23c89790936)))) (q (q (w 0x208c3cd87f90f3a 0x278413e403d825a 0x26641958d4f1682 0x2d044f0438b93ba) (w 0x9f44ca899d065a 0xedc194849e883f 0x15b421e84450a92 0x2e1461d841f0442)) (w 0x9409681ef0716 0xa6414f803d04de 0x194cd8d042a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,10847144907794660253719),(18,623995229644301100981844041753),(19,13356040329),(26,14362869846),(29,37782621509036969099001885),(30,41875712434703229737258766479007277081),(44,963876433666646102),(46,66498041301226114029617291),(50,1067447680156934282),(66,96218408689799),(77,62871706699349633019265160),(80,316950433195228363586554503190),(82,68724845707286),(83,7160007532965636809135149050757149),(88,8117414157133615882380),(98,136351656190009),(119,14362787991),(120,1657386792527913033),(123,100953275899617767240359950),(127,1278107),(128,3383607),(130,12953493683),(131,9298248970029465772060),(140,21270102386402158305244654156669796367),(146,47834124754969),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(185,194621209362531),(187,247607957162471253891663323170),(190,1711438235534524476),(194,10846928735012546469894),(195,2069053383298060412922936460328966),(196,10847144912192706764806),(198,1121523315976298665),(205,69823804979453883109982342),(206,1035923583082487942),(207,1035927981128999046),(211,1425454),(216,1884387),(218,13356179593),(221,4722911480553876881456),(229,11678351531),(230,11544125578),(236,562993938248892448),(239,1135012665119735840),(243,62871263891930617895567496),(246,8707732492638156464267),(249,68723839197216),(256,96218408665131),(259,788210208669253766),(266,5111768917316773664124390468870169),(280,11289920813158069854226),(284,1040449725382910156),(285,133052988022930),(291,7711671376794841366666),(294,126034796609696959604080660),(300,1135043461982617785),(310,623986462054060981719325155350),(311,5111768917316736703072902790373401),(330,2028399433919380983149711151349784),(331,614054529363309102598229131288),(340,136351858475181),(353,118211393167510),(356,123617277192009961460531234),(357,70375321452586),(369,34714232180086052712446159812967899255549509206050),(374,1135013221318860945),(383,14794739153262386675778),(386,16711983318),(392,1121523315976560841),(397,247614002861602096447494873094),(398,846849518089030855946956030024),(399,827042477460455760500823244872),(401,114907555758112),(402,1085481323139809415),(403,106394770366043600984932384),(404,5111768931824215540893267337273369),(421,623994320662247338662162718752),(424,16175169737),(427,128104380047494),(429,247613398214211335395356065798),(430,4722884453457547944015),(433,127007620407462),(437,130305953980587),(441,199018182058061),(445,18777373889420711876228171802628988962),(448,138555109081181),(450,1026942225236975816),(456,1085492869354692816),(457,7674777876003038527624),(460,1121529912375042229),(464,26599578134329822517215302),(480,111225898279992691517825041),(488,11745214507),(490,1134986277176074255),(498,247614305056154502556540813318),(504,12470512451469814947858),(509,7969948318975294357650),(514,921139219441970303187357696050),(517,8412683685340961161351),(519,1049465169229701263),(533,576523981134839850),(557,2434136767347830231678982132613144),(561,16644776150),(562,21270163250965454835942612282177503264),(565,9335174029561080512725),(582,139104932995265),(586,9187564044322335940742),(587,105563585773601),(594,1982691),(595,1117027414004367540),(596,136355079839911),(607,75264524642054433703206944),(615,8892262992566329548956),(618,132506655072457),(628,7627077366491404415415201427030088),(629,856689267492560260162136588294),(630,13282196226605859799080),(632,157233854021657),(638,1080992019110232232),(640,9150666051479267508390),(642,114860718586818256561471531),(653,13577380167729594302541),(654,133055337078985),(655,13429788193594314162220),(658,9187564041576107344045),(660,138554573168812),(661,131957301805228),(662,138554371711148),(679,1089989871509602502),(682,1666395641519816791),(687,8892262994766426644641),(691,16443400371),(704,1089998117913944265),(706,19940793260981850140194676532354359330),(707,7627107077052457967525339045756980),(708,10884029392041627942946),(714,5111783787408652626005323712725159),(715,8389328928),(716,1711436585998581813),(718,503638508511097500995821946896978467684418),(737,34714767393885933500583382057903757640672481845282),(739,70372771119151),(742,66526628151328),(747,139104396050625),(749,3539072),(760,14351864145614343323654),(761,8486466158039661658246),(762,14499438098204019736582),(763,14647012050793696149510),(764,14315123789751604543522),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,3449143),(769,316946806048744554688024018976),(770,3514655),(771,3547451),(772,3383424),(773,106394622359735001183821856),(774,3186959),(776,3514641),(777,2028448957264014187371642338213922),(778,3186967),(779,118477903405421912725274630),(782,14362787926),(783,4722762843619466592270),(784,3383583),(788,9187573042176412975271),(789,3547423),(790,14499591230488700059682),(791,14647165183078376472610),(792,14794739135668052885538),(793,14499591248083033849922),(794,3187043),(795,1139547611231617208),(796,3186983),(799,3383599),(800,2973999),(801,103916131229862),(802,3547439),(804,282280554095039643588122443794),(807,3187015),(808,2810167),(809,1504246261309030417),(810,1292603467974180896),(811,96218811318410),(813,3547447),(814,9298276032309361516649),(815,3383611),(816,8590426162),(818,96218811523207),(820,563016481593065532),(823,1089937637928304672),(826,111830102944390724457275474),(828,3547457),(829,14647165200672710262850),(830,2028448957264014187361744988487686),(831,14942313105852063088706),(832,80273610948709),(833,1035908187906162790),(834,1089951383434608754),(835,15052993570294320398402),(836,1080944184179867760),(837,1878064824006098994),(838,3383631),(840,2941263),(841,3481935),(842,3514703),(845,3187027),(847,1067478470241165512),(848,38690090848689112069111840),(849,3449175),(851,3514711),(853,1085492868750647441),(854,3383643),(855,2842911),(856,3039579),(858,3514715),(860,702641815480746012),(862,1085494517682217105),(863,13023977838920633810992),(865,1540294300385599510),(866,1116972981198831736),(868,114363101438023),(869,222109000056931),(870,70374918848544),(871,74962256293719262833090758),(872,2941275),(875,1540294300385599558),(877,871585959134209438808306614297),(878,282280555275775397087943393298),(880,3481963),(887,27985068106),(889,157235464757280),(890,66526359715872),(892,199018853031983),(893,3416435),(894,3449203),(899,8590606410),(901,38690090862199911957856288),(902,3449191),(904,1504258906229702735),(905,14362787863),(907,576529479028670524),(908,76171477306276165937881288),(910,921139219441970303187357958226),(911,972895730972352647),(912,3121280),(913,3440768),(914,3473536),(915,14564376781),(918,10470162465),(920,1026919683100868776),(921,130305081319584),(927,810742502202146832),(928,1035907085977903119),(935,80273610948632),(941,1040455771153162409),(950,70374918864975),(951,4722911480553876947000),(964,23287267370),(965,113812742193227),(967,819735405792378934),(969,864771402066083904),(970,959381633421082768),(972,927840490828922958),(974,963869287847886934),(976,1121523315976626377),(978,2454431560583041301546289728946210),(980,1035943925054292115),(982,2629760),(984,132505111470283),(986,1135006073687965820),(989,83021718093838),(990,1121528813870399686),(991,4722875425365424463904),(992,508942496047685664),(993,1121523865061171369),(994,9187582063123053093072),(995,76171514217785310546690228),(998,76171514204269013099806900),(1002,8929052894624254124201),(1051,76171477310752275358351477),(1062,1080959577744744497),(1063,12618090917005236035663),(1064,100954456603859264345817158),(1065,196819561537603),(1066,196819561537571),(1067,125359158403281),(1068,113813011112078),(1069,132506990731433),(1070,2629919),(1071,21542207510),(1072,136354877718617),(1073,1035894442332856409),(1074,576496490458251296),(1075,136355548889177),(1076,19193667606),(1077,3449209),(1078,193519952724033),(1079,13872496542763753201752),(1080,2892063),(1081,194065949966350),(1082,1540278906819895321),(1083,576527280542253112),(1084,2891904),(1085,70374650413088),(1086,1080990364070625361),(1087,3481959),(1088,576523981134807078),(1089,576527279736946744),(1090,544999334170386520),(1091,16644751449),(1092,100615380738099),(1093,74962256293719262832951494),(1094,16174932169),(1095,8523422700980246069390),(1096,8412692695292820635790),(1097,68727060889680),(1098,576522881690370096),(1099,13624746122),(1100,1026937277300465809),(1101,29058400270),(1102,8590196750),(1103,11142297321521979711530),(1104,50582836863008),(1105,96718788444595699400957984),(1106,131951865233501),(1107,3506304),(1108,8590196758),(1109,1734183115005916004366),(1110,1080949679992610877),(1111,7637528555652408147993),(1112,101167351095319),(1113,1585329197147168785),(1114,19193667598),(1115,166029477404686),(1116,911162559004888571988586995760),(1117,124523824041323385426673696),(1118,11437526296992653131814),(1119,1117027414004408500),(1120,16175136973),(1121,118211527385238),(1122,7933005284633293947047),(1123,72846340956984881857486982),(1124,216198623455870990),(1125,9187564041576107057297),(1126,2629947),(1127,136905372827879),(1128,1044962122311065775),(1129,559606930624056423382736355374),(1130,3514721),(1131,3394597262067920928800),(1132,12323352882822146080782),(1133,12885958680),(1134,316950432973831394361021431840),(1135,810742502202245153),(1136,14564319433),(1137,3416379),(1138,2580767),(1139,3121499),(1140,626472924366146514227314466984),(1141,1134987379708313724),(1142,1040449725382910154),(1143,127005875364010),(1144,3481903),(1145,1292563883072208918),(1146,396364600662482976),(1147,1292563883072307222),(1148,124526997282158519394205728),(1149,2810191),(1150,139101174341792),(1151,1040432131183337622),(1152,1117010367546597430),(1153,2892119),(1154,3416445),(1155,824241204979908742),(1156,14315123807345938333762),(1157,136354877939814),(1158,2892111),(1159,3416411),(1160,62871780468301629917683794),(1161,1139547611231748312),(1162,2744607),(1163,5111783787408652626005323712716967),(1164,16644571265),(1165,136351656714294),(1167,3247018808625516978190),(1168,1044962120432017583),(1169,1089997560506671187),(1170,138548934615101),(1171,1035913683047817277),(1172,1089956879381569597),(1173,13208413754460270542886),(1174,9150670557827942875304),(1175,100617059377294),(1176,70370891841550),(1177,16644964481),(1178,16711983288),(1179,16175014089),(1180,8855414550312466382990),(1181,3481969),(1183,1040445877024571527),(1184,8590344239),(1185,172631714553885),(1186,96718788228417968880746513),(1187,1585329197147226129),(1188,932356736584630410),(1189,113812742193290),(1190,8486529193589024817254),(1191,1121523863249158325),(1192,113812742193233),(1193,138554371571884),(1194,15200693613227128848416),(1195,4722659249834531635232),(1196,747802228713698135723328405518),(1197,2028404385074964498368057458114566),(1198,2028404384168011861222355525255174),(1199,113643749955256794804297784),(1200,166029410222094),(1201,936862532081139847),(1202,270243468587352078),(1203,136343804387383),(1204,4722659249833994698784),(1205,1135013221318860956),(1206,136351119769643),(1207,1085492868750647503),(1208,13208332681418425950255),(1209,1400676665629884486),(1210,103915594293390),(1211,172631043571767),(1212,68725382701073),(1213,3416427),(1214,50582836740118),(1215,106115490046121),(1216,1121528813870399654),(1217,1630366293939535914),(1218,4362567736),(1219,14020102025498623443004),(1220,101167351906355),(1221,136352327213111),(1222,73148498413213370851410063),(1223,8486470663288824971398),(1224,936862535235461255),(1225,8929192519404828639367),(1226,8486326530506415587462),(1227,1040449725315760270),(1229,38689795660251537076518944),(1230,968389382498336903),(1231,100615380688935),(1232,1116998273120690314),(1233,819754099772031030),(1234,1035933475129811008),(1235,75264635363109006095352008),(1236,233653469265962),(1237,12953493664),(1238,16913006721),(1239,977398780709625990),(1240,69823878608786598065922194),(1241,1121529362552316105),(1242,136905573990569),(1243,819750799357165583),(1244,4867939252799351648780355394158598),(1246,157236001505305),(1247,50582501195798),(1248,563016481593032760),(1249,70374918914080),(1250,8590688338),(1251,139104395854029),(1252,8389279818),(1253,19260735530),(1254,2066283061724913541134),(1255,1139547610493149365),(1256,136905372786896),(1257,113647919311233919278915609),(1258,22481731598),(1259,563012080190742560),(1260,576509136184016918),(1261,576509136184016910),(1262,1040449725517127830),(1263,23220691018),(1264,7674777888649368625296),(1265,114363102093451),(1266,576511335744552992),(1267,1139547609419407541),(1268,252231819058216982),(1269,1657386792527921231),(1270,1085494518957400233),(1271,12987084355169583439904),(1273,121504625524768),(1274,576509136654090262),(1275,3408000),(1276,576529477686001693),(1277,355825057190379534),(1278,14020102025498287898653),(1279,1085495067505434827),(1280,576529479565672540),(1281,132506990485703),(1282,9187577559523492823249),(1283,116009685147786),(1284,576509136654090295),(1285,8590344234),(1286,576491542320398358),(1287,190223229837391),(1288,1035926881885814886),(1289,50583440990233),(1290,114363102478471),(1291,11141234734),(1292,932356186828890247),(1293,8486475169637500305608),(1294,8486479672687237652682),(1295,23689691150),(1296,109413756493959),(1297,1121523865061089449),(1298,8486331036855090659496),(1299,1896072624640639046),(1300,1562819445616410656),(1301,157236001693728),(1302,1085494518957547718),(1303,2515308503280075497729613917339700),(1304,13208413754460270772294),(1305,869295345343209638),(1306,1121523315976634537),(1307,2515296122368525333366585419956258),(1308,1121523315976364201),(1309,8560329705974331457736),(1310,1040455772629557383),(1311,8590426154),(1312,1121530463808970968),(1313,1094493471136735379),(1314,100065692762251),(1315,1585329197416046624),(1316,9150553451042149302470),(1317,9150675049881019793554),(1318,132506990518417),(1319,7302553858654636807934968194465862),(1320,2974031),(1321,72846340947973834312122568),(1322,121504625459232),(1323,12952510521),(1324,1040445326933483655),(1325,12322934004626561294410),(1326,1040450275608510671),(1327,1121528814205984976),(1328,1612380482799722594),(1329,157235464634385),(1330,936862535503962251),(1331,1121530462130938039),(1332,114363102494918),(1333,123615875086320927223398406),(1334,9187573055923462799573),(1335,106114483224733),(1336,972895730904776839),(1337,576496490189815840),(1338,14564352151),(1339,123616539322239865447612450),(1340,1139516820946329760),(1341,19194306592),(1342,1040449725516931207),(1343,14351864157160289263626),(1344,19194372128),(1345,614090803558148201128545271958),(1346,2434173912500959517221948391612463),(1347,576496490458316832),(1348,8486466158589753524424),(1349,940873120095320660024565923891),(1350,517944747164434454),(1351,10134487072),(1352,12953550905),(1353,118761685827607),(1354,1117025214578606253),(1355,1666466560019808338),(1356,1085466477988249768),(1357,2028456387322359833842973107478534),(1358,14462751814677760114728),(1359,2271889873848535090615370251567138),(1360,4243237582343708008527),(1361,199018181902347),(1362,124526480584161725298573400),(1363,1657393389933232207),(1364,576508583206920206),(1365,118761685434451),(1366,940909693458729988909940834361),(1367,68723839205408),(1368,1121523865061171383),(1369,66498742345067554189582476),(1370,118211594076231),(1371,128457260727661745998151750),(1372,901329760961728951386278281259),(1373,11806479223652350337056),(1374,48382874091549),(1375,23220338767),(1376,11806492703664571342873),(1377,1085494518957662409),(1378,114859759342597481028821024),(1379,16175169617),(1380,27985150026),(1381,1139536064882999453),(1382,16644776141),(1383,35738154827808),(1384,117269494144196338226946082),(1385,23220420687),(1386,13429788193594314203180),(1387,139101174235293),(1388,11806492703664101392409),(1389,190223229837386),(1390,118761684885575),(1391,1089970077414260850),(1392,21072592943),(1393,1504253408134668358),(1394,8296332496021207130562548075782162),(1395,122407428963142850071593026),(1396,106115489833105),(1397,122105197422654854925770786),(1398,106115221397649),(1399,136354006204615),(1400,118761685434439),(1401,13429788193594314154028),(1402,1040450275608019079),(1403,576511335207272470),(1404,2028456387322359833842973107478546),(1405,70376462450775),(1406,940873120095347681622732800057),(1407,11806492736650255728672),(1408,118761684885527),(1409,157785287942158),(1410,96718788228417968478093329),(1411,96718788228417418722279441),(1412,8523364151436311453843),(1413,1666395641519685651),(1414,136902151209143),(1415,8560329705972183711912),(1416,1089971726278901906),(1417,136905572950073),(1418,391843957598208032),(1419,1666395090958565426),(1420,1121521666105204940),(1421,3506241),(1422,1040450275608289415),(1423,8560329705974532849870),(1424,4722762847470978596889),(1425,157233317150737),(1426,1085494518219407567),(1427,1044962121035997319),(1428,100066766545042),(1429,936828446482432015),(1430,576524531696156754),(1431,111229698818183583326920775),(1432,66497856824778177679360139),(1433,1288143856530440224),(1434,1121523315305275561),(1435,23221330002),(1436,123616834470152191827386402),(1437,13208413748962376736809),(1438,576509136318234653),(1439,113808983597131),(1441,12214255649),(1442,297140974714950986839901093940),(1443,1288143856530407456),(1444,35737282281489),(1445,133055471313042),(1446,1040450275608486035),(1447,932356186829086859),(1448,11745460390),(1449,4169360520861242884110),(1450,113811198886033),(1451,7121294492848293650486),(1452,1049465169229701254),(1453,1135007167561515040),(1454,1117027414004359348),(1455,7933036814230610911367),(1456,968388282986668167),(1457,1634898480936575074),(1458,972895730300936330),(1459,1396179110161997846),(1460,4362469405),(1461,127005942538415),(1462,14020102025498824507437),(1463,3367548648892260790728930442054176270729756678),(1464,1040432681274695830),(1465,968391031765778567),(1466,1040455773166624934),(1467,73148498413213370851410054),(1468,2089335797133173826439968242941962),(1469,15369437304),(1470,576487143736950822),(1471,1396179110161997862),(1472,125908511481958),(1473,8412692696942356586638),(1474,9150634525731381903510),(1475,127008760782983),(1476,113643749973274493660758072),(1477,1630366294275317807),(1478,14020102025498824941628),(1479,1035947225669755014),(1480,1666395641519857714),(1481,1121528814205796553),(1482,113259361722383),(1483,12322888959833724805134),(1484,576486593645559822),(1485,576504186167099414),(1486,76171181775508936722153504),(1487,1540279456911474743),(1488,12886081569),(1489,12987084357369210339357),(1490,927847080649941007),(1491,19193520145),(1492,103915594236042),(1493,1062963873483456566),(1494,1026919682832433320),(1495,864790096045736000),(1496,138554371612844),(1497,138554640236716),(1498,8523413693231168536710),(1499,8486466149785069477952),(1500,101716571013289),(1501,1139547061341700269),(1502,131955220938833),(1503,16912711773),(1504,136349911556124),(1505,183623811194950),(1506,183623811194894),(1507,968374537145409671),(1508,9298248963432396005392),(1509,1035927977571672118),(1510,127008962691278),(1511,136902151053472),(1512,11745288327),(1513,9187577558973266985127),(1514,12416573609),(1515,111225898316026438285582384),(1516,111225640025577860217970735),(1517,1896078671618916402),(1518,1085482423054246044),(1519,34348856770753160829398245299835047990855842676768),(1521,599232500218713724553526886600),(1522,131957033476281),(1523,199018853187631),(1524,9335137999114659856584),(1526,16913465473),(1527,9335151509361906786461),(1528,138555177181353),(1529,1121502422369714342),(1530,35737819283481),(1531,118761685573767),(1532,9150242661980829327447),(1533,8597218685024632193230),(1534,106115154387104),(1535,133048558100567),(1537,139101174431917),(1538,11745411211),(1539,1089972277175812262),(1540,76473561182718136101077164),(1541,74962293173675168007315629),(1542,128104850071694),(1543,113812943519882),(1544,131957301805227),(1545,157233853997081),(1546,1080977172481056822),(1547,316947410364017349121070596125),(1548,1711436585461579836),(1549,1441187618913452057),(1550,1582191371073917348503010435743750),(1551,8929048386624566739079),(1552,18112759891526742782501747786997104674),(1553,1612351895497400358),(1554,1116998823077920941),(1555,128106460790951),(1556,1418704257271726109),(1557,1121528813870096557),(1558,139101174431925),(1559,139101174423733),(1560,76472970675218251997610152),(1561,106394770212921213654335520),(1562,927827294809628700),(1563,15906234534),(1564,15906463915),(1565,132506722099345),(1566,76171477306280015704719528),(1567,13208337187767973437478),(1568,11745214503),(1569,11744370703),(1570,7121276478999942758446),(1571,8486470661086043488339),(1572,1139511873076887718),(1573,599232499037977971053705937064),(1574,1974501),(1575,139104396050621),(1576,8523413690482456576143),(1577,69521204589668203077222534),(1578,1094501715057696903),(1579,101167351849095),(1580,114909770907791),(1581,1589839395522576444),(1582,75264635363083714307678375),(1583,69521130766659259036942470),(1584,69521130766643865874161798),(1585,75264635363083714307678358),(1586,864776894657339417),(1587,936862535235526801),(1588,1121530463808970936),(1589,105563586011200),(1590,828762948898177171),(1591,9150675058121249792105),(1592,564555066033151200969620537478),(1593,28455182449),(1594,1116991675178483832),(1595,9298249001915302977622),(1596,199018181943338),(1597,76171477306276165669421137),(1598,1103500670391722134),(1599,9187577545228230860983),(1600,8929273571555952459945),(1601,124806650757288),(1602,74962256293718160435437736),(1603,68915413320611904489603206),(1604,8412526040113757872262),(1605,9298249016208954138736),(1606,1116978477884440669),(1607,13208413755560453529670),(1608,936862533154881671),(1609,123615100178949695544115210),(1610,18777373889419200718953653516160606242),(1611,968375087236792467),(1612,1040432681274720431),(1613,114363102224523),(1614,1121521114201645228),(1615,2064499),(1616,98967590600728),(1617,1026919682631098536),(1618,8486430115490425069607),(1619,75264524642109965081100456),(1620,172627352502319),(1621,157783945527343),(1622,270243468587302926),(1623,1396163716999208998),(1624,1135043461982658745),(1625,96718788444595699669393440),(1626,1121523315305357481),(1627,134703060787329),(1628,16711983320),(1629,1630371792168960047),(1630,4722911454162376327200),(1631,50582501425194),(1632,1441218405574606873),(1633,2072803),(1634,105559089668160),(1635,828762948831068275),(1636,136905372598441),(1637,15053106169082238533698),(1638,1040445877024596103),(1639,74962256293718159898493070),(1640,411078048925814595148352666896638757109794),(1641,233653469462570),(1642,1585335795894714385),(1643,113811198918795),(1644,113811735830663),(1645,1121528812259319953),(1646,9298280541963551563947),(1647,563013182924054570),(1648,68727060840490),(1649,76473745672688417816322255),(1650,487304456093550977346198510397108112375842),(1651,1950121864328568870),(1652,9187573055923462774873),(1653,117659959009312),(1654,7896075762190894997590),(1655,75264044819574826139541676),(1656,11745411087),(1657,11745443879),(1658,1288072927291637782),(1659,70374113148957),(1660,9335016377732847435862),(1661,23220338717),(1662,70374918905888),(1663,1540340481685913687),(1664,70376462188599),(1665,14942159963120948363279),(1666,891425031574052344718489354278),(1667,1080963975791386678),(1668,576509132962766870),(1669,828762946549137542),(1670,7600923328665922953231),(1671,43435407302688),(1672,138548129538064),(1673,13466420430076284846086),(1674,117660630130774),(1675,8929264564356697718953),(1676,8590426159),(1677,1693423836756484184),(1678,1121528813870317752),(1679,1085495066498629805),(1680,8590565408),(1681,1269895),(1682,70377133498400),(1683,9298275976233999851552),(1684,43435205853198),(1685,4464621008333423632416),(1686,23220338699),(1687,1080977168656080974),(1688,9150512902143969075257),(1689,74960116241692341310070841),(1690,138555109113945),(1691,576508586361430048),(1692,1080962878159519856),(1693,1666395090623062071),(1694,594245071879327059109264850984),(1695,15052993575242122723394),(1696,138554640236733),(1697,12013535279),(1698,13208386727914703872047),(1699,576504734916255758),(1700,9335169500120178032760),(1702,16913399937),(1703,1085494518219399313),(1704,4722875433061401755677),(1705,19193372694),(1706,131954281152545),(1707,1572897),(1708,70374582911001),(1709,576522880616235025),(1710,1277985),(1711,136353266999374),(1712,576522880616620064),(1713,10552654616125122142240),(1714,1116991675178483801),(1716,1134992876594987040),(1719,138552827412569),(1720,1135043456009175133),(1723,1179681),(1724,131951865233441),(1725,1089975026022015142),(1726,10847144912193310744582),(1728,50582836740110),(1729,106114483200145),(1730,6789212565475876470904),(1731,594273483849931487716397285398),(1732,1139516820946133137),(1733,8590139414),(1734,8590647321),(1736,69521167673662056447795350),(1737,616567892894588970784754426024),(1738,23689691158),(1739,106115221528733),(1740,106115221528720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387278,get4 s2387278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e0416185691115 0xe2e25e89dd0656 0x1760f6805100b9 0x21e40f6c6db064d) (w 0x303c233441f825a 0x1c5b9808717ee 0x35a2245c27d132a 0x119c18587311b06)) (q (w 0xb0c2b6843d088a 0x6d41aa84408587 0xb0c24541b5806e 0xf4194838b083e) (w 0x363409681ef04de 0x85414f8299004a 0xc9c0338872807b 0x111421b8bf11272))) (q (q (w 0xa740b38a330c52 0x15845334215819a 0x8845f8834b088a 0x2844754215842a) (w 0x2943a440a18d02 0x1b1c315811f00d6 0xea421d8445093e 0x47a137c719076e)) (q (w 0x9bc02b80671956 0x13cc51982210ada 0xae408581090366 0x223417a82ef1766) (w 0x72c14e82ed12d6 0x7b2084c1ef02ce 0x85405081091b2a 0x33413680e901ce)))) (q (q (q (w 0x942a68d8d025a 0x9601e829d05da 0x2865f8856117a5 0x6cc0508bb3083d) (w 0x9413b827b0322 0xf414e816705da 0x39c0748158804b 0x9601285be807b)) (q (w 0x2df2050c0cd1b15 0x10444b74109838a 0xcac5c089e10882 0x1522085c4bd13ba) (w 0xf740f341ed8646 0x119c18583070e62 0x110c21e8027118a 0x8ec00680bd0126))) (q (q (w 0x31dc442409384ee 0x2084443881d1036 0x21144e0884083cf 0x9b603e8b52842b) (w 0x9be1958b811505 0x16ac08384850cb9 0x854391886b10ee 0x222a083c49b1ae2)) (q (w 0xcac5c086cf0b02 0x337c42142c3897a 0x212c423883d12da 0x2c440cc890685db) (w 0x9be25e826e8647 0x2dda193c0711139 0xca6588898d1922 0x1ea4588803316ed))))) (q (q (q (q (w 0xe2e0b48d168697 0x201c03e83bd0c3d 0x35843cc43a9903a 0x854421441f9a72) (w 0x1d0c5e4886e8917 0xe2a27fc74710fa 0x316c24d4569853a 0x12164248783090a)) (q (w 0xcac52e84150a9d 0x18a619584408c3f 0x1a06398800b1329 0x321a367cd4905dd) (w 0x301c36dc00f0016 0x15a460182ef05a2 0x276238cc5d7096e 0x123463a8523158e))) (q (q (w 0x1c6413f82991106 0x136c2de8569019a 0x30bc39847198bae 0x175c25b8c0304ee) (w 0x1d1c1eb88128e53 0x1b1c3158b230de6 0x148c2a383b7093e 0x42a439c48d18ea)) (q (w 0x21ca085cb751a9e 0x1ca413f82991106 0x15a42eb84db0e32 0x6cc2eb47198b7a) (w 0x30bc11d8009033a 0x220a394c27704f6 0xa742eb887309b6 0x2a3c394827f0532)))) (q (q (q (w 0x942de81ef0e32 0xc3c6874719825a 0x2a3c08584411abe 0x1234443844503de) (w 0x2b7438e410b894a 0xbfc36a8701149e 0x143428483750c66 0x1c8c4bd86fb0e1a)) (q (w 0x42c43084a313ee 0x7bc4b685bd108e 0x221c222852f0b82 0x116424688311006) (w 0x4b438c845308ae 0x34243bb410b804a 0x9b238cc8a5077a 0x35f40fc472986c2))) (q (q (w 0x17ec322863d03fa 0x9b424f83650d8e 0x3440e2807d077a 0x20741d48807019e) (w 0x7e6096879b0ff2 0x9b65de8b9513b5 0x204c4218d510f09 0x10f457784428753)) (q (w 0x1e6e2c58bd28c7b 0x2c32439c5bd0049 0xcac448488b99f2 0x126c38c849e911b) (w 0x46c6c486210d76 0x31fc1fe47199b0e 0x2c32448c0bd0ace 0x13342db88c58b9e)))))) (q (q (q (q (q (w 0x9ec13b88910886 0x363412e81f9123b 0x42c25e8873004a 0x3584403493d8142) (w 0x104c2ec498d903a 0xff40b682d10a56 0x2f42b3823b1496 0x5b41688c088a57)) (q (w 0x1cc40498d988acf 0xc1c20d84190ace 0xe2c21e863d0616 0x14ac13d819904ee) (w 0x21cc0f78277127a 0x12f401281f90142 0x24e12e8d8d0216 0x10ce2198be509a1))) (q (q (w 0x2742b3c0671139 0x9b62ec81eb04da 0xc2c209800f05aa 0xc8c52583fd07ba) (w 0x1e643948d388647 0x149c4f985d88e53 0x5bc19183f5061a 0x16045ae872905aa)) (q (w 0x6640da82990866 0xa74252829f0a02 0x10641ee826c8647 0x18f41a488bf060e) (w 0xb54191843d0886 0x14040cc81b50e52 0xa7414f8299094a 0x4b412e81f90126)))) (q (q (q (w 0x12f4439810b1b1a 0x222a049c0a1004a 0xbba0dac38b123a 0xe2c0da826f19f2) (w 0x14dc44141b5894a 0x2074410810910f6 0xa74280826f02ea 0x24c0da827f053e)) (q (w 0x12946c6812d0142 0x24e085802510e6 0x1114050c8c50b71 0x42622c838b0d9e) (w 0x357c03e8b031ac5 0xa7c4338d5f077a 0x221a084c12d0212 0x129405081b58586))) (q (q (w 0xa7c0da40a1888a 0x129404981090142 0x24e439810b004a 0x3642050c2530475) (w 0x1c6406682771122 0x9dc2958d908213 0x42608488a9019a 0x220c03e84dd1019)) (q (w 0x360c1d4811d114a 0x21ec4e18605177a 0xa7c14e841f114e 0x2634084827f0532) (w 0x2894004823a8213 0x164c60381b3033a 0x3da0dacab10b72 0xef445380cd0d2a))))) (q (q (q (q (w 0x221c6af807d1736 0x6d207bc44510ce 0x42422280f7053e 0x946c6812d03de) (w 0x3de04988730216 0x1de40c084810635 0x14c402c84c50986 0xf2c1e18be70e76)) (q (w 0x128c1e3897b0e1a 0x27dc391887b1386 0x205c40f881b103a 0x364c2c9823a80b3) (w 0x23145e94109944a 0x39c0848169180e 0x1e0c6148ca88213 0x34403b89308303))) (q (q (w 0x12b420186870bfa 0x155c2ac815105fa 0x1bec45283c70302 0x27dc43d89c3064e) (w 0x28c58682b905ae 0x15cc2c9836f0476 0x9ec1108bd31632 0x6d402c810904ee)) (q (w 0xe5c0f7812d126a 0xae40338cac8213 0x341b682ef0762 0x267431e8b77060e) (w 0x33413b82210a56 0x16443d83b71152 0x4b4084839703de 0xf8c547843c8213)))) (q (q (q (w 0xdd433f87030e3a 0x25ec37d8be70a1a 0x20c44b689f70946 0x221c43088471006) (w 0x115c22c81b50303 0x4b4084844508a6 0x129a084c1ef0b82 0x2cca0dac8bf18fa)) (q (w 0x1a04006852706da 0x11cc2ec84b90652 0x1fec60b877c83f3 0x1a0456f8d1b0f3e) (w 0x7e416b82d51a92 0xedc6c580cd036a 0x21ec4e186050e12 0x4b402c88a70c12))) (q (q (w 0xa7414c839703de 0x60202cc109053e 0x1114229845708b2 0x3dc084829f00b2) (w 0x4b40f788730126 0x42c01285c11b1a 0xc421b89ae804b 0x4c4035895880b3)) (q (w 0x188c47189428127 0x24d42ca8c0681ef 0x42e019819c8213 0x1d2c01d88b11aa5) (w 0x1d5c3a6875d1aba 0x6066258a248077 0xee3a580f70075 0x19140498aed0e55))))))) (q (q (q (q (q (q (w 0xec45385db0c0a 0xee0128769038a 0x24e4208c8b1721 0x20fc41d85751719) (w 0x2b436e40f79072 0x2b844ef846d06be 0x115431188e3121e 0x25e45918cfd08a2)) (q (w 0xbcc395812308f2 0xa7c3b3875d1b06 0xa6465082d30ed2 0x1534012803b053a) (w 0xb1c68c403b8b7e 0x943b4803b0e96 0x2b616b82ee8077 0x32846c18ba70e55))) (q (q (w 0x18140568299053a 0x2b601d8025114e 0xec2de8c170ec9 0x35743ab874d0eba) (w 0x9601280ad0e96 0x207201dcb7916f9 0x2212056c763089a 0x1dbc34441b58aea)) (q (w 0xd5a0fcc6830d8a 0x7ac032426d8372 0x7ae2f683c080cb 0x146a137c5ed1145) (w 0x17945eb43238bbe 0xca6626892c864f 0x28da0bbc14f02ed 0x313446343498962)))) (q (q (q (w 0xea62f3870a86af 0x14921e0c14f12b5 0x5bc46543dd82de 0x120649a89168867) (w 0x27ba171c5ed05c5 0x17840be45018bce 0x146e2f48cbc82fb 0x351a1c8cc4d0721)) (q (w 0xc0c3ca4525824e 0x210c04988388a57 0x13fe1e584fe8127 0xbdc40086d70ff1) (w 0x14de0f28ca285ef 0x29e22cac5230a8d 0x113c43b45e58532 0x328441b8c750f3a))) (q (q (w 0x7e65fc81f8889f 0x17a644189c10cb9 0x113e13f829d089d 0x1a0616782d318e9) (w 0x1c0e6c182cf18e9 0x2c007801103f1 0x1f540d340118f3a 0x7e614e802502d2)) (q (w 0x21ec10a870909fd 0x221c13f81230c12 0x182435d8106842b 0x9fc09182150286) (w 0x50c27f4107910e 0x270c43d87091ae2 0x221c08388430c12 0x1294642812305de))))) (q (q (q (q (w 0x41e01281a703f2 0x85644185e918dd 0x1d8a27fc9bd0ed1 0x1c2e40e85e9937a) (w 0x2214242857509fd 0x181444381e7173a 0x182438a80f7114e 0x22bc20f41e78246)) (q (w 0xb4c443841f9942 0x48c0f38ced059e 0x35c438b41e78572 0x210c28886811096) (w 0x79e15c81e71096 0x79c242c1951af5 0xbac0fc8025034e 0x136c0f64107820e))) (q (q (w 0x2aa43b341e79106 0x80c03381e71042 0xca46268bad03ca 0x69c177827f0532) (w 0x41c443897f0246 0xeac5da41e7804a 0x12945c3854709b2 0x8146268bad03ca)) (q (w 0xbbc0ca829903fe 0x944bf81e7034e 0x30f419441e7820e 0x25ac19481e903db) (w 0x41c0f382eb03f3 0xb4c3ea8bac8d03 0x12146268681059e 0x79c1758025034e)))) (q (q (q (w 0x35c44c34107820e 0x122c38a82151096 0x23bc44382b90c12 0xbd416e827f03c2) (w 0x113a0f3c9ab05e6 0x26ac17982f505a6 0x41c01281a703ce 0x85610a848a83cf)) (q (w 0x2ff40d389ab1531 0xbcc60581a685d7 0x41c0f382eb02de 0x50c3bf4107804a) (w 0x79e43d89f910fa 0x251c6b881430e8d 0x26f43b042eb9386 0x26f43b3444f9036))) (q (q (w 0x165c23244859042 0x1c3409184dd10a6 0x18243848d1b0e46 0x165c422448b910e) (w 0x20fa38cc1230d03 0xbaa0f3c12303ce 0x221c38c81e70916 0x182435d81230a9a)) (q (w 0x112c41142eb820e 0x15ac3dd827c8917 0x19c5b5829d190a 0x48c1758195040a) (w 0xbae0838025034e 0x20fa38cc8870b2d 0x20d4425872988ca 0x41c2a68719100a)))))) (q (q (q (q (q (w 0x1a064438681110e 0x1dbc4138a6f0021 0xbd413f8299053a 0x2ff43814011910e) (w 0x1d9c459874705e6 0x182435d8d5d0022 0x4634082eb110e 0x2ff46c189ab1a71)) (q (w 0x1d8c09e8d790e86 0x4617586810022 0x2ea209ecc8d13f9 0x440ca82f3180a) (w 0x4601281a705d6 0x22720fcc1f905dd 0x1ccc03382eb8246 0x2eb419481e50406))) (q (q (w 0x31340fc8299053a 0x6ce0d98b5083f3 0x29ba340cbb303da 0x80c03381f905d6) (w 0x69c3408a9503ca 0xbae00881f9804a 0x8145e88c5504f9 0x18ac08f4703832a)) (q (w 0x29442547198e1e 0x221c06687190b56 0x1c0c0aa823704fa 0x9fc0f082f30246) (w 0x73403384db076e 0x8142a2854716d6 0x65461b81ff180a 0x4401282eb034e)))) (q (q (q (w 0x298413a4011820e 0xbae01281a6820f 0x1c6626280210635 0xc3c54947319462) (w 0x79e43081e68e67 0x9cc05e8ab5098d 0x944603823b02ea 0xcec2bf831a8477)) (q (w 0x224c2e28377073a 0x12b400d85111832 0x5d426284c71262 0x8ec13b8275019a) (w 0x182438a842509ba 0x9ce15c87230e1a 0x9d4201817519c9 0x128c1108227165a))) (q (q (w 0x19a42e285170a32 0x1e9c3ff8c8b0126 0x1c3407b82731082 0x27dc39187150df6) (w 0x41a049c2b90c12 0x128c391870d0476 0x2124422883f0cba 0x138426f861281ef)) (q (w 0x35ec0ba84c5020f 0x15f42bd83730382 0x1b842e285c90a12 0x1444251871510fe) (w 0x210c41e860918e6 0x211c3d788031062 0x48c15c80f70126 0x24e00882f505de))))) (q (q (q (q (w 0x8542ba84590ec9 0x34d430487090b4e 0x24c13f821509ba 0x9fc10a886110ce) (w 0x15f430940f78126 0x27f42e28373081a 0x48c66a423b858e 0x360c179874704e7)) (q (w 0x137c11d878505a6 0x20c440187af09c2 0x1aec0e784a30a22 0x31cc37086090e2a) (w 0x8ec67984c48477 0x21fc3708509037a 0x31d463985110946 0x212c421883d05da))) (q (q (w 0xa6414e80f7108e 0x2efc60c40938126 0xf2c68840f78572 0x137444980f70286) (w 0xbd417782b91832 0x20d469a846481ef 0x214c2a682f50246 0x3dc26e87230e1a)) (q (w 0x24e04986090e2a 0xbbc15c84791831 0x24c41f86090e2a 0x3de23e89fc8127) (w 0x8ee09188670b2d 0x24e049884505ea 0x50c22c83cb0e55 0x2efc4fe8bc085db)))) (q (q (q (w 0xbb6449851105da 0xbcc15c848f1831 0x1dbc449871505da 0x1374049827f0c12) (w 0xbb469a876e85db 0x2532176c09304fe 0x1dfc0f382f305a6 0x1444304871501ee)) (q (w 0xa64176883f104e 0x28fa07bc093053a 0x2114163847d0a0a 0x27dc48786090e2a) (w 0xbcc11d884483cf 0x34e40f3878105a6 0x24c14c829d01ee 0x3de09e87848127))) (q (q (w 0x210c09181430c15 0x4f617a86090d76 0x360c3a382731095 0xbcc14c829d18ea) (w 0xa6414e8c7505a6 0x1aec38a80f7027a 0x212c42185110c12 0xfcc50d40938126)) (q (w 0x4f60b487d481ef 0xbac0f3c4a51909 0x2daa11dc0930ad2 0x79e0f38273853a) (w 0x15ac13e8c050079 0x6541398c850476 0x24e049801105d6 0x62211dc4451555)))))))) (q (q (q (q (q (q (q (w 0x18b4324863b0006 0x12c45f34003829e 0x9040d18003095a 0x2b8415a81fd03ae) (w 0x25ec47881c5116e 0xe311862711c6 0x24a0c4c29d0279 0x2e1c04841f983f2)) (q (w 0x2c22169c4a516ea 0x55404882ed87ee 0xbcc04c82d30e06 0x2eb429b81e10a8e) (w 0x30141398b6b0532 0x7e40ca81ff040a 0x4404982eb189a 0x24e20f879c8023))) (q (q (w 0x4f40918887185a 0x7e617580111806 0x9ce3ce844b18e9 0x1c2c242876f089d) (w 0x229c3028123110e 0x20720fcc1f904fe 0x7e2169c8430896 0x24a0fcc0110b7a)) (q (w 0x17940c48ca1025a 0x4417581f911fa 0x179413980110b7a 0x7e45fe801111fa) (w 0x128c2bb87308127 0x284456f84dd10de 0x1e8c3fe861283f3 0x139c63785790aee)))) (q (q (q (w 0x9fc44188770ede 0xf1c0fc81cf1806 0x270c43d8377077a 0x1c8c386886b1a36) (w 0x50c23d878483f3 0x48c4e189470e8e 0x7e2139c8a711aa 0x48c0c48273185e)) (q (w 0x4404982eb084a 0x257c2bc87a483f3 0x300c13f888310ee 0x30bc69c4273839e) (w 0x21ec384837704e6 0x20e442086091386 0x7e43d387ff1086 0x48c00882eb0312))) (q (q (w 0x2a920fcc0110b7a 0x31d469c84dd0c12 0x179447e8bfd1422 0x130a0fcc01103f2) (w 0x46c25180cd15e2 0x24aa139c4450eca 0x9ca1cec30f02ea 0x181422c812309ba)) (q (w 0x2184391870d114e 0x1322139c09303f2 0xf8c187855b133e 0x2a0420fc43d0882) (w 0x1c8c30286fb0e1a 0x211c25188a713ee 0x11140498273107a 0x442de812303f2))))) (q (q (q (q (w 0x23f45fe8d648127 0x7e443380930bca 0x33420f40938022 0x16f40c48bac83f3) (w 0xbac5dd8c4d185e 0x1bca049c0110126 0x79a139c07d0006 0x4404982eb0b7a)) (q (w 0x2641d5809083cf 0x81447e8595005a 0x30bc5d684d9180a 0x129425b82eb032a) (w 0x79c2de85d70ad2 0x251a008c0110126 0xc3c51840938262 0x113e50f8cd483cf))) (q (q (w 0x325a242c18b1809 0x13745c444df846e 0x34d443387090eca 0x854304845910c2) (w 0x27402d8146842b 0x6d43f944e7813e 0x14163f787f10fee 0x1da43b081b50ec9)) (q (w 0x6d628282930ec6 0x3302282c8050e51 0x1fc442287630582 0x6d60da82148a33) (w 0x21543ae85110b85 0x218469a886710a6 0x168c2d0845908a2 0x6d437887150e1a)))) (q (q (q (w 0x443048723042a 0x346c23c8504836b 0x270c33887090a32 0x446ab854d0c12) (w 0x2aec59c41b5836a 0xb8c3438491155e 0x24ec33887150646 0x1d5463982c10c12)) (q (w 0x218c3ae874d0eae 0x114422a8d3510ce 0x6d600881b508b2 0x85613e80bd1621) (w 0x1d52171c3bd1785 0xa4c3df432388b2 0xf1c69f44918ec2 0x127c24d85fd0a0b))) (q (q (w 0x2dda28cc459019e 0x12c461045698b7a 0x214c42a8291051a 0x1c341378bd90786) (w 0x1f0433886f11176 0x137410986090e46 0x6d454785688ad7 0x15a60088d57001a)) (q (w 0x112c67e8505093d 0x17f4002861901ca 0x47403b80710a32 0x229c69086bb0c0a) (w 0x69c12e88a90c12 0x28c3c887eb0fca 0x446ab80110f26 0x15dc44245058ad2)))))) (q (q (q (q (q (w 0x15ac258845108ca 0x1c341e38bd910a6 0x182439181bb0de2 0x69c2e084dd0426) (w 0x69c28281b50922 0x14e20ddc0111aae 0x11c4236848f0a06 0x10f401a446589ba)) (q (w 0xea248c4450896 0x90405482bd1372 0x1e9c0e28ae1056a 0x176c30388290ffe) (w 0x22a445a807700e2 0x4445386050fe2 0x4cc0dd8839034e 0xee00881bb0fe2))) (q (q (w 0x11d40ddc60d1211 0x270c4a3807f078e 0x182435d8d610dea 0x110423281e68a07) (w 0x112c248803507c6 0x5c6908503088a 0x1f94454811d019a 0x181430486f10fd6)) (q (w 0x1c8c38688a70d6a 0xc9a0f3c0390fde 0x2ce42ff886503ba 0xa44146840d0d0e) (w 0x214c42a876f110a 0x1c8c38686f109ba 0xc9e30487091a36 0x47428180171151)))) (q (q (q (w 0xf0c1e383270ffa 0x1c2437a89c31a36 0x119645386050c12 0x9ec2a6827f17bd) (w 0x28c40ba84ad1622 0x140e26e88551256 0x2a459c82bb0565 0x1a1c24785f11176)) (q (w 0x5c690846d1212 0x1ff441288a9023a 0xf8c18785030f46 0xd454084910882) (w 0x1114225845108aa 0xe4006801108ca 0x181430487090ce2 0x176c30388a70d6a))) (q (q (w 0x79c2e087230e1a 0xffc31e41e78022 0x2ac2fe869d07e2 0x18ac08d811d002e) (w 0x126c4f286c707c6 0xf1c0dd807e8a07 0x6d40f781e68377 0xf1c19341b58076)) (q (w 0x79e37a89c30786 0xecc1878c411255 0xedc3f387370112 0x1aec37a8d61128e) (w 0xc9e391870d0c12 0x1244220839d0429 0xd41cec0e71486 0x1e4c19384450896))))) (q (q (q (q (w 0x1d3a193c7230e1a 0x112c22c8035073a 0x1c3419381e7088a 0x3543b041e78e46) (w 0xecc187842f064f 0xedc43e880d0112 0x229c37a8d610d4e 0xa4c43b439d806a)) (q (w 0x185450580e50aa2 0x11c4484803f0dba 0x22a40008475116a 0x270c41287fd08ca) (w 0xf0c45386b50c0a 0xec41ac86f5078e 0xedc43e880d0112 0x28c0f786f51ac2))) (q (q (w 0x1fbc12e839d084a 0x79c34188610022 0x60da803b0022 0x342c0b081650555) (w 0x39609984968077 0x40b0c0111aad 0x34dc1e4807e8003 0x17f42fb86870c1e)) (q (w 0x1e920dac01701b6 0x330456c8883057a 0x79e30486710526 0x1ffc3d384750ec6) (w 0x219c4e186f506ee 0x441c80110fe2 0x600880011aaa 0x33c1478b7916dd)))) (q (q (q (w 0x21a408e80770ece 0x84c41888030f5e 0xaf401c88430f96 0x229c30287f50576) (w 0x9bc3e085db0c8a 0x1fd442186090ce2 0x441e87cb0022 0x2de44b681f6873b)) (q (w 0x20c4401811d00e2 0x191445386050146 0x1f0415d82bd0bb6 0x443fa87cb0426) (w 0x20f4421839d0d8a 0x8fc64a439d8002 0x348433083c70802 0x33dc67d82e51386))) (q (q (w 0x19c415f847b16d2 0x119645386b50c12 0x14fc07a84e1052d 0x1bc435d83cb128e) (w 0xa5e055847081eb 0x183c02b85f706b2 0x3d43a3807f00b6 0x9dc1108a0b037a)) (q (w 0x21a408e80cd002e 0x7bc12e83970116 0x1ad43028039073a 0x20c42328785114e) (w 0xaec15e87af1006 0x19c4174827f10ca 0x1fd4421883d0c12 0x41a07ac0110002))))))) (q (q (q (q (q (q (w 0x291c29f847708ea 0xaec07a8813077a 0x200c3d78865057a 0x1aec00887f51062) (w 0x210c41e86090de2 0x8f463a40f58002 0x80c30781c90c5e 0x1ebc1cb807f125e)) (q (w 0x20401c81ef1062 0x2a6c52d41078e8e 0x11d445386951a6e 0x125e30486bb148e) (w 0xcd4461834d0139 0x111424b80350882 0x5c08388131ac2 0x16c434811d019a))) (q (q (w 0x85c10d87470102 0x11943c280f5043a 0x1fd441888030f5e 0x229c302839d0022) (w 0x16e0008843107a 0x21a207ac0ab0db9 0x126c06686c70c56 0x41e40187af0a06)) (q (w 0xc34356836911f1 0xf8c1f9832108da 0x2bda190c43d0882 0xc8406689bf167e) (w 0xe44198107088a 0x6ee1e581ba820f 0x1d9a190c2bd0bfd 0xd3600088211ab2)))) (q (q (q (w 0x1ad44e1823b08d9 0x1384261423b914e 0xaf415d85530bfe 0x11c451f8a0b07e2) (w 0xc6c020803f0d36 0xf1c0dd86871212 0x1c8c38688a70d6a 0x211c251841e8377)) (q (w 0x6ec43d84451486 0x47400b823b08ea 0x348430286fb0e1a 0x229c4fb87231152) (w 0x1fd441888030f5e 0x39c21280a30022 0x62c12b82aa8377 0xfdc26f827d017e))) (q (q (w 0x6ea05fc0e7046e 0xaae42181ef072e 0xce41adc07906b5 0xc3c19a83a510a2) (w 0xfd422284070a9e 0x263c1de8d61148e 0x1aec34a82ab1026 0x39c05f8609114e)) (q (w 0x16c36280a3069a 0x20c43d78011073a 0x16e0008843107a 0xaae45480cd0475) (w 0xcd61e3844910f5 0x38406d84750cf9 0x1ebc690886919fa 0x181401c88311006))))) (q (q (q (q (w 0xce64108335114e 0x210c00887f50556 0xcec18d42ab8002 0x11142648d6110f6) (w 0x128c588841f02ea 0x1bec42384251062 0x334391870d13ee 0x229c302811d002e)) (q (w 0xce4006883d1152 0x11d442180110fea 0x16f400082ab08ee 0x415584791096) (w 0x198406688888557 0x208219cc8a9130a 0xaec118434d99fa 0x11c451f8a0b07d6))) (q (q (w 0x19342fe8041007e 0x38423a867f0d0e 0x1ad4434834d023a 0x229c69083350c0a) (w 0x20c440187af1042 0x16f465843358146 0x7bc0dd43f18ae2 0xcd44c78397073a)) (q (w 0x1fd441e884304ba 0x1b1405d80b30022 0x4cc000805b0556 0x600880010fea) (w 0x314a02dc7ad1289 0x6ee1fe83030822 0xaae0a781510ab5 0x36c18986870bfa)))) (q (q (q (w 0xfac36186d701c2 0xe760408202866b 0x1fca208c3eb162d 0x472232c7ef1102) (w 0x125e3d581198232 0x140e0068a8f16ed 0x1eac18c833b07c9 0x20ec361842f085a)) (q (w 0x6ec4c743198d86 0x6d60da811c8377 0x1a9c30283350f56 0x11d439186fd114e) (w 0x7bc01c89c308ee 0x14143d181b48a0b 0x11dc17b8d1b0632 0x1814353886b08ea))) (q (q (w 0x229c39189c30dea 0xd422581ef0072 0x22c64d8202836b 0x1bd41db8a8f0376) (w 0x1e9218cc1b5001a 0xedc11e85cd08ee 0x80c0e48c9b1946 0x168c4c282e903ae)) (q (w 0x1324263815105fa 0x182433887230e1a 0x2c1217ec08b08a2 0x18342ff807f0522) (w 0x242434382bd0576 0x4746908339002e 0x1e8c3fe88251152 0x5d40c5830b05fa)))))) (q (q (q (q (q (w 0x2c441fe830f072e 0x10f422087550376 0x116422884551502 0x18143388319088a) (w 0xe400688a70c12 0x140c00881b503de 0x6d643c8c3280ff 0xbf60a6814f1415)) (q (w 0x20140f3c1e70ed1 0x112c18cc7f70f66 0x165c2de847708ea 0x132601a844b1386) (w 0x1324281c5bd107d 0x11d418c44c98b2e 0x165c4e185bd08ee 0x1db43ac43198022))) (q (q (w 0x12442b689948a0b 0x229c302807f1502 0xc6428145198022 0x1fc28c83198b2e) (w 0x14664e3830c8a07 0x270c23a847703cd 0x20fc3fb87b3100a 0xd6453241e78b2e)) (q (w 0x12441f189c90a0a 0x1b3430283b71502 0x11e422c8011114e 0x17fc14885868a0b) (w 0xaf415d87010f4a 0x348419c82ff0d0e 0x1ecc402872310d6 0x141441f88350fee)))) (q (q (q (w 0x440f3845108aa 0x1fc28185bd0a9a 0x1fcc4e9876480ff 0xfac696833483cf) (w 0xbfc379881085ff 0x1b5c1878b46866b 0x181419a8497076e 0x127c39186fd0d6a)) (q (w 0x11dc23a87091a36 0xd430486bb0936 0x69c45386a705ee 0xd9423843358022) (w 0x242432785f1063a 0x1b0c36b801f0676 0x1a0c41d89230146 0xd417b83350f46))) (q (q (w 0x1fc45386b50d4e 0x11d43848d1b093e 0x182435d849b08ee 0x88457043358022) (w 0xcd401d80e7132a 0x4403f85db0c0e 0xd2c2484335834e 0x112c01a8a810882)) (q (w 0x229c3028335088a 0x4426483358022 0x1ea41f88a428673 0x125e01d84df046e) (w 0xcd40d8807f0672 0x125c01a43398022 0x4403f83390896 0x1d3a19ac3350362))))) (q (q (q (q (w 0x1824384879313a6 0xce6225887b076e 0xeb653487b10759 0x17c217fcd1b05fd) (w 0x242417f87a31a5a 0x1b0c36b801f0676 0x79c0518d1b07d6 0x11dc1db82f70672)) (q (w 0x1a9c35a86fd08ea 0x1c8c4e1887b0e12 0x112c0008609114e 0x79e008807f006a) (w 0xec425489ff06d9 0xeb408e8067040a 0x62c5c2854885ff 0x39c17f898f042a))) (q (q (w 0x229c43d8605076e 0x79c00080110076 0x146217fc07f066a 0xd5a19cc307079e) (w 0x11041fa82150952 0x39c17f84450922 0x1fc00881e70076 0x165c47541e78002)) (q (w 0xc6618c81e685ff 0xc6205fc0bf0075 0x79c05f80350896 0x1fe008807f066a) (w 0x17ca18ccbb70fcd 0x462029c0530096 0x15342de883f100a 0x176c315859705fa)))) (q (q (q (w 0x69c391886b1a36 0x6d208cc0350896 0xbfc028839d00a6 0xc0c1838c7a80a7) (w 0x15cc13f82590752 0x2cc05d857104ee 0x4642de80530172 0x400880350896)) (q (w 0x14e0d881e700fe 0x80a08cc4790475 0x1fc01d804b00a2 0x325a01dc011066a) (w 0x2ec521804b87e2 0x1fc029803b0172 0xee0b081b103ce 0x1fb2029c4a318f1))) (q (q (w 0x16f4425407f8266 0x25b41ac89828173 0x1d1c40983d70762 0x22d459186f300ce) (w 0x229c4fb860512f6 0x443fa81330002 0xec423883d0f96 0x4cc0f980b882c3)) (q (w 0x5843e580110fea 0xfac59b40b98076 0x6d641081618be6 0x5d4221830f1101) (w 0x6d420f8b111706 0x33435a870d0dfa 0x128c45488a70e46 0x1b1441e88330116))))))))) (q (q (q (q (q (q (q (q (w 0x6f402941e7908e 0x25ec5318747073a 0x204c45389f70c0a 0x1fd4099883d03ce) (w 0x211c05c86c50022 0x22c08340538076 0x1d1a083c54d0266 0x18ac0de8a63073a)) (q (w 0x2b4c1b086b7197e 0x349c1a681071026 0x212c160813308f2 0xec00887f50b7a) (w 0xec36280b900a6 0x22d403381b480a7 0x1fd458d86050d6a 0x41e01d88470022))) (q (q (w 0x22d45dd80670cad 0x229c08c86051096 0x41c073800d0266 0x1fd402980b90002) (w 0xaca083c03b0022 0x19dc33382e51112 0x1c1c57c84308233 0xd7469b8315088e)) (q (w 0x6d645386a707d6 0x263c0f3c3e3157d 0x6d441080e70477 0x41c40988a70d6a) (w 0x20f441887af108e 0x28c00887f50266 0x2082083c03b00a6 0x41c05f85bd1a4e)))) (q (q (q (w 0x4401d87f50266 0x14e05c8053001a 0x264a05cc009183d 0x2f9413c40bf8012) (w 0x41e5ba856f09ae 0x6d625b84b90a85 0x2d345b2815916e9 0x1d6c1c542798656)) (q (w 0xbfe003836c85fb 0x1f4c39a81eb0fb9 0xcd62778b1e83d7 0x17621a6cbf1194d) (w 0xdb41da4357940a 0x70c0df83c086bb 0xe2e4c587ce8387 0x151a1cecad31029))) (q (q (w 0xa422043a9986e 0x34c3b4402d805a 0x1f64069875e87e3 0x1f9c0a08738883f) (w 0x125e05486488283 0x32fa254c12b0ebd 0x217a163c361058e 0x2bf2264cac101a6)) (q (w 0x27dc4e18985120a 0x14160bf8b988a07 0x14661df865514c5 0x288a2b4c78908d9) (w 0x32e44d3456b89f6 0x30644738ad28adb 0x4cc514846e8adf 0x5ac25b8b0e8af7))))) (q (q (q (q (w 0xafc4aa457d896a 0x1686479811a8aff 0x168e2f585ef0fe1 0x204a2e1c8e5056d) (w 0x179c63a45f78bce 0x183609182f28c17 0x212307c8ad0fe1 0x178440a4613832e)) (q (w 0xcc40cb84d88c2b 0xcc60698762832f 0x186641c817f0fb9 0x552317ca7504ed) (w 0x55613e8bc701ce 0x9f413f822112ad 0x1f1a31ec19516e2 0x233c63484ef0a46))) (q (q (w 0x210424688488cab 0x1f7a32bc5eb0bc2 0x80c0d3466984ee 0x1f3427d87c28d37) (w 0x12340b484fb054a 0x18be31785708d3b 0x227a362ca210765 0xc545084707838a)) (q (w 0x1ca6015819e8e17 0x1cc615282a31759 0x103e0ff840f0405 0x9e239dc06d023d) (w 0x1ccc1d2402d805a 0x114c22b86868e67 0x9fc5b581a68e9f 0x325a3adccb305ca)))) (q (q (q (w 0x17c0a342338466 0xdf429e4147813a 0xf0c35d86f1093a 0x1dbe0748a708edb) (w 0x12723c4c07d0749 0x151a3cac3b908ee 0x25d46cb81e918b2 0x1eb606785fc8f53)) (q (w 0x3b23d8c8d5093d 0x7da3ddc007001a 0x148c56f47c3834a 0x27e0a3809e8f8f) (w 0x33420a3c5911481 0x192c11847cb8f86 0x1f3609687648c97 0x16da1aac355006d))) (q (q (w 0xc440d7830d0836 0x211a3eac4f709a6 0x1d5232bc5e70cae 0x4a43aa47f981aa) (w 0x156c35884708fff 0x2e5c47d884e8d63 0x206e0ca84d89007 0x11c240ec6a70dad)) (q (w 0x344c28f46af8d5e 0x3c0058c70906f 0x2740248064801f 0x17bc5d740498762) (w 0x151c27c8be880cb 0x246465c896f0a92 0x26b2428c5a3135a 0x2bc06445d58baa)))))) (q (q (q (q (q (w 0x1f3a064c43d0846 0x1f943f787f3150a 0xd2c429c5ef0fd6 0xeac10181a70872) (w 0x11ec0e2856890c7 0x7fc0d385ef0ee6 0x218c22082a704e2 0x7842ea80c907c6)) (q (w 0x1942918bef0b2a 0x14bc18182b904aa 0x16e413f89b50b36 0x24640a385bd0b22) (w 0x3264d688510b46 0x67c6028853034d 0x19438f829b02ca 0x104c2ec85230a82))) (q (q (w 0x16d42cd852f07ea 0x16442dc827f136a 0x168c48c81470b7a 0x25cc5b34271935a) (w 0x1fbc3f987cf0946 0x9fc2da84db0bde 0x1892209c0cd0b72 0x1dcc6a984a3144e)) (q (w 0x2fbc2f787ef0fe6 0x104c14d80650a46 0x10f421d80cd061e 0x136c2de80c904e2) (w 0x51c2da89b50b72 0xc0c2d189190b22 0x151a064c9ad10a2 0x1fb42d1845d12de)))) (q (q (q (w 0x192138c0c90bde 0x104e0b8816b02de 0x26b458c852104e1 0x246406484130b46) (w 0x9c664d81cc8193 0x1ab435d8cc50931 0x1fcc09c83eb08da 0x4e62f787370ee6)) (q (w 0x734003808b18c1 0x17bc3f744998396 0x148c0f085d88ad3 0x1dcc09287548bab) (w 0x7fc0d341258bde 0x13140e2885182ea 0x1acc303887f056a 0xfac2518cfb0d6e))) (q (q (w 0x492359c7f30ee6 0x16e412a806517de 0x34541db854509f6 0xf3c18685910192) (w 0x246420983d3135a 0xf3c1868591140a 0x26b448c841307a6 0x11cc5658138824b)) (q (w 0x49450285bd0bb2 0x16440648d15076e 0x104c1e983cf061a 0x2a22092c9ad1232) (w 0x27442a4852109f2 0x32dc2da41398a8e 0x1ade2f787ce87a7 0x3244d681250271))))) (q (q (q (q (w 0x47a092c5a31232 0x17bc3f948638e26 0x21be470812490cf 0x26b406481391231) (w 0x13bc66184d090e7 0x21f62de89ac90f3 0x2dfc0f785ef11a5 0x166c297829b194e)) (q (w 0x1762442c27f097a 0x221403285231856 0x1b5c0ba86a90cb6 0x129443387d509a6) (w 0x31a443c830f10fa 0x32468a844509de 0x106c4d683cf10ae 0x1f56092841312de))) (q (q (w 0x136c359c5ef0d65 0x17645f782b90a8a 0x21bc4d685230baa 0x49420d80c91a2a) (w 0x1264359486f8ad2 0x1942ec82b905b2 0x16dc26d84fb0a82 0x1ace2b48d15135a)) (q (w 0x67a43ccc4f1359 0x80c032802b0536 0x192015cbd5186e 0x69c42982a10536) (w 0x21e42ec84990056 0x21bc359827f0b66 0x106c42b859b0a5e 0x104c43987d512de)))) (q (q (q (w 0x24644d680c9024a 0xae2d189ad0b7a 0xae01583d70b45 0x2c645c782ff1439) (w 0xac43940c994d2 0x17bc3f3402b8b46 0x2adc35241258056 0xc54550884f0a1e)) (q (w 0x8bc35842ff8946 0x70441b449987de 0x271c58c46a5838e 0x11144d682ff1a2a) (w 0x49448c84130b46 0x1ac62de886685ff 0xbfe2b489ad05fe 0x148458c8cc3163d))) (q (q (w 0x26b417f84ef14be 0x104c2d189190056 0xac2f78d0c85ff 0x15a440188668d67) (w 0x24644d688cf0b7a 0x1f561db81250b46 0xe8c347897b0df1 0x143c1db812506c2)) (q (w 0x1aac22e8d150faa 0x168c22284131232 0x16b446047d585fe 0x294428648038bb2) (w 0x128c1b081c50746 0x219c4678569024a 0x1f541ef85bd071a 0x168c48c802b135a))))))) (q (q (q (q (q (q (w 0x1f5617f834f076e 0xc3c18a87bd0ad1 0x16f443383eb0742 0x117468a83b7088a) (w 0xbfc35583611232 0x4942d189ad0826 0xe8443e84a48743 0x1ace3ea86b30743)) (q (w 0x1ef62d188cf1231 0x5d41d186910989 0x25d4348c1ff00ce 0x1a4410145d58baa) (w 0x31e45b18c048d23 0x175434881bd039a 0x136c2d684a306c2 0x1ef42b488030a8a))) (q (q (w 0xf7c2de838d10ce 0xd3c35981a70742 0x49417f83b710ae 0x26b448c85a30826) (w 0x310c1d142ff8056 0x1b8c3868695098a 0xd842518c790dbe 0xd3c0de8690869f)) (q (w 0x1f3a1a7c3610946 0xad21d0c75501ae 0xe2a0eac1dd03aa 0x172c2da438b818a) (w 0x29045fd85b487bf 0xfe65f183f88bab 0x1ad423846918b22 0x219c25185070dc6)))) (q (q (q (w 0x168c277856910fa 0x11c2359c3611232 0x298a368c4c30da2 0xe8a371c3a3122a) (w 0x148c5c947bd93aa 0x1c44377868e8fab 0x17bc39b468f86c2 0xfac25186d08ddf)) (q (w 0xc541b0887d10ce 0x27442a4856909b6 0x1ac2368c9190b46 0x51c2b4868f07d6) (w 0x1bbc36883b70d56 0xbfc4d6841300da 0x219a347c9190b46 0x15a41f984db069e))) (q (q (w 0x16440a385d50b6a 0xac4d683b70d56 0x168c48c841305fe 0x143c1f186b2869f) (w 0x27442a4854717f6 0x24642d182ff0056 0x1b40d386ef069e 0xae3478d1500fa)) (q (w 0x168c17f856b10c6 0xd841d3434f9232 0xd3c31386930827 0x28d218ac02b062a) (w 0xd3e27d8913094a 0xd3c01a83150ad1 0x26b417f85a31232 0x47c48a83a6862b))))) (q (q (q (q (w 0xc3c35b80d306c2 0x26d42c8854f11b6 0x244c2b5802b062a 0x246417f85a309f6) (w 0x151218acd57135a 0x10ca032c0650a46 0xe9e2918bef0b22 0x26b403282ff07a5)) (q (w 0x19618a89190b46 0x14341b988550d49 0x1c3418b84990a0e 0x36044fd84a312f6) (w 0x219c31186251a52 0x17041b0887d023a 0x355c015852f135a 0x168c277856909b6))) (q (q (w 0x472015c0651232 0xac09240658d5e 0x1e6429188ce8057 0x4965208593069e) (w 0x12ec092896f13a1 0x150a092ca41028e 0x1b2428342ff87be 0x27dc386897b0986)) (q (w 0x16f456f84a30e46 0xac28785231422 0x151c17f84fb09b6 0x128c11687da862b) (w 0x5fc25187de87a7 0x1d041efc4c70986 0x131e03389308933 0x19c0418d771139)))) (q (q (q (w 0x126444e45438056 0x1c342a184e71aee 0xc3c1fa81650e46 0x4e45348423034e) (w 0x136c01585d10752 0x13e4290830d04ae 0xa6c27d819f036a 0xc5413685930b72)) (q (w 0x4e438f854705fe 0x1b3209cc1250b7a 0xf5c1db8ba10056 0x12ec67141658272) (w 0xae44c28c6a85ff 0xb6c5438bae862b 0x26d415c802b062a 0xf5c12a827f1742))) (q (q (w 0x11cc17f83570b72 0xd7209cc13902ca 0x59624a8033000e 0x15fa18ac44d10f5) (w 0x1d643bb81350c12 0x16e427c827f17de 0x279c3cc85230b6a 0x1bf4391435d8ad6)) (q (w 0x7e445443a98aae 0x1c3437e83eb100e 0x5042518723165a 0x16442c588110866) (w 0x279c3cc835d0ae6 0x20343f3802b0ad6 0x201a0a0c1250272 0x34ec2b983e30baa)))))) (q (q (q (q (q (w 0x1c8c37e85570ab6 0x16f4408822d0946 0x4e40a087d3101a 0x1322092c02b024a) (w 0x84c30141f98256 0x28ec1a384d086bb 0x108e69887e687eb 0x1c94539893b1171)) (q (w 0x4ae09589bc8933 0x27da264c7210b89 0x301404844e78d16 0x14322a1c92f0316) (w 0x10c2286c14d02a2 0x4862388121073e 0x151a1cfc6930e49 0x844432443187ae))) (q (q (w 0x15fe4d487248ad3 0x15222d1c4790935 0x9544a744f389e6 0x14442ef84c88bab) (w 0x80c39481fe8993 0x1a2e1de849e8bbf 0x3412347c1ab153d 0xaa4601425f84be)) (q (w 0x15fa357c48d0553 0x11e4366457f86c2 0x7ae0f587ce8d63 0x19f2359ca0f0fa5) (w 0x11bc05584010082 0x5c35a8d2108da 0x22a44538605023a 0x100636689c30682)))) (q (q (q (w 0x257235bca310fdd 0xad401f80170382 0x229c30288a9023a 0x1a1a364c9f711c6) (w 0x1b8a368c4470892 0xb0438b46e380da 0x1c5e2ba8a008ddf 0x1c861e283c91211)) (q (w 0x1b8a394c2f50055 0x1d0c4078bbd06c2 0x39c07486888dc7 0x1d0e01589f68e83) (w 0x7da403c22d1415 0xac44e41f78426 0x17e2429c2df106f 0x22a453f82b30576))) (q (q (w 0xac2ed86070782 0x1cc03c885585be 0xba442982bd0506 0xac304867105ce) (w 0xab4172485385be 0xac0d181a904ca 0xe0c04d486385be 0x219e06988a88137)) (q (w 0xea21c8c8570721 0x2c6407643a98946 0x21be01588a681db 0xff22acc3eb0ab1) (w 0x10dc19b4873882a 0x15c1c783ae90f3 0x3b4180836910f2 0x179c0124057800e))))) (q (q (q (q (w 0xa7414c8c75188a 0x9dc110866081db 0x123430a438f819a 0xc08e45f78bee) (w 0x16341538c688007 0x16360b3816d0866 0x21f614d858f18d1 0x8d42c7862f0731)) (q (w 0x2e1c10242358536 0x163e0ca8399976a 0x347420d893708c1 0x10dc5c7441b98d2) (w 0x300c2b08480886f 0x2dc40c582531b0a 0x166c13d827718c6 0x2d42129c011053e))) (q (q (w 0x25d20c5cbad0316 0x6c411a818b098e 0x48c5b580cd126a 0x4414f82ef05ea) (w 0x173c12d81088903 0xbbc2408d7b18ba 0x94c008829f16d6 0xed41c183b28213)) (q (w 0x42608482ea84a7 0x2f4a02bc08300ad 0xb5458640838b9e 0x64404182ee85d7) (w 0xa740b48c49053a 0x42449981091a9a 0x64649981088107 0x353461782eb1a71)))) (q (q (q (w 0x17ac0c880830212 0x190c58640838212 0x1ca42af82ee8213 0xa7c5f981091b0a) (w 0x945f680830b36 0x96c6348a248213 0x64614f8b0d04a2 0x28940178c2b1911)) (q (w 0xf3c0b2402f84ee 0x7a424a854718ae 0x2c340178d851a3e 0x64414f89350b36) (w 0x5965f68010805f 0x20c0d38109005e 0x6740858990805f 0x47456486228213))) (q (q (w 0xbc5f881648217 0x121c2ec402f8106 0x23a0c8c467117e 0x1ac48f408f970e) (w 0x179c3a387671042 0xdb404783b5061e 0x108430f805d110e 0xb5c0d385d9094e)) (q (w 0xf3c0c88acb094a 0x148c5dd859506a2 0x442de82ef01da 0x12340a1812305ae) (w 0x17661785d7096e 0xbc2047c5e70e8d 0xb5c02e88fd01da 0x1794305405d891a)))))))) (q (q (q (q (q (q (w 0x6462468bfd11fa 0x123400885e70d9d 0x5a464085d684a3 0x123407685bd04a2) (w 0x1652076c083005e 0x1740c880ed17ba 0x20c017848d0022 0xbc2fb8024805f)) (q (w 0x5f2012c083034e 0x1492017c46d0aa2 0x1ddc2a38067076e 0x2eb46cb81e912ea) (w 0x123462685bf046a 0xa7c5b581b1161a 0x20c01285f70022 0x3b61c788a880bb))) (q (q (w 0x442468bf100b9 0x81202ec0830bee 0x16540ca84a518a2 0x2eb45f685bd1776) (w 0xa6414f829d0022 0x300c6184251989a 0x2f7463381448533 0x9dc27c8a6710f2)) (q (w 0x175412d82cf0326 0xbd41778643020a 0xa760b2825116d6 0xa745d68d97099d) (w 0xbd41778c4d0532 0x59c0c5425184a2 0x174626825102d2 0x1fca012c083004a)))) (q (q (q (w 0x1763f787e90822 0xac3f783a90fe5 0xa663a7876484a3 0x4e214ec44b0935) (w 0x14da175c3971632 0x195c01543838972 0x4962468124871f 0x2e8a1d4c5f70055)) (q (w 0x178c57f44678bc2 0x12562f68cb28903 0xaa263c5e10b45 0x17ac34541918322) (w 0xee2f3803a899f 0x1db2163c47d058d 0x31341c845258bd6 0x14de2f5899a8723))) (q (q (w 0x14622a8c5ef0af5 0x2f421e41318262 0x1466257868e817b 0x200a2afc5ed0c05) (w 0x17b43ad45618a42 0x168e2f786a08af7 0x1a92083c10713b9 0x17b41ae45bf829a)) (q (w 0x140e2f7850286bb 0x15a2e7c5ad0d21 0xac1734057801a 0xc421b42e785be) (w 0xee2cd803a886f 0x1952232c02b08c9 0x2d405e45e582da 0x2f62ee8716816b))))) (q (q (q (q (w 0x23a22eec5e30ddd 0x17ac6b045ed8536 0x41e19581068bdf 0x173a2fbc02b1a85) (w 0x13bc5d9458b8b16 0x27442c68bb08b9f 0x22645b0458d919e 0x1c4468b648c07)) (q (w 0x66c5ba8b870656 0x216434f83b08337 0x10ee2b1843a8c5f 0x2422b1c2c516d9) (w 0x81460281970132 0x16545dd81950b1e 0x1a5c31586f2832f 0x124c6c0458f8246))) (q (q (w 0x1f41b081230746 0x65c5d644938b1e 0x124c0d38189185e 0x175c0c884a5096e) (w 0x440b285bd1266 0x9d2008c025072e 0x166c5bd8d850db6 0x173a0b2c011053e)) (q (w 0x22c445541899856 0x9403e81c512ca 0xbd40918b0d0572 0x25920c8c011053e) (w 0x5d40c8419780fa 0x199c3028cf48323 0xbd415c81231952 0x2fcc1108025161a)))) (q (q (q (w 0xa7c0c8827b019a 0x1ea417741918022 0xa7c0c881a705ea 0x1ae22c7c0830022) (w 0x1de22e7c8eb08ce 0x173c64b882308ce 0x123408f86210d76 0x19c04182f50246)) (q (w 0xa7c13b80cd18ae 0xc1c4a944678022 0x151c233842508c2 0x11140a280810132) (w 0x175412d84f914ce 0xbbc24682dd020a 0xa7c0c881a705ea 0x2662c780830022))) (q (q (w 0x2bb4167854302c9 0x941cb8c570132 0xa7c0c881a705de 0x272012c58f0022) (w 0x1eec0238b1907b2 0x299c1aa8145039a 0x414167825b04ee 0x80c49781931946)) (q (w 0x2dec2c78025040a 0x69c17a82ef0b36 0x4414f80830322 0x9637d85588023) (w 0x127c24e84791add 0x39c0b14083884a 0xf8c236409981d2 0x1da406987e281cf)))))) (q (q (q (q (w 0x3fc0228116820b 0x2c6451140458206 0x40e433875881ff 0x246004800d0121) (w 0x1f743f882871085 0x51623d8400822f 0x1f4a0b1ca510745 0x11e440a41038206)) (q (w 0x64603e880e82cb 0x1462022c0450221 0xa3c17441118f4a 0x19fc343815f1672) (w 0xb0446e425b88b6 0xc7432786d284ef 0x106442b8a52853f 0xd4008861c85bb))) (q (q (w 0x1fc41de87e6806b 0xf663e285d88747 0x8dc26f85b10ae1 0xbb40d8804b1486) (w 0x12e521823707ee 0x25da176c8670ec9 0x188c4718b6714ae 0x45a200c6250c02)) (q (w 0x106601582e5092a 0x2142233c2130a79 0xadc570826b037a 0x188c31288e30c02) (w 0x16f43c1822d0236 0x146622284c689bf 0x23b41d9804f04f1 0x1c64261404f8e3e)))) (q (q (q (w 0x4d609a876684f3 0x270c43d847b1869 0xdc41bc85068a7b 0x6b40d284c486f3) (w 0x233c1c689d0834b 0x8dc05988fe835b 0x150e5098c648167 0x15663a5813b0ea9)) (q (w 0x15642a1813f18d5 0x1566225887a8a87 0x28fa2c7c02b0bb5 0xc520bbc66102ee) (w 0x4401587551aae 0x446ab4315876e 0x8142fb81a68b9f 0xecc019803104fa))) (w 0x1e4c04387e9062a 0x318022 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150666050926625734784),(1,4206317045657737887758),(2,14794586003383372562438),(5,1026919682631073927),(7,8412526041763293757582),(8,1581239),(9,657604719695413264),(14,10847144907794660253719),(18,1878064824006139954),(19,13356040329),(21,1572993),(22,8523368657784717566090),(23,114860718573301960121221171),(24,64685169125668182490693696),(26,1753174),(29,126456119214201),(30,1022435325195247754),(34,8117414157133615890578),(36,71636529590032336279421064),(37,1094492920844050579),(39,8523368657784785199302),(41,9150620989089882620032),(43,41376886887580596205893744730687283339),(44,119310837670039),(45,4722659247634904252433),(46,111834567574430449008115762),(50,45084943056910),(63,15369502753),(65,12987642805372205006880),(66,96218408689799),(71,136349106577424),(72,113259563843727),(73,193521630511121),(76,968374536809668746),(77,7564079388915934544008),(79,7674710320909116358792),(80,134706416214162),(82,68724845707286),(83,7160007532965636809135149050757149),(86,131955757547609),(88,8117414157133615882380),(89,8966158051953823932563),(90,118761685672083),(92,1089971726882881671),(94,563016481593196636),(95,1089989321216409735),(98,136351656190009),(100,75264118800224598531629260),(114,12886179873),(115,23221395548),(118,828762945340538912),(119,14362787991),(120,1657386792527913033),(122,282280555275775397087943393303),(123,73450730016758360065032392),(127,75264192587199793589575849),(128,3383607),(129,927841587387023392),(130,138550679928855),(131,4929219814729685833611690047226006),(132,8486439136440018600103),(133,50582501195790),(136,164715276911536210420766502787198669389858),(139,9150666030035837517881),(140,129361814882706616601772064),(144,104584702257689168632733718),(146,1139547611097399374),(149,157236001775641),(152,70374918840337),(154,1116958682647896093),(156,76473745654660274002067534),(158,1089972277175771305),(160,76473745654660272995360846),(162,4722816879118547943453),(163,9335174030110903435477),(169,91819019944070),(170,64986515114354248252702858),(171,98416089710726),(172,124804368777350),(175,14905419600110310195234),(176,856724028316249778152612454487),(177,1634850650502807566),(178,138552290287694),(185,194621209362531),(187,38689315873753439947579431),(190,208915598835772),(192,73148498417721920294600872),(194,10846928735012546469894),(195,2069053383298060412922936460328966),(196,1135044011470151869),(197,1026921332435443884),(198,1121523315976298665),(200,1080977167783157775),(203,355817359266930726),(205,571997215260460432665081200814),(206,1035923583082487942),(207,1035927981128999046),(210,1612345298024603689),(211,1425454),(214,136905372786893),(216,1884387),(217,128104850096297),(218,16175112400),(221,73148498557346151113310342),(225,247607957162471253891663331334),(229,11678351531),(230,11544125578),(234,21073076269),(236,562993938248892448),(239,1135012665119735840),(243,23221395535),(245,911196412064140109638250856502),(246,9298276038363789492392),(249,68723839197216),(251,11142342363015744405542),(252,576496490458308633),(256,96218408665131),(259,788210208669253766),(266,1089987120582672534),(280,11289920813158069854226),(281,968375087236817043),(282,1121529913046130869),(284,1040449725382910156),(285,104580569867326509655572559),(291,7711671376794841366666),(294,126034796609696959604080660),(296,8929260065150619615282),(297,113813212414094),(300,1135043461982617785),(301,16070165170111809658597839933443613082723850626791959232266272),(303,59822521210098784730594229708680224808),(310,15637487750),(311,11806425149669892284448),(312,114363102232747),(313,4206317059402103119904),(315,38690238400125902631862304),(316,59485062437019639940397353020015870024),(330,2028399433919380983149711151349784),(331,190220477849619),(332,123319362338289190317948994),(334,12987084355170455969824),(335,893896075285153764909821575240),(340,1139547058120081581),(341,203417369329699),(353,74962330121229603585056975),(355,68724778680349),(356,123617277192009961460531234),(357,70375321452586),(361,1117024663345430617),(366,8892375604000712237256),(369,183626025787462),(371,1441187618913386528),(373,626472924403031012219519860928),(374,1089941486218698784),(379,1540364127829688387),(382,1089998118584770729),(383,9335174032310597722319),(386,16711983318),(392,1121523315976560841),(396,8486466157489234174016),(397,247614002861602096447494873094),(398,846849518089030855946956030024),(399,827042477460455760500823244872),(400,123616354697178089397747746),(401,105561237168192),(402,1085481323139809415),(403,126450683011095),(404,1117025214578606248),(408,131948911976471),(410,75264524642109967430238414),(412,9335137994165448188104),(420,307042983687456028022492430370),(421,73148498539327906527953046),(422,76171514199764864320585902),(423,9335174030110903435433),(424,16175169737),(426,119308287025286),(427,626472924513770026206316077244),(429,247613398214211335395356065807),(430,34155991687204313848209440),(433,127007620407462),(437,130305953980587),(441,199018182058061),(444,199018181959757),(445,18777373889420711876228171802628988962),(448,138555109081181),(449,130304208887976),(450,1026942225236975816),(453,136352328237113),(455,16241401970),(456,16175046873),(457,7674777876003038527624),(460,8523413693231168610470),(462,1558384023360733276),(463,2744448),(464,864791189852258327),(465,1080977173152145472),(467,76473745654651475627057297),(468,132504976629838),(470,132505111486662),(480,247607957162471252242194317318),(488,11745214507),(489,1035927977571672115),(490,1134986277176074255),(492,626472924403067043765989015740),(494,1121528812595183789),(495,108207789899353300258045999),(498,247614305056154502556540813318),(504,138546787049495),(506,8560329705974331482318),(508,73148498561853053369696456),(509,7969948318975294357650),(512,1292639203645382678),(514,921139219441970303187357696050),(517,8412683685340961161351),(519,1049465169229766826),(520,1666395090958606386),(521,183623744012302),(524,6490985163970653630572395663581216),(525,1121528813870301368),(527,15369420823),(529,9150512907648506642489),(533,576523981134839850),(536,132506990534801),(537,1121528812594897041),(539,126458401448087),(541,9039999095636198351046),(551,563012077975904270),(557,2434136767347830231678982132613144),(561,16644776150),(562,8929260065147532607526),(563,111225898279994890608189487),(565,9335174029561080512725),(576,1441220604597829664),(578,100617059377291),(581,1135024762164027481),(582,139104932995265),(584,945861484931391577),(585,88519343726639),(586,11806425149670160719904),(587,282280554095039643588122443799),(588,316949224232465717916732882976),(594,1982691),(595,1117027414004367540),(596,15368462369),(607,75264524642054433703206944),(611,193522435817504),(612,68727262289980),(615,1585329197147611168),(618,132506655072457),(623,9334755093077620391958),(627,576524531696025650),(628,7627077366491404415415201427030088),(629,856689267492560260162136588294),(630,13282196226605859799080),(632,157233854021657),(633,132506654998697),(638,1080992019110232232),(639,1288168040215273504),(640,1585333594590093344),(641,4612231004564197179424),(642,4722830383870988599310),(646,24294015011),(652,193528610136096),(653,544971292731113504),(654,133055337078985),(655,13429788193594314162220),(658,1855545174051389472),(660,138554573168812),(661,117112015798416),(662,138554371711148),(667,4169432583403485921312),(670,7600761199083632918560),(673,105563585970209),(679,1089989871509602502),(680,50582904193089),(682,1666395641519816791),(684,576527278596030496),(687,34155991687204313848217632),(688,76473745654662473696518332),(689,1711438235534524461),(691,9597616160),(692,4722659249833927507985),(693,1121528812863414441),(694,9187577558973267247304),(695,563012082002944060),(701,96722588789153246367678496),(702,127008962429102),(703,70375992582186),(704,1089998117913944265),(706,19940793260981850140194676532354359330),(707,7627107077052457967525339045756980),(708,10884029392041627942946),(709,626472924550627491053938786504),(710,623997044398305783554801844369),(711,3539136),(714,139104395853997),(715,8389328928),(716,1711436585998581813),(718,503638508511097500995821946896978467684418),(720,252231818252910614),(721,4464621020978478514208),(735,307042983687456035719006535686),(737,19260653610),(739,70372771119151),(742,66526628151328),(743,1499169),(747,139104396050625),(749,3539072),(750,68726725247041),(751,1035927981598785704),(754,9187568552323835166893),(756,1288161442340200480),(758,76473745650164369345388712),(759,62128313196576),(760,14351864145614343323654),(761,8486466158039661658246),(762,14499438098204019736582),(764,14315123789751604543522),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,3449143),(769,8412683688093565460615),(770,3514655),(771,3547451),(772,3383424),(773,1116991675178483841),(774,12953550881),(775,1080969474155085885),(776,3514641),(777,127005338247303),(778,138552290582606),(779,118477903405421912725274630),(780,8855473083357954695207),(782,14362787926),(783,9039994594235594236111),(784,3383583),(788,1040450275608486038),(789,3547423),(790,14499591230488700059682),(791,8744783628215493673102),(792,14794739135668052885538),(793,14499591248083033849922),(794,3187043),(795,1139547611231617208),(796,3186983),(798,571983612963129092403693584416),(799,3383599),(800,2973999),(802,3547439),(804,282280554095039643588122443794),(805,14757908699015465558034),(807,3187015),(808,2810167),(809,1504246261309030417),(813,3547447),(814,9298276032309361516649),(815,3383611),(816,8590426162),(818,96218811523207),(820,8929052891873461289014),(823,1089937637928304672),(826,111830102944390724457275474),(828,3547457),(829,14647165200672710262850),(830,2028448957264014187361744988487686),(831,14942313105852063088706),(832,9298276038363789516972),(833,1035908187906162790),(834,1089951383434608754),(835,15052993570294320398402),(836,1080944184179867760),(838,3383631),(841,3481935),(842,3514703),(845,11409670190),(846,1121529364297031849),(849,3449175),(851,3514711),(853,1085492868750647441),(854,3383643),(855,1139543209829384365),(856,70377133441056),(857,12766074740593524400182),(858,3514715),(859,886434588447054839993682411584),(862,1085494517682217105),(863,13023977838920633810992),(865,1540294300385599510),(866,7674777880953391005831),(868,2596396037224760757459627656085522),(869,222109000056931),(870,70374918848544),(872,15052993573043837698114),(875,1540294300385599558),(877,1026919682631073959),(878,282280555275775397087943393298),(880,3481963),(881,1080977169931173920),(889,157235464757280),(890,66526359715872),(892,199018853031983),(893,3416435),(894,3449203),(897,1094501715326394503),(899,1360143716006101039),(901,69519876230419213707763783),(902,3449191),(904,1504258906229702735),(905,14362787863),(910,921139219441970303187357958226),(912,14315123807346273828881),(913,3440768),(914,3473536),(915,14564376781),(918,10470162465),(920,9187505475537685831852),(921,100953275899579284265820174),(925,1288072926284922897),(927,810742502202146832),(928,8855405529915917942896),(929,3408064),(935,15052993573043099418649),(951,972895730905047175),(964,1504246261309030447),(965,113812742193227),(967,819735405792378934),(969,864771402066083904),(970,1585337442880823328),(972,927840490828922958),(973,76473745663680668939780263),(974,963869287847886934),(976,1121523315976626377),(978,2454431560583041301546289728946210),(982,123615100178949695544049670),(984,1932114614792355872),(986,1135006073687965820),(990,360331405865254926),(991,4722875425365424463904),(992,508942496047685664),(993,11142090152090762821673),(995,76473487400254785128300658),(997,411078048925822023393198867443441444667426),(998,16241279009),(1002,9335174030109359808685),(1020,105558955261975),(1023,105557411504145),(1027,70376462147626),(1037,1040455772025577647),(1038,1932107467966832710),(1051,12885164046),(1062,1080959577744744497),(1063,12618090917005236035663),(1065,247611886577276425851256455200),(1066,16616688747294118882158346825508143110),(1069,132506990731433),(1070,2629919),(1071,21542207510),(1072,136354877718617),(1073,792375319291987964199147216928),(1074,576496490458251296),(1075,70372435427353),(1076,19193667606),(1077,3449209),(1078,193519952724033),(1079,3506368),(1080,2892063),(1081,134706416476306),(1082,1540278906819895321),(1083,576527280542253112),(1085,70374650413088),(1086,9187573055923462529205),(1087,3481959),(1088,576523981134807078),(1089,576527279736946744),(1091,16644751449),(1095,8523422700980246069390),(1098,576522881690370096),(1099,13624746122),(1100,1026937277300465809),(1101,29058400270),(1102,8590196750),(1103,11142297321521979711530),(1104,50582836863008),(1106,131951865233501),(1107,3506304),(1108,8590196758),(1109,1734183115005916004366),(1114,19193667598),(1115,166029477404686),(1117,124523824041323385426673696),(1118,11437526296992653131814),(1119,1117027414004408500),(1124,216198623455870990),(1126,2629947),(1127,136905372827879),(1128,1044962122311065775),(1130,3514721),(1131,3394597262067920928800),(1132,12323352882822146080782),(1135,810742502202245153),(1136,14564319433),(1137,3416379),(1141,1134987379708313724),(1142,1040449725382910154),(1144,3481903),(1146,396364600662482976),(1147,1292563883072307222),(1150,139101174341792),(1151,1040432131183337622),(1152,1117010367546597430),(1153,2892119),(1154,3416445),(1155,824241204979908742),(1156,14315123807345938333762),(1157,136354877939814),(1158,2892111),(1159,3416411),(1160,62871780468301629917683794),(1165,136351656714294),(1168,1044962120432017583),(1170,138548934615101),(1171,1035913683047817277),(1172,1089956879381569597),(1176,70370891841550),(1177,16644964481),(1178,16711983288),(1179,16175014089),(1180,8855414550312466382990),(1181,3481969),(1183,1040445877024571527),(1184,8590344239),(1187,1585329197147226129),(1188,932356736584630410),(1189,113812742193290),(1192,113812742193233),(1193,138554371571884),(1200,166029410222094),(1201,936862532081139847),(1203,136343804387383),(1204,4722659249833994698784),(1206,136351119769643),(1207,1085492868750647503),(1208,13208332681418425950255),(1210,103915594293390),(1211,172631043571767),(1213,3416427),(1214,50582836740118),(1216,1121528813870399654),(1220,101167351906355),(1221,136352327213111),(1223,8486470663288824971398),(1227,1040449725315760270),(1230,968389382498336903),(1232,1116998273120690314),(1233,819754099772031030),(1234,1035933475129811008),(1237,12953493664),(1240,69823878608786598065922194),(1241,1121529362552316105),(1243,819750799357165583),(1247,50582501195798),(1249,70374918914080),(1250,8590688338),(1251,139104395854029),(1253,19260735530),(1254,2066283061724913541134),(1255,1139547610493149365),(1256,136905372786896),(1257,113647919311233919278915609),(1258,22481731598),(1259,563012080190742560),(1260,576509136184016918),(1261,576509136184016910),(1262,1040449725517127830),(1265,114363102093451),(1266,576511335744552992),(1267,1139547609419407541),(1268,252231819058216982),(1269,1657386792527921231),(1270,1085494518957400233),(1274,576509136654090262),(1275,3408000),(1278,14020102025498287898653),(1281,132506990485703),(1283,116009685147786),(1284,576509136654090295),(1285,8590344234),(1286,576491542320398358),(1287,190223229837391),(1288,1035926881885814886),(1289,50583440990233),(1290,114363102478471),(1291,11141234734),(1292,932356186828890247),(1293,8486475169637500305608),(1298,8486331036855090659496),(1301,157236001693728),(1302,1085494518957547718),(1303,2515308503280075497729613917339700),(1304,13208413754460270772294),(1308,1121523315976364201),(1310,1040455772629557383),(1311,8590426154),(1312,1121530463808970968),(1314,100065692762251),(1315,1585329197416046624),(1316,9150553451042149302470),(1318,132506990518417),(1322,121504625459232),(1324,1040445326933483655),(1326,1040450275608510671),(1329,157235464634385),(1332,114363102494918),(1333,123615875086320927223398406),(1334,9187573055923462799573),(1335,106114483224733),(1337,576496490189815840),(1339,123616539322239865447612450),(1341,19194306592),(1342,1040449725516931207),(1343,14351864157160289263626),(1347,576496490458316832),(1349,940873120095320660024565923891),(1350,517944747164434454),(1352,12953550905),(1354,1117025214578606253),(1355,1666466560019808338),(1358,14462751814677760114728),(1361,199018181902347),(1363,1657393389933232207),(1366,940909693458729988909940834361),(1367,68723839205408),(1369,66498742345067554189582476),(1372,901329760961728951386278281259),(1373,11806479223652350337056),(1374,48382874091549),(1377,1085494518957662409),(1378,114859759342597481028821024),(1381,1139536064882999453),(1382,16644776141),(1383,35738154827808),(1384,117269494144196338226946082),(1385,23220420687),(1386,13429788193594314203180),(1387,139101174235293),(1388,11806492703664101392409),(1389,190223229837386),(1391,1089970077414260850),(1392,21072592943),(1393,1504253408134668358),(1394,8296332496021207130562548075782162),(1395,122407428963142850071593026),(1396,106115489833105),(1397,122105197422654854925770786),(1398,106115221397649),(1401,13429788193594314154028),(1402,1040450275608019079),(1405,70376462450775),(1408,118761684885527),(1411,96718788228417418722279441),(1413,1666395641519685651),(1417,136905572950073),(1418,391843957598208032),(1420,1121521666105204940),(1421,3506241),(1422,1040450275608289415),(1424,4722762847470978596889),(1425,157233317150737),(1426,1085494518219407567),(1427,1044962121035997319),(1428,100066766545042),(1429,936828446482432015),(1430,576524531696156754),(1431,111229698818183583326920775),(1432,66497856824778177679360139),(1434,1121523315305275561),(1436,123616834470152191827386402),(1437,13208413748962376736809),(1438,576509136318234653),(1439,113808983597131),(1441,12214255649),(1442,297140974714950986839901093940),(1444,35737282281489),(1445,133055471313042),(1447,932356186829086859),(1448,11745460390),(1450,113811198886033),(1451,7121294492848293650486),(1452,1049465169229701254),(1453,1135007167561515040),(1455,7933036814230610911367),(1456,968388282986668167),(1459,1396179110161997846),(1461,127005942538415),(1464,1040432681274695830),(1465,968391031765778567),(1466,1040455773166624934),(1468,2089335797133173826439968242941962),(1470,576487143736950822),(1471,1396179110161997862),(1472,125908511481958),(1473,8412692696942356586638),(1477,1630366294275317807),(1480,1666395641519857714),(1487,1540279456911474743),(1488,12886081569),(1490,927847080649941007),(1493,1062963873483456566),(1494,1026919682832433320),(1495,864790096045736000),(1497,138554640236716),(1498,8523413693231168536710),(1500,101716571013289),(1501,1139547061341700269),(1502,131955220938833),(1503,16912711773),(1505,183623811194950),(1506,183623811194894),(1507,968374537145409671),(1509,1035927977571672118),(1510,127008962691278),(1511,136902151053472),(1514,12416573609),(1517,1896078671618916402),(1522,131957033476281),(1523,199018853187631),(1526,16913465473),(1527,9335151509361906786461),(1528,138555177181353),(1530,35737819283481),(1531,118761685573767),(1533,8597218685024632193230),(1535,133048558100567),(1538,11745411211),(1542,128104850071694),(1544,131957301805227),(1545,157233853997081),(1546,1080977172481056822),(1548,1711436585461579836),(1549,1441187618913452057),(1550,1582191371073917348503010435743750),(1553,1612351895497400358),(1554,1116998823077920941),(1555,128106460790951),(1557,1121528813870096557),(1563,15906234534),(1564,15906463915),(1565,132506722099345),(1567,13208337187767973437478),(1571,8486470661086043488339),(1574,1974501),(1579,101167351849095),(1583,69521130766659259036942470),(1588,1121530463808970936),(1590,828762948898177171),(1596,199018181943338),(1601,124806650757288),(1602,74962256293718160435437736),(1607,13208413755560453529670),(1609,123615100178949695544115210),(1612,1040432681274720431),(1613,114363102224523),(1614,1121521114201645228),(1615,2064499),(1616,98967590600728),(1618,8486430115490425069607),(1619,75264524642109965081100456),(1623,1396163716999208998),(1626,1121523315305357481),(1628,16711983320),(1629,1630371792168960047),(1633,2072803),(1634,105559089668160),(1635,828762948831068275),(1636,136905372598441),(1637,15053106169082238533698),(1638,1040445877024596103),(1639,74962256293718159898493070),(1641,233653469462570),(1643,113811198918795),(1644,113811735830663),(1645,1121528812259319953),(1646,9298280541963551563947),(1648,68727060840490),(1651,1950121864328568870),(1652,9187573055923462774873),(1653,117659959009312),(1655,75264044819574826139541676),(1656,11745411087),(1659,70374113148957),(1661,23220338717),(1662,70374918905888),(1663,1540340481685913687),(1664,70376462188599),(1665,14942159963120948363279),(1667,1080963975791386678),(1672,138548129538064),(1676,8590426159),(1677,1693423836756484184),(1678,1121528813870317752),(1680,8590565408),(1681,1269895),(1682,70377133498400),(1685,4464621008333423632416),(1686,23220338699),(1687,1080977168656080974),(1688,9150512902143969075257),(1689,74960116241692341310070841),(1690,138555109113945),(1692,1080962878159519856),(1693,1666395090623062071),(1694,594245071879327059109264850984),(1696,138554640236733),(1697,12013535279),(1698,13208386727914703872047),(1702,16913399937),(1707,1572897),(1709,576522880616235025),(1710,1277985),(1719,138552827412569),(1723,1179681),(1729,106114483200145),(1732,1139516820946133137),(1734,8590647321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387278 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac5d08cc510f5 0x69a019c3b70022 0x1ffc498431599b2 0x442eac02b019a) (w 0x17dc6a1827c8bef 0x17de008802b00d6 0x6640c780330211 0x4439b81ef0bee)) (q (w 0xc40088793062a 0x226a018c0110fd2 0x1c4535403380d6 0x20b42aa8816831f) (w 0x27da2aac4b3095a 0x21345394025804a 0xcc2ed45f784fe 0x4ae09587628067))) (q (q (w 0x21bc53986050426 0x190e0d380110056 0x1a1c454818f1135 0x14943ae874d0eae) (w 0x111c22480ad089a 0x1b120c7c6090bb6 0x44015887b076e 0xac170818f18ae)) (q (w 0x2401880150022 0x33640d38035000e 0x63c3e0812a831f 0x1c00480310c86) (w 0x69c4378605006a 0x190a095c01119b2 0x24018812b04fe 0x4ae66c8035000e)))) (q (q (q (w 0x13fa0c7c4ef164d 0xe442ec46438902 0x190c09c85230b62 0xae42f483050016) (w 0xa6c1508a8704de 0x1c004803104fe 0x69c4378605006a 0xac2ed867919b2)) (q (w 0x2852005c3970022 0x2c843b1439187ae 0x2bd408380be8bd3 0x28f40cc8007007a) (w 0xf8404383b4807b 0x1184183836d14d2 0x2c9c27a832f000e 0x20a083c18f007a))) (q (q (w 0x84c29f86f711aa 0xc459384db0056 0x69c01a80070012 0xf40088d5719b2) (w 0x2b42f44083831e 0xac31b8d570106 0xf408380350022 0x9fc2af4083831e)) (q (w 0x173c59384db0106 0x1c00480310426 0x63c01e8cd9034e 0x9d42b285b88107) (w 0x2b60838a3d0332 0x20e04183b7127d 0x18fc0418067116d 0x2b413f826f0ce2))))) (q (q (q (q (w 0x1c00480310426 0xf42e78cd9034e 0x36343b14083831e 0xd4008802b0106) (w 0x28f201ec18f007a 0x120201ec03d094a 0xa44b1408390be 0x152427d810904f6)) (q (w 0x173c0058cd9007a 0x43c5df810a8017 0x16f411a8d230196 0xe242e78b4b0362) (w 0xe14033814906b2 0x2d8450a8b1908be 0x3a44ce8b730816 0x240da800b0ede))) (q (q (w 0x2c62005c03d0022 0x2c1e7876f189a 0x1cac1608568815b 0x50401a844d1ade) (w 0x440158397088a 0x69c2e7887b07ae 0xedc056803119b2 0xac00480070016)) (q (w 0xf540fd400b8022 0x9ec32281750f36 0x4401585db1386 0x1dbc22280e9109a) (w 0xf400581ef0256 0x2c09580e9017e 0x7bc008802b0bee 0x2c095403d8016)))) (q (q (q (w 0x19dc1db87b0815b 0x20ac1b6826f16be 0x111430180070612 0x2b43b780e916e6) (w 0x2c008802b04fe 0x3a420540ad807a 0x24d2043c12b010e 0x2c01e8087015a)) (q (w 0x21e008858e807b 0xf666c803d034d 0x11143018d5b0e6d 0x1fc43b780e916e6) (w 0x1c01e87ed0062 0x2c008802b0012 0x251c3f840098b9e 0x84c29b400b8e6e))) (q (q (w 0x1c5ac8c048063 0x177c0f081cd1766 0x177201ec2ef17e2 0x2b655786cd0a6a) (w 0x32e10984990de9 0x22dc44f8d030d95 0x14140b94107838a 0x17e40af86351a06)) (q (w 0x32ec083820b041e 0x34c26f4107838a 0x1f4436441098e96 0x53405482610fae) (w 0x19844548219047e 0xb045578a87147e 0x10ec561410b8bc6 0x29042a4830d068e)))))) (q (q (q (q (q (w 0x31340d68b1914da 0x320c4c0410f89de 0x94c186412b8db6 0xc0c22e80f6831f) (w 0x6665c0819a81ef 0x63e1958b81031d 0x6d60a6815118f1 0x12720fdc5e10d61)) (q (w 0xa2447b420b8d7e 0x9a2107c0d31826 0xbd415c827f02ee 0x5de2ed865b05e6) (w 0x443ef87cd05d9 0xee40884275871e 0x92c0eb840d0686 0x29cc43b888310f6))) (q (q (w 0x20043d58a870cde 0x1fcc149813f0056 0x10c2088c76508b2 0x219a181ccdb0f8e) (w 0x1fcc09f82750056 0x211a184c76504ea 0x1c8c43589d313a2 0xd1e13a87f30056)) (q (w 0x1a144f181cb00ad 0x5b414d8c6d04f6 0x240a0819d0606 0x21244e9884719b6) (w 0xd1c391859710d6 0x4fc015882f07ae 0x15e1cb82750fe6 0x11dc1e383210d0d)))) (q (q (q (w 0x21ec147828b08ea 0x21043df87c11386 0x20b440087ab00ae 0x1fcc09f802b0f92) (w 0xaf412d405784ea 0x182414586710a4a 0x1eac10987bf0f82 0xac3e4882d1002)) (q (w 0x114c13a87f3027e 0x2820cec45908ae 0x347451285b9016a 0x9d424087f28143) (w 0x2d433c8086816b 0x332442480a104fe 0x67442083d70282 0x2ffc22c881f108e))) (q (q (w 0x4fc1cb8057088a 0x1f7c13a87f30eca 0xb243a740578612 0xd5a043c13f098e) (w 0x21ec2c88473088a 0x16541db86ab0d9a 0x83415c80871092 0xa841748c1b15be)) (q (w 0x20043d5827f0536 0x4fc3e4882f105a 0x19c445388d50fe6 0x21e13a802b0c12) (w 0x21c56f85e50301 0x1e542978111108e 0x1fcc09f88a711aa 0x15c40882750056))))) (q (q (q (q (w 0x2863b283090fbe 0x207c27681f1187d 0x143c07f86d50afe 0x20ec2a585610c66) (w 0x1aac23984750776 0x16444e1887b13da 0x15ac2db8445094a 0x20bc416880109f6)) (q (w 0x23543ca87230e1a 0x211c297802b114e 0x9d43f987c9041a 0x8f41a486f8816b) (w 0x1eac15c80b50142 0x211c04387250dc2 0x23543ca852f0222 0x2044015813f114e))) (q (q (w 0x1d9418487df00ae 0x1f2410682091092 0x2b9a043c2750fe6 0x1d3c4e1887b08ea) (w 0xb941458aeb0bfe 0x1eac104820d010e 0x1824338882d1002 0x1f2445388d50f2a)) (q (w 0x20443f98765027e 0x21e13a802b00ae 0x28613a82bd0fe5 0x21ec23a83bb0d0d) (w 0x23543ca874f1386 0x28443240b5914e 0xac3f987c90412 0xb2404340a184ea)))) (q (q (q (w 0x17fc14582e91836 0x2d430486710f56 0xac0508801105a 0x1d9409f80571022) (w 0x29ca043c2750fe6 0x67207fc20d051e 0x21c42085ef17fe 0x1f2402b881101fe)) (q (w 0x1fcc3b2813f0056 0xdfc04b405784ea 0x1b3443d80fb0e9e 0x270a043c8a70c22) (w 0xf243a7867f08ea 0x17fc0af8087078a 0x1eac02d828b0142 0x4fc015882d1002))) (q (q (w 0x9d43f987450422 0x21e02b87650f92 0xa3c09f805b0e89 0x1f243b28057010e) (w 0x15e13a802b0fe6 0x229c35a82971151 0x1fcc1608a3e80b7 0x4417687de810f)) (q (w 0x21e1c78087071e 0x88406682610cd1 0x181404bc11b04fe 0x1c4440f40a1914e) (w 0x162c092883b17f6 0x211c27782ff0b5a 0x17642b980a10b4e 0x151c26d8acb076e))))))) (q (q (q (q (q (q (w 0x1a54417854506a2 0x3ee391886b114e 0x127c10c85ff0531 0xec41db83d70e8a) (w 0x15fc1af881114f6 0x143c41688010f56 0x229c46a860506b2 0x24a407d850f0a16)) (q (w 0x28fc15c8241057a 0x1b8404388491416 0x25c53940fb8e4a 0x282c453860501f6) (w 0x67c25e8172812f 0x148c61b85090cca 0x295207dc0570a1e 0x3ec2a385d9076e))) (q (q (w 0x161c2b986ff0c6a 0x21ac2eb84db0b4e 0x4439286e10e46 0x2f5413f848d108e) (w 0x1fcc02b884905de 0x282c15c8241012e 0x6ca04bc087147e 0x5d45a840fb82ce)) (q (w 0x1d9413f80d30b42 0x15c56f82d105de 0x3ec15480110fbe 0xac008848d0bae) (w 0x15c0438849012e 0x282c0508a72810f 0xbb204bc7f30056 0x86c32440a1871e)))) (q (q (q (w 0x20b44548097019e 0x1fcc01580871082 0xaf43b287df0022 0x2843ef80110fe6) (w 0xe3c51f40878482 0xe3c5054087810e 0x36c0904087810e 0x13bc1fa409787da)) (q (w 0x4ec67b40a193a2 0x15c2b382028223 0x21a02bc38f0f9a 0x15e3e68057037a) (w 0x2a1a043c7ad0e9d 0x2ce416484c90492 0x4ee2778cdc8243 0xea0a0c4450b2d))) (q (q (w 0xeca0b9c193032a 0x6062a48205184e 0xb7c015859f150d 0x6545aa83328327) (w 0x47a0cec6131242 0x104c3f341298252 0x443dc881b061e 0x1fa406a81288367)) (q (w 0x6cc0448b750e6e 0x176c392862b0d26 0x19c0ca802b0eaa 0x81400887b9094a) (w 0x35600887b9032a 0x23fa094c0111341 0x22c3c982370baa 0x443dc80d5011a))))) (q (q (q (q (w 0x301438187928367 0x4406a87b9032a 0x4439b81b30122 0x443dc8195040a) (w 0x443dc819519e2 0x48c08680e48123 0x1424372862b023e 0x16f43f887f70a22)) (q (w 0xe0c0f081e3119e 0x2dac094829b193a 0x3340598067037a 0x2ed425088ff015e) (w 0x3543c9823702aa 0x81404481ff180a 0x1ee40488613032a 0x1ee45b58bd50022))) (q (q (w 0xfa42ad40918022 0x1ba42f8867b0452 0x14cc28f83490dce 0x10400d81db0356) (w 0x308c0fe8b7d067e 0x1c9443f85db0c8a 0xb2c1ba89f70df6 0x15d426440af8946)) (q (w 0x35046128bb28167 0x88464c40d58022 0x4a61cf8bc2821b 0x5561608aad0901) (w 0x6ce03687330e75 0x24220f1c0110e25 0x15a108c47508ee 0x8ac08342198b7a)))) (q (q (q (w 0x1914370822d0446 0x41e2ed87251282 0x17ac3b3848d0ec5 0x8a62f087690bce) (w 0x198451f81a10385 0x26ac15c80df1942 0x1d5c53782f302ee 0x443a982290eba)) (q (w 0x48c6ae81330eaa 0x28fc0de8bb882ef 0x18344d582b91942 0x8a46ae8d8305ea) (w 0x1d4409987550246 0x1b43e9417782ee 0x17ac3ee406d8e6a 0x70e2f3849e8343))) (q (q (w 0x1ed2080c1010c35 0x178441f422b8bc2 0x12342f08804847b 0x178441a42498056) (w 0x9d62f0874884b7 0x1f8a114c2290055 0xa5e01580110bc2 0x8aa14cc5c30239)) (q (w 0x9d466d843103d2 0x2fb403e806b0c2a 0xc34674842e83d3 0x5d426b8363061e) (w 0xb262f0878684eb 0x9fc11480d30b41 0xac17982ef0246 0xbb614b817f052e)))))) (q (q (q (q (q (w 0x196c3518275195d 0x106c37286df04fe 0x43c284861d0e26 0x128425281ad0a1e) (w 0xd342be85450a92 0x9d6015801109de 0x5fc0f4812d1155 0x2fb413a823d05da)) (q (w 0x8a406981ef038a 0x272c60941e9852e 0xa5c01582cf0592 0x8a40f482c98572) (w 0xa5c13a823d05da 0x7a60f781c517da 0xaa213ac72d0531 0x273214cc48d0022))) (q (q (w 0xb5c6bb82291522 0x15c11682750056 0x1234008891b0b7a 0x714047806b0056) (w 0x23e01581e9091a 0x9d606984010235 0xbcc02b81230452 0x246c16882a98b7a)) (q (w 0xac0f4848d0022 0x22ac0338048859f 0x3624114812301a6 0x242c0bf802b05ea) (w 0x182c35e81b70372 0x10c41eb8523059e 0x246c0e2808f1876 0xac00881e9091a)))) (q (q (q (w 0xb4430540498752 0x7a2047c02b05aa 0x6dc2a241b98b7a 0x65a0dbc02b05de) (w 0x4448d817f045a 0x216c48582190056 0x123402481b70572 0x142a0cbc02b03d2)) (q (w 0x14220b1c36102c6 0x5fc25181fd0c82 0x13cc1db8162836f 0x15c03e81b71216) (w 0x7140cb850f0372 0x7a4246891b0092 0xbca0b1c02b0022 0xac246808f0926))) (q (q (w 0x12602481e902c6 0x34e20b1c5eb0f01 0x17ac41c41978bd6 0x6e613a802a836f) (w 0x6820f4c2a90055 0x9d601580110092 0x304c11441e983d2 0x8b415886670c0a)) (q (w 0x7140b185bd00ae 0x7a416b82b90092 0x35320b1c2750056 0x65a024c1630092) (w 0xa8c11541638546 0x58a0f4c02b054a 0x8a20b1c02b054a 0x48c008891b0372))))) (q (q (q (q (w 0xac2de805705e6 0x12340dc81a084eb 0x8a410c802b0022 0xac179812304ea) (w 0x23c07d85d68373 0x6e402481a71266 0x3ec2db408f8056 0x198c37e85570ae6)) (q (w 0x6340db84a3045a 0x16f402b8977094a 0x58c02481a70572 0xb54047848d032e) (w 0x23e01581b905a2 0x4448d848d0341 0x2fb4047c08f0056 0x65e61585de82c7))) (q (q (w 0x103c2ef81671765 0x1240d3808f0022 0x62417741a18056 0x1894300826904fe) (w 0x68411480d3023e 0x7fc0ba81630246 0x1240d3820300ce 0x62604782970056)) (q (w 0xbcc5e7819703d1 0x23c008818905ea 0x1240d3802b02c6 0xf020c4c08f1a9a) (w 0x35320bdc17b0306 0x7843984183811e 0x6240b182f505e6 0x1240d3802b189a)))) (q (q (q (w 0x15c41f18d2c832f 0x15c15b822102f6 0x188c20088e3121e 0x48c0de811b0b42) (w 0x9fc0e7825b0492 0x6c411e85450b5e 0x8a406981e5119e 0xac0c481e105de)) (q (w 0x58c0c18197052e 0x106c01e417b811e 0x69c008817b03d2 0x58c047802b0092) (w 0x7a401e41838306 0x60c6a6817b021e 0xac02481a70022 0x8aa01ec163011e))) (q (q (w 0xf434e82290592 0x7a41778189037a 0x58c047802b02f6 0x176c015c08f1a9a) (w 0x2a2a024c65b007b 0x182433089c50e2a 0x1f444e408f8056 0x7cc40a41638056)) (q (w 0x4cc1d0417b82c6 0x62609987548307 0x22520cbc02b114d 0xb0415941a18056) (w 0x6e635b87f0836f 0x129a0f0c57100ad 0x153425241e98a9a 0x8ae2ae80568453)))))))) (q (q (q (q (q (q (q (w 0xff211ec02b05d1 0xac24f42498a9a 0x9d6015849a84b7 0x16aa14bc02b0b51) (w 0xac2d242a98056 0xb3e01585a68593 0x15a174c3f300ad 0xac29c42ed87ee)) (q (w 0xc0e01585c885e7 0x1712184c02b0a75 0xac24e43338056 0x8de11b8056868f) (w 0x14fa172c02b05c9 0xac49843578056 0xdfe2a688be86bf 0x28321c2c02b1385))) (q (q (w 0xac4ec43898056 0xe7e01589e4871f 0x153a1d0c02b1411 0x29b402b43a98a9a) (w 0xf1601586088783 0x13a21eac02b10ed 0xac39143e18056 0xfb601589f687d3)) (q (w 0x282a1f9c02b0e49 0xac45443f78056 0x10062a6858087fb 0x29a207c54d0a39) (w 0x15344d940a78056 0x10be0158ad88827 0x220221dc02b10f5 0xac59644618056)))) (q (q (q (w 0x126e01586cc8927 0x171a24ec02b0cc1 0x18dc02b449f8056 0x10ae015842a8943) (w 0x33f2252c02b16f9 0xac68d44a78056 0x137e0158d2089af 0x2c1a274c02b147d)) (q (w 0xac6c644ed8056 0x13ee0158d0089e7 0xd2a161c54d0585 0x153430f434b8a9a) (w 0x14760158b3c8a17 0x220a17bc54d05ed 0xac4fe451f8056 0x4f62a6813c8a4b))) (q (q (w 0x2232c54d08c9 0xac08c40018056 0x8562a682148233 0x6ea05fc54d017d) (w 0xac02941bb8a9a 0xbf62a682fc80a7 0x18f20fcc02b03f1 0xac09845338056)) (q (w 0x141601585048263 0x179229ac02b1389 0xac3ca45378a9a 0x14ee0158afa8a73) (w 0x29ca1efc54d07bd 0x15341fc453f8056 0x1526015880687f3 0x219a2a7c02b0d91))))) (q (q (q (q (w 0xac24c455d8056 0xb2e01582ca8933 0x5122b0c02b0afd 0xac14e41458056) (w 0x159601589f4853b 0x15a2b3c02b1a49 0x163402b456990fa 0x1762a6805c8ae3)) (q (w 0x942076c02b01d9 0x15345a542518a9a 0x139e01584e68afb 0x158a2bfc54d10e5) (w 0x8d402b45638056 0x160601589da846b 0x2a1a29ec02b0a79 0xac13b45878056))) (q (q (w 0x162e015894084ef 0x40a2c6c02b1139 0x12c02b41038056 0x3fe01580fe8097) (w 0x3462019c02b0065 0xac3df458f8056 0x82e015820a8b43 0x32a056c02b0159)) (q (w 0xac01240cb8056 0x15562a68554804b 0x2e205ac02b0169 0xac23340b98a9a) (w 0x43e087805688cf 0x16a02bc0f700ad 0xac4b4405b8056 0x446015811081ef)))) (q (q (q (w 0x1562090c02b0241 0xac057454d8056 0x4a60158128815f 0x41a0aac02b02a9) (w 0x744173402b8056 0x9842fc82bd055e 0x181c33c82830502 0x7461e28714820f)) (q (w 0x2dfa157c2850b0d 0x14459840498092 0x15662b087d285cf 0x67c10245a5932e) (w 0x1c28781690b4a 0x187423d853a8b4b 0x334a2d2c7710b4a 0x20342d3c3f30946))) (q (q (w 0x6f428785608b53 0x30145ac8bb28b57 0x16a22dec0070022 0x16ae28781bd0b56) (w 0x8121fcc3f91435 0x1242d245c3832a 0xbbc13f825705ce 0x72c026836b037a)) (q (w 0x327c2e885d303ca 0xdac2b087e686d7 0x143c25c81751362 0x16ac048800d037a) (w 0xdae0f281cb03de 0x122063c0c70229 0xdac2b087d31a62 0x6540ba81bd0a1e)))))) (q (q (q (q (q (w 0x16ac0f281cb186e 0x290458c83f48093 0x148402484ef13a2 0x172c2d582290972) (w 0x39429e4049993e 0x11141aa82e7013a 0x16dc2da873104ae 0x13402380070972)) (q (w 0x6341c185cb0ba6 0x7940e585ab0452 0x30441c68c9f0ba2 0x3ac221409d8092) (w 0x924003809d184e 0x340248c11060e 0x7940e585ab032a 0x8b4071826a813b))) (q (q (w 0xd401e865b0ab2 0x143c0ba8195013a 0x7940e585ab037a 0x926222843a813b) (w 0x7940e5809d186d 0x1f4c2118b7e813b 0x2dfc2ac426b8ac2 0x196c13582ef04fe)) (q (w 0x333c0ba8195007a 0x6f42878049013a 0x72c02685ab0452 0x73464f85d303ca) (w 0xb1c3b9404983ca 0x15843bb409d8fce 0xb92163c47d04d7 0xc0c38d867901ca)))) (q (q (q (w 0xb9c04e8925058e 0xe0c12a852d04ae 0x7340e5821917aa 0x143c0de804903ca) (w 0x1c54292826a813b 0x7841f1846d0d5a 0x3541638c050996 0x6f4287809d0b7a)) (q (w 0x254c18382590a52 0x14b412b82e7049e 0xe0c12a81cd0432 0x1240f281cb17aa) (w 0x2742b08814813b 0x12410c81bd0a1e 0x12145b581ec813b 0x86429481cb039a))) (q (q (w 0xfec0f040d583ca 0x9941348221019a 0x196c2b984450ab2 0x3401e82cf0552) (w 0x30140ba8c270996 0x72c0de850f09b6 0x8644a98307039a 0x12404e80d503ca)) (q (w 0x8642948bb30e12 0x1a041e2804903ca 0x8640f285290396 0x1584211409d8092) (w 0xae40de82b483c3 0x784177803d0c0e 0x9fc06a81bd0a1e 0x204a04ec049013a))))) (q (q (q (q (w 0x6f4287809d0ac2 0x15a40d88234813b 0x14a409d809c81ab 0x4ee024821903ca) (w 0x1c09d819f186d 0x33241c180d5039a 0x2744a9838d0396 0x1240f282190a52)) (q (w 0x254c1e782708093 0xd1a04ec04903ca 0x1e1423d851d014e 0x29e41887af0fea) (w 0x112c14e89030dad 0x194436b413b88f6 0x1dcc116844b117a 0xfac053813b0ee2))) (q (q (w 0x169467386a8814f 0x31a4222827f0dae 0x31c39680a7024a 0x265c0ca89b1006a) (w 0x174c10c8397037a 0x14400685cb0ba2 0xedc25c862f008e 0x1341da830f07ae)) (q (w 0x5d42a085d71872 0x7340248c9b180a 0x29e0f2809d0396 0x119408884610efd) (w 0x9a408080fc8223 0x11843ed876110c2 0x48c21e838b019a 0x62c060841d082e)))) (q (q (q (w 0x44406381150226 0x5d405385f305d6 0x150418785d7180a 0x326c1da862f076e) (w 0x1c0288047009a 0x14840e681cb1872 0x27410c85d30ba2 0x11e02481e50972)) (q (w 0x11c608838d04e1 0x1bc2023c1e50092 0x13746114049878a 0x1460b485ec809b) (w 0x1b5c04ec6a7032d 0x111411484d9061e 0x13f2053c0350432 0x92060c35301f6))) (q (q (w 0x164c663849307a6 0x31e10c83eb0ae6 0x22dc0d0806712a1 0x1a9c5cf8bca81f7) (w 0x111410c83eb032e 0xd9c5bc40fd806a 0x308c5f3842b0a2a 0x1f6c0e2822f044e)) (q (w 0x3f469d855b0fba 0xfcc370870d07d6 0x11140cb86a705ee 0xd41f486fd0aaa) (w 0x69c0b48cc70432 0x136c1a980c109fa 0xd405380c70b6e 0x13043b040a78432))))))) (q (q (q (q (q (q (w 0x9fc69d80d716fe 0x1b5c1f486fd0c02 0xfac0cb86a7085a 0x31e01a84450432) (w 0x34b41b9840d0cf9 0xc4c249822f08da 0x1e343ed8bcb0822 0x1b841f486fd0d6a)) (q (w 0x10b436b801f07e6 0x8640cb86a707d6 0x65c35382f7018e 0xfa437e8555088a) (w 0xc9a00fc219006a 0x9f4110855b0946 0x8641f5842d019a 0xfa435386fd003e))) (q (q (w 0x134c01a8445032e 0x86411480a717ca 0x11d41e3837a803f 0x2fd421d842f014f) (w 0xf433c813f1426 0x35e2938bee818f 0x143c61b8b8b034d 0x1b8415c84730bb2)) (q (w 0x8641f98587070a 0x355c2d8827f088a 0xaec05340fd85be 0x14fc2c3843b070a) (w 0x1e8c41287fd1072 0x111416f8d5701fa 0x35c3b840a784fe 0x35c65040fd9346)))) (q (q (q (w 0xc3407e810901a6 0xe1423d83fd083e 0x3f600882a50546 0x9f406b805119dd) (w 0xc3406687730f9e 0x1d541fe81450aba 0x1fb43f587e50f22 0x117422f844501fa)) (q (w 0x29e00f80a70b62 0xa94151812d1941 0x29c0918d5711fa 0x1f3c1168250814f) (w 0x4066a287ce81fb 0x44609182f51aad 0x15cc24984690709 0x31c3ed41138432))) (q (q (w 0x20943fe87611072 0x1dd406341158f46 0x1d2c3b587710ef6 0x331a063c47b114a) (w 0x2e4209dc21900a2 0x14c413c4169845a 0x44c28385ef078e 0x5a43eb8bcb0fba)) (q (w 0xddc23a80fd022a 0x11142b9843b070a 0x1c3400f8111084a 0xfcc37083e90dfa) (w 0x44e10c80a70276 0x862080c1010fdd 0x5a61f4870d1a8a 0x84c18780fb1949))))) (q (q (q (q (w 0x1f741ef8c230bde 0x69c080811502d2 0x44c2db84db0182 0xfa401e870d0c8a) (w 0x29c09d8111088a 0x36243b840c18432 0xe141e5847b0e6a 0x1caa07dc7dd0876)) (q (w 0x44e6c481018aba 0x44c4a3855d0ec5 0x23541c2847b0212 0x111407d8113832e) (w 0x29c088813b0182 0x1f742f787d2814f 0xb5c46f40c18226 0x48c17882d105aa))) (q (q (w 0x2cac2c640c18182 0xe8c5de80c700c2 0x355c21d8385076e 0x164186827b0182) (w 0x12dc27b8be5004e 0x29c26984d916ea 0x111400f845f08ba 0x162a00fc2190452)) (q (w 0x11ec1c24059845a 0x1d4c3b88137088a 0x27604e86c2814f 0x17c408e804115b5) (w 0x1bd41c2833b0422 0x181404e80db01c2 0x14fa060c1970d6a 0x167c34382bd14ee)))) (q (q (q (w 0x31e2bb85790326 0x10ec1db85ef1755 0xe2c24040fb888a 0x33431487128223) (w 0x188434681b28227 0x136c27781ea822b 0x4ee10c87e2826f 0x1b0a0b4c3db0a95)) (q (w 0x60c5b386590d4e 0x23f412e861d110e 0x293439641838246 0x5b40f4830d17de) (w 0x1e120c9c52302de 0x2fba09ac7f5026a 0x5b41bf8523126e 0x60e0c18218833f))) (q (q (w 0x4d40c484590a85 0x11209ac2d505b6 0x14ac072805f0162 0x17641bf84210a16) (w 0x392022c12302da 0x2eec0c98045090e 0x148c10c859506a2 0x48c0c1813511fa)) (q (w 0x48c47e898a808b 0x2d9c2504045808a 0xa9c2a1844501e6 0xf432d825d0312) (w 0x12340c4854301f2 0x17e0b68167008a 0x148c1d384f902d1 0x39609f81888163)))))) (q (q (q (q (q (w 0x123402f80b11741 0xedc21d4045808a 0x11422283d900bf 0x103c1fc40b18a46) (w 0x96116802481e7 0xe5c12e80f30c3a 0x2c409288cf0a8e 0x8642ec85730b22)) (q (w 0x2b2a058c2db0a46 0x3ce058816f0faa 0x3cc1db84730935 0x67c058c0b1008a) (w 0x3e65018a2c81e7 0x8a407c816f1595 0x262c1c440f98a46 0x4d621e80cd045a))) (q (q (w 0x3e42ec85730049 0x1872012c52305b6 0xa6412e8025026a 0x5b40f4841501e6) (w 0xb6c07c85d90162 0x960588bbb0a46 0x862058c87f07e5 0x9743574025804a)) (q (w 0x161c15f810881e7 0x9741c58045004a 0x83c3aa404581e6 0x8b402287f50ee6) (w 0x9601280f30432 0x1522022c1c919ad 0x233c0b385df037a 0x148c12e8219004a)))) (q (q (q (w 0x9402c81a6804b 0x97c20240258432 0x18c42ff87010db2 0x992079c2810506) (w 0x151a00ec267003a 0x1df207cc521079e 0x4260918ad7024e 0x4d62228b4300bd)) (q (w 0x1f6a09fcb430281 0x1f741148335109e 0x18742228397077a 0x29a20a0c7d91632) (w 0x2c6430e813519fe 0x1a8c0a087d30fb2 0x2d0c222843b07d2 0x59e1f5831c8283))) (q (q (w 0x12f43e982390c3a 0x2242a38d0682d3 0x23b40c783870336 0x1f643e981670c3a) (w 0xc1c18083b7097a 0xef44e387dc82db 0x8443f1864f02da 0x8a43e887d708f2)) (q (w 0x10ec1db83e90d46 0x5b65a18445070a 0x1034201829f07c1 0x242432781688307) (w 0xddc11c861d0306 0x10ec09a886b0d46 0x12f4222838507d2 0x1f4c5a187d10fae))))) (q (q (q (q (w 0xb0a0b4c7e10a5e 0x1f4c0a084630452 0x8e436b861c8307 0x60c35181690676) (w 0xfa421d81350282 0x5a65a184450fa6 0x147c1ea8343018d 0x2c8c00c8184818f)) (q (w 0xc3c2c684e508c2 0x1f6c5e583ad04f2 0x1f743e981690c72 0xf2c1df83c90e42) (w 0x50c3a9873509e6 0x29c3e887d715ae 0x11dc23a81350876 0x18141f4870d070a))) (q (q (w 0x1f8c0a087e1032e 0x4d65a184450b2e 0x4d43e7838b018d 0x10ec0a084770fc2) (w 0x1e343eb8445070a 0x1c9c063cb430fa2 0x50656680c6826b 0x11d437e84690b39)) (q (w 0xe141f482cb0792 0x1f443eb8bcb0876 0x243446c41439686 0x1f4c1df806f04b6) (w 0x7140a184bd0332 0xc1c3db8b430452 0x3ea037c59b06de 0x2d0c1de87dd0a42)))) (q (q (q (w 0xb644d140fb818e 0xe9c29083d919b6 0xb2a0a1c4890602 0xd640e2816d1796) (w 0x169a0b4c7b7018e 0xe543ed850f038a 0x1f741e3816911da 0xedc07d87d30286)) (q (w 0x1114037873500c2 0x29c24481350282 0x10ec06387b70fc6 0x1be09f8b43088a) (w 0xadc23885530595 0x243c471803f0082 0x29e5a1858d07da 0x17c405a87211839))) (q (q (w 0x34406780a70bfa 0x10ec2c683fd08ea 0x1f443c687d7070a 0x1bc0f784451686) (w 0xa1c172406f8ea6 0x31e0e88c18814f 0x4a207dc4590ebd 0x336401d41358e16)) (q (w 0x2ebc2548ace827f 0x5060b7817102d6 0x50e143844b0b45 0x40b4c0e90171) (w 0x313425b84b511a2 0x2fe07480be82db 0x2e04419830f191d 0x11144058cb90752))))))))) (q (q (q (q (q (q (q (q (w 0xc2c03f8385148e 0x313441583e90e1a 0x60c29d879c8307 0x5ac1e286bb08e6) (w 0x20c1c16f02e2 0x12d4468830519b2 0x1d7a0c4cc4d096e 0x6243ec819390ea)) (q (w 0xfac21283e90d46 0xef409a41898432 0x10940c4880b179a 0x20ac0b7816b02e2) (w 0x5b46994135989a 0x1fc172827f126a 0x176415c81351032 0x12ec1e286710306))) (q (q (w 0x5c40b58baf0972 0x14d203fc21902de 0x17e41b385f107de 0x284425181790596) (w 0x22dc26984730032 0xaf432281750bb2 0xf425282b90576 0x69c10981c50282)) (q (w 0x12ec25a821900fe 0x1e7c25c84b70956 0x5c40b58baf0ff6 0x1fe626882b02de) (w 0x31344158479018d 0x2ebc03f87b50582 0x1fe0b7817102d6 0xfa41f586a30325)))) (q (q (q (w 0x5bc3ec879d0432 0x5ac0b8807f0022 0x202c18782e2826b 0x12d44138b8109a2) (w 0x28c44194141896e 0xc2c1d48cb9061e 0x11cc084838482db 0x111425c84bb0bb2)) (q (w 0x1a4c0a084a302da 0x20ac1f4870d07e6 0x4d410c84b70bae 0xae427d410980fe) (w 0x443ec82190212 0x18342cb410980fe 0x1fc23c80c70572 0x5bc0b581090f6a))) (q (q (w 0x3ec419407f82e2 0x1fe03f84451972 0x1fe03f8c4d1055 0x355c07dc0cd07f9) (w 0x122c42541098022 0x50643487f4826b 0x63a077c10901dd 0x12f4503802d06c6)) (q (w 0xb621c8435009e 0x13e05b81091651 0x5ae08480b71489 0x128c1f4822d17b5) (w 0xdb450c878f0d06 0xc1c05b83e302d6 0x2dd421a84390752 0x42411480ef009e))))) (q (q (q (q (w 0xd7c033894a809f 0x5ac21c80cd1aee 0x8c075416d81de 0x2dc1d7836d0136) (w 0x22640b584390212 0x3bc02782e902da 0x8e03f80fb0246 0xa434181c50a09)) (q (w 0x2dc0d3802300ce 0x13c174816b005a 0x42407d8b4301de 0x8c044894a8047) (w 0x3bc21c816b02da 0xa603f830c8047 0x2b2a016c07f1631 0x1fc205404f80fe))) (q (q (w 0x2de03f888e8137 0x25ba077c07f1705 0x1fc5d640fb80fe 0x48e03f83388213) (w 0x3a0b5c07f0d55 0x1fc064400f80fe 0x5b603f88988193 0x1b6a0b7c07f0315)) (q (w 0x1fc175417180fe 0x60e03f82dc82f3 0x161203fc07f0255 0x31c2c38acf081a) (w 0x8c31440c78992 0xbe4238402394ba 0x4bc29f412b85f6 0x65c35a812a825f)))) (q (q (q (w 0x55628c81548257 0x47e3158cf1023d 0x324a0c4c0730239 0x62408d812b019e) (w 0x1fac3aa8d57016a 0x4ac01e862b0f22 0x2742b98b12816b 0xb2a0c5c4e70712)) (q (w 0x8740974193934a 0xc3c1f1843e825f 0x8f20ccc4c30ab6 0x1da20cdc11d10ba) (w 0x11d4517419f8526 0x18720d0c12b08ee 0x726187832b0742 0x72e1e286710831))) (q (q (w 0x73640784230b41 0x74616f838b0b41 0x4ac03d80750be1 0x1d415681fc80eb) (w 0x146c054824115a2 0x210c08b826904ca 0x20a43d387dd0c32 0xfa430081cd03a2)) (q (w 0xb7c0e583f311e2 0x1f74198835e80eb 0x29fc12085f880f7 0x7d4038826904ca) (w 0x1804104820d00f6 0x20a41f481cb0a36 0x45c42187dd0f4e 0x2da03dc12b05be)))))) (q (q (q (q (q (w 0xcf416441cb819a 0x70a0e8c4e30986 0x29fc10841c38896 0xe1430283bb0312) (w 0x78609581970876 0x8440f2c33d0251 0x265a0f4c12b091e 0x181c15a41eb9292)) (q (w 0x7d6438829c83db 0x21120fecbc5101d 0x2ae463c42098432 0x90c0d0420d86c2) (w 0x1aec14b8275098e 0x1894310833b10d6 0x28ac47a838f162a 0x45c099820f81c6))) (q (q (w 0x210c3ee88290fe2 0x90c1a181a0849f 0xa5c1548275098e 0x1894310886b0d76) (w 0x90e08d838f13d2 0x1a640c480690799 0x11d4108867b14fe 0x4ac00242558256)) (q (w 0x95e09585fa800b 0x19fa12cc12b0bf9 0x4ac484425b8256 0x9a6095868684bf) (w 0x17c2135c12b0c65 0x4ac2fa42718256 0x9ee0958ae484f3 0x2de213ec12b1689)))) (q (q (q (w 0x4ac3d242818256 0xa760958cca8533 0x29fa14fc12b1a05 0x4ac2df42a38256) (w 0xa9e095854e854b 0x214a161c12b10a9 0x4ac22d42c78256 0xb4609586d0859f)) (q (w 0x30720a2c12b0289 0x4ac01542d58256 0x2be09580ae8057 0x21a108c12b0421) (w 0x4ac06040878256 0x3600680ea8183 0x1a24045807b034d 0x3ae05b89dd05da))) (q (q (w 0x2d5a095c08b0d11 0x12340bc42d98022 0xb6e008849082f3 0x1f3a093c1270289) (w 0x1644db414589f6 0x69c0cb8605023a 0xb8e138825e85bb 0x308a172c3e300c9)) (q (w 0x35bc21d40b18162 0x2b8c16842e7877e 0x37606e842904f6 0x26a175c19516a9) (w 0xd94551409b81d2 0x30c112824c81d3 0x18b415d828d0b06 0x61431d827904d6))))) (q (q (q (q (w 0x127413083fc8187 0x21fc37e80f2830b 0xfa429f84a3057a 0x146c5578acf07e6) (w 0x2a32112c7a71052 0xd2126c28501a6 0x9343b14261816e 0x71c43182c2849b)) (q (w 0xf42a486710cb6 0x20a441c8225078a 0x9c42fc42f18f4e 0x13bc29b8bb285eb) (w 0xa2406989e885ef 0xb5217cc7590513 0x8b417c42fb807e 0xa2217cc8130fa6))) (q (q (w 0x23340534289845a 0xa8c108430392ee 0x181446a81890a02 0xc1623c87b3106a) (w 0x1041f3845505c5 0x33ec13a834706e2 0x1ad446a811d08de 0x992171c47b0c0a)) (q (w 0xbbc0ff827f02ea 0x25dc15b82b9037a 0x7fe11686590cce 0x203a132c55d0eb1) (w 0x13aa185c21313a2 0x95a186c11d00f2 0x24840d3431d819e 0x47412a830c864f)))) (q (q (q (w 0x9c4108425587fa 0x9e613c8616861b 0x62408e811b00f2 0x784228825e8663) (w 0x65c30281890546 0xeec1de8254866b 0x65c35a86050772 0xce60b181a684ab)) (q (w 0x35da19ec213034d 0x69a096c12d02ee 0x17fc13441778112 0xeec204827c8687) (w 0x5f40478503158a 0xb0423c81fb0b2e 0x19c41f6890509be 0x3bc221417d878a))) (q (q (w 0xcbc12340ef8882 0x14d2123c007199a 0xcd213ec3fd1602 0xf1435d83fd0a72) (w 0x6400d8460865f 0x6e0d487c28033 0x9ee06d842904f5 0xd4635a80cd0231)) (q (w 0x1f2a157c2c1055d 0xedc1c74353857a 0x90c43584d686ab 0x1da2121c11b0c4a) (w 0x30440e43638b2e 0x193c10840c19636 0x1a9c36b833b02ce 0x59e0cb83850876))))))) (q (q (q (q (q (q (w 0x32121b2cd2d04e1 0x38412c42fd85fa 0xff426f82d101b6 0x1ad4696436b82ce) (w 0x20e21b8c19706d6 0xdc21bbc80d0bde 0x3841b2437187d6 0xfac253821101b6)) (q (w 0x112422581410f5e 0x1e9c0604141806a 0x28ac3f143658fe2 0xdc6155837086f7) (w 0xdfe1f583ed0df6 0xdfa1c1c0e307f9 0x18741f686fb0aaa 0xe1e51586b286ff))) (q (q (w 0x7d623c81f51455 0x31a107c287041d 0x1e343ee80c78582 0x721c4c7cf0fae) (w 0x9ec168401d8b12 0x135c418438b8d2a 0x1e340938770871b 0xe6c23743958fae)) (q (w 0x19c2e143a18936 0xe9e0cb8605023a 0xeb60f082a303d1 0x18140c488310fc2) (w 0x79c21e43af832e 0x8321ddc06f03cf 0xa8c19a86e7095a 0xebc28083bb041b)))) (q (q (q (w 0x62446a85390742 0x3340cb8605023a 0xe1c01a81b507fa 0x243c1cb852f0b82) (w 0x65c302874312f6 0xc143f143bf874e 0xff41d0838108f2 0xc160cb8605023a)) (q (w 0xe9c3a1890f077e 0x6ce22281b2877f 0x4b419c812d077d 0x16c13843bf8432) (w 0x6243eb825f06c2 0x140410681970c0a 0x14e41d083af08ea 0xff40c481b511aa))) (q (q (w 0x65c302811d00f2 0x243c1d38304841b 0x4b419c83bf0e86 0xf360668532877f) (w 0x20c0db827f0219 0xf3408d862311c6 0xa243aa40838582 0x19c0e5410d8f9e)) (q (w 0x2bac148853e8397 0x89c15e829f02be 0x181c570858f045e 0xe9c01e858d034e) (w 0x1f9c40487971026 0xaac1b54289877e 0x2dc01a855507d6 0x1bec066806700e2))))) (q (q (q (q (w 0x12f43a183fd0b1a 0xa241d381a7077e 0x68c0e382c28513 0x15245bf80df057a) (w 0x108c1fe83030a36 0x20243cb88130fa6 0xc0e01e865b0fce 0x8c222805f1649)) (q (w 0xa2418184bd06fe 0x72c2c64289877e 0xf361bf83fd0397 0x69a1e9c9110765) (w 0x19321eac1f30106 0x904118c231053e 0x54e0a98b74853f 0x8c612080a90461))) (q (q (w 0x2052120c2890431 0x1d621ecc7e707aa 0xb041ec87d303f2 0x9041df87e7102a) (w 0x301411b815683f3 0x65408f80cd11fe 0x19c1728a4882af 0xecc180830706b2)) (q (w 0x8e6195823911da 0xba44ee80cd071d 0x111411c83b701f6 0x8e614481f90046) (w 0x684135815b1539 0x70c23a84770792 0x4d414b82a904ea 0x1b1c38788351096)))) (q (q (q (w 0x9fc04181570e92 0xbac66c8b6b0122 0xd429784bd03de 0x56e1ea874882af) (w 0x162c02d829f0b1d 0xec41ac83d50f66 0x19c5a4815b07ae 0x56e25e825d0006)) (q (w 0x56c0d0c7f907f9 0x8e401a8157034e 0x55e144824103f2 0x20d409a820f0fc5) (w 0x1fd209ac5671096 0x4d43e787f703ea 0x8e40ab80350482 0x69a09acd570512))) (q (q (w 0x8a417e4157874e 0x7143e5415b8672 0xa3415e864503eb 0x84c2d087c1007a) (w 0x204c0fcc3a7034e 0x56c40788090f2e 0x55a0adc25d097a 0x2b440a420f82c6)) (q (w 0x56a11cc80f02ca 0xa8c2fc415b826a 0xaec01f821b0483 0xb1c2c683fd057a) (w 0x210c116849d07ee 0xfe41887af0fc2 0x9ae197845503c1 0x4d4126c24d0fb9)))))) (q (q (q (q (q (w 0x110418781288513 0x153422280cd006a 0xa241de85ef07fa 0x56c17c8135007e) (w 0x8741e588ba82b7 0x2dc1b580348513 0x69c066806700e2 0x12f42c683fd074e)) (q (w 0x20c43d78297872e 0xb964148296853f 0x53c3e542e98f4e 0xaf42aa858b038a) (w 0x125405b8213051a 0x19c06681a704de 0xe9c33c86450df6 0xf43a1858d07fa))) (q (q (w 0xa7c174825d097a 0xf3214fc15b026a 0x56c174c397097a 0x1d52099c133053e) (w 0x83c31587cf09e2 0x4320adc7e7007a 0x56c3f58791052e 0x43609987f51aae)) (q (w 0x1f74099c26b07f9 0x20a43d3880f041e 0x96a0adc1351086 0x204a135c15f08ea) (w 0x1e5c0fc429f841e 0x12f414f820f1012 0x1ebc1d741f984ba 0x15340f38034853f)))) (q (q (q (w 0x17bc5238445053e 0x1aec1fe80cd077a 0x7e40cb86b5078a 0x34b416a41e782b6) (w 0x5c06c86dd0d6a 0xff426f8197025e 0x11443cb88090b1a 0x108c0a185a308aa)) (q (w 0x79c40987d3039a 0x4d4086815b03f2 0x56e10c884a8287 0x170c4b641cd8582) (w 0x197c08e82b500ce 0x7342bd86710c42 0x79e1ea8208839b 0x19241f2814d056d))) (q (q (w 0xedc1e3838d07a6 0x181c26f81c30896 0xf1438486bb007a 0x33405b803501b6) (w 0xa3414882bd00ce 0x20dc03b807107fa 0xe9c0d385a10f82 0x43409a81e7039a)) (q (w 0xc220e1c14304ba 0x7aa0e6c4af0962 0x22412380b7001a 0x79e48085a2801b) (w 0x24e4066808d01d5 0xcac222800d0486 0x69c3ee88430046 0xb4c127400d80f6))))) (q (q (q (q (w 0x4d408b800d006a 0x360e18143021a 0x19c06680e304c1 0x1f8403dc58d07fa) (w 0x111406285a281d7 0xc8415340c58046 0x11d41e380db04d2 0x129c2a683fd09be)) (q (w 0xa3414887d70f1a 0xe0c0f34117850e 0x3ac0628035022e 0x360e18143001a) (w 0x1632046c08d0255 0x9cc04840c580ce 0x1f3a075c4bd04ba 0x4343f380eb0266))) (q (q (w 0x343fa87eb0f22 0xecc066835481d7 0x11140018067016e 0x97425e80230656) (w 0x68401a40918122 0x3ac006810d0122 0x24403d87ce8123 0x366ab800d01d6)) (q (w 0x1ee1dc8483068d 0x10ec31586950365 0x2c2a048c03d032e 0x9a41fe80ab0aee) (w 0x1bec2fc85ff04e2 0xf1c03b8071057a 0x1d0c14682910786 0x1684065858d0f82)))) (q (q (q (w 0x1cc03c82c28197 0xb1c1af82170436 0x43621c821481d7 0x20243cb80cb101d) (w 0xdf45978ae28197 0x12bc25889ea8257 0x4d60e082b08267 0x50e0a581f70f4d)) (q (w 0xff406f80d904b1 0x6ce0b188128343 0x6ea0e1c1690075 0xd2a029c0530176) (w 0x110421e80530172 0x14e029898e8177 0x151c28785610b51 0x14c05c81a7038a))) (q (q (w 0x2ec222843b076e 0x65c302811b019a 0xec507881280a7 0xcec155830c8177) (w 0x163436b83eb00e2 0xfa437e81970d4e 0x69c0ddc43b070a 0x50405d80b903cf)) (q (w 0x15540cb86b50c0a 0x38406683e90dfa 0x3401a83fd01b6 0x1f4a029c00d00a6) (w 0x1ad44bd8053041a 0x14bc2e081970e86 0x65c35a820c80a7 0x25ec12e830304ba)))))))) (q (q (q (q (q (q (w 0x170402980bb8e86 0x16c15240538a5e 0x163400b82cb0a0e 0x109416741eb87fa) (w 0x130c0a08087068a 0x3ec187843b07fe 0xd9c1d883b5076e 0x1c344bd81eb06b2)) (q (w 0x19c00b86050d6a 0x128c1f4874309be 0x20f42c683fd032e 0x14bc00688310f5e) (w 0xcb42a6803483ef 0xdb41d883b5076e 0x29ec00383250246 0x7dc01d886f0c0a))) (q (q (w 0x1e02985c1001a 0x141c237837d03d5 0x130c23486748247 0xedc18785cd0dea) (w 0x7ac1ac83b1076a 0x137c38686fd12f6 0x163403383e90e86 0x7dc00387db1796)) (q (w 0x14c29785c1001a 0x19c10081a6800f 0x8b42c68ae10a92 0x7ae0ba803d0c0e) (w 0x8b41f48601117a 0x1c02985c103ee 0x14e04d803a800f 0x204dc22f04f1)))) (q (q (q (w 0x1f840d380cd0172 0x65c30281b310d2 0x32e0b180ca8367 0xd942f787970181) (w 0x1bf401a85550896 0xfc40940c187d2 0x7de23b8268807f 0x86c06f82bb030d)) (q (w 0x3ac05388bd042e 0x1e8c3ed822d0a36 0xf14338880d104a 0x69a053c3e90c02) (w 0x6cc06081c30196 0x306003800d04ba 0x1c2e080bb0fb9 0x30c15183fc8177))) (q (q (w 0x130c1b9831704be 0x52c10b821b01d2 0x126422884dd0946 0x17bc52380a7009a) (w 0x140405d8133077a 0x30403a8303007e 0x1c341e286f10d76 0x1c3a1897b07d2)) (q (w 0x36c0dd403f801a 0xd42aa8141013a 0x5466c80bf034e 0x65c35a86050002) (w 0x3400383e90dfa 0x13b41614001807e 0x15240e081c705aa 0x163406f80d900b2))))) (q (q (q (q (w 0x20c43d788690fc2 0x65c30283c50ce2 0xd6402d82d4802b 0x7bc4a583b50072) (w 0x26a026c067072e 0x2b8403881170526 0xc3c02681a70b42 0x16341fe8a310032)) (q (w 0x1c343ed878d1796 0xa2401e860707d2 0xe5c0008015049a 0x1c00683c5007e) (w 0x152417d811c80eb 0x99c0a580df01b2 0x8b41438d2b117a 0x54126828900ea))) (q (q (w 0xf1401f83970002 0xfa430081970c0a 0x1e8c0fa4001800e 0x1ad41824007904a) (w 0xb9c3a44015832e 0xec0b981c3010a 0x212c1c0808e807f 0x241401781b680eb)) (q (w 0x19c4339865f0d5a 0xfc40a402f8582 0xe4440a403f827e 0xb2c3a4835902c6) (w 0xfc0d381c50066 0xfe41f84a30076 0x1f8c14381eb16fd 0x212c01e865b007e)))) (q (q (q (w 0x1d201fc00d0002 0x1d6000803f0582 0x2160b98a9516a1 0x143c042858f034d) (w 0xb041e287150666 0x1e340e88342810b 0x158c5e587db0fae 0x11fc143828d0522)) (q (w 0x1c2438a870d0906 0xf141f485030b0e 0x15d404285750582 0xfe006803f00ea) (w 0x212c69a819f0551 0xf1438488450cba 0x216078829c80eb 0x210c60c81210a22))) (q (q (w 0x1bc441887af107a 0x742047c3c50e2a 0x2cc41c8d3d0946 0xccc241847f03b6) (w 0x23c2ba8abb0a06 0xb0455784810352 0x1c2438a870d00ea 0xfc1e283e90ce2)) (q (w 0xb2a000c001001a 0x1014156850915e6 0xaf42ff86ed0e0a 0xfe1f486fd0576) (w 0xfc0d581a30161 0x1d625185870a7e 0xb2c00b804104ad 0x8bc15683fd023a)))))) (q (q (q (q (w 0x17fc0af8705080a 0x65c30282bb057a 0xbca047c3e90dfa 0xa5204dc3790a26) (w 0x10c0e983fd0482 0x1c340d285070b4e 0xc72053c24507d2 0x74c1fe815f01a2)) (q (w 0x141c2d380a70086 0x9141f4870d034a 0xdf41ba846e814f 0x91405381dd0692) (w 0x65c35a87eb0f22 0x1c340d2874312f6 0x89c15340a787d2 0x2a61fe849d0152))) (q (q (w 0x1e444d281a5014e 0x1c3429787ef0fd6 0x29e006800107d2 0x13943e782db0551) (w 0x2ac12b815f1676 0x33400b857907c6 0xff408e82510ab6 0x169c02181d3055a)) (q (w 0x1fbc3f587910a0e 0x65c30283c50e12 0x25ec1f486fd0e1a 0x1baa021c9a50e86) (w 0xd0456a845104b6 0x2c624d838506f2 0x15cc24984690245 0x77405884730bb2)))) (q (q (q (w 0x1fac15c80430a1e 0x65c35a87f70a5e 0x10e4d2874312f6 0xff401d80cd0171) (w 0x25ec5f381a7028a 0xa92059c9a50e86 0x127408e8017045e 0x2c41b983fd09d2)) (q (w 0x1fac02180b303aa 0x65c302852f0fea 0x1d0c4bd803d0c0e 0x400689a5014e) (w 0x69c0e187ce8087 0x2e9418c8501066a 0x1aec3f587910fce 0x115404940a7878a))) (q (q (w 0x71c138821105aa 0x64c02d846f038a 0xf1435d87eb0f22 0xe5c3c581970d6a) (w 0x1d0c4bd809b014e 0x8418783c50de2 0x1fbc26e89a5098a 0x6e403383e90e1a)) (w 0xff41f4870d0fe2 0x65c30289a5023a 0x3400087f50086 0x43)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1116998268422201376),(1,4206317045657737887758),(2,1805962143481282566),(3,6125857183550587315178940731351084),(4,136903090692231),(5,106394327428013047157358624),(6,16644890816),(7,810744151738220686),(8,1581239),(9,657604719695413264),(10,1135043457753669664),(12,63228830932999),(13,1360118426701742121),(14,421967084667289578646179748031015021772834),(15,1139547611030298790),(16,1116998269026590752),(17,127008090284239),(18,139104395567159),(19,13356040329),(20,14228750536),(21,4612194980164553531426),(22,136903762043084),(23,1445724207580938305),(24,34155991723241357808361504),(25,3154378769),(26,1753174),(29,126456119214201),(30,432),(31,492749472769627473791845268320392174698530),(34,113811198943371),(35,1941675),(36,369),(37,968387731620257906),(38,512567024548731923731318956038),(39,139103053611165),(40,9335174029561080242357),(41,8486470661638013960313),(43,9187514494833447780466),(44,7717969967),(45,4966318099),(46,111834124780502986145660978),(47,14026473504),(50,45084943056910),(54,927841588460568591),(55,119309226369078),(58,492749472769627473791955957792033351155744),(61,1585335793613381664),(63,9187564043223227007144),(65,8523220017001278218272),(66,1010270297844469834767580037213),(67,247614909260620715815583432710),(70,8855369496720516964464),(71,20605468108575070027442318021306368032),(72,968317905651630097),(73,193521630511121),(75,12766687287315572318227),(76,968374536809668746),(78,63227824889878),(79,7674710320909116358792),(80,9187564043226314358990),(82,68724845707286),(84,4243201529903967387680),(86,563012082002829344),(87,20605366681672678065844336154296762402),(90,12885549120),(91,1040449725315334286),(92,824254949143666803),(94,563016481593196636),(98,1171488),(99,309521281802300118143636619296),(100,9187514495932623872204),(106,1121528810648805490),(107,9335151492319476555933),(110,55497297295264351977437296352259489815),(114,12885434401),(115,23221395548),(118,101167351169056),(119,968387732626915470),(121,276899572657911084732245871725231149004965029429477410),(122,282280555275775397087943393303),(123,292766964349485088),(124,139104395845837),(125,132505379938511),(126,8486367065098192576576),(127,292759817054060569),(128,79168528449552),(129,113261912113184),(130,138550679928855),(131,8783244030077202572493210748452887),(132,98967791960232),(133,819723856020504593),(134,7933050320630171615347),(135,1121528813870309490),(136,96723216019022086316498976),(137,1040450275071410199),(138,124829560836968210466340881),(140,15791237168294919634976),(143,1950154857059188758),(146,1139547611097399374),(147,6711164957),(148,5369356358),(149,911224822743391341560090714189),(150,33),(151,62126769504273),(152,6174662673),(153,202317723639887),(154,172627352502317),(155,7464543298711831151550780046180406),(156,76473745654660274002067534),(157,100063880560694),(158,828762948495548531),(161,11142914320168420458531),(163,9335174030110903435477),(169,69823804979453880693768326),(170,940940827136052768497688125472),(171,127005874307104),(172,124804368777350),(173,136347764326514),(176,856724028316249778152612454487),(177,5301985312),(178,138552290287694),(179,34760380900119972609114144),(180,968374536943755379),(181,132505379938449),(182,116562259992721),(183,100617394970796),(184,98967590600871),(185,100617059360889),(187,113809185431598),(188,9335174030109829619916),(189,1135020360157487136),(190,68724778868768),(192,8892267506062165663886),(193,1085495068377948360),(194,32989174489120),(196,157235464634379),(197,75259875414005870571700246),(198,1121523315976298665),(199,69823399137573463825432678),(200,1080977167783157775),(203,428),(204,61484056442545548688442607980019204146),(205,292764765326147598),(206,70126220897290829648224401),(208,1842002486446260234),(210,1612345298024603689),(211,1425454),(214,136905372786893),(216,1884387),(218,24294055971),(219,172631714701362),(228,8523328116590300037175),(229,1040449725314367511),(230,202317723639856),(236,562993938248892448),(239,1135012665119735840),(240,30226392473137311662735383),(241,14362877975),(242,48933636792393),(243,430837893978371435593690398726),(244,1747451637242994767),(246,29058629674),(249,68723839197216),(250,50180425894265383714990096123466973218),(251,1837523629790363720),(253,8389263392),(254,12323506018405763907598),(255,1927646755131646007),(256,96218408665131),(259,788210208669253766),(261,4169432585602509176864),(263,127005874577440),(264,213311967436872),(268,2072690),(274,594245979606831031550730436640),(276,1859699),(277,16443531378),(280,282268767068293895154347204623),(281,968375087236817043),(282,1121520564311597170),(283,100617327632498),(284,9298239990315115618336),(285,104580569867326509655572559),(286,1441187618644951072),(292,14563278880),(294,8855256873742201528352),(296,8486367028814241333298),(297,113813212414094),(298,34760307027570334900699168),(299,1823976541990764550),(300,1841990940500246534),(303,1747451636638908488),(306,113254932602912),(308,1837523629186318408),(309,247616118186611482075414724642),(310,15637487750),(311,11806425149669892284448),(312,1751918947952836614),(313,4206317059402103119904),(314,193520221224992),(315,4612172457769041264672),(316,212942008510136900825406062598),(317,1012735900725291188677219991575),(318,118761684959264),(320,255045873156951779398740230154),(331,69823103859013311032213536),(332,299613227610234533879222730786),(337,1751930493898776586),(341,203417369329699),(343,562985691240464409),(353,2028401909194627655172778547560454),(355,30226060368693591047159840),(356,1693419988130267224),(357,6577274922),(360,1837523629521952844),(362,193132550029904561722414415878),(364,869298643206905910),(365,945856537129066585),(366,819750799357665312),(369,8701453336216380489775208535834630),(370,594281041960841545263417147424),(372,1040445325590814752),(374,118211661160562),(376,4868347792055221854031108920049670),(378,247603725516224686323537100806),(379,9298280541963484070003),(381,193132550362018013742803050502),(383,9335174032310597722319),(389,616563962704975440806330900527),(392,1121523315976560841),(394,113811735502894),(397,247614002861602096447494873094),(399,827042477460455760500823244872),(401,105561237168192),(403,1044962120432017454),(404,1117025214578606248),(408,708127697291188008489387753490),(409,1711436585663037500),(414,95665095450673),(419,193520221159456),(422,76171514199764864320585902),(423,9335174030110903435433),(424,12802864581624392318999),(425,3367551376800496292246586264113355109792301090),(427,1657386792259289136),(429,247613398214211335395356065807),(430,34155991687204313848209440),(431,2147663886),(433,138544370941976),(440,916110389452081522847869681696),(443,8855473096551423475744),(445,10552672617331841228832),(447,7896026181908633862176),(449,5838921760),(451,104582635862117171990290464),(452,594269254011501892914012143648),(453,8701401334876233268154081225228311),(457,7674777876003038527624),(458,12215091254),(460,8523413693231168610470),(462,1558384023360733276),(463,50583441129504),(464,1558296053906931727),(465,1080977173152145472),(468,972895731240714355),(470,247616118297215375427596640266),(477,104580016316354721990959158),(480,9187564043225643262066),(482,413),(488,11745214507),(494,1121528812595183789),(500,420),(502,416),(504,138546787049495),(506,8560329705974331482318),(507,409642),(510,262166),(512,1040450275608436851),(514,921139219441970303187357696050),(521,1121514518608420979),(525,1121528813870301368),(536,132506990534801),(537,1121528812594897041),(539,126458401448087),(541,5906235424),(551,563012077975904270),(560,63228831383590),(563,13577312604387119996975),(565,9335174029561080512725),(576,1441220604597829664),(585,63779392733266),(586,11806425149670160719904),(587,282280554095039643588122443799),(589,6174670880),(591,4026941487),(594,26391433527334),(595,6174728224),(607,75264524642054433703206944),(615,1585329197147611168),(618,132506655072457),(623,630816),(628,491562),(637,7718010935),(639,1288168040215273504),(646,24294015011),(661,117112015798416),(666,753746),(668,193519348719648),(671,35737886392352),(676,7717969962),(680,50582904193089),(682,203424013377637),(687,34155991687204313848217632),(689,208915598835757),(690,48384350666774),(691,8389320736),(693,1121528812863414441),(694,9187577558973267247304),(695,563012082002944060),(696,623997044324473749822541799538),(701,96722588789153246367678496),(702,119311172780147),(703,134704335569011),(704,48383880593422),(707,35738154893344),(709,409647),(710,262158),(711,491567),(715,8389328928),(716,1711436585998581813),(720,508942495779250208),(723,63229167198250),(737,127005875363982),(759,62128313196576),(761,8486466158039661658246),(767,15089887040847405711394),(770,3514655),(771,3547451),(775,1080969474155085885),(782,14362787926),(784,3383583),(789,3547423),(802,3547439),(805,14757908699015465558034),(807,3187015),(809,1504246261309030417),(813,3547447),(815,3383611),(828,3547457),(841,3481935),(842,3514703),(845,11409670190),(851,3514711),(854,3383643),(858,3514715),(875,1540294300385599558),(881,1080977169931173920),(889,157235464757280),(894,3449203),(899,1360143716006101039),(902,3449191),(905,14362787863),(910,921139219441970303187357958226),(927,810742502202146832),(928,8855405529915917942896),(929,3408064),(964,1504246261309030447),(972,927840490828922958),(976,1121523315976626377),(990,360331405865254926),(992,508942496047685664),(1037,1040455772025577647),(1051,12885164046),(1062,1080959577744744497),(1078,193519952724033),(1099,13624746122),(1101,29058400270),(1104,50582836863008),(1114,19193667598),(1124,216198623455870990),(1127,136905372827879),(1130,3514721),(1131,3394597262067920928800),(1136,14564319433),(1137,3416379),(1141,1134987379708313724),(1151,1040432131183337622),(1155,824241204979908742),(1171,1035913683047817277),(1181,3481969),(1187,1585329197147226129),(1189,113812742193290),(1200,166029410222094),(1203,136343804387383),(1208,13208332681418425950255),(1210,103915594293390),(1211,172631043571767),(1213,3416427),(1214,50582836740118),(1216,1121528813870399654),(1220,101167351906355),(1234,1035933475129811008),(1247,50582501195798),(1255,1139547610493149365),(1256,136905372786896),(1258,22481731598),(1259,563012080190742560),(1262,1040449725517127830),(1267,1139547609419407541),(1291,11141234734),(1301,157236001693728),(1308,1121523315976364201),(1312,1121530463808970968),(1315,1585329197416046624),(1324,1040445326933483655),(1329,157235464634385),(1341,19194306592),(1342,1040449725516931207),(1355,1666466560019808338),(1363,1657393389933232207),(1369,66498742345067554189582476),(1374,48382874091549),(1385,23220420687),(1389,190223229837386),(1396,106115489833105),(1398,106115221397649),(1422,1040450275608289415),(1425,157233317150737),(1429,936828446482432015),(1434,1121523315305275561),(1439,113808983597131),(1441,12214255649),(1447,932356186829086859),(1448,11745460390),(1452,1049465169229701254),(1453,1135007167561515040),(1464,1040432681274695830),(1471,1396179110161997862),(1495,864790096045736000),(1502,131955220938833),(1505,183623811194950),(1507,968374537145409671),(1509,1035927977571672118),(1514,12416573609),(1523,199018853187631),(1531,118761685573767),(1542,128104850071694),(1546,1080977172481056822),(1548,1711436585461579836),(1553,1612351895497400358),(1557,1121528813870096557),(1565,132506722099345),(1571,8486470661086043488339),(1583,69521130766659259036942470),(1588,1121530463808970936),(1615,2064499),(1619,75264524642109965081100456),(1626,1121523315305357481),(1633,2072803),(1636,136905372598441),(1644,113811735830663),(1648,68727060840490),(1653,117659959009312),(1672,138548129538064),(1686,23220338699),(1687,1080977168656080974),(1707,1572897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387278 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb1414c83230591 0xccc2cc848308fe 0x1c242ba8791017a 0xa62021c3c50e2a) (w 0xb6c13a82c908fe 0x10c28b83fd019a 0x1c2435d87ef0f22 0xf1438a85750ac6)) (q (w 0x124c07e83e3044e 0x842ba8251134a 0x600680010fea 0x861e5821d0abd) (w 0x1cc10d82170585 0xa8c0834043858e 0xff401e812f00d2 0x29e000815a8137))) (q (q (w 0xfda058c0010431 0x5cc5e382210402 0x9fc076403b8076 0xcdc01c88968167) (w 0x336402682d50be6 0xe6033839703de 0xec0d3805302f5 0xec27f80348077)) (q (w 0x65c302858d00ce 0x414058800d014e 0x161a01dc0b107fa 0xec160804d8166) (w 0x165c222827c80a7 0x19c408840a788f2 0xee029803b078a 0x14e25984b10665)))) (q (q (q (w 0x16340cb86b50741 0x2cfc4df40b18fce 0x14d2059c479014a 0x159c22a845101ea) (w 0x1fac3fb81df08f2 0x410c84df07fa 0x66ab803b0fea 0x6b401681470051)) (q (w 0x28464f80010f42 0x201dc0010452 0x8ac1fa40a193a2 0x2842778a41021e) (w 0xa205dc0010076 0x14ac05d84d5035a 0x69a05dc0010142 0x8642b8819d02f6))) (q (q (w 0x5ac1ed83c108ba 0x13bc01d80bb0142 0x454378403b8002 0x28609b87350fa6) (w 0xd5c10e81290e71 0xc3c05dc3c50de2 0xff205ec4db0752 0x2ee21d80bb0852)) (q (w 0x42dc85910179 0x170c16180a0817b 0x1ef4033807300f2 0x1ce439e872f06c2) (w 0x84426821b042e 0xd405e827f0abe 0x1b8c00084db0176 0x1a545e187388043))))) (q (q (q (q (w 0xea41878197025e 0x9ec13440a184fe 0x1ce439785390236 0x181434a84470892) (w 0x10ec09784af0d76 0xd405d83c5032e 0x16d413f85910142 0x2ef437180210b76)) (q (w 0x2ef412480010076 0x24468840218076 0xec5de849b02ca 0x10a432940918042) (w 0xff434a81651a22 0x2860cb843b0936 0x8405080910069 0x1e62010c03b177a))) (q (q (w 0x10f43a08099077a 0x206c2e1810d0102 0x2464f381950452 0x203c3d3882904a9) (w 0x2841de82648143 0x2324033809e8177 0xef41098799038a 0x2c7413681a7076e)) (q (w 0x30544f384f70122 0x401d80210176 0x2f6107880e813f 0xec05d8c15013e) (w 0x163400b8042813f 0x6541148398817f 0x1bcc24781668183 0x30e0cb8605094e)))) (q (q (q (w 0xdfc60a83bd0141 0x12f406181a70182 0xd41f486fd0aaa 0x27e01d809f0187) (w 0x232200fc195003d 0x29f40e2826d1656 0x1843cc82330afa 0xb455e877701ae)) (q (w 0x13d41db820f0616 0x16cc2d6844509ee 0xec000801f034e 0x1ba030c09f0042) (w 0xec03080cb8176 0x2dc40f34061813e 0x38406d855500de 0x27437e80cd01c6))) (q (q (w 0x16cc030803507d2 0x186000809f088a 0x21c138821104e9 0x188446a811b019e) (w 0x19c433b807100ee 0x20243cb87590336 0xef41e3821304de 0x2440d380bd013b)) (q (w 0x8401d8001166a 0xa41b785bb04fe 0x1842da85910802 0x2ec60a40618002) (w 0x9aa030c03b00c2 0x24607b88d7037e 0x9a41f38475073d 0xa2c04882bd0bfe)))))) (q (q (q (q (q (w 0x1e5c3ac809d051e 0xf0c1e382131012 0x69c22280bd077a 0x4030803b003e) (w 0x30c01d80610196 0x2645a840618076 0x13640868081087a 0x2060ca8229040a)) (q (w 0x16e413f835d03f9 0xe9418783a90b22 0x1f437986270d26 0x82c2ff81f68123) (w 0x115c229828f0516 0xc41ae8213039e 0x203c3cb87590f32 0x279c59a80911012))) (q (q (w 0x1f44ea87888123 0x46c043886c8133 0x1c403b862111aa 0x9bc0cd86710cee) (w 0x203c3cb87590426 0xa4187836f0132 0x16d413f85910752 0x24425784db0b76)) (q (w 0x20604081a70802 0x7d2048c1910b01 0x77444d807d0f2e 0x125423384af048a) (w 0x244109803104de 0x1b0433c86451276 0x69c222886d0d8e 0x97425e8081003e)))) (q (q (q (w 0x109c3c48370803f 0x155434a843b0852 0x181408d83e90dfa 0x69a018c035032e) (w 0x12f400f80310182 0x11042668204803f 0x16341fe8067019a 0x12602481328063)) (q (w 0x9e421e80a30afd 0x10c0438425019a 0x1cc03c83e30556 0x1bf4066811d087a) (w 0xfa421d83fd0c0a 0xa41b78049032e 0x100401885b50b22 0x84030801f049a))) (q (q (w 0x7c081803b0002 0x401d802100c2 0x58c02c87d28063 0x18400f8031034e) (w 0x924000803b0042 0xd6c2c6403180c2 0x18143c6809715b6 0x28ac0cb86b50d4e)) (q (w 0x112422381970c0a 0x1bf42aa837f0876 0x7c018803507d2 0xec25e800100c2) (w 0xbc2bd401f8042 0x203c40a81650582 0xbe10d823c8043 0x6da010c20f0041))))) (q (q (q (q (w 0xef43038815045a 0xc660a80a1007a 0x21143ee82c109f5 0x1f8c05f83fc80c3) (w 0x1ab4073407d8f66 0x33403786bb087a 0x29427d8035068e 0x206160856708f2)) (q (w 0x205203ec04900fa 0xc4030807d0102 0x7e01d801f0042 0x21140418273034d) (w 0x8612e84bd101e 0x205404189d7034d 0x762018c021077a 0x205203ec083067a))) (q (q (w 0xc4010807d041e 0x8601d801f0432 0x8e41de817d1089 0xbe141802e8063) (w 0x1f7416084790add 0xff203ec7e30fa6 0x1f40fd808187e2 0xec00f82190062)) (q (w 0x311c01a401f8042 0x69c56d84710172 0x58c35a80cd0736 0x860cb83fd0b1a) (w 0x1d40d2803f0151 0x1d0c251870d12f6 0x2034404879707d2 0xfda018c0010b36)))) (q (q (q (w 0x15140de85af1312 0xae429182030bb2 0x279c2b5804d001e 0x19c0d3844508e6) (w 0x58c21d849b019a 0xc401083fd0b1a 0x86000852f0b82 0x327a01dc29b0465)) (q (w 0x10cc08440218042 0x192c1fb407d9992 0x16c15d81bd000a 0x69c1b0804d0406) (w 0x5ec00b806700e6 0x20543d983fd0b1a 0x1cfa002c21904ba 0x35403e8cc907ba))) (q (q (w 0x1f445081a680fb 0x1e6203ec4790262 0x35403e8cc907ba 0x33446a811880fb) (w 0x1f41db80a5068e 0x159c23c803500ae 0x7c01080050582 0x33411d40058002)) (q (w 0x860cb83fd0d6a 0x23c10d81a50a7d 0x29c02684a30e1a 0x2024407879707d2) (w 0x166c0b48021101a 0x128c04740218002 0x3fc3e080a700af 0x2034404880f0f2e))))))) (q (q (q (q (q (q (w 0x840d381630eb2 0x14000801f0b36 0xddc18986d68043 0x36c12c826905a2) (w 0x137c23a8041002e 0x129c56d83fd0b1a 0x1ad437e85550556 0xfac0cb83e90d4e)) (q (w 0x1400f8021006a 0xff41c585ee8043 0x20d43d983bd032e 0x129c23b8567108a) (w 0x181404383308083 0x65c1fe85ef00b6 0x1ef423b807300f2 0x20d43d983bd0aa2))) (q (q (w 0x1ce2128361108a 0x11e4569835112f9 0x97410c80730582 0x6dc11f849680e7) (w 0x18ac30384810236 0x1c6c10d82170cf2 0xb046978c1904ee 0x203c404881502ca)) (q (w 0x1ce12e80730432 0x159c10c80411029 0x840028073006a 0x181410c837a800b) (w 0x8601a8567032e 0x101425681e903c1 0x68415182bb0e0a 0x6d41d0822d12ee)))) (q (q (q (w 0x29c01883bb0312 0x16341c380cd006a 0x1ad4302859b07fa 0x181c1f486fd032e) (w 0x43a1897b007a 0x12402140318a5e 0x6d44bb82bd05e2 0x181c0cb86b50776)) (q (w 0xff400b80cd007a 0x15c4bb40418b1a 0x203c3cb87d3005e 0x29c020880d1012) (w 0x19c42cd8387006a 0x65c35a8605078a 0x25ec018803d0c0e 0x1400f80010e86))) (q (q (w 0xe740c483ac803f 0x1f8c40a88350f66 0xff405386050d6a 0x860108219032e) (w 0xbda002c005003e 0x4f200fc48104fe 0x1384047402f8542 0xf8c54b40318986)) (q (w 0x33843d940418ada 0xd8a021c14d02a2 0xe0c01a4049888a 0x86008802080af) (w 0x152403383d1034d 0x65c302858d0de6 0x841fe80d30eb2 0x1e6574806c80e7))))) (q (q (q (q (w 0xe5400a858d05ae 0x1e200ac0110fa6 0x441ca858d05b2 0x1cc0378015196a) (w 0x2ba200ac0110042 0x72c01a402185b2 0x54a039c01501c6 0x17c1d9407982b2)) (q (w 0x72402fc35f00ce 0x1ce03983fc80fb 0x38c01a8a7b016d 0x11740c74083819a) (w 0x44a048c4bd0046 0x1cc008801500de 0x1594187805e812f 0xd404b8753089a))) (q (q (w 0x44039806f0046 0x2d3c03c405f802a 0xc1ac81a714b2 0x19c1f182ed00ca) (w 0x78c19580b713ba 0x17c00a84bd019a 0x17e02b800387fa 0xc00881cb00f9)) (q (w 0x5402f8023088a 0x95c3364003825a 0x162c118858e802b 0x1d4a02fc58d07fa) (w 0x138417a4065810e 0x155c0cc80ab0496 0x1bf438682b30ab6 0x33401e860707d2)))) (q (q (q (w 0x111413e803480e7 0x1f8c5ad856708f2 0x1a403240798022 0xb5c57487350126) (w 0x137c35d801700f2 0xf141ca858d07fa 0x443ee878d0fae 0x1a6053883e80cb)) (q (w 0x155c259804900e5 0x152425181d3038e 0xfa437e84fb045a 0x1261fe80d301be) (w 0xff406980a70ed1 0x65c3028a2b006a 0xb8c166407380ca 0x92c33586ff080a))) (q (q (w 0x71c2ab82a30966 0x152425181d3029a 0xfa437e84fb045a 0xff406f80d9032e) (w 0x34c3b0821900f3 0x19403985c107fa 0x196096800305be 0xfda039c0a70275)) (q (w 0x4740338203037a 0x1f611681ff0c0a 0xdd419f84290635 0x1184611843b07fe) (w 0xedc07d85a70596 0x8140c081bd02ea 0x19c00b806d0406 0x1c341fe811d14c6)))))) (q (q (q (q (q (w 0x1cd40cb83e90c0a 0x1f43ed87d71796 0x1b603280030022 0xbbc5fb85b30651) (w 0x151415c8b59181a 0x8140de804709d2 0x47401a80670406 0x65c1fe860501c6)) (q (w 0x194023c0030022 0x44039871280fb 0x1b6036807d07fa 0x865768bd50041) (w 0x1ce1eb80890301 0x11c01080110729 0x402010c06500da 0x69c0cb86051646))) (q (q (w 0x49c05382cc808f 0x19ac0eb821f02ba 0x1c415184a50c8e 0x53c1118263006a) (w 0x163c1fe8a2b023a 0x181402380950b16 0x71429782df032e 0x10c43e94047834e)) (q (w 0x169c287816305ba 0x11c3ed81a7038a 0x1e3402f80110006 0x4401081a7008e) (w 0x25c2001c12d00ca 0x89c15b4011815e 0x2f9a010c03d0c0e 0x6540d340118022)))) (q (q (q (w 0x19604581a6808f 0x69a036c975034d 0xe4c0d3407d840e 0x2260f78ca6810f) (w 0x69a045c1ef0699 0x3c0d34095831a 0x25e47f81a6801f 0x69a04cc16f034d)) (q (w 0x2d440d34045808a 0x27e08f81a6813b 0x69a039c073034d 0xbc0d3408d811a) (w 0x2862e181a6805f 0x62a01cc039034d 0xc00040a387d6 0xb423580288153))) (q (q (w 0x12b42ab40298826 0x1c540aa40ab8966 0x199c32f88d50ce2 0x1fdc23c80b0815f) (w 0x52c00e40b18006 0x2dfc15e82bb0346 0xf432d85870a7e 0x8b41f486fd0156)) (q (w 0x2de23c84be803b 0x7e1e28671003d 0xf431581890341 0xf2c0bb87368173) (w 0x1fdc3f880a50166 0xc03c87ee814b 0x21452340798b82 0x1fc43f385110172))))) (q (q (q (q (w 0x1aec3c887ef0fee 0xbea042c3c50de2 0x152404d80d901be 0xf4315811b116a) (w 0xfa437e822d0156 0x26c0a685488137 0x1d417084fa8137 0x25ec3d38839044a)) (q (w 0x1bf411680ab07da 0xe5c04d40b387d2 0x166c2e080790166 0x12402e409b8152) (w 0xc3c887ef0fe2 0x17611683e90dfa 0x15c03480430091 0x26c12e805d00c2))) (q (q (w 0xc00280788093 0x15c00280b080af 0xc6ab80030092 0x15e25188388093) (w 0x5fc38382e116fd 0x12202ec22d093e 0xc006804980b2 0x11140bb800a801b)) (q (w 0x1872005c0230122 0xc4400580619456 0x18ac1e286bb04ba 0xd8418f400b807a) (w 0x3740514069897a 0x79412f864f00d2 0x133c52384070256 0x1e4400587e70746)))) (q (q (q (w 0x1bc435d822d0fd6 0x1fc40cb8695078a 0xc0248229001a 0x259c00e400b825a) (w 0x251c395400d897a 0x244222876302ee 0x12011c7a10046 0x1aec01180058006)) (q (w 0x12f400e8285078a 0x124005800d0452 0xf4315825d00c2 0x50a005c059025a) (w 0x2c10c400d829a 0x187407180a4803b 0x1fac12e8085014e 0x8e001801d0fee))) (q (q (w 0x7400180830149 0x8e01e862b0046 0x2e423f834504d1 0x17bc5238aa700f6) (w 0x1fac3c880230fce 0x1bc435d87f70fe2 0x4b4001801d078a 0x1fac3f887f70056)) (q (w 0x8e00e80030f22 0x31a015c01d0101 0x1c54029859b0086 0xabc3b182c1078a) (w 0xac054801d0016 0x394011400b8046 0x272005c00b0006 0xb420d401d82ea)))))))) (q (q (q (q (q (q (w 0x224290834f035e 0x8e27784d3119e 0x2dfa015c13501e5 0xf432d8025003a) (w 0xfc015401d8016 0x1c3401e86070946 0x8b405583ed12f6 0x1d8414183e90dfa)) (q (w 0x2a42cd85c10a5e 0x1d3400e82850016 0x86403c801d050a 0x2dfc13f8c68803b) (w 0x134c03f81750b26 0x13bc0128229012a 0xf432d801d0432 0x4200ec0a90016))) (q (q (w 0x1fbc4d281c502fe 0xfb44bd870d0f22 0xfa437e822d0156 0x14fc0f885488023) (w 0x4401e865b16fe 0x9600185c1003a 0xf432d864500b9 0x4401282850ec2)) (q (w 0x86400e85c10006 0x4466180228023 0x2a4005825d003a 0x29c675400b825a) (w 0x2c12e80030fee 0x2e00580808023 0x19c424082c10309 0x355c008800b078a)))) (q (q (q (w 0x11e4056400b8006 0xc3e787dd0fc6 0x159c01a40118016 0x7600187f7014e) (w 0x34b438e82590e09 0x129c1f580db08ea 0x8e1fe83e90dfa 0x187420980410879)) (q (w 0x641fe80cd0046 0x1e342cd85c10b1a 0x65c35a8bcb00de 0x2a41f486fd0fb6) (w 0x21a008c0110016 0x66559814902da 0x13c1838063004e 0xd4209802901de))) (q (q (w 0x19c3b9802300da 0x163409380cd002e 0x1fac4d28baf07fa 0xbc2cd80030f22) (w 0x1ad400880510b82 0x62011c0a9032e 0x66183804f00c6 0x183c3bd876b0061)) (q (w 0xc3c00c89270946 0x104c01480ef006e 0x1704004859b0006 0xff406683e90e1a) (w 0x1634033800f00da 0x13415f802f00a2 0x6601180a90022 0x19c00c81610069))))) (q (q (q (q (w 0x1ad400880090b1a 0x4664f80a9032e 0x166c1c440198432 0x643f180110152) (w 0x26200cc00b0006 0x12c03e8023808a 0x440d88009046a 0xe2012c0190152)) (q (w 0x16c00b84270126 0xd408e83fd08e2 0xf431583c50d76 0x25ec28681970d6a) (w 0x159c422401787da 0x17cc1ac8035002e 0x6410c8009004a 0x4a008c0a90022))) (q (q (w 0x19c04688eb089e 0x42009c06502ee 0x55c1748011818a 0x6610c80178022) (w 0x166c00c83890fc5 0x2c05480170006 0x9600880a10033 0x25c066809f0079)) (q (w 0x240128013046e 0x2a402380170432 0x4609680110032 0x1f8a009cc5f1295) (w 0x1bc09280178216 0xc000800b0f9e 0x410c80168003 0x441cb80730e6a)))) (q (q (q (w 0x600580030f9e 0x1a6a00bc0b70fc5 0xc542f9801300aa 0xda401d89068033) (w 0xf741d88437001e 0x5e422e83cf04a6 0x31418a80110032 0xe5c00880030272)) (q (w 0x327c00080a9005e 0x4c025807c801f 0x2406a8023018a 0x4008800f0152) (w 0x285c1d589d08013 0x11c05484ef064e 0x4b400880010012 0x191415d83528003))) (q (q (w 0x84c01e87c10b42 0x6a007c1c50013 0x1f042d0808f0c8a 0x1f5c3c68bcb007a) (w 0x2a42cd82191686 0x7143ee80030f9e 0x4600587e30002 0x275c00884bd0011)) (q (w 0x1f5c3c687cf038a 0x2c3ee80031686 0x10c439a40098002 0x2d0c2d3850f0066) (w 0x2bc15a40118fb6 0x8643f182c108f2 0x2d0c00187cf0022 0x2c00081c50152)))))) (q (q (q (q (q (w 0x8a4092808a8023 0x86400b401380de 0x41cb80110026 0x2c5a180030f9e) (w 0xa5a004c0090152 0x2400187910fd6 0x71414084a48023 0xb3403b80148027)) (q (w 0x16341b38515045e 0x163c2c58021024e 0x7144d282cb0b4e 0x1e443f587f10fde) (w 0x4a00ac0010006 0xf1437881cd00e2 0x4117858a8027 0xaf40098006802f))) (q (q (w 0x1f042d08837048a 0x400580030426 0xad2003c03d0c8a 0x15c03a801b011e) (w 0x1c4148839038a 0x25ec322800d002e 0xc3a1803d11c6 0x5400080a90b36)) (q (w 0x1a009c5c1000f 0x4c00e800103e6 0xc3c8805e800f 0x17a009c0010016) (w 0xf43228013001a 0x1e00380010016 0x3a008c0130022 0x40058213039a)))) (q (q (q (w 0xb941e286f1097a 0x401e8645001a 0xf4322800d00be 0x1c00880010016) (w 0x6c04740078012 0xf432281c50946 0x1e0968006801b 0x10ec1db80f90191)) (q (w 0x1c0018139088a 0x163a007c3970152 0x20d441f8075001a 0x2a42cd80010f66) (w 0xc3a1897b03e6 0x400e80070a5e 0xbfc2ec400d801e 0x5c429189d11856))) (q (q (w 0x60c11489811472 0xe5c09c89cf11c2 0x30ec39b400f89de 0x4001896100d6) (w 0x1d22008c03d0c8a 0x4400f80331876 0x8a44c081750002 0x3400780a909de)) (q (w 0x1c00480a90006 0x2c3d9805e800f 0xb040f640098002 0x4c01e81c50012) (w 0x4b400080070432 0x1f9a002c0050003 0x140018001016a 0x31aae))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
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
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u109 := (R u45 Z2276 45)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have good : Claims4 f s2387278 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4097,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1178 u88 88) u119 119),(R u34 Z2119 34),Z3333⟩,⟨Z329,Z1395,(R u48 Z2342 48),Z3635⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u98 Z1735 98),Z2699,Z3847⟩,⟨Z936,(R u34 Z1924 34),Z2978,Z3957⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,(R u98 Z2163 98),Z3460⟩,⟨(R Z405 u88 88),Z1429,Z2488,Z3718⟩,⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z1777,Z2793,Z3882⟩,⟨Z970,(R (R Z1979 u47 47) u55 55),Z3087,Z4003⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4162,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),Z3538⟩,⟨Z459,(R u29 Z1504 29),Z2610,Z3761⟩,⟨(R u48 Z797 48),(R u34 Z1810 34),Z2897,Z3912⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2021,Z3177,Z4026⟩⟩,⟨⟨Z288,Z1344,(R (R Z2271 u76 76) u112 112),Z3591⟩,⟨(R u15 Z530 15),Z1617,Z2654,Z3806⟩,⟨(R u82 Z901 82),(R u53 (R u45 Z1866 45) 53),(R u125 Z2945 125),(R Z3934 u76 76)⟩,⟨(R u82 Z1107 82),(R Z2063 u112 112),(R u63 (R u48 Z3267 48) 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4106,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1184,(R u34 Z2131 34),Z3341⟩,⟨Z336,Z1404,Z2375,Z3642⟩,⟨Z700,(R u98 Z1740 98),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3858⟩,⟨Z941,(R u98 Z1938 98),Z2991,Z3981⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4145,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1245,Z2179,Z3465⟩,⟨(R u1 Z420 1),(R Z1444 u76 76),(R (R Z2539 u97 97) u117 117),Z3724⟩,⟨(R u15 Z782 15),Z1781,(R Z2801 u117 117),Z3886⟩,⟨(R u18 Z981 18),Z1985,(R Z3094 u59 59),Z4010⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4166,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1303 18),(R u48 Z2228 48),Z3553⟩,⟨(R (R Z506 u66 66) u76 76),Z1513,(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u98 Z1827 98),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3917⟩,⟨Z1052,(R u48 Z2029 48),(R Z3201 u61 61),Z4031⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1366 u31 31) u59 59),(R u45 Z2281 45),Z3596⟩,⟨Z558,(R Z1631 u31 31),Z2670,Z3813⟩,⟨(R u82 Z907 82),Z1882,(R u125 Z2955 125),(R Z3939 u76 76)⟩,⟨(R u82 Z1120 82),Z2074,(R u63 Z3271 63),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4111,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1190,(R u98 Z2145 98),Z3397⟩,⟨(R Z348 u79 79),Z1412,(R u48 Z2448 48),Z3683⟩,⟨Z720,Z1752,(R u53 Z2755 53),Z3866⟩,⟨Z952,(R u98 Z1948 98),Z3003,Z3987⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4149,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1259,(R (R Z2196 u47 47) u59 59),Z3491⟩,⟨(R u65 Z437 65),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3737⟩,⟨(R u48 (R u15 Z786 15) 48),Z1792,Z2871,Z3899⟩,⟨(R u82 Z999 82),(R (R Z2008 u111 111) u119 119),Z3113,Z4014⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),(R u48 Z2235 48),Z3572⟩,⟨(R u15 Z517 15),Z1539,(R (R Z2641 u119 119) u123 123),Z3791⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),Z2922,(R Z3922 u76 76)⟩,⟨(R u18 Z1077 18),Z2041,(R u125 Z3211 125),Z4036⟩⟩,⟨⟨(R u15 Z314 15),Z1375,(R (R (R u45 (R Z2302 u13 13) 45) u47 47) u61 61),Z3614⟩,⟨(R (R Z563 u76 76) u79 79),(R (R Z1655 u95 95) u128 128),Z2679,Z3826⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),(R Z2962 u123 123),Z3944⟩,⟨Z1130,Z2088,Z3317,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4117,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1199,(R u98 Z2154 98),Z3427⟩,⟨Z388,Z1421,(R u48 (R Z2457 u47 47) 48),Z3691⟩,⟨(R u15 Z729 15),Z1766,(R u53 Z2762 53),Z3875⟩,⟨Z963,Z1959,Z3017,Z3994⟩⟩,⟨⟨⟨Z194,Z4154,Z194,Z194⟩,(R Z1282 u93 93),Z2211,Z3498⟩,⟨(R u65 Z449 65),Z1500,(R u98 (R u82 Z2586 82) 98),Z3756⟩,⟨(R u48 Z792 48),Z1799,(R Z2880 u55 55),Z3906⟩,⟨(R u82 Z1012 82),(R u48 Z2013 48),(R (R Z3120 u123 123) u128 128),Z4019⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1329 82),(R u48 Z2242 48),Z3578⟩,⟨(R u15 Z524 15),Z1545,(R (R Z2646 u119 119) u123 123),Z3800⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,(R (R Z2935 u59 59) u61 61),(R Z3928 u76 76)⟩,⟨(R u18 Z1088 18),Z2053,(R Z3229 u128 128),Z4043⟩⟩,⟨⟨(R u15 Z318 15),(R Z1391 u123 123),(R u48 (R u45 Z2332 45) 48),Z3619⟩,⟨Z584,(R u34 (R u1 Z1666 1) 34),Z2690,Z3832⟩,⟨Z924,(R u34 Z1917 34),Z2969,Z3950⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2111 u97 97) u109 109),Z3323,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4099,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u34 Z2122 34),Z3335⟩,⟨Z330,Z1399,(R u48 Z2343 48),Z3637⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u98 Z1736 98),(R u53 Z2706 53),Z3848⟩,⟨Z937,(R u98 Z1932 98),Z2981,Z3958⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4123,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1236 29),Z2166,Z3462⟩,⟨Z406,Z1433,(R u53 Z2499 53),Z3719⟩,⟨Z777,Z1778,Z2794,Z3883⟩,⟨(R u18 Z971 18),(R (R Z1982 u47 47) u55 55),Z3091,Z4005⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4163,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3540⟩,⟨Z469,(R u29 Z1507 29),(R (R Z2615 u55 55) u59 59),Z3762⟩,⟨Z817,(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z3914⟩,⟨(R u29 Z1037 29),(R u48 Z2025 48),(R Z3198 u61 61),Z4027⟩⟩,⟨⟨Z293,Z1355,(R (R Z2272 u76 76) u112 112),Z3593⟩,⟨(R u15 Z531 15),(R Z1628 u31 31),Z2655,Z3808⟩,⟨(R u82 Z902 82),(R u45 Z1867 45),Z2946,(R Z3936 u76 76)⟩,⟨(R u82 Z1108 82),Z2064,(R u63 Z3268 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4107,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1186,(R u34 Z2132 34),Z3375⟩,⟨Z342,Z1406,(R (R Z2376 u109 109) u112 112),Z3644⟩,⟨Z711,(R u98 Z1742 98),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3860⟩,⟨Z948,(R u98 Z1942 98),Z2992,Z3982⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1247 29),(R (R Z2191 u47 47) u59 59),Z3467⟩,⟨(R u1 Z421 1),(R Z1446 u76 76),Z2541,Z3726⟩,⟨(R u15 Z783 15),Z1789,(R Z2802 u117 117),(R Z3895 u76 76)⟩,⟨(R u18 Z983 18),Z1991,(R Z3096 u59 59),Z4011⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4167,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1306 18),(R u48 Z2229 48),Z3559⟩,⟨(R (R Z509 u66 66) u76 76),Z1515,Z2624,Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R (R Z2911 u88 88) u128 128),(R Z3918 u76 76)⟩,⟨(R (R Z1071 u93 93) u117 117),(R u48 Z2031 48),(R u125 Z3208 125),Z4032⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1367 u31 31) u59 59),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3598⟩,⟨(R (R Z559 u76 76) u79 79),Z1644,Z2671,Z3816⟩,⟨(R u82 Z909 82),(R (R Z1901 u97 97) u117 117),(R u125 Z2956 125),Z3941⟩,⟨(R u82 Z1121 82),(R u45 Z2076 45),(R u63 (R u48 Z3272 48) 63),Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4112,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1191,(R u98 Z2148 98),Z3417⟩,⟨(R Z352 u79 79),Z1413,(R u48 Z2449 48),Z3684⟩,⟨Z721,Z1754,(R u53 Z2756 53),Z3868⟩,⟨Z960,(R u98 Z1950 98),Z3004,Z3988⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1264,Z2198,Z3493⟩,⟨(R u65 Z443 65),(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨(R u48 (R u15 Z787 15) 48),(R Z1794 u97 97),Z2872,Z3900⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),Z3117,Z4015⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),(R u48 Z2236 48),Z3574⟩,⟨(R u15 Z518 15),Z1540,(R (R Z2642 u119 119) u123 123),Z3793⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),Z2932,(R Z3923 u76 76)⟩,⟨(R u18 Z1081 18),Z2043,(R u125 Z3212 125),Z4038⟩⟩,⟨⟨(R u15 Z315 15),Z1381,Z2329,Z3615⟩,⟨Z572,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2680,Z3829⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),Z2965,Z3946⟩,⟨Z1132,Z2093,Z3318,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4118,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1200,(R u98 Z2157 98),Z3432⟩,⟨Z401,Z1424,(R u48 (R Z2458 u47 47) 48),Z3697⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),Z1768,Z2767,Z3879⟩,⟨Z964,Z1962,Z3071,Z3995⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4155,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1286 u93 93),(R (R Z2217 u111 111) u123 123),Z3500⟩,⟨(R u65 Z450 65),(R u29 Z1501 29),(R u98 (R u82 Z2587 82) 98),Z3758⟩,⟨(R u48 Z793 48),(R u34 Z1800 34),(R Z2881 u55 55),Z3907⟩,⟨(R Z1021 u88 88),(R u48 Z2016 48),(R (R Z3122 u123 123) u128 128),Z4020⟩⟩,⟨⟨Z275,(R u82 Z1332 82),Z2247,Z3579⟩,⟨(R u15 Z525 15),Z1546,Z2647,Z3801⟩,⟨(R u18 Z891 18),(R u45 Z1854 45),(R (R Z2938 u59 59) u61 61),(R Z3929 u76 76)⟩,⟨(R u18 Z1089 18),Z2056,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4044⟩⟩,⟨⟨Z319,(R (R Z1392 u95 95) u123 123),(R u48 (R u45 Z2333 45) 48),Z3620⟩,⟨Z585,(R u34 (R u1 Z1668 1) 34),Z2691,Z3835⟩,⟨Z926,(R u34 Z1918 34),Z2971,Z3953⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2112 u97 97) u109 109),Z3325,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4101,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u34 Z2125 34),Z3337⟩,⟨Z332,Z1400,(R u48 Z2345 48),Z3639⟩,⟨(R Z694 u13 13),(R u98 Z1737 98),(R u53 Z2710 53),Z3849⟩,⟨Z938,(R u98 Z1936 98),Z2989,Z3959⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4141,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1241 29),Z2170,Z3463⟩,⟨(R u1 Z408 1),Z1438,Z2512,Z3721⟩,⟨(R u15 Z778 15),Z1779,Z2795,Z3884⟩,⟨(R u18 Z972 18),(R (R Z1983 u47 47) u55 55),(R Z3092 u59 59),Z4006⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4164,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1299 18),Z2223,Z3543⟩,⟨(R Z483 u2 2),(R u29 Z1509 29),(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u34 Z1813 34),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3915⟩,⟨(R u53 (R u29 Z1038 29) 53),(R u48 Z2026 48),(R Z3199 u61 61),Z4028⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1363 u31 31) u59 59),(R (R Z2274 u76 76) u112 112),Z3594⟩,⟨Z536,(R Z1629 u31 31),Z2656,Z3809⟩,⟨(R u82 Z903 82),(R u53 Z1868 53),Z2947,(R Z3937 u76 76)⟩,⟨(R u82 Z1109 82),(R u45 Z2065 45),(R u63 Z3269 63),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1187,(R u34 Z2134 34),Z3382⟩,⟨Z345,Z1407,(R (R Z2377 u109 109) u112 112),Z3680⟩,⟨Z718,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3861⟩,⟨Z950,(R u98 Z1943 98),Z2994,Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1248 29),(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨(R u1 Z426 1),(R u29 Z1452 29),(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨(R u48 (R u15 Z784 15) 48),Z1790,(R Z2804 u117 117),Z3896⟩,⟨(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),Z3111,Z4012⟩⟩,⟨⟨(R u65 Z232 65),Z1311,(R u48 Z2230 48),Z3560⟩,⟨Z512,Z1526,Z2630,Z3787⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),Z2912,(R Z3920 u76 76)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2034,(R u125 Z3209 125),Z4033⟩⟩,⟨⟨(R u15 Z309 15),Z1369,(R (R (R u45 (R Z2299 u13 13) 45) u47 47) u61 61),Z3603⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1653 u88 88) u95 95),Z2673,Z3817⟩,⟨(R u82 Z910 82),(R (R (R Z1903 u97 97) u109 109) u117 117),(R u125 Z2957 125),Z3942⟩,⟨(R Z1126 u88 88),(R u45 Z2077 45),(R u63 Z3273 63),Z4072⟩⟩⟩,⟨⟨⟨⟨Z88,Z4113,Z88,Z88⟩,Z1192,(R u98 Z2151 98),Z3422⟩,⟨Z353,Z1415,(R u48 Z2453 48),Z3686⟩,⟨Z722,Z1763,(R u53 Z2757 53),Z3873⟩,⟨Z961,Z1955,Z3015,Z3991⟩⟩,⟨⟨⟨Z173,Z4151,Z173,Z173⟩,Z1265,Z2200,Z3495⟩,⟨(R u65 Z446 65),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3739⟩,⟨Z789,(R Z1795 u97 97),Z2875,Z3901⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),(R (R Z3118 u123 123) u128 128),Z4016⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),(R u48 Z2240 48),Z3575⟩,⟨(R u15 Z519 15),Z1541,(R Z2644 u123 123),Z3794⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61),(R Z3925 u76 76)⟩,⟨(R u18 Z1083 18),Z2044,(R u125 Z3213 125),Z4039⟩⟩,⟨⟨Z316,(R (R Z1389 u95 95) u123 123),(R u48 (R u45 Z2330 45) 48),Z3617⟩,⟨Z575,(R (R (R Z1657 u88 88) u95 95) u128 128),Z2681,Z3830⟩,⟨Z917,(R u34 Z1911 34),Z2966,Z3947⟩,⟨Z1135,Z2094,Z3319,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4120,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1202,(R u98 Z2158 98),Z3456⟩,⟨(R Z402 u88 88),Z1425,(R u48 (R Z2459 u47 47) 48),Z3706⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),Z1769,Z2768,Z3880⟩,⟨Z966,Z1965,Z3085,Z3996⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4156,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3505⟩,⟨(R u65 Z452 65),(R u29 Z1502 29),Z2594,Z3759⟩,⟨(R u48 Z795 48),(R u34 Z1801 34),(R Z2883 u55 55),Z3910⟩,⟨Z1023,(R u48 Z2019 48),(R u127 (R u125 Z3151 125) 127),Z4022⟩⟩,⟨⟨Z281,Z1341,Z2252,Z3582⟩,⟨Z528,(R Z1551 u93 93),Z2652,Z3803⟩,⟨(R u18 Z893 18),(R u53 Z1855 53),(R u125 Z2943 125),(R Z3932 u76 76)⟩,⟨(R u18 Z1094 18),(R Z2058 u112 112),(R u63 Z3265 63),Z4046⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1393 u95 95) u123 123),(R u45 Z2339 45),Z3632⟩,⟨Z588,(R u34 (R u1 Z1669 1) 34),Z2696,Z3837⟩,⟨Z934,(R u34 Z1922 34),Z2972,Z3954⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2115 u97 97) u109 109),Z3327,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4103,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),Z3339⟩,⟨Z333,Z1401,Z2374,Z3641⟩,⟨(R Z695 u13 13),(R u98 Z1739 98),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3854⟩,⟨Z940,(R u98 Z1937 98),Z2990,Z3960⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4142,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1242 29),Z2174,Z3464⟩,⟨(R u1 Z415 1),(R Z1441 u76 76),(R (R Z2537 u97 97) u117 117),Z3722⟩,⟨(R u48 (R u15 Z781 15) 48),Z1780,Z2799,Z3885⟩,⟨(R u18 Z974 18),(R (R Z1984 u47 47) u55 55),(R Z3093 u59 59),Z4009⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4165,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1302 18),(R u48 Z2224 48),Z3545⟩,⟨Z504,(R u29 Z1510 29),(R (R Z2619 u55 55) u59 59),Z3764⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u98 Z1826 98),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3916⟩,⟨(R u53 (R u29 Z1043 29) 53),(R u48 Z2028 48),(R Z3200 u61 61),Z4030⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),(R (R Z2275 u76 76) u112 112),Z3595⟩,⟨Z554,(R Z1630 u31 31),Z2665,Z3810⟩,⟨(R u82 Z906 82),(R u53 (R u45 Z1872 45) 53),Z2948,(R Z3938 u76 76)⟩,⟨(R u82 Z1119 82),(R u45 Z2070 45),(R u63 (R u48 Z3270 48) 63),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4110,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1189,(R u34 Z2137 34),Z3385⟩,⟨(R Z347 u79 79),Z1411,(R u48 Z2446 48),Z3682⟩,⟨Z719,Z1746,Z2753,Z3864⟩,⟨Z951,(R u98 Z1944 98),Z2995,Z3984⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1254 29),(R (R Z2195 u47 47) u59 59),Z3489⟩,⟨(R u65 Z434 65),(R (R u29 (R Z1468 u13 13) 29) u31 31),(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨(R u15 Z785 15),Z1791,Z2859,Z3898⟩,⟨(R u82 Z998 82),(R Z2006 u111 111),Z3112,Z4013⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1316 82),Z2233,Z3564⟩,⟨(R u15 Z513 15),Z1538,Z2636,Z3789⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),Z2920,(R Z3921 u76 76)⟩,⟨Z1076,Z2040,(R u125 Z3210 125),Z4035⟩⟩,⟨⟨Z310,Z1370,(R (R (R u45 (R Z2300 u13 13) 45) u47 47) u61 61),Z3613⟩,⟨(R (R Z561 u76 76) u79 79),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2678,Z3823⟩,⟨(R u82 Z912 82),Z1905,Z2958,Z3943⟩,⟨Z1129,(R u45 Z2083 45),(R u63 (R u48 Z3274 48) 63),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4116,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1197,(R u98 Z2152 98),Z3424⟩,⟨Z379,Z1418,(R u48 (R Z2456 u47 47) 48),Z3688⟩,⟨Z723,Z1765,(R u53 Z2761 53),Z3874⟩,⟨Z962,Z1958,Z3016,Z3993⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4152,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1277,Z2205,Z3496⟩,⟨(R u65 Z447 65),(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3741⟩,⟨(R u48 Z790 48),(R Z1796 u97 97),Z2878,Z3903⟩,⟨(R u82 Z1011 82),Z2011,(R (R Z3119 u123 123) u128 128),Z4017⟩⟩,⟨⟨Z244,(R u82 Z1328 82),(R u48 Z2241 48),Z3577⟩,⟨Z522,Z1542,(R (R Z2645 u119 119) u123 123),Z3799⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61),(R Z3926 u76 76)⟩,⟨(R u18 Z1087 18),Z2047,Z3221,Z4042⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1390 u95 95) u123 123),(R u48 (R u45 Z2331 45) 48),Z3618⟩,⟨Z581,(R u34 (R u1 Z1663 1) 34),Z2682,Z3831⟩,⟨Z922,(R u34 Z1916 34),Z2968,Z3949⟩,⟨(R (R Z1151 u31 31) u55 55),Z2106,Z3321,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4121,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1208,(R u98 Z2160 98),Z3458⟩,⟨(R Z404 u88 88),Z1427,(R u48 (R Z2460 u47 47) 48),Z3716⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1770,Z2779,Z3881⟩,⟨Z967,Z1971,Z3086,Z4002⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4157,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1290 18),(R Z2220 u123 123),Z3536⟩,⟨Z455,(R u29 Z1503 29),Z2597,Z3760⟩,⟨(R u48 Z796 48),(R u34 Z1802 34),(R Z2884 u55 55),Z3911⟩,⟨(R u29 Z1025 29),(R u48 Z2020 48),(R u125 (R (R (R Z3175 u93 93) u109 109) u117 117) 125),Z4023⟩⟩,⟨⟨Z287,Z1343,Z2257,Z3589⟩,⟨(R u15 Z529 15),Z1606,Z2653,Z3805⟩,⟨(R u18 (R Z900 u2 2) 18),(R u53 (R u45 Z1860 45) 53),(R u125 Z2944 125),(R Z3933 u76 76)⟩,⟨(R u18 Z1095 18),(R Z2059 u112 112),(R u63 Z3266 63),Z4047⟩⟩,⟨⟨Z323,Z1394,(R u48 Z2341 48),Z3633⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u34 (R Z1729 u2 2) 34),Z2697,Z3842⟩,⟨Z935,(R u34 Z1923 34),Z2977,Z3955⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2117,Z3328,Z4095⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
