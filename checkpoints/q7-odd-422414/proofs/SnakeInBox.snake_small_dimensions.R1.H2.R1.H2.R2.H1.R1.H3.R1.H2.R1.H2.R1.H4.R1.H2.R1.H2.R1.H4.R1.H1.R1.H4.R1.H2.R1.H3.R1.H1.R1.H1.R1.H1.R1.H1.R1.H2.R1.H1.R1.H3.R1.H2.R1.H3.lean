import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2387277 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123159127523406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 14363025554) (lf 3211535)) (node (lf 113811198697607) (lf 1499191) (lf 136904298930377) (lf 3424599)) (node (lf 48932092846103) (lf 11953940565911115726914) (lf 893029) (lf 9663922192)) (node (lf 6509830173) (lf 14832738445) (lf 1657386792527921200) (lf 16643981342))) (node (node (node (lf 9597689991) (lf 15435874394) (lf 9597689991) (lf 9597689991)) (lf 97318524510351) (lf 1761367) (lf 3227941)) (node (lf 1812111379) (lf 3825655849) (lf 6510321755) (lf 3490145)) (node (lf 1269787) (lf 127007486189767) (lf 128108608413863) (lf 10200834072)) (node (lf 1400995) (lf 114363102445710) (lf 1666395090623021106) (lf 16107044899))) (node (node (node (lf 1812062219) (lf 16644874360) (lf 1812062219) (lf 1812062219)) (lf 97318524493969) (lf 118211594469526) (lf 3506487)) (node (lf 117108257235091) (lf 136901614182553) (lf 6510338135) (lf 3375473)) (node (lf 1286173) (lf 14564270279) (lf 136905372803303) (lf 10469228572)) (node (lf 56628540137479) (lf 101553901283135817486237712) (lf 1693419988130267192) (lf 1425522))) (node (node (lf 112710479126669) (lf 1482805) (lf 66526963769369) (lf 3195205)) (node (lf 30238650327047) (lf 499765) (lf 12986944728738332016672) (lf 3187075)) (node (lf 10551960965571011592206) (lf 13893197963) (lf 1663147) (lf 136349911810076)) (node (lf 11879653543) (lf 132506252353681) (lf 208914457788476) (lf 14362001466)))) (node (node (node (node (lf 1204363) (lf 131955220676686) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 6241853525) (lf 3490073)) (node (lf 82209907429036952849072136) (lf 1396146674501828646) (lf 9150562459341049888920) (lf 3342681)) (node (lf 119307280507029) (lf 1745101) (lf 1941733) (lf 9664151568)) (node (lf 6509830161) (lf 44535523139599) (lf 132506789224625) (lf 12215148598))) (node (node (node (lf 13355835527) (lf 15033213024) (lf 13355835527) (lf 13355835527)) (lf 96768768688270) (lf 12617996333166656897094) (lf 3309863)) (node (lf 5570224147) (lf 3825639449) (lf 6241869853) (lf 3228003)) (node (lf 32437539397643) (lf 118211393151111) (lf 1044962122311188646) (lf 10201022488)) (node (lf 10773348927599370633250) (lf 62127843434573) (lf 7852679253) (lf 16643981347))) (node (node (node (lf 5033385995) (lf 16107061360) (lf 5033385995) (lf 5033385995)) (lf 132503030800529) (lf 48934106603545) (lf 3391803)) (node (lf 117108525703317) (lf 33539064487963) (lf 6376087631) (lf 3359091)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 136904835915945) (lf 100066027552796)) (node (lf 127005338443943) (lf 123709085573321) (lf 136905574121688) (lf 113261912113206))) (node (node (lf 17043571204107) (lf 7852171315) (lf 123709622509781) (lf 3162439)) (node (lf 84023517438318590189256710) (lf 4094107697) (lf 123709622460577) (lf 3416479)) (node (lf 2214846493) (lf 6241755211) (lf 7584194605) (lf 12214255646)) (node (lf 15637815465) (lf 1728595) (lf 3195139) (lf 1876026)))) (node (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 14832804051) (lf 3359007)) (node (lf 114909770817677) (lf 101717107859607) (lf 50033349713947) (lf 3473755)) (node (lf 101715631349897) (lf 47834058006599) (lf 57731273482279) (lf 123154966773776)) (node (lf 123705863905425) (lf 12322848423588720623630) (lf 132506990543024) (lf 14362632278))) (node (node (node (lf 84122371432583) (lf 15033319520) (lf 84122371432583) (lf 84122371432583)) (lf 3288702993) (lf 119311441748167) (lf 3178801)) (node (lf 10403094675) (lf 8120639513) (lf 6241755165) (lf 3359079)) (node (lf 32437673615371) (lf 1035945575462789254) (lf 66528037642343) (lf 10201284632)) (node (lf 1417385) (lf 53331750412305) (lf 112434528969722038816768052) (lf 13825851470))) (node (node (lf 11476787339) (lf 63225878454323) (lf 66526426882121) (lf 3350935)) (node (lf 17044108140551) (lf 1414163272302936090) (lf 6375989279) (lf 3309941)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 9150634525732254580904) (lf 117658213859356)) (node (lf 6715398561535624495238) (lf 123709085573265) (lf 136904768684216) (lf 12214640694))) (node (node (lf 43432789794823) (lf 7852236853) (lf 136904298930391) (lf 3195211)) (node (lf 118207768879239) (lf 175925887434800) (lf 123709555343520) (lf 3383707)) (node (lf 53328528793625) (lf 7315628109) (lf 132507057627309) (lf 14362001438)) (node (lf 8560118009301034123400) (lf 50033618214931) (lf 3326211) (lf 16643981370)))) (node (node (node (node (lf 2617368583) (lf 136353804124246) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 16443449557) (lf 3490079)) (node (lf 7674638256168252850316) (lf 101167352037526) (lf 12765570287405265141786) (lf 3318163)) (node (lf 7969822190145161576596) (lf 98530627489893313900199942) (lf 1612345848116068390) (lf 9664610320)) (node (lf 352291) (lf 114912858300559) (lf 63228563054643) (lf 15033720928))) (node (node (node (lf 756688309946753158) (lf 16108003440) (lf 756688309946753158) (lf 756688309946753158)) (lf 7583703057) (lf 118761685926086) (lf 3309875)) (node (lf 12013756563) (lf 101717107875993) (lf 123160135106764) (lf 3211625)) (node (lf 50031738707979) (lf 7047028807) (lf 66527500754985) (lf 126454038577176)) (node (lf 1876141) (lf 62128917192777) (lf 66528306077753) (lf 1425509))) (node (node (lf 13624500363) (lf 92484965266054652776169490) (lf 53332287332377) (lf 3506497)) (node (lf 47832447000599) (lf 4094124077) (lf 53332287299617) (lf 3424633)) (node (lf 17044242358287) (lf 12175202411205714526218) (lf 15906463915) (lf 15369207836)) (node (lf 3825606697) (lf 132505178579089) (lf 7315628093) (lf 12214747190))) (node (node (lf 96216999387271) (lf 12416622741) (lf 136903762043033) (lf 3244369)) (node (lf 819738705199775878) (lf 581699) (lf 126459139874978) (lf 3506559)) (node (lf 18143888220177) (lf 14832771277) (lf 62129722695729) (lf 1875998)) (node (lf 11745468587) (lf 102158438002440724053245970) (lf 3514795) (lf 933955))))) (node (node (node (node (node (lf 1138823) (lf 13825253454) (lf 1138823) (lf 1138823)) (lf 3020251149) (lf 1744981) (lf 3244303)) (node (lf 783705509597364358) (lf 31339772796951) (lf 123709622395033) (lf 3490135)) (node (lf 84628054252200188107210772) (lf 1679561) (lf 958565) (lf 10939924496)) (node (lf 2214797329) (lf 8707854109071898132620) (lf 1657386792527724592) (lf 1425443))) (node (node (node (lf 13355786375) (lf 16107044954) (lf 13355786375) (lf 13355786375)) (lf 96218744414351) (lf 48934106587159) (lf 3309861)) (node (lf 3422724115) (lf 3825655833) (lf 53332555816989) (lf 3514795)) (node (lf 32437673631771) (lf 127008023060679) (lf 127008828350631) (lf 10939990040)) (node (lf 1466531) (lf 113813011087502) (lf 2007157) (lf 16107462768))) (node (node (node (lf 2885804043) (lf 131956831289446) (lf 2885804043) (lf 2885804043)) (lf 132503030849705) (lf 1777753) (lf 3522871)) (node (lf 99516339626131) (lf 833265998702641304) (lf 6510338127) (lf 3441009)) (node (lf 85837127663781805736280084) (lf 15638012103) (lf 132506789404873) (lf 10469269532)) (node (lf 10846928731713944436742) (lf 123709085573325) (lf 1693419988130136120) (lf 16644423800))) (node (node (lf 918828891648401546) (lf 3825639475) (lf 66526426767385) (lf 3227973)) (node (lf 47830836371463) (lf 499757) (lf 123709890961617) (lf 3219847)) (node (lf 1318945) (lf 113263389532298) (lf 129757540335786) (lf 286750)) (node (lf 12416524455) (lf 8855446076609906966728) (lf 3129438) (lf 737338)))) (node (node (node (node (lf 1335435) (lf 13825359950) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 7852466261) (lf 3522841)) (node (lf 88520417992841) (lf 1396146674501828630) (lf 51133398278219) (lf 3359067)) (node (lf 101715631349911) (lf 1876173) (lf 2007269) (lf 113259361976336)) (node (lf 88521223381137) (lf 44535523106831) (lf 132506990739664) (lf 475171))) (node (node (node (lf 11208417415) (lf 15369764960) (lf 11208417415) (lf 11208417415)) (lf 96768768655502) (lf 12617996333166656897046) (lf 3244331)) (node (lf 3422773267) (lf 8120639541) (lf 6510321749) (lf 3260771)) (node (lf 50031738724379) (lf 127008023044231) (lf 127558852591782) (lf 10201096216)) (node (lf 1384611) (lf 53331750412361) (lf 7852679221) (lf 16644333688))) (node (node (node (lf 10403029131) (lf 136355548954736) (lf 10403029131) (lf 10403029131)) (lf 1080961228892078224) (lf 53332287348809) (lf 3440955)) (node (lf 954862087519248530) (lf 11584825526706189451290) (lf 6376087583) (lf 3391859)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 136905372803273) (lf 10469457948)) (node (lf 127005875314855) (lf 132505178595529) (lf 136905574121656) (lf 117659958689846))) (node (node (lf 17043571204103) (lf 4094107701) (lf 136903762043093) (lf 3211591)) (node (lf 100615582834835) (lf 4094107681) (lf 123709823844560) (lf 3441021)) (node (lf 53328528793629) (lf 7315497035) (lf 13429734148748914294828) (lf 475166)) (node (lf 12416524425) (lf 63227757764691) (lf 3227907) (lf 15435874362)))) (node (node (node (node (lf 1006706695) (lf 14362124374) (lf 1006706695) (lf 1006706695)) (lf 15906218155) (lf 16443416787) (lf 3408159)) (node (lf 6493974569610265067656) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3490139)) (node (lf 119309428007049) (lf 56630151028807) (lf 57731273252903) (lf 15369109520)) (node (lf 88521156264080) (lf 12322848423588720590862) (lf 132506722107568) (lf 737315))) (node (node (node (lf 110511187370119) (lf 136354475212896) (lf 110511187370119) (lf 110511187370119)) (lf 7583703085) (lf 119311441748119) (lf 3211569)) (node (lf 10403111059) (lf 94300641405253634983526424) (lf 105180088500219139439820828) (lf 3424615)) (node (lf 50029859659787) (lf 1646665) (lf 62129454243913) (lf 123155503644696)) (node (lf 1482921) (lf 62127843434513) (lf 136905641074869) (lf 14362722390))) (node (node (lf 13624270987) (lf 32439284424723) (lf 48934106505241) (lf 3375425)) (node (lf 30238650343447) (lf 1414162721943142426) (lf 1843297) (lf 3342709)) (node (lf 8117414157133615890572) (lf 1663051) (lf 9150666052578913616040) (lf 10469720092)) (node (lf 8486285992611741450374) (lf 132505178595473) (lf 1121530463204868280) (lf 15369420854))) (node (node (lf 9961593089371192508422) (lf 12416622771) (lf 123709622509721) (lf 3342667)) (node (lf 118209782161559) (lf 175925887434784) (lf 1013430876934635680) (lf 3408255)) (node (lf 2214846481) (lf 14027432139) (lf 1080994217999302828) (lf 737310)) (node (lf 1400875) (lf 63227757748243) (lf 3350935) (lf 737347)))) (node (node (node (node (lf 4764852231) (lf 15033172058) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 16443482325) (lf 3522847)) (node (lf 7674638256168252850312) (lf 100617260679318) (lf 1810525) (lf 3375457)) (node (lf 7969822186296669536392) (lf 98531217785703672605851654) (lf 1612345298024710182) (lf 136349106503696)) (node (lf 417827) (lf 114912858267791) (lf 1666395641519816786) (lf 1876003))) (node (node (node (lf 900812294115631238) (lf 933989) (lf 900812294115631238) (lf 900812294115631238)) (lf 11216124826914660876304) (lf 972895731106496662) (lf 3359031)) (node (lf 14161240211) (lf 136901614297257) (lf 121510263619740) (lf 3244397)) (node (lf 10470252690) (lf 5973352521) (lf 66528037642313) (lf 131951596797976)) (node (lf 1876149) (lf 53331750363153) (lf 66528305946681) (lf 1876142))) (node (node (lf 7453250302387237781643) (lf 92487031301390908245950482) (lf 66526426865689) (lf 3522881)) (node (lf 30238650327059) (lf 4094124061) (lf 12986944728738600517712) (lf 3449251)) (node (lf 10551960966121102983190) (lf 12175256454401242972170) (lf 1859787) (lf 126454307012636)) (node (lf 3288670217) (lf 132506252353737) (lf 208914994790492) (lf 136351656640566))) (node (node (lf 113809185431687) (lf 16443187381) (lf 136904298930389) (lf 3162451)) (node (lf 963853893275631750) (lf 614467) (lf 1876069) (lf 3539327)) (node (lf 2214830105) (lf 15906513101) (lf 62129722499121) (lf 15435874334)) (node (lf 11745452171) (lf 118211795902611) (lf 3547567) (lf 16643981379))))) (node (node (node (node (node (lf 1204359) (lf 15369617486) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 5973385299) (lf 3375377)) (node (lf 927820697673220230) (lf 31339772698647) (lf 136904298930329) (lf 3539287)) (node (lf 84628054252200188107210760) (lf 1745097) (lf 1876195) (lf 11678122000)) (node (lf 53328528744465) (lf 1695823) (lf 1657386792259289136) (lf 1425571))) (node (node (node (lf 10134610055) (lf 933978) (lf 10134610055) (lf 10134610055)) (lf 792729753094504590) (lf 48934106488855) (lf 3326245)) (node (lf 1812127763) (lf 8120639543) (lf 6241869909) (lf 3539297)) (node (lf 50029859676187) (lf 118210990497927) (lf 127558852821190) (lf 11678187544)) (node (lf 1859747) (lf 1712209) (lf 8121131123) (lf 933923))) (node (node (node (lf 5033287691) (lf 15435972710) (lf 5033287691) (lf 5033287691)) (lf 132503030849681) (lf 53332287348821) (lf 3211577)) (node (lf 117108525670547) (lf 1116994424628740264) (lf 6510338079) (lf 3457393)) (node (lf 85837127663781805736280076) (lf 13490512009) (lf 132506789404841) (lf 10940022812)) (node (lf 10847144904496058220550) (lf 132505178595533) (lf 1693419987324829752) (lf 12214288438))) (node (node (lf 918828892453707914) (lf 4094074931) (lf 103971162662587912732344344) (lf 3293509)) (node (lf 47832447049751) (lf 499741) (lf 123709890961569) (lf 3375485)) (node (lf 18144022470681) (lf 1679437) (lf 1941613) (lf 1335326)) (node (lf 15637749927) (lf 8265082710607389065360) (lf 3162371) (lf 15033172026)))) (node (node (node (node (lf 1335443) (lf 136353267253326) (lf 1335443) (lf 1335443)) (lf 7315234829) (lf 7852499029) (lf 3391773)) (node (lf 114908697059465) (lf 1396146674501730326) (lf 51133398278171) (lf 3391835)) (node (lf 119307280507017) (lf 125358554317000) (lf 1892455) (lf 117657408552976)) (node (lf 123705863938201) (lf 43435743043599) (lf 132506990739632) (lf 1335354))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 96218677297294) (lf 12617996333166656798742) (lf 3309867)) (node (lf 5570256915) (lf 3825541145) (lf 6510321741) (lf 3309923)) (node (lf 32437673615379) (lf 963883583378350214) (lf 127008761233574) (lf 113259898847256)) (node (lf 1417379) (lf 62127843434569) (lf 8121131093) (lf 1425466))) (node (node (node (lf 13624254603) (lf 16643981426) (lf 13624254603) (lf 13624254603)) (lf 1466419) (lf 66526963769431) (lf 3506491)) (node (lf 1237015) (lf 1414163272303001642) (lf 6376054863) (lf 3424627)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 136905372803241) (lf 10469531676)) (node (lf 100617059360903) (lf 114912858284177) (lf 136905573990584) (lf 12214550582))) (node (node (lf 43432789811215) (lf 7852204085) (lf 119311441764505) (lf 3342663)) (node (lf 118207768879251) (lf 4094042145) (lf 123709823844512) (lf 3539325)) (node (lf 18144022437905) (lf 6241787981) (lf 16175177933) (lf 548894)) (node (lf 15637881001) (lf 63228026200147) (lf 3260675) (lf 16107044922)))) (node (node (node (node (lf 1543577607) (lf 15369683030) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 14295916693) (lf 3440927)) (node (lf 7674566190327676371080) (lf 101167352135846) (lf 12765570287955625000986) (lf 3539291)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 1612345848116297798) (lf 126453501706256)) (node (lf 123156108083344) (lf 12322848423038629232654) (lf 1085497268139327664) (lf 1335386))) (node (node (node (lf 92919001391241) (lf 15436914790) (lf 92919001391241) (lf 92919001391241)) (lf 3288670225) (lf 119311441649815) (lf 3162419)) (node (lf 12013723795) (lf 101717107974297) (lf 123709890928797) (lf 3457383)) (node (lf 50031738740763) (lf 5436416071) (lf 62129454243881) (lf 10201374744)) (node (lf 1876137) (lf 62128917192781) (lf 134705476960436) (lf 1425498))) (node (node (lf 11476885643) (lf 63225878470707) (lf 66526426882073) (lf 3408193)) (node (lf 47830836387863) (lf 1548349) (lf 53332555800657) (lf 3252619)) (node (lf 18144022454295) (lf 50033081294923) (lf 1941731) (lf 123155772080156)) (node (lf 8486322021408760414342) (lf 132506252353741) (lf 7852630109) (lf 126456051843126))) (node (node (lf 96216999387275) (lf 16443154611) (lf 136903762043081) (lf 3457359)) (node (lf 118209782145171) (lf 175925887369248) (lf 1859683) (lf 3441023)) (node (lf 53328528793617) (lf 14832738507) (lf 1974385) (lf 15033171998)) (node (lf 1342096881098178570) (lf 63228026183699) (lf 3449251) (lf 1876035)))) (node (node (node (node (lf 2617434119) (lf 827482) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 14832803989) (lf 3178789)) (node (lf 7674638256168252833928) (lf 1515577) (lf 53332555817045) (lf 3408225)) (node (lf 7969822190145161576584) (lf 98531217821732469624815622) (lf 128108608643271) (lf 85772107743256)) (node (lf 811043) (lf 114363102478534) (lf 1666395641519816754) (lf 15435874339))) (node (node (node (lf 900812294652502150) (lf 1876082) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524526737) (lf 118761685926038) (lf 3408183)) (node (lf 14161436819) (lf 136901614297241) (lf 53332690034767) (lf 3309933)) (node (lf 10470252682) (lf 7047028745) (lf 66528037642281) (lf 10201481240)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 66527500640313) (lf 15436464230))) (node (node (lf 86321394720907) (lf 100617462112403) (lf 66526963769417) (lf 3547567)) (node (lf 47830836371475) (lf 499771) (lf 12986944728738600517664) (lf 3473785)) (node (lf 10551960966121102983182) (lf 13893214411) (lf 1859755) (lf 131951865233436)) (node (lf 7046832169) (lf 123709085524113) (lf 208914994790460) (lf 548922))) (node (node (lf 113811198713999) (lf 16443220149) (lf 123709622493337) (lf 3359063)) (node (lf 963870385950048390) (lf 680003) (lf 827491) (lf 83572547584016)) (node (lf 2214830097) (lf 14027432077) (lf 62129454063665) (lf 16107044894)) (node (lf 783720904639398026) (lf 14363033811) (lf 3383707) (lf 117661569302606))))) (node (node (node (node (node (lf 1335431) (lf 126457662455886) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 6241820755) (lf 3277079)) (node (lf 927837190347636870) (lf 30239992635415) (lf 136903761928345) (lf 3211609)) (node (lf 84122774184073) (lf 1876169) (lf 1908965) (lf 100065222246416)) (node (lf 6509830169) (lf 44535523139655) (lf 132507057660081) (lf 12214255651))) (node (node (node (lf 11208351879) (lf 16643981402) (lf 11208351879) (lf 11208351879)) (lf 96768768688294) (lf 47834326425623) (lf 3211559)) (node (lf 3422740499) (lf 66524279136281) (lf 6241869901) (lf 3162467)) (node (lf 32437539397651) (lf 127008023109831) (lf 127558852821158) (lf 100065759117336)) (node (lf 368681) (lf 53331750412365) (lf 66528306159669) (lf 1335410))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 132503030833297) (lf 66526426882133) (lf 3359035)) (node (lf 99516339658901) (lf 1116994424494424216) (lf 6376087639) (lf 3482023)) (node (lf 121506572181645) (lf 14564335817) (lf 136904835915977) (lf 11678220316)) (node (lf 100617059377319) (lf 114912858316945) (lf 136904835801273) (lf 12214362166))) (node (node (lf 1171471) (lf 3557187605) (lf 103972048106303450790821912) (lf 3342661)) (node (lf 47832446984199) (lf 12685050028) (lf 123709890896033) (lf 3391869)) (node (lf 18144022470673) (lf 5436448843) (lf 7584194637) (lf 1425438)) (node (lf 12416589993) (lf 8855378520966094717072) (lf 3187075) (lf 827450)))) (node (node (node (node (lf 89070240874630) (lf 14362034262) (lf 89070240874630) (lf 89070240874630)) (lf 11879686315) (lf 14564368595) (lf 3522845)) (node (lf 114908697043081) (lf 1396146124410372118) (lf 51133398212635) (lf 3440987)) (node (lf 119309428007061) (lf 1630279) (lf 57731273482311) (lf 9664413712)) (node (lf 123705863938193) (lf 12322848423588720623686) (lf 1085497268139327664) (lf 13825064995))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 12617996332616565440534) (lf 3326251)) (node (lf 5570453523) (lf 8120639529) (lf 6510321693) (lf 3342691)) (node (lf 50029859659795) (lf 1035941177416278150) (lf 1908841) (lf 117657945423896)) (node (lf 1482915) (lf 62128917192783) (lf 8121131061) (lf 1425475))) (node (node (lf 10403045515) (lf 32439284441139) (lf 53332287348761) (lf 3522875)) (node (lf 17044108140563) (lf 1414163272303001626) (lf 6376054815) (lf 3539315)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 8855486620552901755048) (lf 113260167282716)) (node (lf 127005875364007) (lf 132506252353743) (lf 1121530463204868280) (lf 123157516910646))) (node (node (lf 43432789794827) (lf 4094074901) (lf 123709622509769) (lf 3162443)) (node (lf 100615582834823) (lf 3825606689) (lf 123709823778976) (lf 3359103)) (node (lf 2214846489) (lf 7315529805) (lf 16175177901) (lf 13825064990)) (node (lf 15637749897) (lf 63228026216531) (lf 3293443) (lf 933946)))) (node (node (node (node (lf 1543626759) (lf 14362230870) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 14832836821) (lf 3473695)) (node (lf 7674638247921714299016) (lf 101167352135830) (lf 12765570287955624935450) (lf 3244381)) (node (lf 7969714099905612644488) (lf 47834057990151) (lf 1612345848116297766) (lf 131951059927056)) (node (lf 319523) (lf 114912858300615) (lf 64329148424243) (lf 15033172003))) (node (node (node (lf 110511187435657) (lf 16107044965) (lf 110511187435657) (lf 110511187435657)) (lf 7583703081) (lf 118211661586583) (lf 3277107)) (node (lf 14161207443) (lf 136901614297269) (lf 123709890863261) (lf 3178857)) (node (lf 50031738707987) (lf 5973286983) (lf 66527500755017) (lf 15369175064)) (node (lf 1482925) (lf 53331750395921) (lf 2039929) (lf 15033811040))) (node (node (lf 13624369291) (lf 63225878437907) (lf 66526963769429) (lf 3440961)) (node (lf 47830433718279) (lf 4094124085) (lf 53332555800609) (lf 3375481)) (node (lf 18144022421519) (lf 50033081278475) (lf 1941707) (lf 10469810204)) (node (lf 3288670247) (lf 123709085556881) (lf 7852499005) (lf 131953610063926))) (node (node (lf 113809185431691) (lf 12685090997) (lf 119311441666201) (lf 3490127)) (node (lf 118209782145159) (lf 175925618933792) (lf 13060754226330580041762) (lf 3473791)) (node (lf 6509830175) (lf 15906480331) (lf 62129722695761) (lf 827422)) (node (lf 96218878664843) (lf 102157552558725185994768402) (lf 3482023) (lf 16107044931)))) (node (node (node (node (lf 4764917767) (lf 1876058) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 16443416725) (lf 3195173)) (node (lf 1204243) (lf 3825655861) (lf 53332555817037) (lf 3440993)) (node (lf 7969822190145161560200) (lf 118211393167559) (lf 128108608643239) (lf 10200793112)) (node (lf 1368227) (lf 114363102478478) (lf 1666395641519685682) (lf 15436374118))) (node (node (node (lf 1138699) (lf 16643981413) (lf 1138699) (lf 1138699)) (lf 132503030849709) (lf 118761685827734) (lf 3424567)) (node (lf 86321931657363) (lf 136901614280857) (lf 6510338139) (lf 3285391)) (node (lf 10403070090) (lf 14027399367) (lf 108807456308923179341512744) (lf 136349643374616)) (node (lf 1368103) (lf 101553310987325458780586000) (lf 1693419988130267224) (lf 16107552880))) (node (node (lf 95118293082253) (lf 98968060313746) (lf 53332287234073) (lf 3178821)) (node (lf 47832446984211) (lf 4094124061) (lf 12986944728738600452128) (lf 3539321)) (node (lf 10551960966121102950414) (lf 113813212455051) (lf 15235375275) (lf 10469916700)) (node (lf 7046897705) (lf 132505178546321) (lf 208914994659388) (lf 13825065018))) (node (node (lf 113811198697611) (lf 16443154581) (lf 136903762026649) (lf 3408215)) (node (lf 1253401) (lf 811075) (lf 860261) (lf 85771570872336)) (node (lf 53328528777233) (lf 15906611405) (lf 1657386792527921232) (lf 933918)) (node (lf 1417261) (lf 14228807826) (lf 3162383) (lf 13825163342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe3a427c2390e09 0x209c40684bd075e 0xe3a25ec84b1066 0x1452428c3af0986) (w 0x145a429c2f905fe 0xc3228bc197033a 0x213c2c24855868e 0x1ac637886b090af)) (q (w 0x194c308c6f10c21 0x20ca42dc15b10b3 0x1ce242ec82d0a62 0x1bc4329485f88c2) (w 0x20bc230873a90c3 0x4d40ad48639096 0x1fc425f817710cb 0x20a433c8270f02))) (q (q (w 0xf1c1cf486980a2 0x17ec32d486b80fa 0x211c42f882c8cb7 0xbdc2fc865890bf) (w 0x1b6c36c486d8c32 0xbda32bc65710df 0x4d43f248718472 0x21d623b830c90e7)) (q (w 0x16fa34fc6db0d3d 0x4d43f548778a62 0x184434d48799042 0x17f437785e290f7) (w 0x21fe378869a90fb 0x1a6c440c6f10ddd 0x221627088838bc6 0x1c02323c6f10c8d)))) (q (q (q (w 0x188a443c77d077a 0xc040d486650d32 0x1ad62fb86b49113 0x178c440c8810dad) (w 0x154a446c8771117 0x941d0488f83ca 0x224e1b988549123 0x1bc436048958742)) (q (w 0xf3418648978dde 0x17ec30d4899878e 0x227637c85e29137 0x227e2f185fb0df5) (w 0xb6c3ae461b8c36 0xbcc16d87529143 0x229606682969147 0x572453c0f1087d))) (q (q (w 0x22541d148a9826a 0x215e2988856912b 0x22ae25f84c50ee5 0x22ac40d84cb0ee9) (w 0x5dc0b987109157 0x13842de8584915b 0x194c34d86c105ee 0x18743708634915f)) (q (w 0xa2231ac1a904b6 0x14842a848b1854a 0xd7c1ce48b38686 0x22d616e82f086bf) (w 0x22de2c9837b0b19 0x22e619f8347087d 0xcfc19783c50619 0x22f632386529177))))) (q (q (q (q (w 0x224a45fc5410b19 0x1b5433148c1881e 0x12cc18086971187 0x1a5e0e785268967) (w 0x1742462c4790ba1 0x1ba434e48c7890a 0xf3c27848c98dce 0x17f62fe86e49197)) (q (w 0x1964350c6a30d41 0x19d2466c4df0cb3 0xf6c27848cf8d8e 0x19de351867691a3) (w 0x137a31fc5f50c7d 0x1ba432a48d390f6 0x235e17a88d58dce 0x1a2a46cc4c70ee5))) (q (q (w 0x236e34d868b8de2 0x192246ec5f90c99 0x237e30986498dd2 0x3a46ec8dd0d25) (w 0x1a2c37247958f2a 0x1e663cc800e91c3 0xe723c6c78d001d 0x1bd42f148e3864e)) (q (w 0x227e44f86428deb 0x4ea43ac46d10e9 0xc3209dc13d0012 0x1bc431d413d8786) (w 0x239632b85c28c77 0xa34473c63b0ca5 0x23ae36d868091d3 0x1bc433e48ed8c2a)))) (q (q (q (w 0x18fe31f861491df 0xa6a3c4c789001d 0x1ba437348f1839e 0x17e62fc861891e7) (w 0x19f230cc4790b99 0xa94419467d90c2 0x1b8c30f48f58f9e 0x6f2322c1a90c8a)) (q (w 0xc023c8c8150f22 0x17cc31248f78cbe 0x196417a45f38352 0x67c0d1829a8c4b) (w 0x23ee324863c91f3 0x19fc47ec6e90d19 0x23fe18f83a08cff 0x185e1c988cf0c2d))) (q (q (w 0x24063b387b102be 0xe841ce80530105 0xe741ba830c9207 0x1d9a482c3c309de) (w 0x1dc2483c7b109a2 0x132c40748d991b2 0x8b246cc8d9099e 0x21843774909839e)) (q (w 0xb94430c5e305ea 0x1d7c16d87ee9217 0x243e1728746921b 0x24463c084cb104d) (w 0x57a489c5310a31 0x1914159491590da 0x1e1400742b3907e 0x23e647c800e8c8b)))))) (q (q (q (q (q (w 0x11b448bc3fb0879 0x74e0cf81d29233 0x1fac3bd81230eb5 0x1be635186f89237) (w 0x172a48ec61b02bd 0x164a48fc5070a16 0x1b12490c347069a 0x12a440d45f78bee)) (q (w 0xdec2b946c58eaa 0x1b6c36649238a12 0x1b22325c64b0d9b 0x249e32989258de2) (w 0x177c494c8d505e5 0x1b2c374863c9257 0x17f62fe86c88c7b 0x1baa364c1ed06a1))) (q (q (w 0x17d636c85df0bea 0x1b6617988bd059d 0x1874496c6e10bc9 0x1e02497c1a90002) (w 0x1ba436549318b4a 0x24ce11785908d97 0x2149c24d0525 0xcc22f2c5e70bca)) (q (w 0xb41d045e7867e 0x24de2d2859e926b 0x179e1d185e7073d 0x24e60cf81a10459) (w 0x24ee15182a50e7d 0x193a49ec3cb0619 0x16942ef45fb8bf6 0x69428284f88c9f)))) (q (q (q (w 0x24fe32386e489f3 0xd4247dc8fb0511 0x78411449418a5e 0x3c49c878483c3) (w 0x24e612a82ce8f0b 0x162a4a1c5fb0599 0x1b8433d49458aca 0x19be370866e8cf7)) (q (w 0x1efa4a3c3cf09d5 0x93414b4949909e 0xc7c234830c9297 0xcba4a6c441087a) (w 0x253e220843d0682 0x2546237831f087d 0xe8a359c6db0d65 0x105c18646db864e))) (q (q (w 0xde445c843d12a7 0x255e18f839c92ab 0x10fa4acc1b70495 0x7a42a848c19182) (w 0xc322a8c58b0b22 0x11024adc46908de 0x1204186495d8652 0x24ce2b2893292bf)) (q (w 0x16d24b0c4110619 0x258e2e485d104f6 0x153a4b2c52f0ba1 0x259e2e485cd03da) (w 0x74a09ec3c90279 0x25a614d829703c6 0x197a391c723001d 0x197e1808001125a))))) (q (q (q (q (w 0x93e1278253125d 0x94e21e841109d9 0x1ec20d5c1ab001d 0xf6c186492d8992) (w 0x1724285896292d7 0x13c41bc84ec92db 0x13bc1a384ec92df 0x189631284dc92e3)) (q (w 0x229a4b9c3bd09c1 0x3540ad48a790ea 0x148c27c4975899e 0x25de12e82968a47) (w 0x5724bcc6e90c25 0xb740b982cf11be 0x178c44085c292f7 0x13724bec5a51103))) (q (q (w 0x23f4379497f9106 0x12842f184931303 0xd5c32f4983897e 0x11c421e498586aa) (w 0x262617282f2930f 0xf9a472c8e505e5 0xc1427584ed031e 0xd1401e498b8612)) (q (w 0x164a011c1eb0046 0x25e4346498d8a82 0x4d424b88650d1b 0xc04461867892f3) (w 0x11f418643bf877e 0x14bc2c948c38906 0xbdc2e2898f845e 0x11ec4af49918562)))) (q (q (q (w 0x25ae1ea896a92bf 0x224c186837b0ac5 0x48c0ad4893868e 0x1bf40b3871c9327) (w 0x265e1938440932b 0x8b24ccc4a1092d 0x236c26e41e183c2 0x1944339499b892a)) (q (w 0x267600083590be2 0x178a44fc89f0515 0x19d436386f78dee 0x186c0ad4675872a) (w 0x267e31f828a8d8f 0x1a06340869f09b9 0x1a7e21588ed02bd 0x1d9a4d0c3af0afd))) (q (q (w 0xeac27049a382e2 0x178c37c8682934b 0x269e37985e28df3 0x25fa4d4c4af12fd) (w 0x1ba437949ab8942 0x176c373c5e30dce 0x199e33383008de7 0x136a4d6c8d50bc1)) (q (w 0x1a0a43fc6ef10fe 0x64427846838d46 0x26c62fd86fa935f 0x190a4d9c5e305a6) (w 0xb421e46438cba 0xe941ce49b58872 0xe7c014839c936f 0x26ee15e85cc9373))))))) (q (q (q (q (q (q (w 0xb3a4dec29d0b81 0xb41d149bf85be 0x270e0bb87669383 0x27164da832f0871) (w 0x26e61ce89b90661 0x259a4e3c2bb0ba1 0x11c427549c988e2 0x273622184ea9397)) (q (w 0xa5414b802b03a5 0x2746072815a939f 0x274e1bf837b09d5 0x1c9244bc8970bc5) (w 0x14c428a49d58322 0x276605b829693af 0x152429381e30ba1 0x27760e5852693b7))) (q (q (w 0xcb2331c6630601 0xcb62928527005e 0x223c29649df8a5e 0x15042e4488f8a4a) (w 0x278e1a989b893c3 0x1bc434d817709bd 0x1bbe25085e30dde 0x13c2378c35d1371)) (q (w 0x7942a749e582c6 0x1c124f4c5d113cf 0x35439249eb831e 0x27b62218485085a) (w 0x13ca4f7c135092d 0x27ae1d283b313d6 0xbca332c6650601 0x27124f8c2b102f6)))) (q (q (q (w 0x21fc2f149f388e2 0x1a4e351869290ff 0x1efa4d8c9b10bc5 0xb3a4fac7bd111a) (w 0x220c26f49b19362 0x178c4c084949107 0x13bc20b84f09303 0x214618a885093ef)) (q (w 0x177a4fcc3270871 0x15042c549fb927e 0x27fe036815c93fb 0x185e036861702b9) (w 0x215a500c06d0e09 0x97a42bc3a507a2 0x67c0e8425f8346 0x16d628585b483a3))) (q (q (w 0x7520fec1a103f9 0x141c45941d5833e 0x153e283854e9167 0x15ca2a9c5070aa5) (w 0x6640fa45738a12 0x14fe27f853e83eb 0xd6a18ec2f90639 0xbec1ac435b85f6)) (q (w 0x16c628185b086b3 0x96212dc19b04b5 0x65c0e142598336 0x15ae280856a8387) (w 0xfe21fbc2fd07ed 0x65c0e243f985fa 0xc6e17c831a838b 0x13da18cc2f90631))))) (q (q (q (q (w 0x3b448c44f7833a 0x219626588649233 0x18d24ccc4bf1331 0x1ea415946358336) (w 0x262e25a898a8567 0x26124cec2fb1339 0x12fc4d5498585f6 0x266e25f899a9407)) (q (w 0x241230bc4d10c2d 0x133c4f649058606 0x2406483890093db 0x22f7c5ef0001) (w 0x17a400045f18be2 0x17ae2f580008bd3 0x6a2000c5ed0001 0x187c0d445ed8c3a))) (q (q (w 0x187e31081a88c3b 0xc020d4c6230351 0x1bec2f143018cc2 0x1836374860c8bc7) (w 0x182a304c6a30c11 0x1974307460b8cba 0x188637086a68c1f 0x17fa311c6e10cd1)) (q (w 0x1b8c33845ff8dc2 0x17a637185e88cbb 0xc0230ec6e30c39 0x1b5435443018dc6) (w 0x17ae36a85ea8cc3 0x198a30fc6d50c3d 0x1afc35546638daa 0x635f80008cd3)))) (q (q (q (w 0x19922f7c6990bdd 0x194431746658d32 0x17c632885f08c5f 0x3a0cfc19f001d) (w 0x69400741af835e 0x6860d0800e834b 0x3a0d1c1a3001d 0x1d9400741ad835a)) (q (w 0x19c63cf800e8ca3 0x3a34cc7a7001d 0x1d1400746a38f46 0x1aa63d5800e8d4f) (w 0x6f2007c703001d 0x2c0de4007800e 0x3600681bc8017 0x6f627e82ff09ed))) (q (q (w 0x274227bc1e51165 0x132c4bc46ab899e 0x1b5618589048d7f 0x1b8622884470cc9) (w 0x126421781590729 0x1bdc47e88eb119e 0x26fa371c9a70dea 0x132c3b346e98256)) (q (w 0x177417485c08df7 0x17dc47986d70b02 0x1c0e37b89a710fa 0x1c943b3813512e9) (w 0xbd23a2c163031a 0xbca3b2c2dd1292 0x4ac3a3479f85b6 0x1e8e24d84b7092a)))))) (q (q (q (q (q (w 0x269a3d3c2b11311 0xdfc2c847ab91fa 0x241619d88889167 0xf541e1892d13e9) (w 0x24b615882f6920f 0x14de29b85391111 0x14e600280b712d1 0xbd24bcc87d0ca5)) (q (w 0xb8c2f949898cb6 0x213c48782f4937f 0x1784470849693a3 0x281616f84a90256) (w 0x281e18b83110cbd 0xbd2504c22f05e9 0x13d44ef49ad935a 0xf5c0c784ee93bf))) (q (q (w 0x25e417b4a0b896e 0x283e32982f4941b 0x1712508c1d90c69 0x8bc29782f70cae) (w 0x1912509c5910b16 0x2856005800d000e 0x164434a822f1311 0x4d43b349898aca)) (q (w 0x159411789ac942f 0x26b62a0858b0b26 0x261250cc6fb0f69 0x238424a4a1b87ea) (w 0x25e64bc82f2943b 0x8bc2f085650b21 0x288637385de943f 0xb7c0958a1d0bbd)))) (q (q (q (w 0x288e15385c0943b 0x1252512c8cf0729 0x289e2ef86e90b2e 0x269c372864911fa) (w 0x28a609582df10fa 0x1d1c3e08a2b8f5a 0x28be2cb85de945b 0x1ed425a849b1459)) (q (w 0x1ed437d87bb061a 0x10ac33e82f68df7 0x1d9c22a82b101aa 0x63c0c6884f0e4a) (w 0x1144214467d82c6 0x374071838d130a 0x1a0c2fc86c702ba 0x269c47e8499113a))) (q (q (w 0xb9446b85de945b 0x1c9246bc5a50952 0x1bb40c8865b0f4e 0xb9446b85df109e) (w 0x1e9e0b185a50952 0x10aa518c0cd087d 0x9344524a3381b2 0x28d6158897c914b)) (q (w 0x35444e86830855 0x17d42e14a378ece 0x17d62d284a905ca 0x28e618b83111309) (w 0x115406a816d0d3d 0x166c4ef85be9477 0x28f606e898493bf 0x1d9c3a381251459))))) (q (q (q (q (w 0x58c3c187b9031a 0x15ac33286bc945b 0x14fa520c20b147f 0x28ea35cc61d0d72) (w 0x5b44ba4a3b80da 0x29163d387469487 0x63c3828a3b0ecd 0x115415885f50e8e)) (q (w 0x17d61f78a2d0e4a 0x1d1c0c78a011201 0x58c3b386c7024a 0x10f418780cd0f62) (w 0x1ec42fa87b30872 0xfbc33e8a448beb 0x225c42b467d8f7e 0x19f43d989f90f7a))) (q (q (w 0x13b42fa89470f7e 0x29122fac4eb074a 0x158a33ec7bf1316 0x7cc1a984f50aca) (w 0xb4424c859b0bba 0x192447e86cb11e6 0xf8438289ff0c26 0x169409a82dd0cfa)) (q (w 0x1d9c3d881630f5a 0x17d41f484eb09da 0xc3420186fb0f86 0x267233ec7c10f76) (w 0x1a403580cf06d6 0x57443284990bba 0x1c94308868b11e6 0xbd40c686530caa)))) (q (q (q (w 0x1e9c09a82dd0e8e 0x58c3c187ad0b4a 0x1c141c284ed0ece 0x1efc27583d1109e) (w 0x17d41f4867d128e 0x1f0c3dd830d0806 0x17d63da86fb0f82 0x222233ec4a91439)) (q (w 0x1f0242bc5690ace 0x1c9422187c3146a 0x1eec18685f508fa 0xac416e88e48beb) (w 0x17d650c85f4912f 0x24062f8866d0635 0x28aa500c3e90879 0x262c3a38a1d8952))) (q (q (w 0x1eec186847b0f82 0x1d143a34a2b8bea 0x177c4f984a90f66 0x17342a085a30826) (w 0xb74179829d0ba2 0x178c32986e51136 0x11ec276816310fa 0x17d437d87bb061a)) (q (w 0x17323a2c7ad1456 0x28ae2ef829d0b46 0x213c516c2dd10c1 0x4ac5134a4582c6) (w 0x29143df4a278952 0x1d144a383d10f5a 0x11ec37d84eb09da 0x1ed42fa87bb061a)))))))) (q (q (q (q (q (q (q (w 0x12a424a45f59432 0x25bc2fa46fb824a 0x14e605e85388e8b 0x634427892d0e49) (w 0x28ec392484f82c6 0x24b60c7818d0e0a 0x196c427c18f109d 0x1e9e3d385e30e8e)) (q (w 0x1d1c46bc22f11ad 0x13ac1bf84b70b22 0x58c3d387bf07aa 0x1f0c3da85f50e8a) (w 0x19f43d647458f82 0x1f042d287b307de 0x1ecc1f789de8f4f 0x21bc3668443120e))) (q (q (w 0x241e3e085f50dea 0x13bc25b87a70e8d 0x1f042d285f5120e 0x11cc51a87248f4f) (w 0x1f043e187a7120f 0x1d163a287b50886 0x136a3d3c7bb1429 0x1a842148493070e)) (q (w 0x269c44e88eb11fa 0x6c18e43878dea 0x21fe1d7887e863b 0xe1a29fc1df0a7d) (w 0x91c3d3438787de 0x16140ec85c093bf 0x14c40de4a158a7a 0x994135859d0b82)))) (q (q (q (w 0x19943568a150352 0x176c2ef85690ace 0x23cc2fb845d08ae 0x1bdc43f86cd10de) (w 0xebc2d286f5134e 0x1ebc3c187c30942 0x2dc1ff487f8f72 0x15aa50ac43f0872)) (q (w 0x16942ed85df0416 0x137c1d386630d76 0x23cc3d787b91386 0x1f0c22b845d134e) (w 0x28ee35d856a946b 0x2274350887f1469 0x176c2978944946b 0x1bd443785a50b7e))) (q (q (w 0x136c1d289a711e6 0x1f0c51a889d0d42 0x167243fc87f0f7e 0x128443f494589ea) (w 0xcfc2c5487f8f82 0xc741c74a358686 0x3cc21f431d8722 0xdb41b4838e948b)) (q (w 0x11400b85f0948f 0x170a524c393071e 0x251229fc5bf0a7e 0x2bc1fb4945849a) (w 0xd6a057c59d0b36 0xfde1c9838f008a 0x10fa525c2dd0bb9 0x232426e4a4d861e))))) (q (q (q (q (w 0x21fe43f87b49193 0x149a527c03503e1 0x10fa528c52d0686 0x234c0ad432b8656) (w 0x294e32982f691a7 0x13ba496c92d0ecd 0xb242ef4a5592d6 0x23f4479859f092a)) (q (w 0x126c37a89a70d9a 0x1d1c496874512e2 0x16943da83ef0cfa 0x1edc3e183850f82) (w 0xb263d687b310fe 0x1d1611b82af1169 0x10a2496c0e31309 0x16ec2ef4a57862a))) (q (q (w 0x296e06a891c94b3 0x10bc249812f1259 0x243c4f8492d892a 0x5f44e8490f8e8e) (w 0x27524e8c7050e8e 0xbc2487c9d1121e 0x16b442b82af046e 0x16b62f085df0b5e)) (q (w 0x15fa2d7c84f121d 0x13b21d4c3a90ace 0x241a427ca5508d2 0xf542fa49078886) (w 0x13b2487c4eb07b6 0x241c48787bf0b5e 0x1edc16485e30cb6 0xb263e187c110fe)))) (q (q (q (w 0x16be18283231429 0x23cc2ef82dd0f59 0x1694164849b134e 0x2802164c7c30f82) (w 0x6f42cd487f819a 0xa742d185ca93a3 0x196c47982f30bbe 0xe9426f86a50d3a)) (q (w 0x18ac0fa469d935a 0x150434e462b8c3e 0x149401781d08d3b 0x9cc12f41d18a4e) (w 0xf924d6c29b0532 0x16342c581e713be 0xfcc06e842e93ab 0x27c62a5830c93bf))) (q (q (w 0x297623a846b0619 0x11fe243847f0619 0x278452fc41b12c5 0xde442a4a618a82) (w 0x152c4b14855882e 0x15b42c54a63860a 0x299e16e82f294cb 0xbd2534c5210531)) (q (w 0x17bc3144a6b85ba 0x19404b41c38386 0xc141a4896280cb 0x1c42f8867294db) (w 0x277c1c983f700de 0x1b342cd49df862a 0x1b448a4a6f8dea 0xebc524842e94e3)))))) (q (q (q (q (q (w 0x27844c287bf062e 0x166c2d085a30156 0xfbc3c1850d037a 0xd5433286ad0cce) (w 0x1b3424a87af0f72 0x260c33b86830d26 0x112c222889d0dea 0x1f0416483ef070e)) (q (w 0x29ce3db87b50942 0x15542b789db0f4d 0x17442d9830913aa 0x1eec2a089e112c6) (w 0x275637787668f4f 0x16bc3d387bf075e 0xb241c28a730f66 0x1d9a3d3c7b70f6a))) (q (q (w 0xc542258445125a 0x1e0c3dc83ef070e 0x1ed444e86930d06 0x298c4e2492d8f82) (w 0x12541d783e90f7e 0x1ecc3b381350dde 0x1ef444e8693125a 0x1eec25087ad0f4e)) (q (w 0x1edc3da82c9070a 0x1eb43d1890e8ddf 0x298c2fa889d0d26 0xfbc16486ef0f76) (w 0x17d23d1c7b50f82 0x29223d3c3050612 0x1994188842f014e 0x70a188c6ad0d5e)))) (q (q (q (w 0x75c00e828706ae 0x10bc28c838f014e 0x167c18881bd062a 0x16142bf85d50b36) (w 0x1294254874713d6 0x1e0c3d787b90936 0x1eb2053c3a907de 0x1b340538495142e)) (q (w 0x19dc34186930d66 0x21f444e86f50d82 0x1e8c4b187bf0a5e 0x1bbc3d382c90f76) (w 0x29e3da87c107de 0x27cc197800507fd 0x70e1a187a70a82 0x1d9c3d681350c2d))) (q (q (w 0x13ac1d283d70e0a 0xa1e4b781630936 0x28a43a38a0b0ec9 0x1f0443e86530f5a) (w 0xe140e1896f02c6 0x258c1a185f5050e 0x1e9c50a830f0f76 0x1bbc16480a70f66)) (q (w 0x6cc2da40a78f6a 0xfb450d41c38a9e 0x1c944d18a02850f 0xb241c387b308f2) (w 0x128405384430f82 0x147c14c43118f6a 0xea616e8624870f 0x1eda1c3c5c7070d))))) (q (q (q (q (w 0xfbc52b43118622 0x17564b58a648b8f 0x12143928443146d 0xc4423887b307de) (w 0x1ed43e080a70592 0xb2637c85c6814f 0x289a188c2dd0d39 0x22a43b345c785be)) (q (w 0x1a7619385248c2f 0x1abe1ce83411371 0x185a377c9c31405 0x266230bc39f00ce) (w 0x1ec23b2c353142e 0x275230bc0a70c2e 0x1eb43b2861709b2 0x1bbc44e86930bf2))) (q (q (w 0x1bbe2d985cc8c2f 0x18ce11d861d0c65 0x1d961948891087d 0xc323c1c0770745) (w 0xe944ea47a38826 0x191230bc7b70c2e 0xd62322c07b00ee 0x28ca337c8f70cde)) (q (w 0x8dc2f947af889e 0x185e30b87b48f6f 0xc6a3dcc29d0b9d 0x1ef62158429003e) (w 0x1efe182831f1429 0x1eda448c3010cd5 0x3940af47b78466 0x18d61318634921f)))) (q (q (q (w 0x16c2496c353073d 0x254a368c6650da2 0x102c36849a386ea 0xd0c1ce427184e2) (w 0x27561b0839e9387 0x9c62f082710bb5 0x150447183770b15 0xd741ce49db878a)) (q (w 0x24f61e2893c93d7 0x1bc24abc3cb12ad 0x39443246f18606 0x286e1a983a2942f) (w 0x17124b0c37512c1 0x18dc12c488b9116 0x28a620783fe944f 0xc9c21f80b713f1))) (q (q (w 0x14941a6888e9467 0x295e36b85be946f 0x29962a482c10ba1 0x13842e2857d05ed) (w 0x21f4350886f0ca6 0x10aa539c89d0dea 0xfbc2144a7587de 0x35435f87ac94ef)) (q (w 0x29e63d987670f5b 0xe741a9876702de 0x126c1a087250f6a 0x13bc2fa88c312b6) (w 0x1e9c09e84f11416 0x63c3dd80a70f62 0x16944724a7b8c2e 0xc9c50989f494fb))))))) (q (q (q (q (q (q (w 0x1f0c24482b10b4a 0xddc3e087250886 0xe7c1d083410bea 0x1eec30b87a7027a) (w 0x27b24fac0a70f62 0x27d423887b30df2 0x1e9c09e83a1061e 0x1eec05387b10c2e)) (q (w 0x3541f7869e8df3 0x11c448387c28d3f 0x110c30b869f0f66 0x27b652d87b2920f) (w 0x1be403389070f81 0x6343b387250f6a 0x4f427584ef02c6 0x29c3d886170f4e))) (q (q (w 0x126c53c46f98f76 0x256c46187250f6a 0x13c41a0839d06a6 0x4f437c84b70bea) (w 0x29c3d886170f4e 0x5b43b349078f76 0x13c44618725120e 0x29c3d887a7027a)) (q (w 0x12dc53d87050f76 0x10ba382c6170df2 0x1eca483c4930cfe 0xe841a9831f0f5a) (w 0x1ec43d3813d073e 0x185c2fa87bb014e 0x1d9448147ad8e4a 0x1eb403389ed063e)))) (q (q (q (w 0x13940c687670e4a 0x17d43da870502c6 0x4f437c849b096e 0x29c3d886170f4e) (w 0x1ed2053ca7b0f76 0x1f040538747143a 0xc7e1268294814f 0xb422fac41b0619)) (q (w 0xdfc2c546178bf6 0xf0c4af46f9861a 0x1c9620c85b48e0b 0x125213ec27d0b95) (w 0x2dc0cf47478256 0x5a43b447678056 0x1eb6194843e8f4f 0x1f6a1d4c4a10751))) (q (q (w 0x233453547b18562 0x7cc11447b58942 0x10fc20788948f77 0x215a466c95d0652) (w 0x17c2481c53b0a7a 0xbca4f6c12d0262 0x177a4fac2ab05c2 0x9b617082f304da)) (q (w 0x284e09781330bdd 0x287625b84b50619 0xaa41794a5b89d6 0xd744354a7985ae) (w 0x21f416d8a0e90d7 0x34005878894f7 0x8a23c4c0070fa6 0x161c1144a7f848a))))) (q (q (q (q (w 0x2a0611f82288b0f 0x8b2541c07f0745 0x2672542c1e103aa 0xbc1164a87808a) (w 0x11ec2ea895e9513 0x2a36122822a9517 0x124a547c2dd14f9 0x10a2548c4dd11b6)) (q (w 0x1e2233fc4990cfe 0xf4427747898fa6 0x2a560bb87689527 0x54a54bc16b0ed1) (w 0x752058c14f0162 0xdfc2a84a9983ca 0x53410d80629537 0x132c0ae4a9d8296))) (q (q (w 0x5fc3a04a9f824a 0xca403d83a082ff 0x297e52f85c880f7 0x70e4b181c312cd) (w 0x10fa2e7c5a30b9d 0x8a24b1c4390ece 0x23a417b45898b12 0x2a8605a81a291d3)) (q (w 0xa62460c8c10741 0x67c1164aa3839e 0x6dc0324aa58342 0xc9c02c8a8480cb) (w 0x23a2553c3a1073e 0x2fc08c48e98546 0x2574207843e9553 0x23ec1674aab8652)))) (q (q (q (w 0x2ab6193852c91f7 0x6cc0f1825f052d 0x167a557c9ad03a6 0x224418c4ab184aa) (w 0x1b2c2cf42f985f2 0x224612a82888633 0x1414283869d1069 0x1b6c46089968d3b)) (q (w 0x13f449748c1864e 0xc9c29542ff85fe 0xd341a1843e9567 0x29362218a4c956b) (w 0x160a55bc5a50b81 0xe944964ab9874a 0x2aee2a08526925b 0x2af627884b50279))) (q (q (w 0x162a198c3430661 0xecc2c24abf8a96 0x2b0e072842a9583 0x1f7c3b781230e9d) (w 0xb744a185e2958b 0x2c00386989287 0x1de40064ac7907a 0x1c0d082269593)) (q (w 0x2c003819f0016 0x2c003878c9597 0x1c3284acd8fd2 0x2b2656487790016) (w 0x2b2a566c00d1599 0xcc08b4acb801a 0x209c23087308067 0x79c0f1822a959f)))))) (q (q (q (q (q (w 0xc3c512869095a3 0xfec18646918926 0x12842578752944b 0x2b4e2d28824895f) (w 0x12ea340c68114e9 0x1b1256ac303060a 0x2b544b844af895e 0x1e403a86508d8b)) (q (w 0xf5c1ee830c92e3 0x94015822a95af 0x158a56dcaa115b3 0xd344f34add89f2) (w 0x27a21a6c5cb0b9a 0xd342da8419060a 0x9ac1b6890493cf 0x176c2bf820703b2))) (q (q (w 0xf92482c5810bba 0xebc26f43e58612 0x2b7e01b811693d3 0xcba570c3df0619) (w 0x2b8e1ff8a15000a 0xea626988ab0751 0x149a572c4a10ee5 0x1f41cf4ae78a92)) (q (w 0x11543944ae987a2 0x118438f4aeb8fe2 0x9d405e825e95db 0xd242c4854e95df) (w 0xc1418483e68b13 0x2bce13a829495e3 0x2bd621c83431389 0x97a57bc051044d)))) (q (q (q (w 0x2d614c8295016a 0x8aa553c07f154d 0x230c4684af795ee 0x7941154af98606) (w 0x16241d041e583d2 0xd1401d41e98662 0x1c040c487748663 0xebc3e44589915a)) (q (w 0x256c27848ad8fae 0x2bf6063811e95f7 0x27ba322c07d0c89 0xf2c55f49ef8996) (w 0x2afe2678ac28797 0x2a0253ac4c714e9 0x132c37d4a8183f2 0x27fe26889fe8df7))) (q (q (w 0x298a454c4cb1151 0x133c4874a63860e 0xbfe0ce82fe899f 0x1b4236ac3090da9) (w 0xbec33746d18a06 0xb2626482c88cdf 0xd32487c003154d 0x140442b434d923e)) (q (w 0x1ed625f87b490af 0x241a33fc4c70cfd 0x13fc4814907898e 0x1a7e265869e9207) (w 0x1b8a29bc4ff0a6d 0x13444ef46e389a2 0x130626087ae93bf 0x1efa3d7c4c714ed))))) (q (q (q (q (w 0x130c4f44a7788ea 0x7860f081e893d3 0x7a62f5860300e5 0x26b2553c7e91599) (w 0x148454c4ac3839a 0xc5428c402f805e 0x2b360df822a8a43 0x74a57fc5610451)) (q (w 0x16320e9c25f000a 0x10fa580c5070a12 0xd4c33f4b03865e 0x154a33fc39f061e) (w 0x13aa2a9c52714a2 0xc14184841107ce 0x2c1603e83a094a3 0x19420fec20f03f9))) (q (q (w 0xa52583c08100fe 0x9d414b4b0984ba 0xb7c3274b0b8b96 0x2114298884c961b) (w 0x2c460068aa4961f 0x1c005800d0d51 0xd842f34b139082 0x29d44084b158006)) (q (w 0x21258bc8311036 0x2c661158af7004a 0x177a58dc1f9044d 0xf2470c6fb11c2) (w 0x3cc14b403d869e 0x2c7e1f7859a963b 0x20f2590c4b712b5 0x2b1a591c8410b4a)))) (q (q (q (w 0x2c00686a90b4a 0x692563cb23000e 0x1414003800b001a 0x154e0e78552964b) (w 0x16d2593c00d033d 0x16944244b298826 0x2cb62d287da9657 0x270a597c41b0385)) (q (w 0x17024e1c54f0692 0x1edc3334b318a62 0x2cc02786509667 0xd044a94b35804a) (w 0x17424a9c43d0882 0x1c7a59bc349068e 0x3d414b4b3981e6 0x2cf60e782949677))) (q (q (w 0x193a2fec5fd0c9d 0xf3c2c946e78dce 0x2d0618a876e967f 0x2d0e2e587250ba1) (w 0x215c48184510b7d 0x2d1e12a828a968b 0x2d2639884cb0e3d 0x2d2e00680070341)) (q (w 0x7425a6c1230ea5 0x4d45a641d18a82 0x394069872e969b 0x1ca4230897e969f) (w 0x18a5a8c8ab0fca 0x18e0a9814d0096 0x2d4e09581350e81 0x2d5626484cb0edd))))))))) (q (q (q (q (q (q (q (q (w 0x1f825abc1250e95 0x2d66394876b01aa 0x2d3c39380d50f95 0x5b40b8871096b7) (w 0x2d7e005800e96bb 0x2c00680070ce1 0xf4c2c94671906a 0x2d8e072828c96c3)) (q (w 0x2d96151816f05e5 0xb34167804703e9 0x2c5e3418b1696cf 0xea558c3ef1561) (w 0x1722046c34b011a 0x1dea5b4c50b0a0e 0x28325b5c73902de 0x12a44704a0d854a))) (q (q (w 0xc541c948e185ca 0x2dbe24d814e96db 0x199235ec6bd0ad5 0x135c2ef4b718956) (w 0x26fe17089be96e7 0x2dd625684ab0ccd 0x26925bbc9bf0bb9 0x12b45b849a588ba)) (q (w 0x2de600e81c496e3 0x16062c085b90bb9 0x137a2dcc1fb0451 0x7341154b7b8942) (w 0x4c42f24b7d8102 0x2e062a085ca96ff 0x2b9a5c1c4850b99 0x187c51d4ae78392)))) (q (q (q (w 0x178449982f49477 0x185e30b85e29267 0x25e6262817712f1 0x2b5a5c2c3d109e1) (w 0x2e1e27884ed096a 0x1d445c4ca0b1186 0x5cc0b488110e1a 0x1cbc40a816302ee)) (q (w 0x4d44d8470d82de 0x9543b8880f11b2 0x1f8416e87cb102e 0x1d4611c8ac08e5f) (w 0x57416880670f75 0x1f2e033822a8f77 0x13c2408c3bd16f5 0x3842f2481595ae))) (q (q (w 0x2e2e1e188c296f7 0x131409a84a111a5 0x3f605f80fc971b 0x2a625c7c3b51665) (w 0x4f42754a99804e 0x2e4e25187469723 0x13b25cacad709e5 0x2b5a23dca5508f6)) (q (w 0x2e5e27684ef08fa 0x2e6632986471271 0x220a30dc61b13fd 0xdfc1864b9b8946) (w 0x2dfa490c5911242 0x2e762f68b7f825a 0x13c206dc0db16f5 0x12dc09e8b7b92be))))) (q (q (q (q (w 0x12dc4af4b9f896a 0x16725d0c4ef09e2 0x1ab40d481bd0b4e 0x2e965ad87709747) (w 0x119a490c4171241 0x27c25d3c3010d0e 0x15c62c885930ae2 0x15c44f8c3d915c1)) (q (w 0xb3405586348ae3 0xeac1c740ab85a2 0x19cc333835b0626 0xd6e06688648627) (w 0x2b6a31ac25116cd 0x73c551829515ee 0xd3413a89e695b7 0x7b60f689dc84eb))) (q (q (w 0xd362a183df0b25 0x17421efc4431551 0x121e15e8547090e 0x150e3b881350f75) (w 0xbcc117829d15b5 0x150a3ddc2dd14d6 0x203c2f1889b0bf6 0x1f84516822f05ba)) (q (w 0xd8a2a1c7b311b2 0x71c05a47b380a6 0x2aa64af84ec93bb 0x1dc2570c191172d) (w 0x150e2a1870d8e1a 0x209a5cbc5a50ebd 0xfbc2cf4ba98942 0x6fc11580a69757)))) (q (q (q (w 0x164a5d6c22f00ce 0x8d417b4baf8a9a 0x3944cf86aa9763 0x2ece25085de933f) (w 0x22fa5dac29f0bd9 0x8b210ec21d042a 0xd3c01d4bb78102 0x2ee61f786fa869f)) (q (w 0x28822a4c5490a55 0x9242c94a218942 0x8a25ddc3d30a9a 0x1ec43934bbd847a) (w 0x36438f47b19276 0x8aa49dc42116b6 0x2d2a5dfc241038e 0x108c24a4b4b8016))) (q (q (w 0x19ac18d4bc18d26 0x19ae18787ae8637 0x25fc44e8bc10d8d 0x1c6c15287069783) (w 0x2f160cf82949787 0x2f025e3c29d0ba1 0x4d43634bc9826a 0x2f360e580b49797)) (q (w 0x2f3e28184ff0b7d 0x2f4614e824d1639 0x1f325e9c5410ba1 0x2a7a407c80f01ca) (w 0xdbc5204a9f8bf2 0x125a1b7c5db0bbe 0x269c44188fd06ce 0x345af4a41893e)))))) (q (q (q (q (q (w 0xb5410f4b5f800e 0x2f5609a87c4843f 0x4525ebc0610295 0x68c5e24bd9818e) (w 0x2f6e0638118978b 0x26c25eec05d0129 0x3ac3284bdf84aa 0x125c143849497c3)) (q (w 0x146e18a851a850f 0x2f8e3c482a51625 0x2f9622583ab1109 0x2f9e12a83ef0b41) (w 0x222253dc18114f5 0x2fa640e87930fe6 0x86e173821b0295 0x4e609b81390bdd))) (q (q (w 0x19aa5f5c3eb0cbd 0x55424a466b8886 0x2d2a5f6c3ef14ea 0x2cc43f84bef841e) (w 0x1bfa5f8c7eb0fda 0x1c025f9c16b02ea 0x1d520bfcbf302fe 0x61c38f416782ce)) (q (w 0x1c3ca418782ee 0x1fc25f9c00d0016 0x2fca5fac827026a 0x11843f84bf3903e) (w 0x2d7e3898b5e97ef 0x1c7a5fbcbf70e51 0x1bf20bac175030a 0x5c60ba870102e2)))) (q (q (q (w 0x14b20bac3af1109 0x6920c2c291086e 0x1c625fcc0f501ee 0x21225fdc80b0762) (w 0xd843c14bfd92fa 0x28dc2d7888e8f07 0x223e28683270d3a 0x212a51bc1b31799)) (q (w 0x104c50a4bcd97fa 0x10fa5fec32713f2 0x1c5934bff864e 0x14c44454b278016) (w 0x1d2c09287e29803 0x25de0758976824b 0x2d2601c4a10dcd 0x1d4a0e9c9cf03a6))) (q (q (w 0x1f824e7c99310ca 0x2232602c729089e 0x7bc01e4c078b4a 0x236010808c807b) (w 0x2db249dc2811275 0x12fc5c944cd899a 0x175618585d496db 0x2692585c2b71615)) (q (w 0x12fc40849a58986 0x29b61838a6c9023 0x28fa528c40f14a1 0x140451d4a3f8a02) (w 0x2e260c58b889477 0x93a262c4c511a5 0x6e42b8424f8336 0x1a0625f86808ae3))))) (q (q (q (q (w 0x19d2469c91f13cd 0x247c13a46758992 0x186e268861a84eb 0x2be2263c4c717d9) (w 0xd1c53649e7860e 0x2486580892094db 0x28822b8c2470ae1 0x132414344bf897e)) (q (w 0xc4e2618312850f 0x2d2a1f2c30507c9 0x17ec16742138426 0x81416644c38d2a) (w 0x28865a0877a8993 0x122257cc0d51325 0x1d2a244c4f113ee 0x1bfa4fbc7e30952))) (q (q (w 0x265438f4b4182da 0x26540b28b40932b 0x13b423e8a549683 0x29d418a882088fb) (w 0xecc2664a55885a 0x1f8422687e49727 0x289e0008a268fc3 0x2c3e445897d161d)) (q (w 0x17842ee84a9172d 0x1dd2569c5dd15a6 0x59e0bf871102ce 0x2f320bfc07f1629) (w 0xc3c5184711961e 0x14d429988889463 0x8a40f982d08a67 0x2b74110839e9113)))) (q (q (q (w 0x15941a985628443 0x27dc3274b0f83e6 0x27760d989dc972f 0xb3a482c8571209) (w 0x94a5e6c2df0246 0x94e1eb8ad712b6 0x2c32500c4431401 0x5e43804b0d8952)) (q (w 0x5e65a089950e82 0x1dca3f0c7e10fe1 0x22a24cacb53169a 0x1fba43dc81110f6) (w 0x2d063f687eb180e 0x2ada2dcc0750b71 0x218c36b873d0a62 0x1c4443e846110be))) (q (q (w 0x1ce4603873c90bf 0x134c42f82b10e76 0xe7c10c892290bf 0xd8403f822915ba) (w 0x169425f486383f6 0x2fdc567873d05ba 0x1dfa42fc85f08c2 0x248e0bb877b180e)) (q (w 0x23e255bc1770ef9 0x15ec2ee48f981e6 0x211416e8a2d0b4a 0x1edc16c886097db) (w 0x103433286670352 0x14c44298517111a 0xed41dc8bcf17da 0x1b9435982af0556))))))) (q (q (q (q (q (q (w 0x1c44442897f0dae 0x2d04491887d0dea 0x82455b886090a7 0x12ac2df85dd0a6e) (w 0x1b5c37282ab095a 0x1e8443e87110dce 0x212459588430fee 0x23245d9471185ba)) (q (w 0x214c38847f78942 0xb743f747119682 0x16ec2d2885385e6 0x2fc45e8859e9193) (w 0x12b45f4459f8fde 0xb7411984bf0bbe 0x23242cf8a2d0e8a 0xfa422e845713ea))) (q (q (w 0x150c0798443087a 0x1b9436b8653089a 0x167e4d386cb10fa 0x232614d80bd1359) (w 0x167c16e85a516e5 0x1acc48987eb108a 0xc3c43e86f50dca 0x10f446481bf087e)) (q (w 0x11342a180f30886 0x1df22cfc71110be 0x1b943458495026a 0xb7441184a11766) (w 0xfa42cf87ed1656 0x11342a180f3087a 0x167e42f87110886 0x1cf2388c0771629)))) (q (q (q (w 0x2f2c3ff485f8562 0x1dc4ea49238fbe 0x113421e854293ab 0xd741c14b2b8886) (w 0x1cc2ff88f68707 0x23e439145ff8772 0x6bc07f82c68e47 0x6ae3918bc50356)) (q (w 0xb1e0c081770e81 0x1dba391c1770ca1 0x5dc3bd48f982ee 0x22262fd88889683) (w 0x2cca3e1c59f0f85 0x26c41dc840504c6 0x2db4179897f1482 0x128c53d812b1736))) (q (q (w 0x1a4c43e865305b6 0x14d41594405913a 0xef44b985850202 0x1262251c6c10d36) (w 0x16c2f583530152 0x1c6c039805d0c06 0x9344d981f30946 0x22a40668017052e)) (q (w 0x1fc3c08867026a 0xfc3e18281070a 0x1d8444e86930bf2 0x1fec41f8827080a) (w 0x218416b82d90f52 0x21f432982f7053a 0x167c3f8884b108e 0x127c24e853280b7))))) (q (q (q (q (w 0x20341d789e90b0a 0x218416c82d700b6 0x1a6c41f87fb0f52 0x212c423887d0d82) (w 0x16e2cf88270fe2 0x7dc30f82611625 0x1cc5df82290c06 0xfc41f87a9070a)) (q (w 0x21420fbc71b00ea 0x227433b8be5147a 0x21f434d89e9093a 0x22e41a280968947) (w 0x128c2a1843f065e 0x7dc40681750886 0x219c45480cd002e 0x1c6c03a805d0f02))) (q (q (w 0x8bc11c8233046e 0x209c202876100b6 0x1f0c41f87fb0f52 0x211c3f8889d0bf2) (w 0x17fa02dc59f1096 0xfbc4264097877a 0x19c2f383530932 0x20643c081351152)) (q (w 0x209c44e86930bf2 0x10ba0fbc59f0fe2 0x11142458985002e 0xc54266885113d2) (w 0x20341d7817517ca 0x20fc3d4882703ee 0x206402d86a9013e 0x1a0c33b887d0d36)))) (q (q (q (w 0x167c4258847113a 0x25fc500849483ef 0x14521a2c89d0d26 0xb5c2cc85f30a6a) (w 0x185c4d983f905b2 0x114021867b0932 0x25c33388f705f2 0x1acc44e86930772)) (q (w 0x2a1c24c40978dea 0x2214221843d07d2 0x5c1a2849d012e 0x29042fc86931152) (w 0x1fec3d4889d1796 0x3d4210809f107e 0x1e044138097826a 0x26121fcc84b070a))) (q (q (w 0xe4c25e833300e2 0x2854187832f0f02 0xfec2218409104e 0x253c1d7817513d2) (w 0x1a6c33b83f9101a 0x7dc07a887d113a 0x1fc402d86a9013e 0x211c41f87a909a6)) (q (w 0xd1202dc59f1096 0x22120fbc6c7019a 0x197a1a2c3b90896 0x2f2407180dd093a) (w 0x209c520878110ce 0x48441f87fb0f52 0xd1444e85f9007e 0x1e021fcc8190fe2)))))) (q (q (q (q (q (w 0x16c1fc812103ee 0x12842cf88271096 0x20620fbc59f104e 0xb5c12d43f99782) (w 0x126430b89b307de 0x18e42f880450086 0x38c24e86650cce 0x1e0443383f91152)) (q (w 0x29041a285f90d26 0x1fec3d48819113a 0x1fc404f8121107e 0x25c3c0425b904e) (w 0x209c12d894f070a 0x2cc423884b0502 0x16c0fb86a90176 0x1e0202dc59f0fe2))) (q (q (w 0x167c02d809782ee 0xc142078b0280b7 0x6742d040b387fe 0x2cc4a7419b8336) (w 0x7de1578bb08167 0x96e2a1844d1355 0x1fc1cf85870ac5 0x300a1a2c1fb06c2)) (q (w 0x2fdc230873d05ba 0xd1405980f31406 0x16c27c80a704b6 0x1134501425b8012) (w 0x10161a989b687f3 0x163a1fcc3f90a85 0xad4553823f0ade 0x103e3f48bf71176)))) (q (q (q (w 0xa7443e865314cd 0x2cec0e384f7081e 0x10fc1fd80bd1192 0x3d450184431656) (w 0x29c12d83f90356 0x82429b41ab80b6 0x28b44fa85bf0bba 0x194c25585a505ba)) (q (w 0xdb443e86e50dae 0x2fa20e3c88512fe 0x115c22e84ad055e 0x1b9c17985dd0412) (w 0xb7451681c713ea 0x194c3c987f30b4a 0x2094410887d0dca 0x27620d5c1ab0fc6))) (q (q (w 0x65403141c7817a 0x96e1cc836280c7 0x1dac49882dd097d 0x6ac0bb87730efe) (w 0xd8e0bb87788357 0x1ffa1f9c3f317d5 0xfe65aa877309a2 0x1dea207c16f0e59)) (q (w 0x2572230c8210996 0xfe4555800507fe 0x207a245c8d901ee 0x2b72251c7790996) (w 0x132c3ca44bd8ae6 0x132c3be44d18ca2 0x4f41ce44f79046 0x14ce4558469086a))))) (q (q (q (q (w 0x253229ac8631431 0x2da22c3c951144a 0x11bc3df458f88e2 0x2094265877e8b3f) (w 0x110407a84d08bd7 0xfe446c848b06be 0x236421889ea86bf 0xb7438445ff87f2)) (q (w 0x180e14e8a7d10e2 0xd743018ae91431 0x10d448981bf0532 0x1ac42ff835f061e) (w 0x16fc36f86d70cb6 0x4f427781630b4a 0x22ac221846912b6 0x17ac25183f911b2))) (q (q (w 0x25221afc4610a62 0x28622ffc22f0452 0x21bc4de461f9506 0x6dc0d886c303a6) (w 0x2b742b285730afe 0xd8443183a310d2 0xe9423085310916 0xd7c27583c307a2)) (q (w 0x169445583f909ee 0x10dc55741d38bd6 0xfec268886303a6 0xd7c275813d11b2) (w 0x122c45583f909ee 0x14d41fc41d38946 0x10f424580f509a2 0x236427b835f03a6)))) (q (q (q (w 0x5e60bc860283a7 0x5e457481fd0139 0x244c0df82990046 0x2b7432d86b100a2) (w 0x14cc36f86d7061e 0x12dc1bf8381073e 0x256c4d185bf0daa 0x110c23984e309ca)) (q (w 0x8e2d285311156 0x274c464822315b9 0xe7c18680f50a72 0x22ac4b0841107fe) (w 0x3d429a84d080a3 0x8c0288179887a 0x22ac2cf848b03a6 0xfe427b84a30bd6))) (q (q (w 0x5e20fec8d908c2 0x8c0fe813d0822 0x128c27b846103a6 0x23641fc859f0bd6) (w 0x5e2011c48b1156 0x167c4e481c30826 0x244423884a307f2 0x122c46c88ab0046)) (q (w 0x5e653683e68047 0x74e4ad856d0aa1 0x22ac1e7847108de 0x7f625188d90046) (w 0x3d426883451431 0x13e42cf8051087a 0x236425181fd128e 0x8c45583cf0916)))))))) (q (q (q (q (q (q (q (w 0x141c284858a8047 0x8e01183f880a3 0x2ab20fec343065d 0xc9c5198963034a) (w 0x88c4f5895a8447 0x238c19383a100a6 0x143424588ab0d3a 0xd0e1fc88d90046)) (q (w 0xd0c45583cf07f1 0x223c0c285cc868b 0x156c30f418593f2 0x2ff4111843f030a) (w 0x122c34e832712b6 0xf0c01183450a1a 0x2364455834307f2 0x6161b0861e8047))) (q (q (w 0x17720f6c1ed146d 0x249c2cd43439252 0xd7e3258938868b 0x1f321c0c65b1169) (w 0x122e01187690996 0x74a299c35d12b5 0x251c237853311c6 0x14cc3b2822283a7)) (q (w 0x14ce45588e306c2 0x196c44b88710e11 0x13bc0b188770dbe 0x256c50c886b1156) (w 0x110c2398b49054e 0x122c25188d91156 0x132c3b5453587f2 0x14d427544cb8fc6)))) (q (q (q (w 0x74c27b853308c2 0x128c1fc88d91156 0x74e2f589110b4a 0x128c46c895b1155) (w 0x2d242978a228a6b 0x13444b188a70a56 0x28cc193848b0946 0x61429a88d907f2)) (q (w 0xfa42cd89250dae 0x223c19389f909ea 0xfe448885eb11b2 0xa9424541858a6a) (w 0xa341cd8acc89a3 0x161c1fd80cd0872 0xa36455813d0786 0xa340d08ad91555))) (q (q (w 0xf3c56e8863027a 0xe6457f428d9156 0x15941178a19051a 0x190c2fb857f0b0a) (w 0x13442e086df0dba 0x14d424584a311b2 0xf0c0c284610a62 0x24442f585a5074a)) (q (w 0x22ac0e983cf09ee 0x42c07c418587f2 0x2ab421f85cd0056 0x8c1938bfd1466) (w 0x2364455847107f2 0x942ad86da83a7 0x10fc2e6810b01f2 0xc9c5fe8a3303a6))))) (q (q (q (q (w 0x236445584710046 0x79450c41d387f2 0x2d2a0f2c3f91386 0x286454281f915a2) (w 0x128c01181e50ba2 0xe5c46c88ab08e2 0x16cc21c89b50736 0x4f40e989670826)) (q (w 0x272c53684ed128e 0x2364455818508e2 0x2e920c2c4a307f2 0xd8411141d39276) (w 0x15420f2c76511c6 0xa361ba837f11c6 0xe5e3218b470995 0x3342b285db0dda))) (q (q (w 0x7944a984d10aa2 0xa34186895b0822 0x122c46c849b079e 0x22ac0c284a30b4a) (w 0x1dca146c3f91222 0xa2c16980d316a6 0x1b7c15386430bf6 0x110c23988771692)) (q (w 0xb4e24588d91156 0x2494145887f126d 0x170436f86d70c86 0x7cc12a82d309a2) (w 0xdfc25b8add0996 0x169424588d906ea 0x118429888ab030a 0xe5c36f42d389ee)))) (q (q (q (w 0x122c1cbc4d10b82 0xc342088953019a 0x14cc230853105a6 0x24440c284a30b4a) (w 0xfe42cf828d09ee 0xb4e2f588ab11b2 0x3342308531072d 0x4f4208895513f2)) (q (w 0xa3427b82d309c6 0x614455859f0b4a 0x122c25183f911b2 0x259a146c5eb1222) (w 0x8842c842d3965e 0x1921cbc37506fe 0x64c161807d048a 0x42c07c803d0012))) (q (q (w 0x104420d843d0b9a 0x153450c8397061a 0x614278802314be 0x1d940f284a314b6) (w 0x22ac146847107f2 0x6140f282d311b2 0x236423884a307f2 0xfe43df88ab051a)) (q (w 0x2364455828d08e2 0x106c4fc89668047 0xf3c1e4813d0822 0x128c14684710046) (w 0x22ac0c288d907f2 0xf6192843a8047 0x6ec0da82c3123d 0x42e3a887d680cb)))))) (q (q (q (q (q (w 0x10fa0c2c33f0871 0x1bfa146c029004a 0x1c3a161c17302d2 0x8c5e5891d00da) (w 0x12521cbc0231246 0x29c21fcc023026a 0x1c2411c80d30546 0x58c0c6818f0e52)) (q (w 0x1a341fc443b8046 0x2d743ba446190ca 0x20020b8c1710e66 0x5dc3b9448b91f2) (w 0x132e0118a2c8947 0x1d4a268c0230f55 0x1c72271c77302d2 0x8c4bf44f782de))) (q (q (w 0x2d94069885a8a67 0xc1425c45358046 0x8bc26545398606 0x29622b9c5910ab7) (w 0x269c4bf897911e6 0x128c40d457f8046 0x161e1bc88b28947 0x271a2cfc3791535)) (q (w 0xaf458e45eb8a9a 0x187e5b489668c07 0x220a31cc02310f9 0x5a427b464b8046) (w 0x1ffc1d7882289ef 0x1ac61ee89ae8d3b 0x1b0e3b781730e15 0x2c0236ac325114d)))) (q (q (q (w 0x5a43ba46db845e 0xd32163c2c70eaa 0x3b408b434d848a 0xebc3be46dd817e) (w 0x2d4c16746df8ede 0x29e01180a68e17 0x13dc38f817b0e81 0x1efe15887308f57)) (q (w 0x1daa195cad90655 0xfa434847c382ee 0x1a46011843d087e 0x15223fdc47309e1) (w 0x105c4e241c98392 0x5cc4ff45498822 0x216e03687089033 0x219e3a0817d0e01))) (q (q (w 0x20ca330c6610d75 0x2a543e74097812e 0x21a601189808d77 0x2b8a161c2c310cd) (w 0x1ba2433c9c50a92 0x16ba438cb0d127e 0x193a43eca1d1642 0x1b62441c2cf127e)) (q (w 0x2a8c14d829d049a 0x8c0ad429b839e 0x57e011815e82b7 0x1382214c0230851) (w 0x8c26e44e18046 0x576011815c89bb 0x125a0b0c02302c1 0x8c24a44978046))))) (q (q (q (q (w 0x124e0118492892b 0x136a26fc02309bd 0x8c21644db8046 0x10be011842e885b) (w 0x1262215c0230855 0x8c45744998046 0xe4601183908db3 0xe3a1c9c0230725)) (q (w 0x8c1ca438f8046 0x223e011891c872b 0x242a44bc0231229 0x8c31248ab8046) (w 0x22be011897a8c4b 0x264a459c02312f9 0x8c44f48bb8046 0x19f6011867c913f))) (q (q (w 0x1c0a440c0231101 0x8c2f147038046 0x1bd601186f48bc7 0x227246cc023134d) (w 0x8c37b489d8046 0xfde01183f68def 0x292218ec0230639 0x8c4d948f98046)) (q (w 0x1b1e01186c69217 0x28122e3c0230b8d 0x8c52349118046 0xc460118310922b) (w 0x22123dec0230f79 0x8c4a148858046 0x1d1e0118746923b 0x2232491c02314dd)))) (q (q (q (w 0x8c379488d8046 0x1b9e01186e68de7 0x2832493c0231361 0x8c43049298046) (w 0x24ee0118bc890c3 0x290249fc0231759 0x8c30b49438046 0x25260118bde8c2f)) (q (w 0x29524a8c0231801 0x8c4e749558046 0x25860118af892bb 0x26a2445c0231115) (w 0x8c0d549638046 0x1fde01187f68357 0x5d202dc02300b5 0x8c53941758046))) (q (q (w 0x25ce0118bca92cf 0x2272011c0231521 0x8a4053497b953e 0x10b24bfc06712fb) (w 0x74c3b449818d06 0x8fc05341d396b6 0x269e11580a69327 0x752476c8ed085d)) (q (w 0x1d1a013c229004e 0x2a64114474791ba 0x21945ab48dd844e 0x1b40af49a982b6) (w 0x26be14682229357 0x2ca24d8ca310725 0x26ce4f08bd304f6 0x199a4dac05d0295))))))) (q (q (q (q (q (q (w 0x27b422cc45908be 0x22a442c8a6688bf 0x8bc56d80a6936f 0xbd417989bd853a) (w 0x271e11e8b1a9387 0x2cea4e7c92109e1 0x3d448b49d384ba 0x1eb607b87ac922f)) (q (w 0x17442e6854b0f45 0x276655a854e8f47 0x572500c2390e31 0x2bcc5c04a058246) (w 0x2407d4a0d856e 0x2b432f4a198006 0xae45274407880e 0x26320e5c1cb0a8a))) (q (q (w 0x22fa2a2c9fd0432 0x2840ad4a238ade 0x1dfa050c0cf0206 0x226c2f14a2582ee) (w 0x196c37285ac945b 0x16b616e85e30c72 0x28c638c81730efd 0x1d7a519c07717b9)) (q (w 0x20f43bf81691712 0x28965188a251062 0x178a518c8f311b1 0x5bc3bf4a378cb6) (w 0x2092512ca250e7a 0x230c2794a3d9406 0x96e1b9825a9483 0x68a1b9c2070be5)))) (q (q (q (w 0x21a2523cbb700fe 0xfbc24c4a4987de 0xd7e1af8ab0949f 0x278252ac68d0931) (w 0x2c4252cc5411516 0x2a04005c00b000e 0xc344fe86f094df 0x89a538c3cb127a)) (q (w 0x24240534027804e 0x29ee11680a694e7 0x29a540c07f014d 0x8141684a91848a) (w 0x95447d4a958416 0x1a5e34b80a691f7 0x164a1fecae307f9 0xac07e4a998a96))) (q (q (w 0x23140f8811f023a 0x17ac12482c1006a 0x2954454402b8a9a 0x18e452940fd826a) (w 0x7c646f82d0823f 0x1f8a160c3ef085d 0xbca2a6c95d1352 0x5bc47445eb946e)) (q (w 0x5bc29a48e981a6 0xcb419f85248a6b 0x149631c86c0865b 0x7e45de495d8b0a) (w 0x2a6e0b7897494a7 0x1d3a54fc683085d 0xc6446c4aab82d2 0x5841c6842e8633))))) (q (q (q (q (w 0x287423e41618932 0x128426e438d93ce 0x2abe10485e088fb 0x32a55ac0bf0295) (w 0x9dc13e40cb883a 0x10761de84de84fb 0x1ae2358c4830d61 0x6341c641dd83ba)) (q (w 0x1ae633b889c871b 0x2ac2566c4a10c95 0x39455f8b470b76 0x1b3447586950c86) (w 0x1782347c3ef0d1e 0x2edc05346959462 0x111422586669463 0x194c36b899095a3))) (q (q (w 0x19f62d2867c9323 0xc544c0c9811139 0x81c137892e95b3 0x28408181db0026) (w 0x4e0af810505ee 0x1bca050c2dd0d29 0xd044d141038b4a 0x219a082c39f0742)) (q (w 0xe20edc9cb08e2 0x78c04580210222 0x17441a8852b0742 0x12042a3832109e2) (w 0xe60b4879e8043 0x22e3ae81690ef9 0xbca088c173023d 0x1d412540138026)))) (q (q (q (w 0x22aa0f1caf7045a 0x4145c2424b82d2 0xf4427783d100fa 0x10b44078772820b) (w 0xa943f8426f8f5e 0x1f8c27188a28683 0x14ae0b4876086a3 0x133a082c105014d)) (q (w 0x1a563ec877f144a 0x228e41181350fd9 0x2f32497c3711475 0x239c5334ae391be) (w 0x15b453848e7968e 0x177420685b094e3 0x18e437282dd0142 0x1afc20284c48b63))) (q (q (w 0x2e740ae4405826a 0x38414f82a105b2 0x223c08f88611136 0x11fc5e94af38bc6) (w 0xa8c152873d109a 0x17b257cc83d053a 0x56406d82cf05ae 0x227c5bf8bb49607)) (q (w 0x17ec1278b030d8e 0x824497424f8bc6 0x1bc038824e925f 0xbdc57982d90542) (w 0x2bce31c865305ea 0x25ca0fac62d03e9 0x62c56f4b0381a6 0x2c460e787d895bf)))))) (q (q (q (q (q (w 0x2ae2589c98b07c5 0x34c44b4ab98472 0x14c12d4b218546 0xae415a8bf284b7) (w 0x248642a89208573 0x2b063be8ac10e01 0x61c399816f0ee9 0xbd446a8bb2830f)) (q (w 0x282c0c78aa891ab 0xc541604aa9943a 0x173420983fe9653 0x2b943ba4a299452) (w 0xd8e1b1882a965f 0x2cce0b180930b11 0x1bd25a4c0d50e65 0x16945d54b5590de))) (q (q (w 0x2d7651688a896af 0x2db61f784a108c1 0x24ea40acb691029 0xecc1c94b738942) (w 0x1f2409e8ba09737 0x63c1e88ba0974b 0x231e15e88c69757 0x22ea5d6c95f0ba1)) (q (w 0x4840a54ae395c6 0xfe42cb8bb29763 0x23f447982cf0b2f 0x22a409a86130c92) (w 0x22944934bb58942 0xf3c02848a58d8e 0x2f060e680a6977b 0x84a207c40f0edd)))) (q (q (q (w 0xc242ea42138a12 0x2f260778be08bab 0x2582010c3c90041 0xad44bb416582ca) (w 0x72e12481ca92c3 0x412124c3030da9 0x5bc59041058322 0x248658089208dab)) (q (w 0x297a2a8c0510aa1 0xc142a4497796d2 0x167e181859e8a93 0x772315c1990c55) (w 0x62c01541dd89fe 0x101e17e84068057 0xfca137c42104dd 0xc1458943f385fa))) (q (q (w 0x2c4e3e98ba494bf 0xb4a0e1cb690385 0x184450742d396d2 0x16dc0d54a0f82be) (w 0x92618382488357 0x297a183c30b0b3d 0xc3c217430b8612 0x297e15287688b3f)) (q (w 0x1cc23e5c22f0f95 0x28844894b2181aa 0x1dc43c0877d0ef6 0x1dcc5ab8780974b) (w 0x124c0908b6e9797 0x1ae45c94b6f8932 0x113c25087308d73 0x5725e7c4e109be))))) (q (q (q (q (w 0x1252346c4950d1a 0x34c3e6449587d2 0x12c0a94bd18e62 0x532025c13f0276) (w 0xac43f8413b8436 0x1ed43b5421b8e52 0x4d43ef47b58ee6 0x9a5eec76f0ffe)) (q (w 0x13c09f402783f2 0x140048084809f 0x23760f988dc810b 0x1f125efca5f0f01) (w 0xa9442543418682 0x2cc43c04be18fae 0x2d4c30b4be58ef6 0x2fa61528a6696a7))) (q (q (w 0x2fae3be82390e01 0x194c5b247b58f6a 0x2fb643a86dc96cb 0x2fc616e82e50e95) (w 0x1ffa025c04b0299 0xc54214414d8942 0x291e523822c8853 0x291a1b3c3670cdd)) (q (w 0x73c0758aa103f6 0x13aa337caa3167a 0x13aa237c55108de 0x296454580210bea) (w 0x17d62a083cf0baa 0x13e42d0824d11e1 0x215437c4a4789ea 0xebc3f64417882e)))) (q (q (q (w 0x2a861218bae8df3 0x2dd20f1c1fb03c5 0x2ebe26e84e10756 0xebc5ba8aaf0475) (w 0x8242f6423b8756 0xbcc0ec85e104da 0x8043154aaf85ea 0xb3c166804717e7)) (q (w 0x1c7c158878097fb 0x300e1b884b29803 0x301e5d083dd1551 0x2e1457086b11345) (w 0xf8418549a395d2 0x2bec4ad83d115ae 0x1a0c44e4a0b9416 0x29825c2ca7515af))) (q (q (w 0x10fa604c541082e 0x29a607982bd14d2 0x1daa438c25510e1 0x1dfc46c88fd0b8e) (w 0x17ec3b986390dca 0x1de450e87410bc6 0x303615e8b829817 0x303e2e6829d0bd5)) (q (w 0x18e445586e5143d 0x285440b48ab85ca 0x47413c8116943f 0x4965a6812484f3) (w 0x1c3a5a6c1730e0d 0x2f543e64c1182e6 0x1dfc51082c097ab 0x115438f42c18ee6)))))))))) (q (q (q (q (q (q (w 0x99c50844558f02 0xbcc17a82030146 0x183c32d81450286 0x4ac16d86168147) (w 0x80e158871c8287 0x99e45f837b1319 0x2a62307c30914e1 0x2212508c30d127a)) (q (w 0x27ec1684a71889a 0x2a6633b839493f7 0x1df20f7c1ef069d 0x1da21a7c71702e6) (w 0x1c4c1c64b4d969a 0x304e0b781730dfa 0x30561f7868f07f1 0xc9c60bc3611505))) (q (q (w 0x169455842238446 0x306609a84989563 0xac44a84c1b87de 0x20ec58f8812983b) (w 0x204e28184fd103a 0x2c7e3878b570e35 0x2f925abcc110ee5 0x221458b4be59262)) (q (w 0x5bc3c04b17913a 0x30340c94c118e7e 0x21644324c1f8836 0x2b0a611ca671843) (w 0x15844e04ac3800a 0x2040e68bb71586 0x9449a49c1814e 0xbcc117821e926b)))) (q (q (q (w 0xad45ec421f85ee 0x2a0e54180a6976f 0x302c5ecc1690eb1 0x1ac427884ed04a6) (w 0x1eac23982c302c6 0x2f643bc4c25858e 0x1eac0798c2497b3 0x30a603e80a6984f)) (q (w 0x1eac16381050585 0x268c0534c2b97b2 0xb0c3a7875902c6 0x1d3e3a082c709ee) (w 0x132c325857b0141 0x6ce0d989589347 0x12fa4acc0f31545 0x16ee2f585330b76))) (q (q (w 0x2412616cbf10bd5 0x16f615582af0b7a 0x40a482c0ef1585 0x18e434d84db0aee) (w 0x1d5c2bb8b7689b7 0xdca2bbc1df0e86 0xdce2ee858304d6 0x240c2c1c2631745)) (q (w 0x2dc42bb83730ad2 0x16fc0ef853b16ea 0x1d343a18757111a 0x1b5c36084ab0b4a) (w 0x1bd436686390dca 0xdcc22e85bc86e7 0x1d5c31c86c10dca 0x12ac2d2874d0e86))))) (q (q (q (q (w 0x15de459876086e7 0x1bd436681bd015d 0x19ec31c86d71662 0x11745b888f70d5a) (w 0x12b41b98577089a 0x1d343ab84a10956 0x2be3aa87610b4a 0x14f448182651745)) (q (w 0x15a42d285c11662 0x1b342b386650b7a 0x1b9c08186c10dca 0x1d0c3ab86390dea) (w 0x18e436b85a50e9a 0x1d543b0845708ba 0x136c52b4265815e 0x1d5405782650c72))) (q (q (w 0x1b9a057c7610b4a 0x1d2a132c76117e2 0x64437f82390996 0x2ae437f437382c6) (w 0x17643ac8ae109de 0xdcc31c86c10936 0x1d4c252890289b7 0x110c45985bf0556)) (q (w 0x1d0c26d85dd09da 0x1b9436b849b0e9a 0x2bc13283730c72 0x30b21b9c7610b4a) (w 0x22cc22184ed02c6 0x2bc3b083730406 0x13b2057c2650936 0x299a101c4ef1716)))) (q (q (q (w 0x2c9455d42658cb2 0x11c42784373964e 0x6160c289c489b7 0x248a2bbc8db0925) (w 0x261435685a9037a 0x16c22d4c3570bde 0x2dfa2d8c7b70da6 0x17660af815b00d6)) (q (w 0x280233dc18f1415 0x29e45ce46d3831e 0x1d0e06a8ad88dff 0x13ba055c2e90155) (w 0x2a424c474d939e 0x2274349812f0d8e 0x1d5e4d5877e8eab 0x1d66033888f0efd))) (q (q (w 0xa9446dcadb0fb1 0x132c2f5822f053a 0x273e3f782dd0f82 0x1f0411481f30c2d) (w 0x1d7c3bf812305be 0x58c2ad4a018fde 0x2812500c7ef1402 0x1dfc5008067145a)) (q (w 0x28063f7875f02c6 0x185a505c1351049 0x2c0c3bf4a2d85ba 0xa5e15e829694af) (w 0x5861f880dd02c1 0xfc60f98a2d0fdd 0x214a139c27311e1 0x2ae61528a2d944a)))))) (q (q (q (q (w 0x109651284250eb1 0x289432584a11049 0x194c53587ee9577 0x2c9e5128b038c72) (w 0xef44058b050e31 0x2c161d287c1075e 0x6a45b882710a65 0x1c6411883bb076e)) (q (w 0x8ac109807d04c2 0x1e940df81d7044e 0x1b94512883b0ff2 0x159455085b70c72) (w 0x2c9c11787c10b22 0x28f2138cabb074a 0x100c1db82f9084a 0x1f4508801f0e32))) (q (q (w 0xe741d083770eb2 0x9c428c830f066a 0x289441e883b070a 0x21142c886f50d66) (w 0x1f042c9852f131a 0x2c9c1178abb074a 0x10fc2218a3c84e3 0x28943bf888f019a)) (q (w 0xc3c18a838b102e 0x2c9c117898d108a 0x2aec138880b074a 0x81c318823a85f3) (w 0x7417f85e50be2 0x27c0ae888f0092 0x1e413086990efe 0x2bdc11583950426)))) (q (q (w 0x6fc0eb893f044e 0xec417c85190a2a 0x14bc138880b17f6 0x26342c88593108a) (w 0x20ec3fc87a51542 0x1b9437a86b3144a 0x17e437b88cf0c72 0x8bc55d83a5113a)) (w 0x4fc7c1164e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,657604719695413264),(9,29233222134314316329596796922178171858345584148490),(16,1121523315909451977),(17,29319845736440270149992480),(19,8486322025807343886504),(21,75264524574524632911257745),(23,128106460790951),(25,65289410570967669760229511),(28,1441184320109928477),(30,7969961829224621981831),(37,8117414157133615890578),(39,10403070095),(40,16175112400),(45,9150666050926625734753),(49,4543804506497413293108400376414352),(50,136904567079064),(61,968388282986668167),(66,113259563843727),(69,131951865233441),(70,114910240563337),(75,136354475212833),(79,136905371828321),(80,7248511035),(81,589388003034474113238029023974359000391706),(83,174),(85,52174511276858605917990173586556796968),(87,1116978477213294620),(88,8117414157133615882380),(89,8486470661086043586694),(90,101167352152230),(101,995394484165582994),(109,117570471175457090184601610),(126,27506087995559712257204238),(129,66528171884636),(130,1026944423991386257),(133,111230030661413576745861137),(136,30789547057169),(143,3758489632),(146,10469236763),(156,122407096840672632358789126),(157,8117378128336596975764),(158,1026944424327389391),(161,50031738830877),(166,113256207982670),(173,1288047087694594070),(174,1288047087694594062),(175,1288047087694561294),(176,7018560560291902968517781446934547),(178,10551929455767118389273),(179,123155772473377),(184,123155504037921),(186,508960090113040416),(188,9187559527530716823696),(191,1035945575932354699),(194,8486475169637500330190),(195,15033630753),(205,203417369329699),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(212,14905419600110310195234),(213,1035928528602734689),(214,95117554827398),(215,99515601338502),(217,131953543487632),(222,23757373539),(225,9187559539076260069576),(226,1324114368224616454),(227,116010826260627),(228,1121523314097250473),(229,8892371075658583056529),(232,75264524642109965081100456),(233,117659959230487),(234,1035927981128999046),(237,75264118786712700137881800),(238,277330306866150144393750085666),(240,576949579437753854169768378502),(241,8855225379884650250379),(242,1040450275608494287),(244,193138594659002634868287946758),(246,127008761110697),(247,128102769434758),(248,1292566082363932698),(250,222104301953034),(251,1441218403963764753),(254,1049465170840576134),(257,8412728728487885799577),(269,136349642866745),(270,1121528813870096557),(271,96722773211589328304013344),(272,71335109796399563205386415),(273,8523368657784717828230),(292,118210990121095),(293,3221479453),(295,1115127104275570395223909618900013957127421958),(297,68917073721255861844885649),(300,11289668611578937106450),(301,14027415695),(303,12081062034),(306,194067762184224),(307,1121528813870227632),(310,1711543786435682336),(311,12618392664777339625542),(313,8523229028602338467990),(314,9187559539074112315559),(316,7969808679346279465096),(318,136904768463029),(323,57491443542417847953778846112267059206),(326,118761685377159),(329,828762947891413043),(331,1121496924475826326),(333,571983612963129055019895357466),(345,614054529363309102598229131288),(348,833266547921461338),(352,12618608887587164897302),(353,10470162465),(355,15033663521),(356,4243215057748501389391),(361,9187559539076595646664),(384,14499591248083033849922),(387,1117025214175879373),(389,8855410050012112601245),(392,75264524642039040540368928),(393,555396320173131399113672140928788847935498),(396,63779392602162),(397,14462706763836066160646),(398,827042477460455760500823244872),(399,101167352037427),(405,8523368657782637453447),(406,8560329705974331482318),(408,896308694488260742),(416,136351656132665),(417,522476934429868064),(418,1445719259778662482),(422,1085494517279613073),(423,131951059927073),(424,175932330164280),(428,1486230763086635018),(429,10552217703737335218207),(431,287236849089221411937397956634),(433,15369764897),(435,30226244908204568376573962),(439,7707602885330361681725441530462274),(441,75264524642111064458494120),(448,238048227295280),(449,8707854109072032374924),(451,75264229494205337832972438),(454,1085492869622636697),(455,1504246261309063238),(456,1504246261309063182),(457,1504246261309030414),(459,7600707109152417374230),(468,3579078226248215167008),(479,2028478670243140771177216585777168),(485,1121528814205788361),(495,55616491367525793297227865),(498,1008923428546789520),(504,11476549658),(505,2332724718724998253256490438705158),(507,100957481194278136622710854),(508,12765561280206010277919),(510,8486475167988299972808),(514,4198949041531298524770264944992278),(515,2028471242300489109506482273075206),(519,113259898847265),(523,8892375604000712237256),(526,12987016787981905428497),(532,12618036865563303231567),(533,1540279456911474710),(534,1540279456911376406),(535,1540278906820018198),(541,557121682735447201866181959711),(554,1116976276444995614),(556,123314123386405014953541657),(559,136129065463146919050731739747913897811974),(560,27808651527885493341773846),(567,614091105974079552172769075408),(573,9187564041576979857568),(574,1585320401255989280),(575,1121521666105114777),(579,1121523314298642585),(580,74961702814824861019668632),(581,123159127375905),(585,1558296054712647754),(586,1558361475721682970),(587,1558296054712582170),(588,1558295504352788506),(593,15033122849),(599,15033663581),(601,2028478672963555933725056765018140),(606,8855473095458623422634),(607,63778184716348),(608,12618009843415447429145),(609,1562782060006227994),(610,29319845686869884500394006),(611,7018560508610361091499881717309471),(612,11585046203638290464813),(613,3959816224),(614,12322888959833724805134),(615,10551929453568162258958),(616,347),(621,1121520016703488160),(622,1585320401323098144),(623,1585320401323032608),(624,1585320401054597152),(625,10469720097),(635,85772107784223),(636,1884387),(651,196819561537571),(653,13208332681419566997542),(656,13208337187767973437478),(657,15235342503),(658,369),(661,1116978477548183583),(665,53332488683552),(666,270246216292581401),(667,2454431560583041301546289728946210),(668,15034196169),(671,931039717331005828323848421448),(673,1753174),(674,1121528813870252205),(676,1035949424760234190),(678,1288115257482666006),(679,1080992019110232232),(680,9150670557827942711496),(681,74962256293718160435437736),(685,11878752288),(693,1639371844329504812),(696,1121528812594897041),(697,1085497266527494176),(699,1589821252104241226),(703,4464548965583128100895),(704,940945655496914586780666634288),(705,549957784193497928398120931169224236531746),(707,132505983885488),(708,15033565217),(711,136904567431383),(715,63145347798261896322271409214503411743),(719,1540340479806816278),(724,1282431700738410423162823065898940926821285894),(726,299615645351229325294250188834),(727,127008090284233),(728,2434171436923296868801944423374882),(730,16443408564),(732,96768768483467),(733,4464548965585208705056),(734,4237642503471852493875556038549682849250222114),(739,114860719424482289627127837),(743,1121523865061097589),(746,132506722246861),(748,7890565457472423925014783756255249),(753,432),(754,14351864145614343323654),(755,8486466158039661658246),(756,14499438098204019736582),(757,4026990624),(758,14315123789751604543522),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,9187564043226448666831),(763,3481969),(764,3514655),(765,3547451),(766,1670901989926207548),(767,1080957378722119729),(769,1121514516997619865),(772,3514649),(773,3547417),(774,3416349),(775,9187564041576241553613),(776,3383583),(779,32989308600346),(780,1121530462063755417),(781,355801964828901393),(782,14499591230488700059682),(783,9187577558973267247304),(784,3187043),(785,3187015),(786,3579082729847909646368),(789,3689583026114675408906),(791,3350827),(793,277328793864097631546246447120),(794,94911671617163267563495468),(796,413),(797,3383607),(798,3039543),(799,2547999),(801,3547447),(802,113809252556943),(803,3383611),(804,3416379),(805,53332488618016),(807,1711434386572542012),(808,80273610948638),(811,3088705),(812,2892097),(813,3547457),(814,3219787),(815,2028448957264014187361744988487686),(816,2990435),(817,14647165200672710262850),(818,14942313105852063088706),(819,15052993570294320398402),(820,3285347),(821,12618550336945597931607),(823,69823103863554299089068166),(824,1035926881885814886),(826,409871001766641678),(827,3514703),(829,1026944424528289937),(830,4464630029828141572125),(831,4219253764885110406635521900691482),(832,284755528881373903497283764246),(833,3514711),(837,3383643),(838,27808651527870649867649038),(839,859166961513258265664530341919),(840,534855082268526168386226962446),(841,3514715),(842,1288129556637212686),(843,127558852821175),(846,1080977166776877137),(847,284753715345052483775252078606),(848,3514721),(849,1080944184179867760),(851,702641815480746012),(852,1116972981198831736),(853,10551929453568162258970),(855,8486479672687237652682),(856,123708548259985),(857,3449191),(858,3481959),(860,4169428079254035374094),(861,123157516566561),(862,1819515829424324652),(863,27808651491856696322809878),(865,113259361976353),(866,123708548317340),(867,17594266632214),(868,65289669010057027776749704),(869,3416435),(870,3449203),(872,297140974714950986839901093940),(873,8301759999028618993713),(874,247724369865023502),(876,124523824041332732282142752),(877,16175112241),(878,65289927079803932852248712),(879,1080977166776803358),(880,122408203798455938494070850),(881,27506272499040244306853919),(883,66528171753532),(884,1414180314733232157),(887,1121515068766748853),(888,1035945575999725773),(889,7785513052),(890,420),(891,424),(892,1080917242319331386),(893,1558295504352436253),(895,3568255355678995814374085643310471410817900550),(897,544999334170427496),(898,9187505493132019638479),(901,11585257889863274291250),(902,14362001441),(904,1035945575932108939),(913,657601420891791393),(914,16443449524),(919,14362787926),(929,3800425643785433899033),(930,1441218408795824169),(931,11621863147636018077725),(934,1085491219214500000),(935,85767141728284),(936,1657386792259280913),(938,409868250168680467),(939,10552051063952240721937),(946,972895730972352647),(947,116009685147786),(961,113812742217867),(962,80273879416966),(964,819754099772031030),(966,80273610948666),(968,963869287847886934),(970,80273610948698),(972,1008886590141939808),(975,1441184320109936669),(977,75264524628593670587252920),(979,100059182276637),(981,10470228001),(982,972895730905047175),(983,12618090910408166268998),(984,136351656902713),(985,113263389532303),(986,8855085727058609045534),(987,15089945614031377539106),(988,1121530463204868153),(989,11806956639305094094880),(990,846849518089030855946956030024),(991,83571004620857),(993,6510034977),(997,96218407903247),(1008,1117015867252219962),(1019,4280081524298156048416),(1021,1013428127618302105),(1031,963870381855465495),(1032,12987016787981838319633),(1033,24832032869),(1034,9187491977384999256209),(1036,1288072926217846801),(1063,8892357587952868188320),(1064,100949475365906288218857546),(1065,175929511313440),(1066,125359158403281),(1067,279807395206457740615961870370),(1068,2629919),(1069,648561780943216655),(1070,9150621011627119288416),(1071,83571004817465),(1072,4026925088),(1073,1080990368299081867),(1074,10551947470165694996502),(1075,8486497688185728516296),(1076,50583642456090),(1077,113813212225681),(1078,157783677075488),(1079,3449209),(1080,4464630029826598035485),(1081,1008859099196284955),(1082,1026940026482163865),(1083,13872496542763753201752),(1084,126450682552347),(1085,279803768687194748272108511246),(1086,8523422706478744264861),(1087,118761684885527),(1088,66528238829624),(1089,36574249208843640758485018),(1090,53332220182560),(1091,1080943081916342302),(1092,130872714015405558066536474),(1093,66527433523256),(1094,544999334170386520),(1095,17594266599438),(1096,11437499272096421175334),(1097,8412733230438581674154),(1098,8412692695292820635790),(1099,2066251526631850164238),(1100,1026937277300465809),(1101,3547423),(1102,428),(1103,30790016974870),(1104,1080949679992578107),(1105,131948911779867),(1106,55617339480852335115362330),(1107,8412683683694915035271),(1108,10551947470165694996494),(1109,1085481865579855901),(1110,8855364996965891448886),(1111,2176940997723270815758),(1112,1396182408629731366),(1113,66528171720760),(1114,175925820325936),(1115,132506722082992),(1116,118211527385238),(1117,10551803340134145040406),(1118,2629947),(1119,1121528814205984944),(1120,8523422700980246069390),(1121,1026944424662892697),(1122,1121523864993988761),(1123,1121523865665069209),(1124,116010759012502),(1125,1085491219751624864),(1126,8412683685340961161351),(1127,3481935),(1128,1085491219751575712),(1129,9187559539074112323751),(1130,4280081524296276901920),(1131,6530692400876118867997),(1132,416),(1133,8523224521154017247286),(1134,8597218666330316988459),(1135,2580767),(1136,522467590057222173),(1137,1040449725382910154),(1138,4464634531777025081376),(1139,4243016880121228558358),(1140,247724370334834713),(1141,3449175),(1142,1292580927314640918),(1143,3383639),(1144,1040432131183337622),(1145,3416445),(1146,1117015865104793657),(1147,14315123807345938333762),(1148,8296332496021207130562548075782162),(1149,34758831188952601950732314),(1150,3416411),(1151,968388282987126926),(1152,2068998919981883390543564107759622),(1153,299615645683329272013247643682),(1154,100617059246215),(1155,27808651550416138681237526),(1156,1040432130981970062),(1157,32438948806682),(1158,10469916733),(1159,7933036814229268979851),(1160,486438792501616669),(1161,13208413754460270542886),(1162,1504253408134668358),(1163,972895731307700371),(1164,118211795427475),(1165,126454307012635),(1166,3959832618),(1167,16711983288),(1168,132505983983792),(1169,63779392733266),(1170,3383667),(1171,32989308665882),(1172,66524144861216),(1173,522468138336845856),(1174,113808983597131),(1175,33853944758281041510465570),(1176,136347294523422),(1177,114859759865078811290206240),(1178,114363102060679),(1179,1666398390298755122),(1180,11585073225236054728730),(1181,29319845736439718850330655),(1182,1085492868750647503),(1183,3288653839),(1184,7969930299079226622057),(1185,436899196801646618),(1186,1666456668710273139),(1187,1085491220020134095),(1188,517946946456313882),(1189,101167351906355),(1190,68917073721256414755258518),(1191,8486470663288824971398),(1192,544997684231733304),(1193,8412710711340798935190),(1194,103371643597287042329468950),(1195,1085485721589465289),(1196,8523364137141049614489),(1197,1026944424662982860),(1198,62129386946608),(1199,1121521666642092236),(1200,100617461899411),(1201,53332219789341),(1202,136903694680169),(1203,4464621025927824343072),(1204,8486326530506415587462),(1205,1085492869623087313),(1206,136904768684244),(1207,123709555318944),(1208,788210208870621214),(1209,409860003831472150),(1210,10551929440923711389721),(1211,136904768725208),(1212,53330340937759),(1213,409845160357371918),(1214,11812552846),(1215,11812552719),(1216,48384350666774),(1217,53332421525578),(1218,2028466290842674116885172300431366),(1219,1121520016703504534),(1220,12803125869021149757472),(1221,8855450584058294812829),(1222,1121528813870252208),(1223,132505110650929),(1224,124528251687765581851000857),(1225,16174686381),(1226,10469466139),(1227,1040449725517127830),(1228,1558298803491651610),(1229,29319845736440270149648410),(1230,23576857725373137717116934),(1231,26296202859679909463449626),(1232,13577312604388730871887),(1233,508960090381312032),(1234,12987052816778052313120),(1235,11812520078),(1236,10552240221733660123158),(1237,10551893412126692392977),(1238,100616455241874),(1239,8523368657784717566090),(1240,100953275899579284265820174),(1241,1121528813870317779),(1242,66496823744058005491163275),(1243,3357573164581626568718),(1244,8486466158589753508040),(1245,1121530462130856089),(1246,127005874397233),(1247,1842027227269890082),(1248,13893034119),(1249,1441278886632980512),(1250,8486475169637500305608),(1251,96218878623889),(1252,616567892894588977933727752392),(1253,1121520017039089872),(1254,123709823778905),(1255,127001714114592),(1256,13652184952592550117458),(1257,968375087236817043),(1258,114363102011531),(1259,13208413754460270772294),(1260,8855486620552029077654),(1261,9187564043225576104141),(1262,101167352111273),(1263,3813882065300684681442640847924237334619635743),(1264,1121530463808970968),(1265,8486466158589753491531),(1266,123709555343393),(1267,1085491218744606873),(1268,12987016787981905813536),(1269,114363102503110),(1270,123615100291544634567647238),(1271,12765561280205473407007),(1272,1085492868750647441),(1273,75264118786712700272099528),(1274,175929981050912),(1275,10469744698),(1276,1040450275608510671),(1277,4280058989255642660890),(1278,1121528814205984976),(1279,10551893412126692425745),(1280,10805805170),(1281,53332421574688),(1282,10551803340134145040398),(1283,16617114724944771795730637837180223498),(1284,175933739204640),(1285,62676122460187),(1286,9187564043223428407462),(1287,2213825479221526577166),(1289,122407096840658888262115334),(1290,118761685942470),(1291,86441553801713007995387935),(1292,117657945956491),(1293,113812742193227),(1294,1026944424931295389),(1295,972894081033060438),(1296,1035941169831927838),(1297,1121528813869990061),(1298,933921),(1299,1338782651207984607975840436797446),(1300,136903359135890),(1301,14020647011079904788537),(1302,21475770424),(1303,14020043460559512240179),(1304,113810863341703),(1305,62871780292669494613074056),(1306,132506990485703),(1307,321),(1308,2028466291749552967052931537059858),(1309,33853944681719847509622818),(1311,33853944717761840547381292),(1312,68917073743773313178796185),(1313,10551929440373620023313),(1314,972895730301067417),(1315,111834013960417611940257874),(1316,517964540790104090),(1317,208914994790459),(1318,118207567044679),(1319,12765664862997775466522),(1320,8855450582408893153424),(1321,96218878451854),(1322,1292583126337929242),(1323,4206267508811152752665),(1324,9187577559523090268385),(1325,8412728726288929980573),(1326,1121521666105204940),(1327,100063678767134),(1328,9187564043226448634072),(1329,136905372664009),(1330,1121523315305160857),(1331,175925820325920),(1332,75264229494199290384801945),(1333,175925820260384),(1334,16711819465),(1335,8892357563210836279438),(1336,544988887064903712),(1337,127005875323022),(1338,12618090910408166268950),(1339,136903627759817),(1340,1441184319908610073),(1341,11409866894),(1342,4464630028177397710880),(1343,1085463728873414798),(1344,13892706443),(1345,113813011087499),(1346,8486322025257252274310),(1347,23576857725373137717157894),(1348,896312544523829383),(1349,9187564043776204480729),(1350,1085463728604979342),(1351,4464630028177330602016),(1352,16174686353),(1353,1013430876330262673),(1354,1414190210337841178),(1355,819708462119526429),(1356,1932087675817869326),(1357,1288077324264357913),(1358,544755278406032920444406988938),(1359,1932092074401251350),(1360,1121528812326477993),(1361,1040432681274695830),(1362,788210208669253766),(1363,98967590600762),(1364,9187505493130878361745),(1365,927827290380050463),(1366,1040455773166624934),(1367,960756330244685100811729256480),(1368,111830102944383027137437751),(1369,1044962121573064870),(1370,66496823744058005826723980),(1371,131948912320545),(1372,175929981550647),(1373,7651205200),(1374,68917073748281311054004381),(1375,12617969311018801094687),(1376,111230030490276790905733150),(1377,100617059221639),(1378,113260167282715),(1379,1116991675178483829),(1380,98967590600734),(1381,8412526042313250930856),(1382,53332421509152),(1383,1116976276981891161),(1384,123314123386405015691821122),(1385,1711453628428812348),(1386,14832705692),(1387,343),(1388,463919145969901590),(1389,1040432681274704047),(1390,129757808771242),(1391,65289410557456870878118033),(1392,1026944424863801489),(1393,2176940998273362272278),(1394,6510321694),(1395,1121523315976298665),(1396,1013423729169260689),(1397,1116976276444995642),(1398,684613670324084766),(1399,16443400371),(1400,1080981022584717456),(1401,2028436574840827119644608366379039),(1402,8597218685024632193230),(1403,96768768655499),(1404,8892371087199763374135),(1405,8412728725739174199456),(1406,65288783476248604570755208),(1407,111612242813070),(1408,16175112368),(1409,7650803744),(1410,891775405966237777),(1411,932341339932188702),(1412,828762948898177171),(1413,1121523862846480534),(1414,14020070494802197045277),(1415,124252129419307),(1416,1040427732398129206),(1417,616562149463711930147339354166),(1418,1035945575932084363),(1419,8265105163726017003542),(1420,7600851288121161212048),(1421,96768768712870),(1422,968375087236792473),(1423,111834788547995332696752144),(1424,684596627222290455),(1425,16644874357),(1426,124806650757288),(1427,933936),(1428,103367400792108542871592982),(1429,945838393240854617),(1430,1116992770998689846),(1431,15033147422),(1432,13872496542763753201720),(1433,8264934056631018258465),(1434,85222285762590),(1435,136903225057464),(1436,968374535332282392),(1437,968375087236792467),(1438,1040432681274720431),(1439,1085495068646301872),(1440,126450683093025),(1441,136904768422068),(1442,511804786775567017320404041085301027045410),(1443,11437499272096421175318),(1444,8264825944947636297751),(1445,1026919682631098536),(1446,100065222246433),(1447,963853886832238615),(1448,8264825958691867410464),(1449,702611573675876394),(1450,377),(1451,9664413729),(1452,117657945194519),(1453,963870386016215063),(1454,409860003831472142),(1455,810742502202146832),(1456,1085495067438088337),(1457,11437373169657520111647),(1458,1855516035516719129),(1459,11585897383967863488556),(1460,16711983320),(1461,126454038577185),(1462,284755528844462385004745580566),(1463,856711332602670283501880361034),(1464,14942313113000029519938),(1465,3579078225698459222047),(1466,15052993577442286829634),(1468,1324114368224616471),(1469,9187505493131415617696),(1470,932345739992227975),(1471,117570471193471488694116358),(1472,1121530463808970936),(1473,1121530462734844057),(1474,517963990832963606),(1475,8412728726285708402833),(1476,1026944420635943057),(1478,29319808793396580555415574),(1479,18777373921608059924081185396179214370),(1480,8412728728488490205391),(1481,100949475365900790123339790),(1482,68917073743777711762178193),(1483,14020228124089300516922),(1484,11843327642267988451354),(1485,12322933991431280402446),(1487,75264044999739703767072925),(1488,9187505493131415257245),(1490,886440030384621484793053626398),(1491,2434136767347830231678982132613144),(1492,136347495702621),(1493,9187505493131348123793),(1494,9187523509180333392056),(1495,1010265461218782103974638534688),(1496,8117288054694178029595),(1497,1711431636585504828),(1498,284755528844340787814806577166),(1499,55315034689386229911437448),(1500,12765664862997775114269),(1501,1121528812259319953),(1502,132506520920271),(1503,824254950418817166),(1504,12282290311),(1505,1116992772810154000),(1506,828762946549137542),(1507,136904768684089),(1508,824242854582894622),(1509,13651707570480413556766),(1510,1414162721943052317),(1511,12987192428367037726752),(1512,819738701105192983),(1513,1121528813870317752),(1514,100059182260251),(1515,66498483964537087903039633),(1516,15369207841),(1517,65288783476248604570755222),(1518,13825064987),(1519,136351656124446),(1520,1117024661197946937),(1521,9150404814659709632569),(1522,113648177664726846157553694),(1523,111829881506892948957519927),(1524,1441218405171912736),(1525,131951059410974),(1526,564565645203929936007949082760),(1527,1026919682966642856),(1528,1278013),(1529,3689583028863454478346),(1530,136347495161883),(1531,1116976276981882938),(1532,1022435325195247754),(1534,777456570030584208179836887080),(1535,1040450275608486038),(1536,136349642858526),(1537,2211030263823540322784191168659484),(1538,963853889651286074),(1539,9187505493128194007185),(1540,9187564043226448634056),(1541,123709890822174),(1542,1121530462734835865),(1543,1121530462129848352),(1544,136349643374625),(1545,8892344039765488967711),(1546,299616249518986732075724759071),(1547,113812742463627),(1548,12765556771658043711519),(1549,104576326557677776622018591),(1550,544997684231733273),(1551,616562149795892947707212562576),(1552,11843219555325363609622),(1553,3357573164581626568726),(1554,118207970197537),(1555,118209782186017),(1556,13892722831),(1557,13892812833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387277,get4 s2387277 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387277 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae43ec89cf0355 0x194c51287c100f2 0x84e04f884d0c72 0x2dc433284570a65) (w 0x8c41dd83b70352 0x18e432989f503ee 0x7340e781aa83ef 0x1f6415288528477)) (q (w 0x8bc109822b0476 0x1c6431c86530f82 0x2c9c04f884d03ee 0x1fe441d8a251576) (w 0x194c55c409f8f4a 0x273c2d841f78c72 0x28b43ec829f0fde 0x6fc28c8845039e))) (q (q (w 0x1c64187807d0456 0x15ec2be8b051016 0x27c42483af077a 0x20ec3d28b27045e) (w 0x1bd43598a250f82 0x27e55d86390ca6 0x164c115802f0741 0x1f041f88228805f)) (q (w 0x10fc06687568427 0x256439e4271944a 0x1f0415282b10fb2 0x11c45e942f9853a) (w 0x20c414e82f9109a 0x1b44db42f9813e 0x27aa1bbc77f05ff 0x289426543958786)))) (q (q (q (w 0x236a1dbc7ef045e 0x14bc445829d054e 0x11c439e88b7109a 0x20f4221847312b6) (w 0x205c04f8831076e 0xbe41bb42a78f82 0x202c51287ef104a 0x13ac1f08719128e)) (q (w 0x27c4188817054e 0x1bb432d8ab8854f 0x158c3ec856515a6 0x89c12d81cf0a46) (w 0xb7c27883f10426 0x10e43f78a010256 0x213450e84110ebe 0x298441285af061a))) (q (q (w 0x20f415385871242 0x205c3e0809f1062 0x15343bf4213876e 0x227412985f9019a) (w 0x88c2d78a1d07ce 0x21541bc84e70656 0x20c451287c1107a 0x84c1db8817013e)) (q (w 0x11c44e7884c84a7 0x20c451284f104b7 0xa9e1298817013e 0x139450085af14b5) (w 0x27c418883d054e 0x13b2129c253102e 0x94c04f88311402 0x132c36984ec854f))))) (q (q (q (q (w 0x27c4188a250fde 0xa9c12982131092 0x20c4512881704b6 0x28944e74213813e) (w 0x289452b4253909a 0xb744e1425b904a 0x194c12d87d9054f 0x121439e8a250c72)) (q (w 0x27c41887ef04a6 0x280436984ca84b7 0x289412d896f05f3 0x96e3f7809f1062) (w 0x194c09a86111485 0x29ac38c873d0efe 0x2804369818f031a 0x1fbc04f8831144a))) (q (q (w 0xc3420d8c0e8657 0xcac27684f114da 0x257c3f78a2505ba 0x209404f8831107a) (w 0x94c424825b0426 0xf3c3d9856284a7 0x16342c8851f07aa 0x194c308869484b7)) (q (w 0x96c2b68af905e6 0x8a40e780670fb2 0xb7c1098a25044e 0x20c4129875f0fde) (w 0x209212dc7c1013e 0x1fbc12d83f10256 0x1fbc512855b0ebe 0xcae4688a1c84b7)))) (q (q (q (w 0x28944128c2114d5 0x84c3bf80d50fde 0x20f412d838d0e7a 0x84e04f883104a6) (w 0xfc429a8b11044d 0xb743bf838d0e7a 0x1f041298213045e 0x20c412d87ef107a)) (q (w 0x1fbc3bf8a0b013e 0x94e15185ea8427 0x20c441e8a1d1219 0x126c499825b813e) (w 0x1ae450f4377944a 0x84c422877f00da 0x212419f8347060a 0x1c641e4880b07b6))) (q (q (w 0xd1e04f883107ba 0x20c451282f90fdd 0x1dfa17cc849013e 0x18e416e873d16ca) (w 0x20f43f78a01071a 0xede17c809f1062 0xedc5bd81f71099 0x27c4188303068e)) (q (w 0x23742e94347907a 0x218420d8143045e 0x96c18688250ebe 0x20f4276896f143a) (w 0x20c41098a250f82 0x63450043b7813e 0x12143f783b70777 0x20c414e82a30e7a)))))) (q (q (q (q (q (w 0x21341a38281013e 0x18e43298a2d03ee 0x230c4c8873c83ef 0x20c4512883d0886) (w 0x307439e4347813e 0x20f44af88c3109a 0x84c422809f1062 0x28c16743b78886)) (q (w 0x1fbc486812b0286 0x178c2fd8a251076 0x1dfa051c75f03ee 0x15cc3f741438e86) (w 0x20f44af8a250ada 0x27c41884ef05f2 0x26441dd873c87b7 0x13bc17c8443144a))) (q (q (w 0xf6c426809f1062 0xc0c12d42f98c72 0x213431c8861068e 0xbe4490822f144a) (w 0x120412d8860868f 0x2894490822f068e 0x96e04f883105f2 0xedc25b80a31049)) (q (w 0xbe424d825b1092 0x2c0a051c09f1062 0xedc1eb87190472 0x27c4188a251092) (w 0x50c39e425b8146 0x213c40588c3102e 0x215412d83cf07aa 0x20f422180a309d2)))) (q (q (q (w 0x84c422809f1062 0x205c18782708147 0x7cc4bf84cd0726 0x28240ec82310156) (w 0x1fbc16e84cb14ce 0xf3c1f0880b0e32 0x20c4512883b074a 0x28c1098845013e)) (q (w 0x17ec44d86390ca6 0x7dc44e86770bc6 0x299c1c6885e8287 0x289441e87ef1402) (w 0x50c27886390ca6 0x213404f88310146 0x1b94329837714c6 0x28c0a184eb0c72))) (q (q (w 0x25da04fc09f1062 0x22a441240a38a96 0x7cc11480670efe 0x8dc3f78a670156) (w 0x20ec593822f0466 0x22742fc8a250f82 0x178c2fd86390ca6 0x27e0fb809f1092)) (q (w 0x2232055c21d05cd 0x110c04f873f0b4a 0x11ba0a1c4710e72 0x1cec4b583070ada) (w 0x1cdc4ad84710286 0x2d542df414388d2 0x1754297809f0b4a 0x1cfc39b895b0886))))) (q (q (q (q (w 0x18844e841f788e2 0x82c48185ed07da 0x26fc333420b8b4a 0x9ac1058103094a) (w 0x1b3439a872b0e42 0x82e29d81df0dea 0x15a448186650b05 0x82c2ef85dd094a)) (q (w 0x169439a872b0e42 0x1bd436686390dca 0x16fc398853b03be 0x169445986390dae) (w 0x256c1b28443013e 0x1cfc0a1850d0e6e 0x50e0fb873b08e2 0x24440958989092d))) (q (q (w 0x1b9a095c2dd0952 0x1b9c04f41f785be 0x126c39482dd0e7e 0xaac51d85dc8417) (w 0x8c411a84a70dca 0x18e437388610bd6 0x27c37e87310b4a 0x13b4275816307c2)) (q (w 0x1cfc39482dd0416 0x82e2ba81430e42 0x178c32d8a670e51 0x6140b187a3053a) (w 0x1cdc4e584ed07aa 0x219a0c2c20b0286 0x82c0a1818514c6 0x251c24d88aa830b)))) (q (q (q (w 0x50c1e788cb02c6 0x251c5318a1d0e3a 0x50c39b820b030a 0x7961e781e4830b) (w 0x13ac21c84111429 0x84e46b85928417 0x1ec212dc16311ad 0x21bc2e0829d15b6)) (q (w 0x15942ed86eb014e 0x84c297825b0b22 0x27c530873f0b4a 0xc8c50e871d0e62) (w 0x13c424d81630416 0x50c0c2873709d6 0x84e1268b3c8417 0xbfc14e87b1115e))) (q (q (w 0x1b40538729026a 0x79439681630e3e 0xf8437e8143030a 0x5f445d425b8416) (w 0x1bb4393889b1672 0x1ca40668b0d10e2 0x12d4208871d087a 0x50c39f825b109e)) (q (w 0xf8437e873712d6 0x1ca20bec09f0416 0x794396871f05fe 0x82c1f086fd030a) (w 0xa740a184ed02c6 0x1cdc0be8bd314c2 0x50e3988143030a 0x229433d81230e39))))))) (q (q (q (q (q (q (w 0x1cdc17a82390dfa 0x5f638f81430e76 0x61611c81730995 0xa744a4817d0e4d) (w 0x1c743d580390246 0x194c0c286fd0cf6 0x1cec39b82dd0c72 0xe604f871f0286)) (q (w 0x50e2e082ef0b09 0x299a01cc0390e51 0x26aa0bec2dd1456 0x5e20f2c06d1362) (w 0x123418c417986f2 0x169412a86e71292 0x96e1228b608417 0x9c624e849f11ed))) (q (q (w 0xb7e383806d0f91 0xbe625a896b1741 0x10f217fc0d30071 0xf3c1cf430795de) (w 0xbfe17f8b4e8647 0x223a1a3c06d1725 0x2e24608437780ce 0x28ba1dbc8410a56)) (q (w 0x18e449388690dca 0x1614177888a8777 0x302c57043ad875a 0x1b0429d83ac87af) (w 0x215c2c043ad8c72 0xf6e17882ab055e 0xf5a1eec6670f6e 0x5cc38a43d793ce)))) (q (q (q (w 0x109645a876a87e3 0x1bf2237c2091475 0x1c7a240c70102de 0x60e240818302e6) (w 0x12061f785a51245 0x127e09a82dd059d 0x12de25385670de5 0xd5e09983570931)) (q (w 0xe420b0c12f02c1 0xa7c5fe44cd9472 0x2c6a272c1d904aa 0x2bb43c044e7847e) (w 0x145610082f489d3 0xa0c2f682d90596 0x17ec32d82a1053e 0x147e53488c48597))) (q (q (w 0x180c0798479060d 0xffa183c2bd0c32 0xfec4b6452394a2 0x1ba229ac43d07f7) (w 0x2224352454b8e8e 0x156e31284dd045e 0x15ce329863b168d 0x292a2bdc7b1023d)) (q (w 0x4fc0a745818b4a 0x232421e40b18162 0x161e1dc8b8e8b07 0x1f3a2d8c255113d) (w 0x22cc4b187b108e6 0x174e3ed87490886 0x1d24221818112c5 0xe40bd85d28303))))) (q (q (q (q (w 0x6043e7847108e6 0x12140e945d38e92 0x1a0c53a87cc8bab 0x1cbc22185db913a) (w 0x2a5c4b146038ba6 0x17543a484430f9e 0x16522e9c5d30c06 0x15e42b287d707aa)) (q (w 0xb9412585dd045e 0x22ca125c8c30a5e 0x110c2e987db0f62 0x6043e787690496) (w 0x174c3ed8b2d0b7e 0x1d2431c86d70dca 0x6f20c0c4430fa6 0x15a429f424b8c42))) (q (q (w 0x177412586b70bda 0x19a40de424b85ba 0x143c12582590c6e 0x109c19c89371246) (w 0x1b3437287870fa2 0x1b5c2df81df0dea 0x22cc15585a50c72 0x1cba125c0dd0886)) (q (w 0x26fc373425984de 0x10ac1f586670966 0x96419c824b14ea 0x11cc461872f06ca) (w 0x1f4c3e387870fa2 0x1da426981810282 0x16fc0ef889d0d06 0x22cc2d286390dae)))) (q (q (q (w 0x300c2ee41818886 0x1ec20efc5a50c9e 0x110c2db88b30302 0x1cbc5ad85da8303) (w 0x6043ed8471090a 0x293a0c0c7690886 0x28dc178424b808a 0x9be3d3874884b3)) (q (w 0x9bc3e98b890d75 0x3240a38b9484df 0xb9e10a82e685cb 0x2874030808f1481) (w 0x9bc5a6408f806e 0x230c172811684df 0x5bc3b442e580c2 0x2e1a178c26f0e4e))) (q (q (w 0x60404f4339831e 0xdda1b2c7d30672 0xb742f5437783a6 0x1ec43e282f1084f) (w 0x1cbc1878a148967 0xb7c1a383b30726 0x1c1c25a8b9f1626 0x1da43e9836509da)) (q (w 0x13b21a3c7d70302 0x42c3e484b5957a 0x18e429886c10fa6 0xd94383410b8fae) (w 0x6041a387db0216 0x42e3ea889d0cee 0x63c38381850f89 0x42e3eb87690216)))))) (q (q (q (q (q (w 0x1b0414e89650b09 0xd1e31c857b023e 0x134e27583a503c9 0x22740e985f90cee) (w 0x251c3e482df111e 0x143e383876905e2 0xbc40368b5d0f89 0x255c1bb83228a7f)) (q (w 0x1da4178853f0f92 0xd4c4f787c48647 0x227434983230f9a 0x28743e687070ed2) (w 0x1f4c0c6850f0936 0xc8e08583650302 0x42c191832b09d9 0x134a085c1810fa6))) (q (q (w 0x26ac1c681d310fa 0xbc43e983650e0e 0x1f2408581810ed2 0x74e44e86770bf2) (w 0x166c2d08269144d 0x124450986ad037a 0xe440528133003e 0x26ac4ff8b9b16ba)) (q (w 0x1f1c3c3870705be 0x19dc2fc87c905e2 0xecc37a86cd113a 0x1f5c1b287c90e0e) (w 0x14343b487cd03a6 0xbc41a3401f8216 0x604276818d0472 0x1f5c1e88707074a)))) (q (q (q (w 0x7c1e48a1d079e 0x8425940a58fa6 0x1f4c2788a5b031a 0x7c052810b0302) (w 0x2852052c09f003f 0x8fc0e8410b946a 0x1daa0e8c1b1117e 0xbca0e9cb631122)) (q (w 0xb7e15285c10cae 0xa261458b790511 0x1a9a191cb411059 0x14e20b5c79902d6) (w 0x1f32195c4171516 0x110c0c087cf1406 0x1034491418185e2 0xfbc3de434787d6))) (q (q (w 0xdde122826686cb 0x26121e4c2bf154d 0x17f4558440d8896 0x278413d8372882f) (w 0x90e121823f17a6 0x2272259c2a505e5 0xfbc18c44d3953e 0x6f4330856a8a1f)) (q (w 0x29242eb83188a73 0x14fe12a83ef1292 0x15ae30888650fd1 0x194c17982dd0fd1) (w 0x1e440b780d50ad6 0x247c2c78737053a 0x2b2440f850b181a 0x142e0dd81b9036a))))) (q (q (q (q (w 0x20645af83e100a1 0x6ec0da8bbd100a 0xcdc4eb40518372 0x22341f6859907ba) (w 0x2b1c24c8497094e 0x142427d8add06a6 0x6e433887f50f36 0x20e442081bb036a)) (q (w 0x23f437a86b300a2 0x1bdc2fb88d911e6 0x22742fc86390ca6 0x7cc04f892704a2) (w 0x1fa409a82dd0c2e 0x6e42858ac9103e 0x1fea028c1bb036a 0x5bc609873707c2))) (q (q (w 0x6d4564816317b2 0x1421eec1bb0372 0x14628385050d2e 0x27c16e813511f5) (w 0x2f8a1f6c81f0fd2 0x6d40dd829d123e 0x12145b444a78372 0xf74494406580ca)) (q (w 0x19442087d30db6 0x1f4c25383ec87bb 0x2c8c2e043ed80a2 0xc3c29486710a26) (w 0x14140dd83ef085e 0x210428381b9036a 0x27c475886f037e 0x6e43c880e5103e)))) (q (q (q (w 0x129c37a81b50376 0xfb402887d300ca 0x2cc4293883489f7 0x129c2838505158e) (w 0x6fc0dc81bb036a 0x210437a886f07da 0x13ec1ee883900ca 0xbda028c77900a2)) (q (w 0x62426540658cb2 0x2c0411782450e26 0x29c3f480511056 0x6e614e80b4836b) (w 0x6ee152844d12cd 0x16c1eec0f71585 0x268c250881e87db 0x20e43f480511056))) (q (q (w 0x1460288363036a 0x29a0dac7230f31 0x129e05b8363960e 0x2c5227dc9c10ca1) (w 0x13ea253cbc9094e 0x129e05b84a71432 0x3ee05b89c101f5 0x1bd41d188eb0b3d)) (q (w 0x29c583890900b2 0x1dc425380fb1792 0x3ee06683e9016e 0x1942253c57709bd) (w 0x2dc21987ad06c2 0x1eb43288a8301f6 0x3ec21b80b70866 0x2dc32283a281f7)))))))) (q (q (q (q (q (q (q (w 0xa74117889689f7 0x60c282cbc5044e 0x2a0c3b381a10106 0x1eb405b80cd00ce) (w 0x3ec27d80f30866 0x4d452a44fb8746 0x1c3c384850790ca 0x65420a813c8a13)) (q (w 0x49424d8b6f02a2 0x1441f484990926 0x1ac37f413d89a2 0xbdc0af815b055a) (w 0xb642f1865b1136 0x1e4c40e87310fc6 0x60c16a813d0fe6 0x4f40c18860827b))) (q (q (w 0x8bc28483a1009a 0x2a9402c80570452 0x29c05b84330f5a 0x13ec1a980f30306) (w 0x13606683e901f6 0x1d9c0d085050105 0x60c026806700a6 0x1eb407d80b7019a)) (q (w 0x13627d80f30866 0x2dc21987ad0f09 0x14e02680b70c8a 0x29ea02bc4f1030d) (w 0x14c02680770522 0x13627d805300b2 0x1345e2836109f5 0x13605b84330f5a)))) (q (q (q (w 0x134029c0b70801 0x206c28387e4809b 0x1de0f6855280b3 0xfa406684d30a85) (w 0x1360268437061e 0x129a041c18b1369 0x24d41d183a506a6 0x1284016c025005a)) (q (w 0x16409284c481f7 0x1dac15188e6827b 0x12bc09e87690e3e 0x33409f8195153a) (w 0x3e4001817107d2 0xb209ec0b706a6 0xb63ba877315ca 0x1d941d183a50279))) (q (q (w 0x2dc02680f9004a 0x285420884150612 0x14c2198437013e 0x1e342508404827b) (w 0x4fe0538c170f32 0x1e540cacc17014d 0x654328413f827e 0x4f40788589027e)) (q (w 0x14c21b80b7019a 0x1284230878c827b 0x3c432887990f2a 0x14c05b83e9019a) (w 0x1cc422f87e2827f 0x12b43f98793103a 0x1b1c325888501f6 0x33402c8011019a))))) (q (q (q (q (w 0xd4c09e807b074a 0xb421b80250746 0x2dc026813f01f2 0x130a016c3e900a6) (w 0x4d412a83f905aa 0x5ac250878d0096 0x3c432887990f2a 0xbc40b1841507d2)) (q (w 0x10dc50a8411005a 0x134029809f0866 0x1584518402d816e 0xb407c80250746) (w 0x10dc3b3804d016e 0x10dc09e878300a6 0x3f43c6402d80a6 0x1e541a98afb02c6))) (q (q (w 0x10dc1f489eb073a 0x94328806700a6 0x13602880b7005a 0xf3c1e183990979) (w 0x26bc0d081ad009a 0x14c21980b7004a 0x1584116402d805a 0xb405383a3009b)) (q (w 0x65402984370ece 0xa52016c053086e 0x95449b4053853a 0x10d4236889480b3) (w 0x14433d407b80a2 0x3e6028830c816f 0x253207dc05110e9 0x14445340fd80a2)))) (q (q (q (w 0x4fe028895a827b 0x25aa0b5c0511125 0x14444a419580a2 0x6b602889c88343) (w 0x230a0f6c05112bd 0x144006422980a2 0x1e0288006801b 0x2972148c05114c1)) (q (w 0x14442a429580a2 0xe66028847e861b 0x296a1cec0511515 0x14438243c380a2) (w 0x101602888cc8803 0x24f2219c0511181 0x144565443580a2 0x117e0288952886f))) (q (q (w 0x2b8223fc051173d 0x1445d044a780a2 0x130e0288b88897b 0x2872268c0511695) (w 0x14453744fb80a2 0x14260288a588a0b 0x2a285c05113e1 0x1443d1400b80a2)) (q (w 0xe36028838c8a27 0x412293c05115f5 0x1445f7410580a2 0x154e02888988a53) (w 0x2aa22b5c0511755 0x1445d6457780a2 0x163e02885f48af7 0x183a2cac051180d)))))) (q (q (q (q (q (w 0x144604459980a2 0xdce02883728b43 0x80a2e9c0511721 0x14423d420380a2) (w 0xf5e02883d688f7 0xbe22eac05116f5 0x14404742f980a2 0xb9602882e4811f)) (q (w 0x12d219cc0510671 0x1445f644b580a2 0xcae028832a8baf 0xe4a028c0510485) (w 0x2fac17a4243899a 0x27e40168bfe899b 0x276c2edc295005b 0x299c2728a6a8beb))) (q (q (w 0xbec60c45f785ba 0xb217dc76d05fa 0x1a4c17d42fd88e2 0xe5409f42fb913a) (w 0xe56221817c827f 0xbee3f982fb0fb9 0x17f6016830d11c5 0x2fe42e2829d1545)) (q (w 0x2acc2218c170a5e 0x73c5568327005a 0xbdc3e5815e8c07 0x682307c65b1136) (w 0x686193802d08d2 0x11a6037813302b9 0xbca268c2b509a1 0x1ff2310c15b10b2)))) (q (q (q (w 0x442312c72d1536 0x21b40ae41118472 0x170c2d381dc8c63 0x16cc07c45c38b8a) (w 0x1eac05b81828b8b 0x206a322c1870c6f 0x193e29987e512e6 0x117e25c841108bd)) (q (w 0x56a013c1b1004d 0x101c21541b183e2 0x12e644387b483e3 0x6c232ccbeb1581) (w 0x19420e41b1826a 0x5ec3cf40658312 0x6260fd80a682f7 0x2402330c0cd0865))) (q (q (w 0x112c020812f0036 0x2e1444786c709a6 0x197a332c2fb07de 0x124c24c8041122a) (w 0x114422389850cea 0x1e7232fc2fb07de 0x6760cb819d0a36 0x25b211fc23f0b21)) (q (w 0x281a28dc98d07ca 0x2c2405a466985f6 0xa2c31f815a8ce3 0x147e15e851e8517) (w 0xd3c0bb84c3105d 0x7ac08c463f8efa 0x2fc239818d0dba 0x8342f786bc83d7))))) (q (q (q (q (w 0x2a400b836b008a 0x1bec24b81450bc2 0x1a2c30688f302b6 0x12a432986550c22) (w 0xe2c44240a985f6 0x5bc39d41459302 0xdae0728ae2841b 0xb92106c63f0419)) (q (w 0x15cc3cf408f811e 0xe2e24184fa85cb 0xe9444e86770485 0xe2e1c582028487) (w 0x120e38b806d16b9 0xe2e0c6838b0969 0xec181834b0a4d 0xa2a01dc6dd03d6))) (q (q (w 0x7ae3f688a304aa 0x196c44d860b0025 0x29d434f868500d2 0x1a41e044b585f6) (w 0x198c06d867908d2 0xf0617d849d04e2 0x2293c2fb0dc1 0xbec2f7400185f6)) (q (w 0x178617d85f08ae7 0xc022f7c2fb0ccd 0xbec2f2430185f6 0x17a617d85e88bcb) (w 0x1b422f8c2fb11f1 0xbec4ef460b85f6 0x198e17d8a128c1b 0x14da333c2fb13d9)))) (q (q (q (w 0xbec51f453785f6 0x19e617d8b448ceb 0xc4a33dc2fb16e9 0xbec06d431385f6) (w 0x1a1617d8b7e81b7 0x4e21b7c2fb06dd 0xbec22c413985f6 0x16b617d85ac88b3)) (q (w 0x4a127c2fb049d 0xbec579401385f6 0xefe17d83be8d2b 0x2b4234cc2fb174d) (w 0xbec0f446a785f6 0x161e17d858683d3 0x16f235bc2fb175d 0xbec37f45bd85f6))) (q (q (w 0x16a617d85a88d73 0x176235dc2fb144d 0xbec13845d985f6 0xf6e17d83da84e3) (w 0x5720efc2fb03bd 0x1fc35142fb8c22 0xbe617c847a80ff 0xb0a0b6c16d0969)) (q (w 0x185a25ac5891826 0x8e45e146a38246 0x178c32d886105e6 0x39447686aa8d7b) (w 0x1b4e03c80a68da3 0x244a36dcaa3014d 0x2832370c951149a 0xdb420346e9839e))))))) (q (q (q (q (q (q (w 0x5144474407866a 0x1504028851a828b 0x73c03e8a8c8a37 0x2fac21246f3814e) (w 0xb0616087708dff 0x1bf203cc0791519 0x9456146fd81aa 0x6a433187e2804b)) (q (w 0x1ca40ad82ad05c6 0x132c3f3878b0ed6 0x226c430811f04d6 0x8ac11780110bc6) (w 0x9456180ef019a 0xa7418f426b839a 0x5bc39488b5123a 0x109218fc6390ca6))) (q (q (w 0x18e4329831f1802 0x58c0c187ab0b2a 0x8bc11681f304d6 0x9456180ef0456) (w 0x3dc2024025839a 0x73601280a681ef 0x11e1668047059d 0x22e3be820d0115)) (q (w 0xbd2106c0670459 0x10cc2a1426b9732 0x7ac4cf82cd819a 0x7ae45187ed04aa) (w 0x462167c0430c55 0x16cc1b9431f857a 0x1a02015c9e10056 0x126c52444058942)))) (q (q (q (w 0x1c160668b28884b 0x1b8c22584451309 0xc5416483ef02c2 0x227434986830bf2) (w 0xc5454c889c8dc7 0x1446288859c8e27 0x12ca139c2731545 0x170238ac939117a)) (q (w 0xfd44ce471783ba 0x5344cc8869008a 0xfd644e86930f1e 0x223c4b980710d75) (w 0x1aee44e85f908d2 0xa1e0ae8071050d 0xa1a38cc051014d 0xf06363815d0782))) (q (q (w 0x6c19b85e504e1 0x4bc247838f0722 0xebc1e0438f88d2 0x1a4c2fc83a70756) (w 0x75c31943c1913a 0x24a445882d705b2 0x8f42c441d78966 0x3c40188278847b)) (q (w 0x1b9c25480ae8e3b 0x2bc3ae472b8b6e 0x1cb603a80a6815f 0x1ee219807b0059) (w 0xce23b80f10065 0x29a11ec23d014d 0x181c0744735844e 0xdf404940018002))))) (q (q (q (q (w 0x1b4c04a40938136 0xc94364409b80c2 0x18402f80f9000e 0xc4146809480bf) (w 0x13c42c440e982c6 0x58c02b816301d2 0x15e0b1805681d3 0x13cc27d81470065)) (q (w 0x45c064805e8067 0x1624018871d023a 0x3a402b80f10066 0x13c4163403382c6) (w 0x1f92019c1630066 0xc404d40578f86 0x11cc07d82c70b12 0xce322803302c6))) (q (q (w 0xb0c23984fb09d9 0xd2c0b181830b12 0x2dc3d5405f8066 0x17c018809b830e) (w 0x8b40f3852880bf 0xffc01e40e98456 0x1406484ed09f6 0x18dc23980f1022e)) (q (w 0x13b201ec05f02c6 0x9e408b803d0196 0x58c31b80f108e6 0x1a01ec05f000a) (w 0x1c7408e81e7047a 0xa3412480f90126 0x17c07881170192 0x58c2c482c7030e)))) (q (q (q (w 0x90405340cb807a 0x4540638007022f 0x1624163818702c6 0x9dc0f38006822b) (w 0xa40498215022a 0x3ec078805f02c6 0xf42c481870196 0x61c0788440800f)) (q (w 0x11b41ff4029807a 0x32c0038029000a 0xdf4058803d030e 0xb1c065830d01f6) (w 0xc019803d030e 0xc3c4a0400382c6 0x19c11783930b0a 0x252003c095013a))) (q (q (w 0x31c17340298e5a 0xce02e8083029e 0x252201ec4430059 0x5a43b5405f932a) (w 0xbc402f80938e96 0x2dc04f8bf1184e 0x32e4b783e68163 0x3c645c847302c6)) (q (w 0x4564a482eb0b61 0x4d407880cd013e 0xe345ab81730e12 0x3c605881830586) (w 0x5e419985ad0f01 0x25bc27683e70936 0x3c43bb87630ed6 0xe341a7847302c6)))))) (q (q (q (q (q (w 0x3c605881830586 0xbc407988b90195 0xb0c239838d01e2 0x2c60b180b10306) (w 0xde41be8ab507fd 0x20c0da40cb8612 0x3e422f89170192 0xb1c00181630196)) (q (w 0x3c60c380f30b12 0x6d4027805514e5 0xc19780f10176 0x15621880b1067e) (w 0xbbc252879707b5 0x12fc32d86c10dca 0x178c31c88b30dce 0xb742d2808b075a))) (q (q (w 0x11e42858097013e 0x15421e844308da 0x15c2c4818701e6 0x156058848b0946) (w 0x11e404b820b013d 0xb7410540f1830e 0xbc42518057013e 0xf8c2b7802a823b)) (q (w 0x22fa0a3c37b01f2 0xc2c13d804b05ce 0x23144bb85c90192 0xb1c0c3816312da) (w 0xbbc2d8414f8162 0x14bc2a0863f12ba 0x334076809f029e 0x47404b8147074a)))) (q (q (q (w 0x15417882dd01e2 0xc19780570946 0x61c1638589067e 0x2ec1ff41478162) (w 0xf8c18480cb8196 0x25c0a3843d1366 0xb1c0c38163023a 0x3c419f8003065e)) (q (w 0x128c02a82f105ba 0x3c202ac0b100ae 0x32c22040f185ba 0x3ec23682c702c6) (w 0x8bc59940cb830e 0xa9416a804f04b2 0x424178804b0296 0x32c08680f301da))) (q (q (w 0x25c02a82c702c6 0x3ec1be830d08f2 0x452065c0b1030e 0x10e406684111762) (w 0x32404f8163087e 0x1540658a148213 0xc0da805d0212 0xbc402b8589058e)) (q (w 0x61c02a80cb148a 0x3b421f41098162 0x61c02a80cb0212 0x11742d640558162) (w 0x2f7c298888b09ae 0x1d8c3bb809700b6 0x2c61918ab702ee 0xb7425f85a30c3d))))) (q (q (q (q (w 0xb425180030162 0x9bc079831e8163 0x58c16e809f1292 0x61c09a82c70192) (w 0x119419b89128197 0x1edc1128689037e 0x185c445826903e6 0x8bc17682ef124e)) (q (w 0x29c2c2814300fa 0x1acc065809710ba 0x18e437a86c10dae 0x20a43ba882f026a) (w 0xb419180b10f2e 0xf342a980fb0806 0x128c07f83c707a6 0x10840c3858900ae))) (q (q (w 0xb0a058c055074a 0xf44065c1830716 0x162202ac0550162 0x2c60b181830ff6) (w 0x23d207dc05513c9 0x29fa084c29d163a 0x47603e85510ab2 0x2c403e804d073d)) (q (w 0x22c48981bf00aa 0xe7c1d0830f023a 0x2c437a86b300fa 0x3ec191809700aa) (w 0x175c0da404d814e 0x13418180371466 0xc0b180fb058e 0x29a026c0550162)))) (q (q (q (w 0x11b407c811d90d6 0x13402a80b108ee 0x13602a80b10136 0x191402a81630ff5) (w 0x1544182810a8137 0x42426c80068163 0x2bf40da825f00ba 0x58c18180370bae)) (q (w 0x162416380550006 0x1641784007853a 0xcbc4e28a4507d2 0x22c4468b31000e) (w 0x191402a80030162 0x227433b86d70d82 0x15942d288d90d96 0xc8c31c86e50b02))) (q (q (w 0x15c04b804d0916 0x154431f40078136 0x1c2218477111a 0x1542d285810aca) (w 0x25c02b82c70c8a 0x26c19186390dca 0x2540278032800f 0x1c04f4033813a)) (q (w 0x15c415f800c800f 0x3b405f89190232 0x27540da404d88f2 0xb4c5dd804d00b3) (w 0x1624163800314ee 0x58c26d818708f2 0xa742d882f0809b 0x2cc2e880cd01e6))))))))) (q (q (q (q (q (q (q (q (w 0xdc50a85d703fa 0x13443385490606 0x16241638003013e 0x58c26d818708f2) (w 0x28a457a88c4806f 0x3cc17885b1053a 0x11e400180b3019a 0x253c56f83fc809b)) (q (w 0x13407680bf1232 0x11e42c482c70006 0x2ec5eb404d830e 0x2fc48c843d01f2) (w 0x29dc02c809581da 0x16241638003009a 0x15c01b818708f2 0x154003816309b6))) (q (q (w 0xb9c0278098800f 0xde02e804b0106 0xca003c007013d 0x147429a403380ba) (w 0x21c47882c50ac6 0x3417382110132 0x2ec05e814904ee 0x10f421f8119006a)) (q (w 0x15400181630dba 0x2fc0768009000e 0x110c14e88808013 0x3c41784035812e) (w 0xd4026c0a71546 0x2423c80970b4a 0xdfc1ba85fd013e 0x3e402b84a300c2)))) (q (q (q (w 0x1c48c80ed09f6 0xd623b8ade8013 0x23c4027c94905e1 0xb5402b809f014e) (w 0x54c23981210172 0x2403080950296 0x3b40b1803501f2 0x2605f80071232)) (q (w 0x242c484730075 0x3094076800302c6 0x29a4027400981da 0x1d4484403592ee) (w 0x9540f980a705e2 0x25c2d2888313f6 0x128c2c48135006a 0x126c0018009036a))) (q (q (w 0x1c04f805705ba 0x8dc315403581f6 0x257448e82050b56 0xbc412a80a1097e) (w 0x126c4bb852f14d2 0x2adc36f877705ba 0x1dd437380970b42 0x128c02b82dd006a)) (q (w 0xc00481b5007e 0xb404f85af0936 0xffa01ac0fb000e 0x3340a9843d0192) (w 0x58c4a4811505aa 0xcc083843c8077 0x48404180c907fe 0x58c28f82f10076))))) (q (q (q (q (w 0x6d402e805700aa 0x162416380030012 0xce00380fb006a 0x4dc0cb801d0001) (w 0xec4588b47026a 0x10841788255054a 0x17401f805701fe 0xb1c0018009036a)) (q (w 0x178c32180350b12 0xda000c0fb0946 0x32408c804b04ee 0x58c079843d07fe) (w 0x6d42c482c700aa 0xd4001800901f6 0xcc0008096806b 0x604f803501f6))) (q (q (w 0x11cc08681130099 0x1c02a81630052 0x6d402e84a300ae 0x162416380030012) (w 0x6322800108e6 0xe5e1817317bd 0x9b41d5840b0c15 0x280c5d983bb0b76)) (q (w 0x250c16e84a1159a 0x18e432988d911e6 0x1b1c43f8868800f 0xa62b981f48013) (w 0x1a9c216833509c1 0x199a019c4ad0cf6 0xab4533403580e2 0x194c2f78a790be6)))) (q (q (q (w 0x2194230861106d2 0x6c201bc0d50a0e 0x184416c86530a2a 0x1e5c0c38865006e) (w 0xde3ba80d51052 0x29a01dc1c9014d 0x99423e403f839e 0x13e59e80a6809b)) (q (w 0x6c020836d03e1 0x223c2998683066a 0x206c44e89810d8e 0x2e143c9881d162e) (w 0x200c3c7840680ab 0x6c0a28533110a 0x10ac363888f0082 0xca02cc89d0d06))) (q (q (w 0x1e4c40e881b0bc2 0x104350864f091a 0x6c363842b015a 0x223c44e8683085a) (w 0x200402c842c80bb 0x16644e8ad90d06 0x16440381451059 0x1d655080a680b3)) (q (w 0x9c2041c4050fc5 0x1ebc19a83650c46 0x227429988850d06 0x1dbc1648772810f) (w 0x260204cc7710ef6 0x1f9202cc0591442 0x12438940838106 0x10a41f9806f02ba)))))) (q (q (q (q (q (w 0x23ac46789150756 0x14cc44280e31136 0x2b642f186f50dee 0x21cc40d4049862a) (w 0x27617484e48137 0x96a056c2bf17b5 0xda430640b18a82 0x2ee42889e9075e)) (q (w 0x2f63f187e11405 0x17940f482710839 0x37407185e081e3 0x21c33289430d4e) (w 0x1e1c02487c8810f 0x3ee07287d101ca 0x3fe40381751085 0x1bd4359819d0091))) (q (q (w 0x16407d80fe8093 0x1fb4241877c80b3 0x6143f140fb9046 0x17da07fc7730e1e) (w 0x236432486390ca6 0x4262f4831a820f 0x2943e68bb90e91 0x55421284f28217)) (q (w 0x58c3d784d30886 0x4361f7889d0d06 0x1d22089c4fb09e5 0xb7433e8715014a) (w 0x4de2d2835e8233 0x2f54043824b16b9 0x227434987cf0f8a 0xfbc46c86cb0336)))) (q (q (q (w 0x1aac332809a810f 0x204c0cd808701ca 0x227446c85f90d96 0x2a8a043c72f07de) (w 0x2cbc4d140e981d2 0x51e15e8ada828b 0x132a0a4c4cb0fc9 0x2e409d414b97d6)) (q (w 0x73c13980e88173 0x192c1c4849681d3 0x5e6158817a829f 0x574066806701d1) (w 0x5ee44e85f90d8e 0x2d4422180f30b05 0x1fc405e84a11406 0x5ec04d81cf026a))) (q (q (w 0x2f43dd87e2817b 0x1c5a05ec5e30cb6 0x27d408f89a505c6 0xd043f884b30b4a) (w 0x26c09a8bd50f16 0x178c32d889d0d42 0x53a0cbc6390dae 0x22742fc815d0942)) (q (w 0x20cc5f487ce829f 0x14340cb814f0fca 0x196c46c88fd0aea 0x7920cbc0bd0bc6) (w 0x203c1d881b18886 0x81c2d881d70b86 0xa944d282550966 0x1f8c41387cd0d2a))))) (q (q (q (q (w 0x65c3c9881d1036 0x17e42ba850d017a 0x196c44e86a10cee 0x18e436b85e30c86) (w 0x120454a8538817b 0x4d424c83550b02 0x128c02b809707de 0x143405e80010e1a)) (q (w 0x23cc47e86490aea 0x2f604f80a711b2 0x1704171846303b9 0x86c2f5811f1166) (w 0x18e436b878b0e52 0x2e5a0cbc7f10b4a 0x27d40cb838d17e2 0x178c46c865b11e6))) (q (q (w 0x2f42ba850d0fe2 0x1f6c16e89388393 0x7643e88bf283af 0x17c5a985eb04a2) (w 0x19245f8870b10c2 0xe3417f41dd91b2 0x1bc4b981dd014a 0x19c05380e916ba)) (q (w 0x7244b98b5d019a 0x110c26341c9817a 0x13c447e86830936 0xf8446c889d09de) (w 0x58c000870d096a 0xa6a0e4c0bd0392 0x72404f41dd819a 0xd441c68bd08393)))) (q (q (q (w 0x1f3412a82a5113e 0x79e2f1865b0fc6 0x4941c687bf14cd 0x178c32d87e302f6) (w 0xe3439841f1814e 0x79a0fac4e302de 0x15320f3c1f503e2 0x27a0f8c12503ba)) (q (w 0x2f40e4882703ce 0x3a404289ac817b 0x7264648b2a810b 0x308c24f829d0425) (w 0x79e43286130c92 0x13420fec2dd0e29 0x72c56d8227138e 0x79a0e5c245039e))) (q (q (w 0x77609a82dd03ba 0x1cc456782b114f9 0x83450741e7904e 0x68c11780cd03f6) (w 0x2cf456d8aa30ce2 0x7ee0e782b9120a 0x23cc0ef814103e1 0x1954231845b0c22)) (q (w 0xac453388e50ca6 0xb740fd873103ce 0x20740e784e70b4a 0x128a0a0c8270fc6) (w 0x19c33041e783ea 0x7ee0bd80a683e3 0x29a102c0bd17ba 0x180c3f041dd83ba))))))) (q (q (q (q (q (q (w 0x4d404d87f11406 0x29c31c86d702f6 0x27d40cb4207840a 0x49409a838b0fe2) (w 0x196c2ba850d02f6 0x81410380a70bc6 0xf601e8542832f 0x1f7c4068be90f91)) (q (w 0x1fc41a088b2840b 0x25cc0f88b5c840f 0xb4221820703e3 0x1d2c1c58aea8417) (w 0x42c37d8abf142e 0x82c2a1808707de 0x17e4341865b040a 0x236444e85e311fa))) (q (q (w 0x42e05e850d032e 0xb320cbc67f0741 0x22a44328a1700ce 0x1f6c0eb864d0bf2) (w 0x67c55641d7826a 0x42e085809e840b 0x82e0928bf10c41 0x14bc53586570b7d)) (q (w 0x16942c8858b045e 0x29ac4c785be841b 0x1bb4375865b10de 0xb7410685650bba) (w 0x504053420d8b4a 0x109a0a0c10b013e 0x209c0a087cd054a 0x2aaa085c10b0fc6)))) (q (q (q (w 0x506207848b071a 0x42c0a086f30969 0xb7409b4211817a 0x1c3402b80970136) (w 0x305209bc1770002 0x13bc60887290936 0x58c0b78137020a 0xf4c0f380010e1a)) (q (w 0xbc405e8141096a 0x2f604f810b0422 0x19dc053838f02f5 0x5d444e864b0bf2) (w 0x1f7c3f287ed075e 0x42e3f187e70f16 0x150c07981cf0391 0x5d45388acf014e))) (q (q (w 0x209c411881b075e 0x2f408581dd0ffe 0x1fb41d78acc8217 0x17b209bc7df0fca) (w 0xb5c021823701b6 0x1a545ae897305b2 0x212c12a89271216 0x4d441f87a90fb6)) (q (w 0xffc20a804a82f7 0x62c21e85af012a 0x2274349814e8097 0x7f43e44095826a) (w 0x4d404a814f901a 0x25605e810b026e 0x24a40378237049d 0xa2c16c80e116ba))))) (q (q (q (q (w 0x20cc41782550e2a 0x1f3c47a87971052 0x4dc09a80951002 0x12a04ac10b017a) (w 0x1c3c24d80cd05aa 0x227c2f583510a86 0x8e43258443159e 0x95415281bb0cb6)) (q (w 0x178c49483af02ea 0x209c411881b0f9a 0x42c04a87ff0fc6 0x12442d4404b817a) (w 0x1d441c88015067a 0x8e41d980891356 0x4bc31c86c100da 0x167427a8076802b))) (q (q (w 0x4bc14086bb014e 0x2514478408983f6 0x22406680a700ee 0x196c36585a513ea) (w 0x1f7c3f885e311b2 0x2260ee80bd0f16 0xc74081848f0d8d 0x15f42bc852701b6)) (q (w 0x6a42f6866d0a76 0xb844df84b70b82 0x1b5c23482070b4a 0x17e433b8233046e) (w 0x227449486390bd6 0x1fc43e283410fda 0x2563f3878b0fbe 0x25409a81fd0fad)))) (q (q (q (w 0x42e28680bd0112 0xb744a4801f0e55 0x25409a817b0216 0x143405e804b0112) (w 0x22404a8135029e 0x1f8a025c0bd0a1a 0x2262f1865b054e 0x196c0448be90f99)) (q (w 0x12c3f188270bc6 0x8e41de86d88097 0x86c5fb80128113 0x19c2a1807b0e52) (w 0xe14286888f0cca 0x17e4304878b0fce 0x4e2f1865b113a 0x334053807d01d1))) (q (q (w 0x22438481330026 0x1f940fd87f10c72 0x6cc05a40138fda 0x29c14e81cf15b6) (w 0x1ee3f687090222 0x1dc03e855f1211 0x256053808995d2 0x2f43f1801300f6)) (q (w 0xd6c07440138096 0x18c432980670c22 0xa9a03dc13505ee 0x4c074c5e30cb6) (w 0x7ac0338b5c8027 0x2f43eb87ed17c2 0x1f92085c0130096 0x7c43f8834112ce)))))) (q (q (q (q (q (w 0x1434043802d0886 0x42c009804b070a 0xa9401e8966826f 0x208c40d87cd0376) (w 0x12c05e8137104e 0x75c3f8403d8026 0xb4193813e826f 0x126c0c78a92827f)) (q (w 0x3943688907024a 0xd4c187854307de 0x1f457483a10342 0x29c088870907a2) (w 0xf408587c50682 0x1d220a7c04b0026 0x6842a18a17003e 0x1af444d806705b6))) (q (q (w 0x46200fc5e316ba 0x1f40d0854307de 0x53c09a801f014e 0x4c025810b026e) (w 0x444411401f807a 0x68440788e68217 0x29c085870f00fa 0x1f8c41387cd054a)) (q (w 0x12c009803d003e 0x2f40454013817a 0x19a4269401f8026 0x13d45238347019a) (w 0x29c000870d00ee 0x5dc4148797007b 0xbc407281148097 0x12641ab83550096)))) (q (q (q (w 0x1a0c34986cb02c2 0x227446c8a491136 0x128c04d83ef0bc6 0x1c3405e848b00ae) (w 0x12e009800102ee 0x149c2b983170f5d 0x5841ab81bd0d5a 0x1a4c2d28481096e)) (q (w 0x178c44e889b0d06 0x1f9c3c587df0fe2 0xd5c01e410b87de 0x178c44d86c302c2) (w 0x2364365819b0d06 0x2274349849906d2 0x43868a4907de 0x13d4240403d826a))) (q (q (w 0xedc08cc0a700ee 0x23643658813007a 0x7c025810b017a 0x143400980010e1a) (w 0x2d5c2618730807b 0x4c0b7803d09c6 0x4d408a403d8096 0x438680e50216)) (q (w 0x209c15285b08097 0xbc4072804b0fc6 0x1c34286801f007a 0x1c3200fc0130002) (w 0xf604b80010232 0x1a0c03e859f0745 0x126432080a706a6 0x23d4072868f168e))))) (q (q (q (q (w 0x26c1f7803d05e2 0x15c04b84a30b12 0x40bb870d017a 0x60a01ec01f0026) (w 0x30ac05380890716 0x4c01e801f017a 0x1c2408287288097 0x2d1c31e8b1e8113)) (q (w 0x954000870d0006 0xc84089400385e2 0x1f40cb83a10886 0x4d4053800307a2) (w 0xbc4072874f0112 0x1c340b183ef0096 0x40b7816902e6 0xf400f83850026))) (q (q (w 0x2d5c08287308007 0x5bc00f803d0006 0x1fb2001c09f0026 0x20403f401383ba) (w 0x114422383be803f 0x12e0e78084807b 0x1fe1d384ad09bd 0xaa42f984590d6d)) (q (w 0x19dc0d8408580fe 0x178c44e88851136 0x41648280a6817b 0x93a03bc077014d) (w 0x8cc11b806f00e2 0x29a038c695111e 0x94433c410b8396 0x21844de85ea8227)))) (q (q (q (w 0x2f61d880bc822b 0x46627f85011341 0xbc447a80e50b61 0x4de00080570e1a) (w 0x29c0e786711789 0x223c01a86c6829f 0x12e02580a6806b 0x60a0bac0cd111d)) (q (w 0x5ee0b1838b1526 0x5420cbc2db0d45 0x3dc0d540c98192 0x6fc14e86e081ef) (w 0x253c05988c9038e 0x19741ac41a187ba 0x7a403987550c02 0x1a1440e85ec80e7))) (q (q (w 0xda454341b1826a 0x5c5248c1b01ba 0x1a14037815c8377 0x17ac16b85ed01b6) (w 0x274119823701c2 0xfb43ed869500e2 0x203405d80a70a86 0x1fc442387a9107e)) (q (w 0x17e431c869b1096 0x17ec44e86830cee 0x8e4032409d8bc6 0x1774157892e80cb) (w 0x299c26589f50bbe 0x1e5c41985a505ba 0x4d41dd41bd8fca 0x1fc416e88271752)))))))) (q (q (q (q (q (q (w 0x115c22e836e838f 0x1b942508acd1406 0x1f9c2d287e30c72 0x8243c98a3a8393) (w 0x177425f82af095a 0x132c53389f50afe 0x1b9432985a505ba 0x6f40e381c90c72)) (q (w 0x15d431c86530dca 0x23cc2cb849e837b 0x194c32a86470d16 0xabc31541c785ba) (w 0x1f44021820113ea 0x7f44fd81c71256 0x4d42508bb511aa 0x17020e4c2dd0b4a))) (q (q (w 0x1b9422b845d0b7a 0x18e444686c10dae 0x1fb43f585310b4a 0x72e3f3878b0fe2) (w 0x8bc04e8b7d00b5 0x132c25080a70fb6 0x20fc42589a3020e 0x20844468822813b)) (q (w 0xfb405341cf8fee 0x41c3e641d78006 0x75c0e481e7903a 0xb740e7844d0a86) (w 0x72c001809d0b4a 0x150a04ec1bd0006 0x1ccc12681c9963a 0xaac1588bfd0cf2)))) (q (q (q (w 0x17ec11b8409053a 0x1b9c2f587cf0dae 0xb7c31c85e30996 0x223429882dd0e06) (w 0x20cc416882f0b4a 0x2743f287971052 0x1ce204ec003037a 0x5720dec75b071a)) (q (w 0x33c35c857300d2 0x17b431985d901a2 0xb3c50240cf8352 0x34644e85f9032e) (w 0x10c00b82570051 0x28145e681990402 0x22742fc81971176 0x33a014c5e30bf6))) (q (q (w 0x17e409a82d10402 0xb742f185fb113a 0x29e453384cb03b2 0x209c021c6390ca6) (w 0xa43b0838d0e7e 0x20fc3d487f10996 0xda41c8415d8aea 0x1f7c2b2806d0206)) (q (w 0x2cfc2c68709074a 0x14bc29b83390b26 0xb8c117844308b6 0x47c45985c117e2) (w 0x27410d87290bd6 0x169444e86770dae 0x1e2c31c865313ea 0x11ba081c0030fd6))))) (q (q (q (q (w 0x1b9c2ee82af0962 0x2fc43a585eb10c2 0x15d43c58103071a 0x5744fa85a50dca) (w 0x40e31c8653013a 0x163451d852f0a2d 0x15941048371037a 0x8bc0ec80290562)) (q (w 0x132c53386e70bba 0x16944fa810305ba 0x194c37286b302ba 0x15d400186390dea) (w 0x15941a14103813a 0x6664e6820c82bb 0x33e0ec82a9019d 0x150c4ba8135104d))) (q (q (w 0xaa45fe824d1676 0x178c2fd87f1107e 0x1aa42f5829d03b2 0x29c012822f0b72) (w 0x249c24d8bb0837b 0x2fc128826d011e 0x6f439f82b301d6 0x63c01285b90d52)) (q (w 0xa408380af0fb6 0x61438d80a7107e 0x8bc31c86e50ca6 0x8cc16e85eb03b2) (w 0x17e442587f10996 0x6fc1494025913a 0xc3c1f48913126e 0x150c0798a45087a)))) (q (q (q (w 0x159c2b481a90a4e 0xa741a0821b055e 0x1b342e0870313ea 0x110c32986d70d66) (w 0x223431c86f50a62 0x1f9c3c587eb0fda 0x149c2a1408f8b4a 0x1ce401c88770352)) (q (w 0x7220c2c73b0e42 0x2ff42df824d0a4e 0x210c3ce85790352 0x6f6104850105ba) (w 0x7220e5c7a11475 0x145c204824d0cf2 0x72c298887717fa 0xa405780a5037a))) (q (q (w 0x17ec37a86b30dae 0xa9414e81d90bc6 0xdc428085eb0556 0x1b942ee82090dce) (w 0x942d282dd0c72 0xdc410481850996 0xaac15885dd0a02 0x1b9c36b86e503b2)) (q (w 0x169431c84cb0bd6 0x274012808f05ba 0x3e2012c0030206 0x93a047c55311fe) (w 0x1a5403782370466 0x2be14e88a4813b 0x17aa012c025013d 0x40e16e80af815e)))))) (q (q (q (w 0x128450184430011 0x194c05482fa8013 0x1e2c5f8874b05e6 0x6ac04080f68153) (w 0xce2f980328103 0x12845c6892d0d7d 0x2ca4071865e81ef 0x17e4164831502c2)) (q (w 0x227434986830cee 0x25a44b080b8830b 0x6d403e80bf01d6 0x40b187110bce) (w 0x27042c482c7030e 0x293c1a981850916 0x227452486930936 0x25c0018323026e))) (q (q (w 0x1c340bb88290f2e 0x128c04d80250002 0x209a04bc02502ee 0x77a05cc8471652) (w 0x21e459487e305ba 0x255405c8451088e 0x5a4386815517ba 0x1a0c31c86e502ee)) (q (w 0x1bd43668813113a 0x55c12140b98002 0x584164810d0812 0x203418a8a491652) (w 0x1c343d48847104e 0x227434986830bf2 0x437a86cd1026 0x17f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761313),(1,16644890655),(3,3579078221300412710938),(4,7932536850888888934426),(5,810744151738220686),(6,98967590600851),(7,657604719695413264),(9,72544072396860114862342175),(10,249954599371508231792201499538604776944402607640895505),(15,8855369496720516964464),(16,1121523315909451977),(17,29319845736440270149992480),(18,16643260447),(19,1035927981665935533),(20,4243016876271394349085),(21,5050916748231637524401333480923281),(22,127008090284239),(23,72845455409661261185933454),(25,3925396677836655088054450298094702778544029718),(26,123615579906890551083130902),(27,37221467045949393310512099543371702297),(28,123709487775768),(29,136904701427881),(30,2454419179067212780406520760860688),(31,15503646887),(33,277328795302988699793770143769),(35,1414163272303001611),(36,38217637610966626105426624176464330783),(37,1040444775902396560),(38,3579078226248215232544),(39,127005942538418),(40,9187564043225642967215),(41,100617260679225),(42,554661819374347247366963453974),(43,15032860705),(44,326709292092749578780713339725052121448479),(45,9150666050926625734753),(46,8264537709619991273494),(47,702624767815409719),(49,4543804506497413293108400376414352),(50,508960090381287441),(56,2292159897098957734867316498489366),(57,15121550668179665906149640431900639238),(58,136905372598441),(59,1117024664487215287),(60,1085463728604979335),(61,4685689757391776498417037220249631),(63,1585320400450592800),(64,69521167660138612577476705),(65,67704089045920786837405718),(66,58488060295680909584238072413102014489),(67,4543789644565156320741616764846111),(68,1013423719504347152),(69,16107044897),(70,114910240563337),(71,7933054828629254611086),(73,10469457953),(74,74962256293717612290302097),(75,136354475171871),(76,8486466157484066930718),(77,123151745015835),(78,18777373877034661764033056755624828934),(79,114),(80,7248511035),(81,1121528813199229129),(82,123707273224246),(83,174),(84,386271145537556516367417729050),(85,1121528813870096564),(86,75263602079690012673384598),(87,6751778579393078878234),(88,9187564043225038971025),(89,8486470661086043586694),(90,101167352152230),(91,123709487816849),(92,74961887246185662597292059),(93,32156849903345165088018794460827794744876292374559),(94,7932536844291819167761),(95,5030607102133363492441810746466330),(100,66498779238543056822280332),(101,123708950839329),(103,3568508533403877584291258048453810557666189337),(104,247605841431574934801929723933),(109,14351814606019314769930),(116,127005874413600),(120,32154296149512646684405254918499236385674999447558),(123,512550096709821963447423983638),(124,14228750536),(125,1080943082922958880),(126,8302003222551797006486),(127,9664602202),(129,824191169549557786),(130,12282175623),(131,517968936688869408),(132,252563344724350982228952563718),(133,1085494516071473297),(136,62126165319697),(137,4192704813265485580618126724964089652291371042),(138,127005874421792),(139,11879653521),(140,1657386792058101839),(142,13893214353),(143,3758489632),(146,10469236763),(149,72845454887184322930147357),(156,14942272559708702466054),(157,8117378128336596975764),(158,968386083359498375),(159,127008694264015),(160,1085480765128712223),(161,931042135182645058132087799841),(162,8264650305110045622302),(163,9187518980838405824665),(164,123151745155104),(165,1080943079365804062),(166,113256207982670),(167,1040432681274392710),(173,1288047087694594070),(174,1067416887388209184),(175,1288047087694561294),(178,10551929455767118389273),(179,123155772473377),(181,1017932827026137258),(182,156546505979496182316982617608320452837393),(184,123155504037921),(186,83015275634702),(188,1441218405171699737),(189,1013430876330237985),(190,114859759901112006355673120),(191,1035945575932354699),(192,119309226369078),(193,10201727009),(194,2454456319384417372527687511588895),(195,15033630753),(196,1400971),(202,132506252378321),(203,32438411845661),(204,596755109130410823075322355744),(205,203417369329699),(206,1612415116274950179),(207,91819019944070),(208,59487618297960308521363088808440897639),(209,98416089710726),(210,124804368777350),(212,14905419600110310195234),(213,1035928528602734689),(214,75264635363109005894017224),(215,99515601338502),(216,146092642294823503782681468934),(217,131953543487632),(218,1008886590141939745),(220,100617394896953),(221,470969905316932940674351465084489188958223),(225,9187559539076260069576),(226,1324114368224616454),(227,97020540212110691964248095),(230,15100993671),(232,75264524664630714949877933),(233,11437499287489583964198),(234,1035927981128999046),(237,75264118786712700137881800),(238,8523219970817360396319),(240,576949579437753854169768378502),(241,8855225379884650250379),(242,6775032974612055878588697816588305),(243,819718360140308512),(246,136904298930380),(247,128102769434758),(250,1085491211294482463),(251,544998783004925981),(257,1013430876330262681),(258,69823804979453880693768326),(261,702592330343112726),(270,1121528813870096557),(271,96722773211589328304013344),(272,71335109796399563205386415),(273,8523368657784717828230),(276,123709622419609),(285,824254950284402785),(286,123157181997089),(287,1085497266528444589),(297,32989040082969),(307,1121528813870227632),(309,34758831188952051725107226),(314,9187559539074112315559),(318,136904768463029),(323,3858418221483236265264885407569734608315736090),(324,93702598165047054264844328),(325,16926990841650492131721238),(328,1121528813870358744),(330,136903762043084),(331,1121496924475826326),(352,12618608891993197363222),(353,10470162465),(355,15033663521),(357,71952335094390630085134960507564015639),(361,9187559539076595646664),(370,34758794281953104350126102),(371,12685050033),(376,12214255649),(380,1121528813467205789),(382,1121523315909517519),(384,1769969634775760968),(387,136903627563161),(392,75264524642039040540368928),(393,67797402364884203993368181265721294858),(396,63779392602162),(401,126458870415393),(405,1121528813937467609),(406,8560329705974331482318),(408,896308694488260742),(417,522476934429868064),(418,1445719259778662482),(422,1085494517279613073),(433,113809252540446),(435,30226244908204568376573962),(437,26296313540144351720759325),(441,9187564043223227007144),(443,9187564043224904753297),(448,238048227295280),(449,8707854109072032374924),(451,75264229494205337832972438),(453,123708950945945),(454,132506251927705),(458,114859759901043836433424416),(459,7600707109152417374230),(460,136903761952921),(462,1121528813937500377),(468,3579078226248215167008),(470,4464621020979418177569),(477,4243165518150721036314),(480,156546506101198065766588267816342144671770),(481,1013428677374443677),(484,9187311809207695777850),(485,1121528814205788361),(491,8892344041415361306654),(493,63145794518835847095676069033267298338),(494,118209782341767),(495,55616491367525793297227865),(498,1008923428546789520),(504,1035907085977788447),(506,4178461133881088529195087310217222),(507,100957481194278136622710854),(508,12765561280206010277919),(509,9187523502582592594067),(510,8486475167988299972808),(512,1121520016837714127),(518,136129065503743931046839593349617379590150),(523,299616249518986732075791900727),(535,1540278906820018198),(537,1040449725315334286),(538,132505379938511),(539,810744701695393960),(541,557121682735447201866181959711),(554,1116976276444995614),(564,10551947481160811274251),(573,1121528813467697312),(575,9187491980133442781341),(579,1121523314298642585),(580,74961702814824861019668632),(581,123159127375905),(585,1558296054712647754),(586,1558361475721682970),(591,1414180314733232159),(593,15033122849),(595,123709823328401),(599,15033663581),(602,132500815093791),(604,1080943081915940894),(606,1121520016233332893),(608,12618009843415447429145),(609,123705595469969),(610,29319845686869884500394006),(612,11585046203638290464813),(613,3959816224),(614,11806997150253545947166),(615,10551929453568162258958),(617,47834259308566),(621,1121520016703488160),(622,1585320401323098144),(623,1585320401323032608),(627,132502896615590),(628,1116976276981882910),(635,85772107784223),(636,1884387),(642,1085466477988216974),(644,1121530463808970977),(645,132505379938449),(647,522480784801194034),(648,111829918476949987696984103),(649,9187564034978970435768),(653,616566985868155845438965407888),(656,13208337187767973437478),(657,8855450581309045489808),(658,369),(660,98967926169768),(661,1116978477548183583),(671,4243161012352003268634),(673,1753174),(674,1121528813870252205),(677,3394610782212584783901),(678,1288115257482666006),(679,1080992019110232232),(685,3549773284930045095102916887576602),(693,1121520016166199441),(697,1823976541990764550),(699,1121520015696437393),(701,1121523865665241272),(707,279804675603033005058632851490),(708,15033565217),(711,1121528813870391503),(714,1121520013012082833),(716,1121528812729393357),(720,1121528813870358728),(730,16443408564),(732,96768768483467),(734,517290344662091368881293461737021832110114),(738,1121531011081502901),(739,114860719424482289627127837),(743,1121523865061097589),(745,1013430876934668495),(746,1121520016233693344),(749,1121523315238363340),(752,1841990940500246534),(753,432),(754,1751918947952836614),(755,8486466158039661658246),(756,1769933346462318598),(757,4026990624),(759,1837523629186318408),(760,1012735900393213761052850970642),(761,15089887040847405711394),(762,1121528813870309583),(764,3514655),(765,3547451),(767,1080957378722119729),(774,465561775549399985527666119131376627499039),(775,130872677081337733121826838),(776,3383583),(780,1121530462063755417),(781,355801964828901393),(782,14499591230488700059682),(786,86446092236734625036361754),(791,3350827),(793,277328793864097631546246447120),(794,94911671617163267563495468),(796,413),(797,3383607),(801,3547447),(803,3383611),(804,3416379),(805,53332488618016),(808,80273610948638),(812,13577884581332616077342),(813,3547457),(814,3219787),(815,31608697296444705490859237808514012121835503763462),(817,14942272545964605792262),(820,2028456387322359838346022978994186),(821,12618550336945597931607),(823,69823103863554299089068166),(824,101167352037523),(826,4132561611054912176172),(827,3514703),(832,284755528881373903497283764246),(833,3514711),(837,3383643),(838,27808651527870649867649038),(840,534855082268526168386226962446),(841,3514715),(842,247611886318976968973818789919),(843,127558852821175),(844,297135835857889432578000748568),(846,1080977166776877137),(847,284753715345052483775252078606),(848,3514721),(851,15052993577442018517068),(853,10551929453568162258970),(855,8486479672687237652682),(856,123708548259985),(857,3449191),(858,3481959),(866,123708548317340),(867,17594266632214),(869,3416435),(870,3449203),(874,247724369865023502),(877,127005942538390),(881,19109741775214669460946880811434762246),(884,9187564043223428407471),(887,1121515068766748853),(888,1035945575999725773),(889,1085494517682331793),(890,420),(891,424),(892,1080917242319331386),(894,5608458764584881414160),(895,1441283831818027038),(897,544999334170427496),(898,103368729011731642826022991),(902,14362001441),(906,36574249064727902658232346),(908,1121528813870317745),(913,657601420891791393),(914,16443449524),(918,9731956875),(919,14362787926),(922,11812552870),(930,1441218408795824169),(934,1085491219214500000),(936,1657386792259280913),(946,972895730972352647),(962,80273879416966),(964,819754099772031030),(966,80273610948666),(970,80273610948698),(972,1008886590141939808),(975,1441184320109936669),(981,10470228001),(983,12618090910408166268998),(988,1121530463204868153),(1032,12987016787981838319633),(1033,24832032869),(1034,9187491977384999256209),(1069,648561780943216655),(1072,4026925088),(1073,1080990368299081867),(1083,13872496542763753201752),(1084,126450682552347),(1085,279803768687194748272108511246),(1088,66528238829624),(1090,53332220182560),(1093,66527433523256),(1094,544999334170386520),(1095,17594266599438),(1096,11437499272096421175334),(1099,2066251526631850164238),(1101,3547423),(1102,428),(1103,30790016974870),(1104,1080949679992578107),(1105,131948911779867),(1106,55617339480852335115362330),(1108,10551947470165694996494),(1110,8855364996965891448886),(1112,1396182408629731366),(1115,132506722082992),(1119,1121528814205984944),(1123,1121523865665069209),(1124,116010759012502),(1125,1085491219751624864),(1127,3481935),(1129,9187559539074112323751),(1132,416),(1135,2580767),(1136,522467590057222173),(1139,4243016880121228558358),(1140,247724370334834713),(1141,3449175),(1143,3383639),(1145,3416445),(1150,3416411),(1159,7933036814229268979851),(1163,972895731307700371),(1164,118211795427475),(1165,126454307012635),(1166,3959832618),(1170,3383667),(1171,32989308665882),(1173,522468138336845856),(1176,136347294523422),(1179,1666398390298755122),(1180,11585073225236054728730),(1181,29319845736439718850330655),(1183,3288653839),(1185,436899196801646618),(1187,1085491220020134095),(1188,517946946456313882),(1189,101167351906355),(1192,544997684231733304),(1200,100617461899411),(1206,136904768684244),(1207,123709555318944),(1208,788210208870621214),(1209,409860003831472150),(1211,136904768725208),(1212,53330340937759),(1213,409845160357371918),(1214,11812552846),(1217,53332421525578),(1218,2028466290842674116885172300431366),(1219,1121520016703504534),(1221,8855450584058294812829),(1222,1121528813870252208),(1225,16174686381),(1226,10469466139),(1227,1040449725517127830),(1229,29319845736440270149648410),(1233,508960090381312032),(1235,11812520078),(1236,10552240221733660123158),(1241,1121528813870317779),(1243,3357573164581626568718),(1244,8486466158589753508040),(1245,1121530462130856089),(1248,13893034119),(1249,1441278886632980512),(1250,8486475169637500305608),(1253,1121520017039089872),(1257,968375087236817043),(1260,8855486620552029077654),(1262,101167352111273),(1264,1121530463808970968),(1265,8486466158589753491531),(1273,75264118786712700272099528),(1275,10469744698),(1278,1121528814205984976),(1279,10551893412126692425745),(1281,53332421574688),(1287,2213825479221526577166),(1290,118761685942470),(1291,86441553801713007995387935),(1293,113812742193227),(1296,1035941169831927838),(1297,1121528813869990061),(1307,321),(1309,33853944681719847509622818),(1315,111834013960417611940257874),(1316,517964540790104090),(1319,12765664862997775466522),(1321,96218878451854),(1327,100063678767134),(1329,136905372664009),(1330,1121523315305160857),(1331,175925820325920),(1333,175925820260384),(1334,16711819465),(1336,544988887064903712),(1337,127005875323022),(1339,136903627759817),(1340,1441184319908610073),(1341,11409866894),(1344,13892706443),(1346,8486322025257252274310),(1348,896312544523829383),(1351,4464630028177330602016),(1352,16174686353),(1363,98967590600762),(1366,1040455773166624934),(1367,960756330244685100811729256480),(1369,1044962121573064870),(1378,113260167282715),(1380,98967590600734),(1382,53332421509152),(1386,14832705692),(1387,343),(1395,1121523315976298665),(1396,1013423729169260689),(1400,1080981022584717456),(1402,8597218685024632193230),(1403,96768768655499),(1407,111612242813070),(1413,1121523862846480534),(1415,124252129419307),(1420,7600851288121161212048),(1424,684596627222290455),(1426,124806650757288),(1428,103367400792108542871592982),(1431,15033147422),(1432,13872496542763753201720),(1434,85222285762590),(1435,136903225057464),(1436,968374535332282392),(1437,968375087236792467),(1441,136904768422068),(1444,8264825944947636297751),(1451,9664413729),(1452,117657945194519),(1454,409860003831472142),(1459,11585897383967863488556),(1461,126454038577185),(1462,284755528844462385004745580566),(1465,3579078225698459222047),(1472,1121530463808970936),(1473,1121530462734844057),(1478,29319808793396580555415574),(1490,886440030384621484793053626398),(1498,284755528844340787814806577166),(1499,55315034689386229911437448),(1503,824254950418817166),(1504,12282290311),(1507,136904768684089),(1508,824242854582894622),(1509,13651707570480413556766),(1511,12987192428367037726752),(1512,819738701105192983),(1513,1121528813870317752),(1514,100059182260251),(1518,13825064987),(1519,136351656124446),(1522,113648177664726846157553694),(1523,111829881506892948957519927),(1524,1441218405171912736),(1525,131951059410974),(1528,1278013),(1530,136347495161883),(1536,136349642858526),(1538,963853889651286074),(1541,123709890822174),(1542,1121530462734835865),(1544,136349643374625),(1549,104576326557677776622018591),(1551,616562149795892947707212562576),(1556,13892722831),(1557,13892812833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387277 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xfc43ad84c316d5 0x9404b810d82d2 0x111c2de41378006 0x16944468b3108a2) (w 0x4dc0c281f51046 0x1b5c360870d033a 0x204c35986390dca 0x2fc00086f50d9a)) (q (w 0xc01280970172 0x1c0c3a28112826f 0x169449b84a50a62 0x5041f78a491012) (w 0x1f7c3ff88070f1e 0x1c3405c80bf026e 0x18e436b8653012e 0x9400086f50d9a))) (q (q (w 0x5cc04440b98006 0x159c01e408982de 0x16942ee888d0286 0x7d4411853105ba) (w 0x2fd40448135007b 0x5dc0b9870d10f2 0x1b9436b86c1012e 0x1bd436688130c72)) (q (w 0xe1401280010006 0xe2c60840898172 0x5ec27b40bf8a56 0x292424d81630406) (w 0x1f8a089c0010e1a 0x2fc0868113007a 0x204c05c83850112 0x1b0436b86e50d9a)))) (q (q (q (w 0x438686390dea 0x940bb81730006 0xeb2012c09f012e 0xf6000870d08a2) (w 0x110c11788850291 0xf9407c896d04ce 0x2262a083a514da 0xe64392827f00c5)) (q (w 0x2fc42e88b810656 0x47c430829d05aa 0x26344fe822f0ada 0x942a080890a8a) (w 0x226548898c80c7 0x48409d809102a1 0x107c363854d0156 0x2f4c4f080cd04f6))) (q (q (w 0x17e423589b3087a 0x29b42d0850b113a 0xb743f14091804a 0x17ac2cd83ef012f) (w 0x2f4c4f0829d0b46 0x2d22055c6f50d9a 0x110c1cc805d110a 0x150c19684f50156)) (q (w 0x2241d283d90122 0x27c012854100c6 0x1e8441b83c080bb 0x18e34e88a31012) (w 0x1c45ae80170139 0x200440d882f0f9e 0x2263f287971052 0x4a048c5250231))))) (q (q (q (q (w 0x71c4e14013875e 0x4c3ef814d05ba 0x77440d40138d3a 0x2b3404b409d8fca) (w 0x4c31c86531386 0x95424f4013813a 0x178c1d785fb0fbe 0x18e456869d00c6)) (q (w 0x1fb43eb82dd1291 0x2b343f140979146 0x10f43458494813b 0x137c06681810d36) (w 0x12845c689490a86 0x6c2055c13516e6 0x8dc11980e1053e 0x252434a80710bd6))) (q (q (w 0xb7405587930f9a 0x2aa038c09d0122 0x27403887ff05ba 0x4c0448063012e) (w 0x1be43ef401380ba 0x18e19b83f680bb 0x27a038c65d0602 0xfa44c140138026)) (q (w 0x223c2a18389138a 0x22743418acd1652 0x2612044ca030886 0xff419784030022) (w 0x464e2843f0d22 0x442a180e30dc5 0x4bc04480cd02b2 0xeac221828714c6)))) (q (q (q (w 0x2b3450185f90d26 0x1fac3ef84a1113a 0xeea008c7e70f16 0x4409a82dd0942) (w 0x226009809f004a 0x15d406783070e61 0x24640e87930fc6 0x7fc3ca89d3086d)) (q (w 0x277404883dd0b72 0x1c3c053829d045e 0x22742fc87ff017a 0x194c3f18a670996) (w 0x13540be40918c72 0x150c024860d0886 0x20743c987e30122 0x1a0c33b86e50ca6))) (q (q (w 0x18e434d807f113a 0x4c01287ff1042 0x2b32024c09f0112 0x4d4004408980ba) (w 0x25e02480890123 0x19a42f086a70f5d 0x11400b80dd0376 0x25cc5ae8943093a)) (q (w 0x22409a893b1836 0x66c44e86930d06 0x204c1f786f50d9a 0x25c2a186f50d9a) (w 0x17c401a40458092 0x2142338313066e 0x8cc3438131025a 0x1fc03880af046e)))))) (q (q (q (q (q (w 0x16dc16e84cb14ce 0x192c204881d0f26 0x2ec44e8677110a 0x19dc31c869b0ca6) (w 0x208c3c9889d0d06 0x1f8c410869d0ffe 0x1240128013008a 0x2efc0054035813e)) (q (w 0x40c3f2400b94a6 0x1f8a01ac0350136 0x1c1fa40118022 0x2d7409a80171286) (w 0x1e00881e712e6 0x1f22008c05d0139 0x111406e819b081a 0xfbc0728a4f00b2))) (q (q (w 0x24400b85431026 0x79c4b98b5d026a 0x1a4c36680070022 0x4c012889d0dea) (w 0x299a003c09f006a 0x194c03780db0596 0x18e42f1897316ba 0x200440d809b0f9e)) (q (w 0x1c3f287971052 0x11d45314007806a 0x5e15d89dc8027 0xa742d1815d117d) (w 0x2f4c4f0805105ba 0x165438440358302 0x1260d28204808b 0x19c5e888a90e51)))) (q (q (q (w 0x150c016843308f2 0x14606680e501a6 0x1663e78b6d0f99 0x1d2a02ec4a90a95) (w 0xe2c3a9406f8716 0xe8c5448a8480e3 0xf4c03e802e80ff 0x1f8c59487de805f)) (q (w 0x21656b807d8fd6 0x1f8c38488110fd9 0x24650187728113 0x170204bc505014d) (w 0x9542d288910a22 0x1b1460540ab813e 0x175205cc2f908f6 0x29a05dc3cf0b32))) (q (q (w 0x243c05340bd83f2 0x33e57480a6817f 0x29a070caf7014d 0x884053410d83c2) (w 0x46643180a68227 0x29a096caff014d 0x16e4053413182fe 0x4ee57380a6826f)) (q (w 0x29a0a0c34d014d 0x291c05341438cde 0x5364b880a68293 0x29a0aac1e3014d) (w 0x139c05341578446 0x57611d80a682b3 0x29a0b0c55b014d 0x183c053416986ee))))) (q (q (q (q (w 0x9e01380a682df 0x29a0bec51b014d 0x2c4053417f8dd2 0x61611f80a68163) (w 0x29a03cc079014d 0xbc0534147828e 0x7e00f80a6805f 0x29a005c00b014d)) (q (w 0x6840534017802e 0x67658c80a68337 0x29a03fc07f014d 0xf7405340818102) (w 0xd601a80a68343 0x1c3203dc07b014d 0x2f9c04f40a78002 0x4e40d441a589ea))) (q (q (w 0x24ac20b80a68273 0x24c416e8773165e 0x1b5c32180aa8363 0x236431c85e30d96) (w 0x1dac1408bdf0ef6 0x943c040ab804a 0x6c07840ab8156 0x112c09783ef09a6)) (q (w 0x39402080550fc6 0x1f943f686ab099e 0x1a6c3c587e70ed6 0xe142f1889b0c72) (w 0x167200dc2810e5e 0x161a02ac50309fa 0x30a404e808f0806 0x4441708709023a)))) (q (q (q (w 0x1f9c3c58979023e 0xef41da807281e3 0x1b1c020809d0fc6 0x1e2c14281c1111e) (w 0x173a020c3850fd6 0xfa428c83190a5e 0x33421f843d061e 0x1acc2f18643051e)) (q (w 0x100c34c40738dea 0xed408e808f1406 0x27404487e30772 0x1cc141888f00ce) (w 0xa8c39484790082 0x6c21080f1053a 0x1f9c2db876b000e 0x2ac44e86a10fca))) (q (q (w 0x41a00dc7ed0fd6 0x1bd4366804180aa 0x6e00d805584aa 0x24744c18b0f0141) (w 0x14fc09a8775165e 0x95405384a307de 0x13e4047c05700e7 0x63c2ca401b8036)) (q (w 0x63415180388143 0x33438489a90222 0x13b44e580fd07a2 0x70c16983090826) (w 0x17e42388a77035a 0x3c63f187ed113a 0x1c2439482a30221 0x3944d4856b0716))))))) (q (q (q (q (q (q (w 0xa043f180f10e5e 0x1fb444e85f90036 0x29b416940f18156 0x3f623884db09da) (w 0x1ca411c81910e11 0x10ec5f8825310c2 0x1cbc07280848223 0x3c43ef811101fa)) (q (w 0x6c14087ed0ed6 0x112042c0550156 0x58c3b5809302e6 0x24e23f817a808b) (w 0x24c61540f182c6 0x2140b180ab0036 0x168c1a487b88127 0x143c2768c0b0dfe))) (q (q (w 0x3fc578816b026a 0x18e43298595097a 0x252402f81f301fb 0x95404982dd123a) (w 0x6c27c808b008a 0x21405381630156 0x3b4056401b813e 0xa8c069816e810b)) (q (w 0x46c0c583308127 0xafc0768085142a 0x30c04987291232 0x2fc0ac878d154e) (w 0x24092876503aa 0x1f8c50184430bc6 0x1dac04e83a500ea 0x6c05587e50502)))) (q (q (q (w 0x260c09983668013 0x1cbc1f786ab088a 0x274501833b0012 0x1f9c3f2876b0fc6) (w 0x178c44d83850502 0xe54501400980aa 0x18e437286530942 0x26004809e810b)) (q (w 0x1fa049c3290279 0x1fe1b08a810312 0xf141ae81130b21 0xc3c50d409d8ada) (w 0x57c217849300ce 0x1a6c44d88ef0d16 0x191c26440ad8d4a 0x19c5da40bf8cea))) (q (q (w 0x19443ca879905ba 0x24e48c80930f0a 0x30e50b88df093d 0x20a013c993004d) (w 0x1cbc3948c0501b2 0xba041c7e50502 0x242c4802f9522 0x1532004c01b0502)) (q (w 0x302c32680e50bf2 0x34e4ca8ad51272 0x2a609280a90fc5 0xa2c39780cd130d) (w 0xa74054825501a6 0x49420d84110b9a 0x302c1e180f917e2 0x251c2ba828114c6))))) (q (q (q (q (w 0x2742ea816303da 0x2ac00d8009079e 0x405d4009813e 0x1c3b540a982c6) (w 0x23c00480550177 0x364473408f89f2 0x23c04f40d38546 0x2160428772811f)) (q (w 0xf8438481e50ed5 0x11c400981db074a 0x3943b540d98fbe 0xa0406c872f00fa) (w 0x226c04780090036 0x227434186770bc6 0x95402040098156 0x27c37a86cd0012))) (q (q (w 0x23c02280aa8013 0x2fc402f40418012 0x240b182f90082 0x27c00d80ab011e) (w 0x1dac3bb81068013 0x11a00dc0090006 0x189c2f4861d05b2 0x14f42d381d3038a)) (q (w 0x192432180e701be 0x178c44f888b1102 0x1e02020c25511b2 0x108c49b40478362) (w 0x236444f80410d96 0x1d8c1408a5f014e 0x1df43b582550eee 0x24001850d0f02)))) (q (q (q (w 0x297c023401b8036 0x2fa020c2810f02 0x194c204846306e2 0xb7454783431256) (w 0xe3438f893117d2 0x11e12a87810aea 0x18b414481a716cd 0x22c400e85730c52)) (q (w 0x4a4093863b0c8e 0x1e7c17287150ca6 0x1434023874105b6 0x11e12a87630f02) (w 0x60c1f081410911 0xb0a047c00102c6 0x58c047838d07ae 0x297c3b58041008e))) (q (q (w 0x2400182810f02 0x2992001c09f0036 0x171200dc03b0cd6 0x15c05d403b8a8e) (w 0x1cc0d284a28083 0x1bd43668055008f 0x174401d85cc80e7 0xe6400d8aa7057e)) (q (w 0x1cbc1f784c10e52 0xa043f287e30bb6 0x1cc34180090006 0xc2ed872f113a) (w 0x1f9200dc0090502 0x6c008c0550022 0x1b3402380a68077 0xec023c0410dea)))))) (q (q (q (q (q (w 0x1ac331401b8036 0x1dac02884c502be 0x226c17a82e30352 0x1a9414f82a10cb6) (w 0x2241de80650472 0x1f943f187090942 0xa043c587e70fda 0x1dd201dc0030012)) (q (w 0x15401d40518972 0x4742c4801b023a 0x11c008401b8036 0xf2200dc01b008f) (w 0x20c1cc8bd314ca 0xc00d85f50b32 0x2c42c480550012 0x196001801b0012))) (q (q (w 0x25b2020c0550082 0xae2a0817d0056 0xaa035c4a10621 0x61c16381690732) (w 0x6c03280410b12 0x1daa00dc0030012 0xec08e85db010e 0x2428682810fc6)) (q (w 0xae02a83850006 0x1a9414e865b043d 0x12841cc84df17a6 0x15bc3f287e30106) (w 0x15141d285f50b32 0xac511820f042e 0xee00d80090006 0x1ac39880c9095d)))) (q (q (q (w 0x2f9c40d40418622 0x194c09089250082 0xb740698a6b04d6 0x1cbc2d084f50076) (w 0x10d40e8822f042e 0x288c10e85f514da 0xa0401585450ade 0xae00d80090006)) (q (w 0xee33980630bdd 0x288a008c02b0021 0xc008802b9326 0x25f2008c01b0012) (w 0x2f42c4823d1852 0x11c020c0110036 0x25b40878b80808f 0x59c1f281530b6a))) (q (q (w 0x91c10b85a102e2 0x1514511821d14da 0x58c02080470a82 0xc00d81b70022) (w 0x23843a540118012 0x1ca45c1838b0b46 0x6e001829d0546 0x56c217812f0211)) (q (w 0x1a4329861111de 0x114c36a82f70032 0x1ca411c816d11d2 0x82c2bb838b0e12) (w 0xe1428680e50036 0xfbc3f3878b0042 0x4417e872f0fc6 0x1dac14080090006))))) (q (q (q (q (w 0x1c439840198fda 0x1d0200dc0c306d6 0x1c7c1f7838b00ba 0x1cbc069801b0ee6) (w 0x24001801105fa 0x6600c82550502 0x6400dc0f11855 0x242c780030022)) (q (w 0x186a00cc0110006 0x36c5574015802a 0x16545f889f70a9a 0x19dc23480150e12) (w 0x194c30286e51136 0x18e42f1889d0222 0x1fb43f187df0ed6 0x24286878b0fce))) (q (q (w 0x15400c80110006 0xdcc2aa813a802b 0x9ec38c8a23117e 0x441ce850917a6) (w 0x2400180150a82 0x6942ca8b56802b 0x7cc49c805f01fa 0x24742fd86cd05ba)) (q (w 0x22c0b185e30dea 0xc008804504aa 0x6600c8015014e 0x15041ce897708f5) (w 0x4400a81630032 0xe04f80090006 0x24c2004c49f1035 0xb742664011804a)))) (q (q (q (w 0x1dac0228024802b 0x2a443a6401980ae 0xe34161404187c2 0x1dd2023c08f008b) (w 0x1563be876b028a 0x1f3c3e684a11345 0x15e00187c50fae 0x50a02ec02500a9)) (q (w 0xa7460086db01de 0x97459d8c0480bf 0x30a40058961056e 0x1f8c044878d1406) (w 0x18e31c869b1382 0xa7405e85ff023d 0x2c2c5a1800b001a 0x1964e0878501ea))) (q (q (w 0x30a45ae80ff1045 0x153c032406b80ce 0x2f3a032c11914ee 0x12ac13089610b0e) (w 0x3fc26589a30016 0xd4c60d88230f26 0x1942a188130bce 0x1a6c031806b0f0a)) (q (w 0x18e402a88fd0d96 0x46400b89c111b2 0x40a02ac05700ba 0x1543f287750136) (w 0x3a02ac09f00ae 0x7c3ca879910f6 0x3e5408c2900ce 0x1da401680870f99)))))))) (q (q (q (q (q (q (q (w 0x14341c280030302 0xadc0a7401f80aa 0x29cc4d381890a52 0x265a016c03f002e) (w 0x225c0668b591192 0x1fb43b587090472 0x2acc07a838680af 0x27040ab8aad0092)) (q (w 0x1ec5904049807e 0x2f439a822f112e 0x19c01f800f001a 0x15c024854300a2) (w 0x53c14e82bd056e 0xb40338c291502 0x7c01f80171382 0x3604f805d00aa))) (q (q (w 0x6d461489610015 0x4c44e08589030e 0x341788001001f 0xad40a1401f8006) (w 0x16240c38c290016 0xc17880499382 0x2182006c00d003e 0xc3e282db0052)) (q (w 0x8dc13180d0803f 0x218449385eb0402 0xa609182db032e 0x2943a4801f013d) (w 0x1da4001800d003f 0x258460040518006 0x545f287850016 0x196c3be81cd0232)))) (q (q (q (w 0x3431c86d70bc6 0x15602880250ed6 0x196c02a8c290029 0x156012876b0bc6) (w 0x8bc0868bc7023d 0xd74096856103da 0x5c0e680650bce 0x70a02ec051001a)) (q (w 0x18e2388a77122e 0x2d6202ec05d00a9 0x223c4bd806300de 0x18e3b587e30f1a) (w 0x46402e806700d6 0x340288055039a 0x19c61480630296 0x73402a811900ba))) (q (q (w 0x15604f800d00a2 0x21dc25284510b79 0xfbc249801117ca 0x1e0405383530ee6) (w 0x1b5c36087770ec6 0x943bd86390dca 0x32a02ec89d0d26 0x943be805d019e)) (q (w 0x27c00680550036 0x14e02989b680ab 0x1dcc00a83ef0689 0x443b5809509ea) (w 0x150c012809f00ee 0x154028800d027e 0x57c4548b2080bb 0x54459a814880c7))))) (q (q (q (q (w 0x174c1cd80c50a5a 0x1961b1803f0786 0x1940f684010705 0x1cd417382170432) (w 0xfbc2e380bd0e82 0x18c60587731592 0x191c345892511e6 0x299c32986550c22)) (q (w 0xa7415e82b700ae 0x19c6148a81029e 0x8404f802d002e 0x4fc2a181cd00ba) (w 0x154028803f001a 0xa741c086ce8043 0x2fac27a81430b36 0x1dc00883ef0306))) (q (q (w 0x9404f8773012a 0x340e680190036 0xc01082f1014e 0x404533400d80aa) (w 0x24c0e381610e4e 0x2f5407c80f70942 0x9416e80130f9a 0x1f3c3e2800d0ed2)) (q (w 0x1b94557401b8006 0xfe40e385e50d16 0x128406e80e300d2 0x1f3402c8bb507de) (w 0x1f443c3801b0a86 0x27416e802f0e0e 0x1f3c3e2800d0ed2 0x1f3200dc07f0006)))) (q (q (q (w 0xb7400d8067176a 0xc3e787c50ed2 0x18644f1401b813e 0x12ec15f85b30256) (w 0x9c3c487cd15aa 0x1d2427580750f8a 0x7b41e784f10326 0x1da4012802f013a)) (q (w 0xc00d80a5001a 0x3401a809e8037 0x6e00d80030f8a 0xc00d80250ed1) (w 0x150c22680908037 0x943c0801b0102 0x30041c68ad48043 0x66424d8c0b1256))) (q (q (w 0x1dd41e7801105ba 0x943c0876b0042 0x1bbc07c4021801a 0x8a013c013052a) (w 0x1e341a98961180a 0x150c09885e707de 0x270404b82b7004e 0x1f8c2508017013a)) (q (w 0x3e2016c01b001a 0xbe0098295122e 0x2d6415e83990235 0x137c06280ad019a) (w 0x1dac1d28435011a 0x258455340518a86 0x155c0118185180a 0x8e3f184a106a6)))))) (q (q (q (q (q (w 0x8c3578a631371 0xfbc346812500a2 0x2a043c6802f0a86 0x1f8c250802d00ce) (w 0x2744e087e50ed6 0x6c0068021002e 0x174420c80f88047 0x155c08683cb0b96)) (q (w 0xadc01385e70ac2 0x9e04e89c1012e 0x68c0cf80530f29 0x19c4e0802f06c6) (w 0xb600d800d1502 0x16d40f780c10235 0x26ec4b080eb1686 0xca017c2bd0732))) (q (q (w 0x29e426e82350462 0x23ac329869b141e 0x185430880d5089e 0xb7401780630e62) (w 0x1e4c40e87950e1e 0xfbc250868c8067 0xce4e08033026a 0x8c406b82a90271)) (q (w 0x1a04026899b046a 0xbc38f844f0752 0x2cbc380836307de 0xcc3b187770ee6) (w 0x2744e0802d0a86 0x9c5408c2900ce 0x3400d8021002e 0x112401b40338046)))) (q (q (q (w 0x1ccc1f7869f08a6 0x206c016802f0a86 0x8c01987750f32 0x30a4033809d1382) (w 0x8400b80271502 0x3e2011c00d0036 0x298c4a383c3183e 0x8c1e781ed0baa)) (q (w 0x27400b80271852 0x8600d800d0042 0x8e3b58b59111d 0x2cba010c021013d) (w 0x24ac221849b128e 0x4402f82dd151e 0x3401287810ed6 0xdca013c01b0042))) (q (q (w 0x5fc00b802b8056 0x6c010800d004e 0x6ac3ba401b813e 0x8a40c140219382) (w 0xf3c02088cb0de2 0x40b187810042 0xc00d82f1001a 0x11c0244021804a)) (q (w 0xbc400680210de6 0x3a010c0030036 0x8400680010152 0x3e001801b05e2) (w 0x5c007817f0055 0x6c178800d0042 0x18bc31a400d8006 0x8dc119803b0be6))))) (q (q (q (q (w 0x233c3248409095a 0x221432584cb159a 0xb741d786f711b2 0x1ddc3b7877d0eea) (w 0x3405d80070ec6 0x34003400f813e 0x940018768800f 0x197c12b8bca8037)) (q (w 0x2e9404c801d062a 0x1dcc0cd82c10a86 0x1b2c47e87770ec6 0x1bdc35a88cf11b2) (w 0x1e0400d889d0d06 0x343b5877b0ede 0x1d0200ec0250efa 0xb0459c8179016e))) (q (q (w 0x1d44380801d019a 0x14c432986c10d06 0x1dbc3be8639113a 0x3c3bd87810ed6) (w 0x6e00d8025001a 0x7605280290e91 0xc3e287d10ed2 0x27641fd80b28043)) (q (w 0x6842388017130e 0x3c006801b0042 0x1d042e38772804f 0x25b2014c54d0ed6) (w 0x2dc4c5852315ea 0x3400784710052 0x1a4c01380cd01ea 0x2274372889b0bf6)))) (q (q (q (w 0x6c01086390bc6 0x9d414c4027801e 0x3345ac82bd052e 0x2274341854300fa) (w 0x2fc40574029801a 0x3c050802b932a 0x2842e38740805b 0x3c010802d0ee6)) (q (w 0x18e437285e30bf6 0xb600d889d0d26 0x5407f81350205 0x3c0108029005a) (w 0x6c01385e30cb6 0x2bc05088a0802b 0x1df440488a301f6 0xc00a87d70fda))) (q (q (w 0x5600d800d001e 0x1f443b4801d0fad 0x6e00780030f8a 0x1e04600845512a1) (w 0x1ac460584a6803b 0x5404f401d803a 0x1da4074876a802b 0x8600a80250006)) (q (w 0x3e00780a117e1 0x8bc0d981b9023d 0xfc006804b033a 0x270c00780150036) (w 0x8400d86390ca6 0x534005400f802a 0x3bc0188bb7000a 0x16c0b1800305e2))))))) (q (q (q (q (q (q (w 0x1dd40c382c70b12 0x94007800305e2 0x1dec00e80a6800b 0x16002800f004a) (w 0x18e400286c10cb1 0x1dec298800d0ede 0x1cd2002c0250f02 0xbc401f822f0aba)) (q (w 0xfac1ed400b8006 0x2c008859b05ba 0x1d8c053807709ea 0x1e0401e800305e2) (w 0x1b9436086530ede 0x1bd4366876b0c72 0x9400680050efe 0x16012877d001e))) (q (q (w 0x9d42518705052d 0xaf4396818914f6 0x2e0538323030e 0x6d4338896111a5) (w 0x1a0c15e848b0016 0x14082800d113a 0x3c0c3800305e2 0x3bc5e082988017)) (q (w 0x2e005809e802b 0x3034253841b1029 0x6e2ca87ab090a 0xbc400281630016) (w 0x3e2005c003001e 0xaf45788b3712de 0xb0c0c184bd090a 0x140b1800d0b12)))) (q (q (q (w 0x76001800f05e2 0x45c07581550345 0x1b6c0278015047a 0x74005803f028e) (w 0x3c1788187057a 0x7400d80050006 0x3c178800502c6 0x57403c40058006)) (q (w 0x1da43c0800b8356 0x141c687750006 0x42c3b4400f804a 0x3c0028003004a) (w 0x1dd42748a8e801f 0x1dac3c08041013e 0x3c00280251802 0x1e04547809e801f))) (q (q (w 0x13a40128c010ed6 0x3c0c5818f0eea 0x4140d5400f804a 0x1e0400187690eea) (w 0x56002838d004a 0x194c00a8c0114cd 0x56012876b0c72 0x1da400680f30095)) (q (w 0x29c42a1401b8006 0xe343ba83b10036 0x1c04006876f0f02 0x540128005001e) (w 0x28dc533876a801f 0x3e012800f1802 0x2c3ba819107ad 0x17742588a3a8017))))) (q (q (q (q (w 0x23cc2ba801103ee 0x2c380823111b2 0x1400187691802 0xabc3b182ab10c2) (w 0x1e043b582db0bd6 0x452008c09f004a 0x1d04008876b05b6 0xc0128769001e)) (q (w 0x460228588801f 0x1da43c080050016 0x2e0078003004a 0x140c380410305) (w 0x42c002401582c6 0x1400a800b0022 0x3c00180250ed2 0x98c4ff86328017))) (q (q (w 0x249c44d820103b2 0x178c0cb85eb10c2 0x1f243a4812305b6 0xc3e287870fa2) (w 0x3e0028575001a 0x6fc49f81750531 0x1f7c29087ea8023 0x148448d401b801a)) (q (w 0x4400d88a5158a 0x3437b88610d6a 0xc1c2978bf10a86 0xe3400782bd118e) (w 0x3e0058007000a 0x460038003003d 0x1e3c40180430ffd 0x142ba800d0fbe)))) (q (q (q (w 0x272c05181da8037 0x762388005001a 0x1c241cb80cd0165 0x6540f289170342) (w 0x34050801d074a 0x178c44d8471000a 0x36200ec6f7119e 0x1c0058005001a)) (q (w 0x233c2f1889b0056 0xe400d801d0dee 0x2c0038011001e 0x1d240b287268023) (w 0x6e00187c5014a 0x760068bdd0c49 0xe5a00fc85b0045 0x2842a640218dfa))) (q (q (w 0x3c0058b59003e 0x840508124803f 0x18c16e806d015e 0x226c00d801d003e) (w 0x3c005800d0bc6 0x1e0088543000e 0x1c00580850ed5 0xa741ea8512801f)) (q (w 0x4c53381db13e6 0x1dd4238876b000a 0x1c31c8653001e 0x15ea008c00b001a) (w 0x3840d74013916e 0x6fc0e680b50ce2 0xa74009852f0a32 0x1dac2658a67045e)))))) (q (q (q (q (w 0x194c2a18a210ef6 0x4437b86b50c72 0x1da40078775001a 0x2c0028003000e) (w 0x5c0ac8b24800f 0x3e34b817f007e 0x1400180350f89 0x2c0028541001e)) (q (w 0x252a003c09f000e 0x4dc0da800901d6 0x1425a8a910032 0x5dc00182f1057a) (w 0x10408285e30bf6 0xc1788163002a 0x1400384b50016 0x2f241ef80988013))) (q (q (w 0x58c00681370e46 0xbc408282bd0002 0x1dd40028a910006 0x5405c82c70b12) (w 0x240058163000a 0x1840a94001800e 0x16841cc827d018e 0xaf42438bd31686)) (q (w 0xbc40b18187058e 0x42a08003000e 0xa42001c00b000a 0x58c001847b073a) (w 0x40058541000e 0x12d405c4001800a 0xe0b180050b12 0x1c0018001013d)))) (w 0x16 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h117 h119 h125 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2387277 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4105,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3384⟩,⟨Z345,Z1341,Z2266,Z3719⟩,⟨Z575,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),(R Z3897 u79 79)⟩,⟨(R u32 Z793 32),(R u98 Z1949 98),(R (R Z2881 u55 55) u64 64),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4127 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1158,Z2170,Z3491⟩,⟨(R u1 Z411 1),(R u32 Z1399 32),(R u62 Z2332 62),Z3762⟩,⟨Z618,Z1778,Z2630,Z3920⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2009 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z4009⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4150,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1214,(R (R Z2222 u111 111) u123 123),Z3578⟩,⟨Z489,Z1440,(R u63 Z2388 63),Z3826⟩,⟨Z671,(R u98 Z1827 98),Z2678,(R Z3940 u79 79)⟩,⟨Z937,Z2034,(R (R Z3093 u59 59) u64 64),(R (R Z4031 u23 23) u121 121)⟩⟩,⟨⟨Z288,Z1288,Z2242,Z3633⟩,⟨Z529,(R u62 (R u32 Z1513 32) 62),(R Z2460 u64 64),Z3866⟩,⟨(R Z750 u31 31),(R u117 Z1894 117),(R u125 (R u117 Z2746 117) 125),Z3959⟩,⟨(R u82 Z997 82),Z2057,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4110,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),(R u34 Z2128 34),Z3437⟩,⟨Z378,(R (R Z1363 u31 31) u59 59),Z2273,Z3732⟩,⟨Z595,(R u98 Z1739 98),(R u98 (R u82 Z2586 82) 98),(R Z3902 u93 93)⟩,⟨(R u32 Z797 32),Z1962,Z2904,Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4133,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1179 u95 95) u119 119),(R Z2191 u59 59),Z3505⟩,⟨(R u1 Z421 1),(R u32 Z1406 32),(R u62 Z2339 62),Z3769⟩,⟨Z626,Z1790,(R Z2644 u123 123),(R Z3924 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2014,(R u62 Z2971 62),Z4013⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4162 u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1227,Z2227,Z3591⟩,⟨Z498,Z1453,(R u63 Z2396 63),Z3833⟩,⟨Z718,(R u98 Z1837 98),Z2682,Z3944⟩,⟨Z950,Z2042,(R (R Z3118 u123 123) u128 128),Z4038⟩⟩,⟨⟨Z302,(R u18 Z1297 18),Z2250,Z3642⟩,⟨Z534,(R u32 Z1617 32),Z2479,Z3875⟩,⟨(R u32 Z780 32),(R u34 Z1910 34),(R u62 Z2768 62),(R Z3964 u79 79)⟩,⟨(R u82 Z1009 82),Z2064,Z3319,(R Z4058 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4115,Z88,Z88⟩,(R u82 Z1107 82),(R u98 Z2148 98),Z3460⟩,⟨Z394,Z1375,Z2294,Z3738⟩,⟨Z608,Z1751,Z2598,Z3909⟩,⟨Z821,(R Z1982 u55 55),(R (R Z2909 u119 119) u128 128),Z3996⟩⟩,⟨⟨⟨Z172,(R Z4138 u121 121),Z172,Z172⟩,(R u32 Z1196 32),Z2198,Z3545⟩,⟨(R u65 Z437 65),(R u32 Z1413 32),(R u62 Z2349 62),Z3784⟩,⟨Z632,(R Z1796 u97 97),Z2652,(R Z3930 u109 109)⟩,⟨(R u82 Z906 82),Z2020,Z2989,(R Z4022 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),Z1242,Z2231,Z3613⟩,⟨Z517,(R (R Z1471 u31 31) u61 61),(R u63 Z2402 63),Z3848⟩,⟨Z722,Z1850,Z2697,Z3950⟩,⟨Z964,Z2046,(R (R Z3122 u123 123) u128 128),Z4042⟩⟩,⟨⟨Z318,(R u18 Z1306 18),Z2255,Z3663⟩,⟨Z547,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2486 u111 111) u128 128),Z3881⟩,⟨Z784,(R u34 Z1922 34),Z2795,(R Z3970 u79 79)⟩,⟨Z1021,Z2077,Z3327,(R Z4063 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4122,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1115 82),(R u98 Z2157 98),Z3465⟩,⟨Z403,(R (R Z1392 u95 95) u123 123),(R Z2302 u61 61),Z3756⟩,⟨Z614,Z1768,(R (R Z2619 u55 55) u59 59),(R Z3915 u121 121)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1988,Z2932,Z4000⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4146,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u32 Z1202 32),(R (R Z2217 u111 111) u123 123),Z3560⟩,⟨(R u65 Z449 65),Z1428,(R (R Z2376 u109 109) u126 126),Z3794⟩,⟨Z638,(R u34 Z1802 34),Z2656,Z3934⟩,⟨(R u82 Z912 82),Z2028,Z3086,(R Z4026 u23 23)⟩⟩,⟨⟨(R u65 Z239 65),Z1256,Z2236,Z3618⟩,⟨Z522,(R u32 Z1502 32),Z2453,Z3860⟩,⟨Z735,(R Z1875 u53 53),(R u117 Z2736 117),Z3954⟩,⟨(R u18 Z981 18),Z2053,(R u62 Z3197 62),(R Z4047 u121 121)⟩⟩,⟨⟨Z332,(R u82 Z1328 82),Z2259,Z3691⟩,⟨(R Z559 u79 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2538 u97 97) u121 121),Z3885⟩,⟨Z788,(R u98 Z1942 98),Z2872,(R Z3974 u79 79)⟩,⟨(R u117 Z1053 117),Z2088,Z3337,(R Z4097 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4106,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1082 18),Z2117,Z3385⟩,⟨(R Z347 u79 79),Z1344,Z2267,Z3722⟩,⟨Z588,(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3899⟩,⟨(R u32 Z794 32),Z1955,(R (R Z2883 u55 55) u64 64),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4129 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1167,Z2174,Z3495⟩,⟨(R u1 Z414 1),(R u32 Z1400 32),Z2333,Z3763⟩,⟨Z621,Z1780,Z2636,Z3921⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2010 u111 111) u119 119),Z2965,Z4010⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4154,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1215,Z2223,Z3579⟩,⟨Z491,(R Z1441 u96 96),(R u63 Z2390 63),Z3828⟩,⟨Z694,(R u98 Z1828 98),Z2679,Z3941⟩,⟨(R Z938 u23 23),Z2039,(R (R Z3094 u59 59) u64 64),(R Z4032 u23 23)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1290 18),Z2243,Z3635⟩,⟨Z530,(R u62 (R u32 Z1515 32) 62),Z2472,Z3868⟩,⟨Z777,(R (R Z1900 u97 97) u109 109),(R (R u117 Z2749 117) u119 119),(R Z3961 u79 79)⟩,⟨(R u82 Z998 82),Z2058,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R (R Z4055 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4111 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),(R u34 Z2131 34),Z3439⟩,⟨Z384,(R (R Z1364 u31 31) u59 59),Z2281,Z3733⟩,⟨Z597,(R u98 Z1740 98),(R u98 (R u82 Z2587 82) 98),Z3906⟩,⟨Z814,Z1965,(R (R Z2906 u119 119) u128 128),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2193 u59 59),Z3521⟩,⟨(R u1 Z423 1),(R u32 Z1407 32),(R u62 Z2341 62),Z3771⟩,⟨Z628,Z1792,(R (R Z2645 u119 119) u123 123),Z3926⟩,⟨(R u82 Z901 82),Z2016,(R u62 Z2972 62),Z4014⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4163,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1234 u96 96),Z2228,Z3593⟩,⟨(R Z510 u66 66),(R Z1468 u31 31),(R u63 Z2398 63),Z3835⟩,⟨Z719,(R u98 Z1838 98),Z2690,(R Z3945 u93 93)⟩,⟨Z952,Z2043,(R (R Z3119 u123 123) u128 128),Z4039⟩⟩,⟨⟨Z305,(R u18 Z1299 18),Z2252,Z3644⟩,⟨Z541,(R u32 Z1618 32),(R (R Z2482 u111 111) u128 128),Z3876⟩,⟨Z781,(R u34 Z1911 34),(R Z2776 u53 53),(R (R Z3965 u79 79) u93 93)⟩,⟨(R u82 Z1010 82),Z2067,Z3321,(R Z4059 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4116,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1109 82),(R u98 Z2151 98),Z3462⟩,⟨Z400,(R Z1388 u95 95),(R Z2297 u61 61),Z3739⟩,⟨Z611,Z1752,Z2604,Z3911⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1983 u55 55),(R (R Z2910 u119 119) u128 128),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z176,Z4139,Z176,Z176⟩,(R u32 Z1197 32),Z2200,Z3546⟩,⟨(R u65 Z443 65),Z1418,Z2351,Z3787⟩,⟨Z633,Z1799,Z2653,Z3931⟩,⟨(R u82 Z907 82),Z2021,Z3007,(R Z4023 u23 23)⟩⟩,⟨⟨(R u65 Z233 65),Z1247,Z2232,Z3614⟩,⟨Z518,(R (R Z1473 u31 31) u61 61),Z2435,Z3849⟩,⟨Z723,Z1852,Z2699,(R Z3951 u109 109)⟩,⟨Z966,Z2047,(R Z3123 u128 128),Z4043⟩⟩,⟨⟨(R Z323 u23 23),(R u82 Z1316 82),Z2256,Z3670⟩,⟨Z548,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2487 u128 128),Z3882⟩,⟨(R u32 Z785 32),(R u98 Z1932 98),(R Z2805 u126 126),(R (R Z3971 u79 79) u109 109)⟩,⟨Z1023,Z2080,Z3328,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4124 u109 109),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1119 82),(R u98 Z2160 98),Z3467⟩,⟨Z404,(R (R Z1393 u95 95) u123 123),Z2329,Z3758⟩,⟨Z615,Z1769,(R (R Z2620 u55 55) u59 59),Z3916⟩,⟨(R u18 (R u1 Z838 1) 18),Z1991,(R (R Z2933 u59 59) u61 61),Z4002⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4147 u121 121),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1205 u23 23),(R Z2218 u111 111),Z3572⟩,⟨(R u65 Z450 65),Z1429,(R (R Z2380 u109 109) u126 126),Z3813⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u34 Z1810 34),Z2664,Z3936⟩,⟨(R u82 Z914 82),Z2029,Z3087,(R Z4027 u23 23)⟩⟩,⟨⟨Z244,Z1259,Z2239,Z3619⟩,⟨Z524,(R u32 Z1503 32),(R Z2456 u64 64),Z3861⟩,⟨(R Z747 u31 31),(R Z1877 u53 53),(R u125 (R u117 Z2743 117) 125),Z3955⟩,⟨(R u18 Z982 18),Z2054,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4048⟩⟩,⟨⟨Z333,(R u82 Z1329 82),Z2261,Z3697⟩,⟨(R Z560 u79 79),(R u34 (R u1 Z1666 1) 34),Z2541,Z3886⟩,⟨(R u32 Z789 32),(R u98 Z1943 98),Z2875,(R Z3975 u79 79)⟩,⟨(R u117 Z1065 117),Z2094,Z3339,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),(R u34 Z2119 34),Z3392⟩,⟨(R Z348 u79 79),Z1349,Z2268,Z3724⟩,⟨Z590,(R u98 Z1736 98),(R u98 (R u82 Z2577 82) 98),(R Z3900 u23 23)⟩,⟨Z795,Z1958,(R (R Z2884 u55 55) u64 64),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4130 u109 109) u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1176 u95 95),Z2179,Z3496⟩,⟨(R u1 Z417 1),(R u32 Z1401 32),(R u62 Z2335 62),Z3764⟩,⟨Z622,Z1781,(R (R Z2641 u119 119) u123 123),(R Z3922 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,(R u62 Z2966 62),(R Z4011 u121 121)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4155 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1218,Z2224,Z3582⟩,⟨Z492,(R Z1442 u96 96),(R u63 Z2392 63),Z3829⟩,⟨Z695,(R u98 Z1829 98),Z2680,Z3942⟩,⟨(R Z940 u23 23),Z2040,(R (R Z3096 u59 59) u64 64),(R Z4034 u93 93)⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1293 18),Z2245,Z3639⟩,⟨Z531,(R u62 (R u32 Z1516 32) 62),Z2474,Z3873⟩,⟨Z778,Z1905,Z2753,(R Z3962 u79 79)⟩,⟨(R u82 Z1000 82),Z2059,Z3317,(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1095 18),(R u34 Z2134 34),Z3452⟩,⟨Z386,(R (R Z1366 u31 31) u59 59),Z2283,Z3735⟩,⟨Z600,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2594,Z3907⟩,⟨Z816,Z1971,(R (R Z2907 u119 119) u128 128),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4135,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2195 u59 59),Z3524⟩,⟨(R u1 Z424 1),(R u32 Z1411 32),(R u62 Z2343 62),Z3773⟩,⟨Z630,(R Z1794 u97 97),(R (R Z2646 u119 119) u123 123),Z3928⟩,⟨(R u82 Z902 82),Z2017,(R u62 Z2977 62),(R (R Z4018 u23 23) u93 93)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4165 u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1235,Z2229,Z3595⟩,⟨Z512,(R (R Z1469 u31 31) u61 61),(R u63 Z2399 63),Z3837⟩,⟨Z720,(R u98 Z1839 98),Z2691,Z3947⟩,⟨Z960,Z2044,(R (R Z3120 u123 123) u128 128),(R Z4040 u109 109)⟩⟩,⟨⟨Z309,(R u18 Z1303 18),Z2253,Z3651⟩,⟨Z542,(R u32 Z1620 32),(R (R Z2484 u111 111) u128 128),Z3879⟩,⟨Z782,(R u34 Z1916 34),(R u117 Z2782 117),(R Z3967 u79 79)⟩,⟨(R u82 Z1011 82),Z2070,Z3323,(R Z4061 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4117,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1113 82),(R u98 Z2152 98),Z3463⟩,⟨Z401,(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3741⟩,⟨Z612,Z1763,(R (R Z2615 u55 55) u59 59),Z3912⟩,⟨(R (R Z828 u79 79) u96 96),(R Z1984 u55 55),(R Z2911 u128 128),(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z184,Z4142,Z184,Z184⟩,(R u32 Z1199 32),Z2205,Z3553⟩,⟨(R u65 Z446 65),Z1423,Z2368,Z3789⟩,⟨Z634,(R u34 Z1800 34),Z2654,Z3932⟩,⟨(R u82 Z909 82),Z2025,(R (R Z3016 u121 121) u126 126),(R (R Z4024 u23 23) u109 109)⟩⟩,⟨⟨(R u65 Z237 65),Z1248,Z2233,Z3615⟩,⟨Z519,Z1500,Z2446,Z3854⟩,⟨Z725,Z1854,(R u125 (R u117 Z2731 117) 125),Z3952⟩,⟨Z967,Z2051,(R u62 Z3194 62),Z4044⟩⟩,⟨⟨Z329,(R u82 Z1323 82),Z2257,Z3684⟩,⟨Z554,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2488,Z3883⟩,⟨Z786,(R u98 Z1936 98),Z2859,(R Z3972 u79 79)⟩,⟨(R (R Z1046 u23 23) u53 53),Z2083,Z3333,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4125 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),(R u98 Z2161 98),Z3488⟩,⟨Z405,Z1394,Z2330,Z3759⟩,⟨Z616,Z1770,Z2623,Z3918⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2005 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z4005⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4148 u121 121),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1211,(R (R Z2219 u111 111) u123 123),Z3574⟩,⟨(R u65 Z452 65),Z1430,Z2384,Z3816⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u34 Z1815 34),Z2665,(R Z3937 u121 121)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,Z3091,(R Z4028 u23 23)⟩⟩,⟨⟨Z275,Z1264,Z2240,Z3620⟩,⟨Z525,(R u62 (R u32 Z1504 32) 62),(R Z2458 u64 64),Z3862⟩,⟨(R Z748 u31 31),(R u117 Z1881 117),(R u125 (R u117 Z2744 117) 125),Z3957⟩,⟨(R u18 Z983 18),Z2055,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z4051 u93 93)⟩⟩,⟨⟨Z336,(R u82 Z1332 82),Z2262,Z3716⟩,⟨(R Z564 u79 79),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3895⟩,⟨(R u32 Z791 32),(R u98 Z1944 98),Z2878,(R Z3977 u79 79)⟩,⟨(R Z1070 u93 93),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3341,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1087 18),(R u34 Z2122 34),Z3427⟩,⟨(R Z352 u79 79),Z1355,Z2269,Z3726⟩,⟨Z593,(R u98 Z1737 98),(R u98 (R u82 Z2583 82) 98),Z3901⟩,⟨(R u32 Z796 32),Z1959,Z2901,Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4131 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1177 u95 95) u119 119),Z2185,Z3500⟩,⟨(R u1 Z420 1),Z1404,(R u62 Z2337 62),Z3765⟩,⟨Z624,Z1789,(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨(R u18 Z890 18),Z2013,Z2969,(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1224,Z2226,Z3589⟩,⟨Z497,(R Z1446 u96 96),(R u63 Z2394 63),Z3830⟩,⟨Z715,(R u98 Z1836 98),Z2681,(R Z3943 u23 23)⟩,⟨Z948,Z2041,Z3117,Z4036⟩⟩,⟨⟨Z300,(R u18 Z1296 18),Z2247,Z3641⟩,⟨Z532,(R (R (R Z1548 u93 93) u96 96) u126 126),Z2476,Z3874⟩,⟨Z779,(R u34 Z1906 34),(R u62 Z2767 62),(R (R Z3963 u23 23) u79 79)⟩,⟨(R u82 Z1007 82),Z2060,Z3318,(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4114 u109 109),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1103 82),(R u98 Z2145 98),Z3458⟩,⟨Z392,(R (R Z1367 u31 31) u59 59),Z2285,Z3737⟩,⟨Z607,Z1746,Z2597,(R Z3908 u109 109)⟩,⟨Z818,(R Z1979 u55 55),(R Z2908 u119 119),Z3993⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R Z2196 u59 59),Z3525⟩,⟨(R u1 Z426 1),(R u32 Z1412 32),(R u62 Z2345 62),Z3774⟩,⟨Z631,(R Z1795 u97 97),Z2647,Z3929⟩,⟨(R u82 Z903 82),Z2019,(R u62 Z2978 62),(R Z4020 u23 23)⟩⟩,⟨⟨(R u65 Z231 65),Z1236,Z2230,Z3596⟩,⟨Z513,(R (R Z1470 u31 31) u61 61),(R u63 Z2401 63),Z3841⟩,⟨Z721,(R u98 Z1841 98),Z2696,Z3949⟩,⟨Z961,Z2045,(R Z3121 u123 123),Z4041⟩⟩,⟨⟨Z315,(R u18 Z1305 18),Z2254,Z3661⟩,⟨Z546,(R u32 Z1623 32),(R (R Z2485 u111 111) u128 128),Z3880⟩,⟨(R u32 Z783 32),(R u34 Z1917 34),(R u117 Z2783 117),(R Z3969 u79 79)⟩,⟨(R u82 Z1012 82),Z2076,Z3325,(R (R Z4062 u93 93) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4121 u121 121),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1114 82),(R u98 Z2154 98),Z3464⟩,⟨Z402,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3745⟩,⟨Z613,Z1764,(R (R Z2616 u55 55) u59 59),Z3914⟩,⟨(R u18 (R u1 Z833 1) 18),Z1985,Z2922,Z3999⟩⟩,⟨⟨⟨Z185,Z4145,Z185,Z185⟩,(R u32 Z1200 32),Z2211,Z3559⟩,⟨(R u65 Z447 65),Z1424,Z2370,Z3793⟩,⟨Z637,(R u34 Z1801 34),Z2655,Z3933⟩,⟨(R u82 Z910 82),Z2026,Z3071,(R Z4025 u23 23)⟩⟩,⟨⟨(R u65 Z238 65),Z1254,Z2235,Z3616⟩,⟨Z521,(R u32 Z1501 32),Z2448,Z3858⟩,⟨Z729,Z1867,(R u125 (R u117 Z2734 117) 125),Z3953⟩,⟨(R u18 Z971 18),Z2052,(R u62 Z3196 62),Z4046⟩⟩,⟨⟨Z330,(R u82 Z1325 82),Z2258,Z3686⟩,⟨Z558,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2511 u53 53),Z3884⟩,⟨(R u32 Z787 32),(R u98 Z1937 98),Z2871,(R Z3973 u79 79)⟩,⟨Z1052,Z2086,Z3335,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4126 u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,(R u98 Z2163 98),Z3489⟩,⟨Z406,(R u32 Z1395 32),Z2331,Z3760⟩,⟨Z617,Z1777,Z2624,(R Z3919 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2008 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z4006⟩⟩,⟨⟨⟨Z194,Z4149,Z194,Z194⟩,Z1212,(R (R Z2221 u111 111) u123 123),Z3575⟩,⟨Z486,Z1436,(R u63 Z2385 63),Z3823⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u98 Z1826 98),Z2670,Z3938⟩,⟨Z917,Z2033,(R (R Z3092 u59 59) u64 64),(R Z4030 u23 23)⟩⟩,⟨⟨Z287,(R (R Z1286 u93 93) u121 121),Z2241,Z3632⟩,⟨Z528,(R u62 Z1510 62),(R Z2459 u64 64),Z3864⟩,⟨(R Z749 u31 31),Z1882,(R u117 Z2745 117),(R Z3958 u121 121)⟩,⟨(R u18 Z985 18),Z2056,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4053 u93 93)⟩⟩,⟨⟨Z342,(R u82 Z1334 82),Z2265,Z3718⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨Z792,(R u98 Z1948 98),(R (R Z2880 u55 55) u64 64),(R (R Z3978 u79 79) u121 121)⟩,⟨Z1076,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3382,(R Z4104 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
