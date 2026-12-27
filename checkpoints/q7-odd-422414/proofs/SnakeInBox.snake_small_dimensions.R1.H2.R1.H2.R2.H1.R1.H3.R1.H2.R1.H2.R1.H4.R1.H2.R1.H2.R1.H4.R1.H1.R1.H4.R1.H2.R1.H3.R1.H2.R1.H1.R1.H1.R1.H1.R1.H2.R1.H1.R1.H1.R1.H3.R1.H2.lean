import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2546960 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 92487031301390908245950482) (lf 52232909905947) (lf 3539279)) (node (lf 44532435656719) (lf 103366643826842) (lf 15101264080) (lf 3506559)) (node (lf 14698127515) (lf 15638012103) (lf 1666395090623021106) (lf 14631067738)) (node (lf 88858040197222780681601030) (lf 102158438002440724053245970) (lf 8658067553) (lf 868430))) (node (node (lf 13355786375) (lf 12416622771) (lf 53332555816989) (lf 3244381)) (node (lf 5570256915) (lf 139100906021021) (lf 2007269) (lf 136349106503696)) (node (lf 51131384569877) (lf 13691871370) (lf 139104933028083) (lf 14362001454)) (node (lf 15637749897) (lf 6241853525) (lf 3457297) (lf 14630568026))) (node (node (lf 2885804043) (lf 101717107957911) (lf 139103053766813) (lf 3309929)) (node (lf 116560313360530) (lf 614467) (lf 59930565173323) (lf 16241279000)) (node (lf 10335993998) (lf 14832738445) (lf 13872528070710125199416) (lf 12214640694)) (node (lf 4094009357) (lf 119311441748119) (lf 3522863) (lf 16241279077))) (node (node (lf 9887797121271134814221) (lf 16711622837) (lf 6510338127) (lf 3342709)) (node (lf 31338296188951) (lf 47834057990151) (lf 1941737) (lf 10469851164)) (node (lf 1417379) (lf 123709085556881) (lf 68727329235005) (lf 133053390143546)) (node (lf 26941189333009) (lf 123709622509781) (lf 3350935) (lf 26941189333009)))) (node (node (node (lf 1204363) (lf 133603213631667) (lf 12765570287405265141786) (lf 3342675)) (node (lf 114908697059469) (lf 1548349) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 120407060603019) (lf 14027399305) (lf 134156727763122) (lf 1876131)) (node (lf 2751782921) (lf 133605361361107) (lf 3293443) (lf 119861129461846))) (node (node (lf 11208417415) (lf 12416622741) (lf 53332555767837) (lf 3490145)) (node (lf 14161191059) (lf 16980091053) (lf 1612345848116297766) (lf 1335320)) (node (lf 121508719730843) (lf 6241755211) (lf 139104664576181) (lf 1876014)) (node (lf 58827831877675) (lf 16443416787) (lf 3490073) (lf 138553095848026))) (node (node (lf 80396297311661228071944203) (lf 100617260679318) (lf 123709890863261) (lf 3244397)) (node (lf 30238247673863) (lf 1679561) (lf 1630362445917470762) (lf 10940022812)) (node (lf 53328528744465) (lf 44535523106831) (lf 136905641238713) (lf 133053121708086)) (node (lf 12685025453) (lf 118761685827734) (lf 3408183) (lf 16913309820))) (node (node (lf 112711552966797) (lf 33539064487979) (lf 1843297) (lf 3449251)) (node (lf 84628054252200188107210772) (lf 13423403142) (lf 1908913) (lf 376867)) (node (lf 1876137) (lf 14027399313) (lf 14020102025498287898684) (lf 14362001475)) (node (lf 11879686289) (lf 136903762043081) (lf 3227973) (lf 11879686289)))) (node (node (node (lf 1105927) (lf 8929061901273753084066) (lf 990912328639266970) (lf 3473751)) (node (lf 936828446616682632) (lf 68723570860077) (lf 1876069) (lf 9664315408)) (node (lf 12550627467) (lf 1663051) (lf 2007157) (lf 16241279011)) (node (lf 7046766601) (lf 133605361344659) (lf 3449251) (lf 14362132566))) (node (node (lf 13745036271623) (lf 9002857885867424759956) (lf 68725718491165) (lf 3309923)) (node (lf 12013756563) (lf 9298010295745849426076) (lf 66527500755017) (lf 639000)) (node (lf 990895282651873428) (lf 7315628109) (lf 9298276040563618513076) (lf 16643981358)) (node (lf 58827831861259) (lf 14564368533) (lf 3227941) (lf 15033253984))) (node (node (lf 10403045515) (lf 31339772715033) (lf 9298167940976811344076) (lf 3482023)) (node (lf 47832446984199) (lf 1876173) (lf 68726792478797) (lf 10469531676)) (node (lf 417827) (lf 12322848423588720590862) (lf 136905574121656) (lf 12482887738)) (node (lf 15906349229) (lf 66526426882133) (lf 3522871) (lf 16912449638))) (node (node (lf 25839664226315) (lf 1414163272302936090) (lf 106389051217826615441096736) (lf 3375485)) (node (lf 50029725442067) (lf 7047028807) (lf 15638077617) (lf 12482723875)) (node (lf 1026919682631073954) (lf 50033618231379) (lf 139104127525053) (lf 835651)) (node (lf 1450129) (lf 1008925627905638600) (lf 3424585) (lf 1450129)))) (node (node (node (lf 4764917767) (lf 4094074931) (lf 1810525) (lf 3391835)) (node (lf 936845489248239752) (lf 12685107357) (lf 958565) (lf 15369109520)) (node (lf 120409073868939) (lf 58829174300683) (lf 68727597867061) (lf 12214255662)) (node (lf 12416589993) (lf 1744981) (lf 3383707) (lf 138552827412566))) (node (node (lf 110512261177481) (lf 1396146674501828646) (lf 139103322218715) (lf 3506535)) (node (lf 46731190542357) (lf 1540272) (lf 16712016073) (lf 827416)) (node (lf 10335993998) (lf 14832771277) (lf 2039929) (lf 12214452278)) (node (lf 4094009387) (lf 12617996333166656897094) (lf 3408175) (lf 835685))) (node (node (lf 13624369291) (lf 11511025036863824265240) (lf 9298154428528259072156) (lf 3506547)) (node (lf 14429642887) (lf 47834058006599) (lf 16980484301) (lf 123155772080156)) (node (lf 1466531) (lf 53331750412361) (lf 2072701) (lf 12483076154)) (node (lf 1360113478899384334) (lf 53332287332377) (lf 3440955) (lf 136355683172466))) (node (node (lf 9731956875) (lf 103916399583387) (lf 123709890961617) (lf 3383707)) (node (lf 50031738707979) (lf 7047028745) (lf 64329148424243) (lf 1335374)) (node (lf 30239724199943) (lf 50033618214931) (lf 139104060407996) (lf 15033172046)) (node (lf 32439284424723) (lf 1117015867454554312) (lf 3408207) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 102816619602099) (lf 12765570287955625001034) (lf 3162451)) (node (lf 44533509529617) (lf 103366643761306) (lf 123709823844560) (lf 3539327)) (node (lf 102814874558611) (lf 13490512009) (lf 134706483585203) (lf 15033172003)) (node (lf 92370185240710) (lf 102158438020455122562727954) (lf 8658034785) (lf 16241279054))) (node (node (lf 10134610055) (lf 12685058227) (lf 51133398294557) (lf 3318163)) (node (lf 5570453523) (lf 12685058205) (lf 57731273482311) (lf 138548129792016)) (node (lf 85835946946058649289785356) (lf 14631395466) (lf 136905641320661) (lf 14630469678)) (node (lf 1400875) (lf 7852499029) (lf 3277077) (lf 14630600794))) (node (node (lf 5033287691) (lf 101167352135846) (lf 139103322218709) (lf 3342697)) (node (lf 1237015) (lf 680003) (lf 59930564976683) (lf 16643981336)) (node (lf 18143888220177) (lf 8707854109071898132620) (lf 13872528070710125068344) (lf 15369420854)) (node (lf 7315365933) (lf 118761685926086) (lf 3244337) (lf 16242221170))) (node (node (lf 95117487743115) (lf 16711622825) (lf 6376087639) (lf 3252619)) (node (lf 48930482233367) (lf 56630151012359) (lf 1941713) (lf 133051376877596)) (node (lf 1482915) (lf 14027432081) (lf 14020102025498824900700) (lf 136351925076026)) (node (lf 1369121227708629008) (lf 136903762043093) (lf 3547567) (lf 1369121227708629008)))) (node (node (node (lf 1335435) (lf 133602945163411) (lf 121510733439131) (lf 3359063)) (node (lf 114910844559503) (lf 33539064504349) (lf 106994141352965631956762658) (lf 9664053264)) (node (lf 120409073885339) (lf 15638143177) (lf 1099011914909499570) (lf 1335398)) (node (lf 7046766631) (lf 133605361377491) (lf 3326211) (lf 123159664394326))) (node (node (lf 13355901063) (lf 16443187381) (lf 68725987057741) (lf 3514795)) (node (lf 10403111059) (lf 16980091037) (lf 1612345848116068390) (lf 376856)) (node (lf 121508719730829) (lf 7315497035) (lf 139104933028053) (lf 835630)) (node (lf 32438747488267) (lf 14295916693) (lf 3375389) (lf 15033213024))) (node (node (lf 9597722763) (lf 1515577) (lf 139103322218653) (lf 3309933)) (node (lf 47830433718279) (lf 1745097) (lf 1630362445917274154) (lf 10469359644)) (node (lf 1335331) (lf 43435743043599) (lf 136905641107641) (lf 136351656640566)) (node (lf 11879686285) (lf 118211594469526) (lf 3424567) (lf 868454))) (node (node (lf 918828891648401546) (lf 32439015923739) (lf 53332555800657) (lf 3506553)) (node (lf 84628054252200188107210760) (lf 1646665) (lf 1712305) (lf 1335342)) (node (lf 1482925) (lf 15101206673) (lf 139104664527069) (lf 14630469699)) (node (lf 11879653521) (lf 136904298930389) (lf 3260741) (lf 11879653521)))) (node (node (node (lf 1006706695) (lf 8929043885775664726162) (lf 120960977617050) (lf 3490135)) (node (lf 7674638247921714299016) (lf 68723570860061) (lf 827491) (lf 117657408552976)) (node (lf 14698111115) (lf 50033081294923) (lf 68727597867123) (lf 16241680498)) (node (lf 11879653543) (lf 981902380739747986) (lf 3482023) (lf 14362165334))) (node (node (lf 22541666230281) (lf 1499191) (lf 105181121517887267174711324) (lf 3342691)) (node (lf 14161240211) (lf 12685090993) (lf 66527500754985) (lf 14362001432)) (node (lf 990895282651873420) (lf 14027432139) (lf 9150688575524852891828) (lf 16912449582)) (node (lf 102815948431499) (lf 16443482325) (lf 3309861) (lf 133055940280416))) (node (node (lf 11476787339) (lf 66524279136281) (lf 8265136760400524181660) (lf 3359091)) (node (lf 12282159251) (lf 1876181) (lf 68726792478765) (lf 10469621788)) (node (lf 811043) (lf 12322848423038629232654) (lf 136905573990584) (lf 117660227125306)) (node (lf 25841409253391) (lf 66526963769431) (lf 3211577) (lf 16241279082))) (node (node (lf 25839664226311) (lf 1414162721943142426) (lf 106390194929471084095537184) (lf 3391869)) (node (lf 32437539397643) (lf 5973352521) (lf 129757943038128) (lf 12483584058)) (node (lf 1368103) (lf 63227757764691) (lf 139104597410012) (lf 16241279043)) (node (lf 1466419) (lf 1117015867454570708) (lf 3162443) (lf 1466419)))) (node (node (node (lf 79187223900077411688054791) (lf 7852171315) (lf 53332555817045) (lf 3473755)) (node (lf 1204243) (lf 16980091067) (lf 1876195) (lf 9664512016)) (node (lf 8043618171440365453450) (lf 58829979607051) (lf 112434528969722038816768052) (lf 12482723886)) (node (lf 15637815465) (lf 5973385299) (lf 3522823) (lf 123159932829786))) (node (node (lf 109962438189190) (lf 1396146674501828630) (lf 123709890977949) (lf 3539303)) (node (lf 10182981059645553156114) (lf 1507504) (lf 16712016041) (lf 1875992)) (node (lf 1261718) (lf 15906513101) (lf 70926621122665) (lf 117659958689846)) (node (lf 7315234859) (lf 12617996333166656897046) (lf 3440943) (lf 1876070))) (node (node (lf 13624500363) (lf 12416639157) (lf 9298167940976408625308) (lf 3539315)) (node (lf 14429905047) (lf 56630151028807) (lf 16980484269) (lf 10469810204)) (node (lf 1859747) (lf 53331750412305) (lf 70926889558125) (lf 15369453626)) (node (lf 1360112928808026126) (lf 66526963769417) (lf 3473723) (lf 138554706460786))) (node (node (lf 9731956871) (lf 102816351084699) (lf 123709823844560) (lf 3408255)) (node (lf 10537361555) (lf 99135754527527676485877768) (lf 1666395641519816786) (lf 14362001443)) (node (lf 56628540203047) (lf 63227757748243) (lf 1056863) (lf 827470)) (node (lf 63225878470707) (lf 1794139) (lf 3440975) (lf 63225878470707))))) (node (node (node (node (lf 1204359) (lf 133602945179827) (lf 12765570287955625000986) (lf 3277139)) (node (lf 82209907429036952849072140) (lf 846779546229620890) (lf 1859683) (lf 9663873040)) (node (lf 120407060603027) (lf 14564335817) (lf 134156727894226) (lf 15033720928)) (node (lf 1384489) (lf 120410953392339) (lf 3162371) (lf 16643981390))) (node (node (lf 11208351879) (lf 16443154611) (lf 68725718605853) (lf 3375457)) (node (lf 10134659219) (lf 16980091061) (lf 56631493189671) (lf 10469212184)) (node (lf 85837127663781805736280084) (lf 1679437) (lf 136905641320629) (lf 15033172014)) (node (lf 32438747504683) (lf 14564368595) (lf 3375385) (lf 133055537627226))) (node (node (lf 2885902347) (lf 101167352135830) (lf 123709890928797) (lf 3391851)) (node (lf 30238247673875) (lf 811075) (lf 58830516477995) (lf 16912449560)) (node (lf 53328528777241) (lf 44535523139655) (lf 13872528070709319761976) (lf 12214648886)) (node (lf 11879686315) (lf 972895731106496662) (lf 3162419) (lf 16643981413))) (node (node (lf 95118293049483) (lf 1116994424628740264) (lf 6376087631) (lf 3375481)) (node (lf 48932092846103) (lf 56630687883271) (lf 1941681) (lf 136349911810076)) (node (lf 1417385) (lf 15101206729) (lf 14020102025498824900668) (lf 138550948364346)) (node (lf 11879686289) (lf 123709622509769) (lf 3178821) (lf 11879686289)))) (node (node (node (lf 1335443) (lf 133603213598867) (lf 121510733373595) (lf 3408215)) (node (lf 114910844559501) (lf 68723570860085) (lf 106994141370980030466244642) (lf 100065222246416)) (node (lf 12550627475) (lf 14564270217) (lf 1099011914909499570) (lf 868387)) (node (lf 7046832169) (lf 120410953375891) (lf 3350935) (lf 14362124374))) (node (node (lf 13356032135) (lf 12685058197) (lf 53332555702301) (lf 3162467)) (node (lf 12013723795) (lf 139100905971869) (lf 1612345298024710182) (lf 12214255640)) (node (lf 846763051944411276) (lf 6241787981) (lf 139104933028021) (lf 868398)) (node (lf 58827831894059) (lf 14832836821) (lf 3178789) (lf 15369764960))) (node (node (lf 10403029131) (lf 31339772813337) (lf 139103053717661) (lf 3342701)) (node (lf 47832447000599) (lf 1876169) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 319523) (lf 12322848423588720623686) (lf 136904835801273) (lf 138550679928886)) (node (lf 15906250925) (lf 1777753) (lf 3473719) (lf 16241279078))) (node (node (lf 918828892453707914) (lf 1414163272303001642) (lf 53332287299617) (lf 3187075)) (node (lf 1269787) (lf 5436416071) (lf 15906709713) (lf 12214255651)) (node (lf 1876141) (lf 1008921229187940496) (lf 139104664527037) (lf 15033172035)) (node (lf 1450153) (lf 136904298930377) (lf 3293509) (lf 1450153)))) (node (node (node (lf 1543626759) (lf 8929061900174174208146) (lf 120960977551514) (lf 3539287)) (node (lf 936845489248256140) (lf 12685107381) (lf 860261) (lf 119856431841296)) (node (lf 14698373275) (lf 58829979639883) (lf 66528306159669) (lf 16644333688)) (node (lf 12416524455) (lf 1089988771796639890) (lf 3514795) (lf 133055269191766))) (node (node (lf 40133852274697) (lf 31339772796951) (lf 123709890978005) (lf 3424615)) (node (lf 14161436819) (lf 12617973936) (lf 13282128667113555558440) (lf 14630469656)) (node (lf 990895282651824268) (lf 14832738507) (lf 9298262528114529304756) (lf 102266795671606)) (node (lf 94569476931722) (lf 14832803989) (lf 3326245) (lf 136354475212896))) (node (node (lf 13624270987) (lf 66524279119897) (lf 9298167940976811344028) (lf 3391859)) (node (lf 14429642899) (lf 125358554317000) (lf 13429720636300764741676) (lf 117658213859356)) (node (lf 1368227) (lf 1712209) (lf 136904768684216) (lf 119859250413626)) (node (lf 1360113478899417126) (lf 53332287348761) (lf 3359035) (lf 16643981418))) (node (node (lf 43433863553039) (lf 103916399648939) (lf 106390194929471084095471648) (lf 3416479)) (node (lf 50031738724379) (lf 7047094345) (lf 1990771) (lf 1335363)) (node (lf 30239724216359) (lf 63228026200147) (lf 139104597409980) (lf 14362001486)) (node (lf 32439284441139) (lf 1117012018962530504) (lf 3244363) (lf 32439284441139)))) (node (node (node (lf 9597689991) (lf 4094107701) (lf 53332555817037) (lf 3490139)) (node (lf 5570224147) (lf 139100906021045) (lf 1908965) (lf 9664544784)) (node (lf 1286173) (lf 99739700883462732043010058) (lf 112434676543674628493180980) (lf 548910)) (node (lf 12416524425) (lf 6241820755) (lf 3490059) (lf 14630559834))) (node (node (lf 1138699) (lf 1396146674501730326) (lf 139103053766869) (lf 3211625)) (node (lf 99516339626131) (lf 12617973936) (lf 15638012073) (lf 835608)) (node (lf 1261710) (lf 14027432077) (lf 66528306077785) (lf 119858981978166)) (node (lf 4094042157) (lf 12617996333166656798742) (lf 3457327) (lf 868453))) (node (node (lf 15944059559947) (lf 12416639145) (lf 6510338139) (lf 3277173)) (node (lf 963870385950048390) (lf 56630687899719) (lf 139104127393965) (lf 15369207836)) (node (lf 10773348927599370633250) (lf 53331750363153) (lf 70926889492573) (lf 12483084346)) (node (lf 1450033) (lf 53332287234073) (lf 3506491) (lf 138555109113976))) (node (node (lf 79174434898054) (lf 846779546229620890) (lf 15101296856) (lf 3441023)) (node (lf 10537361547) (lf 14027399367) (lf 1666395641519816754) (lf 14362632278)) (node (lf 56628003266567) (lf 63228026183699) (lf 25636634718) (lf 1876046)) (node (lf 63225610002451) (lf 51133398278219) (lf 3457359) (lf 63225610002451))))) (node (node (node (node (lf 1335431) (lf 133603213615283) (lf 12765570287955624935450) (lf 3293523)) (node (lf 97316511015053) (lf 102816283967642) (lf 63229100089443) (lf 85771570872336)) (node (lf 102814874558603) (lf 15638077641) (lf 134156727894194) (lf 1335397)) (node (lf 3825541159) (lf 133605092925651) (lf 3187075) (lf 16912449614))) (node (node (lf 13355835527) (lf 12685090997) (lf 68725987057749) (lf 3440993)) (node (lf 12013707411) (lf 12684992669) (lf 1612345848116297798) (lf 286744)) (node (lf 103914386186381) (lf 5436448843) (lf 139104664576213) (lf 827438)) (node (lf 58827026571307) (lf 14832804051) (lf 3424537) (lf 136354072559706))) (node (node (lf 5033385995) (lf 101167352037526) (lf 139103322218701) (lf 3457387)) (node (lf 47830433718291) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 10469269532)) (node (lf 53328528777233) (lf 44535523139599) (lf 136905641238745) (lf 12214681654)) (node (lf 12684992683) (lf 118761685926038) (lf 3359031) (lf 16644874360))) (node (node (lf 112711552868493) (lf 1531963) (lf 6376054863) (lf 3424633)) (node (lf 48932092911641) (lf 118210990497927) (lf 1908945) (lf 138548935098396)) (node (lf 1482921) (lf 123709085524113) (lf 14020102025498824769596) (lf 639043)) (node (lf 1450157) (lf 136904298930391) (lf 3195205) (lf 1450157)))) (node (node (node (lf 89070240874630) (lf 6863008549520194945170) (lf 120960977617098) (lf 3424599)) (node (lf 792713258540826760) (lf 33539064438813) (lf 15302680738) (lf 102264245534736)) (node (lf 14698111123) (lf 15638012041) (lf 133605831098546) (lf 1335402)) (node (lf 7046897705) (lf 133605092909203) (lf 3416479) (lf 15369683030))) (node (node (lf 7305658333200028598407) (lf 16443220149) (lf 68725987057693) (lf 3260771)) (node (lf 14161207443) (lf 139100905906333) (lf 1908841) (lf 12482723864)) (node (lf 990878240020267148) (lf 7315529805) (lf 139104664330421) (lf 16241279022)) (node (lf 58827026554891) (lf 16443449557) (lf 3195173) (lf 15033221216))) (node (node (lf 13624254603) (lf 66524279136309) (lf 139103053652125) (lf 3285391)) (node (lf 47832446984211) (lf 1745101) (lf 1941613) (lf 102265050841116)) (node (lf 352291) (lf 12322848423588720623630) (lf 136905574121688) (lf 12482797626)) (node (lf 12684992653) (lf 53332287348821) (lf 3506487) (lf 16643981414))) (node (node (lf 1171471) (lf 1414163272303001626) (lf 106390194929471084095537232) (lf 3219847)) (node (lf 32437539397651) (lf 5973286983) (lf 15906513073) (lf 12215148598)) (node (lf 1876149) (lf 1728595) (lf 139104664395965) (lf 1876035)) (node (lf 11879653521) (lf 9150593986187843240136) (lf 3342661) (lf 11879653521)))) (node (node (node (lf 2617368583) (lf 1482805) (lf 120410617757850) (lf 3359067)) (node (lf 936845489248256136) (lf 12685107373) (lf 893029) (lf 123154966773776)) (node (lf 120409073868947) (lf 50033081278475) (lf 68727597867093) (lf 16912769148)) (node (lf 15637749927) (lf 1089990970819895442) (lf 3547567) (lf 136353804124246))) (node (node (lf 110510650499207) (lf 31339772698647) (lf 123709890977997) (lf 3457383)) (node (lf 15944596496403) (lf 1540280) (lf 13282196222757233557544) (lf 15033171992)) (node (lf 10403111055) (lf 15906480331) (lf 9298276040562678857908) (lf 12214362166)) (node (lf 1417261) (lf 1761367) (lf 3260711) (lf 138553498501216))) (node (node (lf 11476885643) (lf 66524279021593) (lf 9298167940976811278492) (lf 3424627)) (node (lf 12282159239) (lf 1630279) (lf 13429788191944442740780) (lf 119857237147676)) (node (lf 1400995) (lf 53331750412365) (lf 1121530463204868280) (lf 123157785346106)) (node (lf 1360113478899417102) (lf 66526426882073) (lf 3391803) (lf 16912449642))) (node (node (lf 43433863536651) (lf 103916399648923) (lf 106390194929471083827036192) (lf 3359103)) (node (lf 50031738707987) (lf 5436416009) (lf 64329148555347) (lf 639011)) (node (lf 56628003282983) (lf 63228026216531) (lf 139104597278908) (lf 14630469710)) (node (lf 63225878454323) (lf 1117015867454570696) (lf 3359055) (lf 63225878454323)))) (node (node (node (lf 10134560903) (lf 7852204085) (lf 68725987057755) (lf 3539291)) (node (lf 3422773267) (lf 139100906021037) (lf 1941733) (lf 133050571571216)) (node (lf 51129237069845) (lf 99740291233316286277107722) (lf 112434676557187076642734132) (lf 639022)) (node (lf 15637881001) (lf 7852433491) (lf 3326221) (lf 15369715802))) (node (node (lf 1812062219) (lf 1396146124410372118) (lf 139103053766861) (lf 3228009)) (node (lf 116558702747794) (lf 581699) (lf 1117020815994978472) (lf 868376)) (node (lf 1228942) (lf 15906611405) (lf 13872528070710125199448) (lf 123157516910646)) (node (lf 7315267629) (lf 12617996332616565440534) (lf 3506479) (lf 1876074))) (node (node (lf 24740957921293) (lf 16711622839) (lf 6510338135) (lf 3309941)) (node (lf 31337759301653) (lf 56630687948871) (lf 1135037413527748780) (lf 10469818396)) (node (lf 1384611) (lf 15101206733) (lf 68727329366109) (lf 12483117114)) (node (lf 26941189365777) (lf 66526963769369) (lf 3522875) (lf 26941189365777))) (node (node (lf 1187857) (lf 103366643826858) (lf 15101296848) (lf 3473791)) (node (lf 12550643867) (lf 14564270279) (lf 1666395641519685682) (lf 14630469667)) (node (lf 56628540137479) (lf 102157552558725185994768402) (lf 8658067577) (lf 835662)) (node (lf 63225878437907) (lf 51133398278171) (lf 3490127) (lf 63225878437907))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb523efc38b0785 0x19a42dd47e1860a 0x199a3f2c6350fc7 0x19a431347e78cd2) (w 0x19dc2be46678cce 0x19e433b47e98b32 0x1fae2be86250cef 0x19e42ea47ed88ee)) (q (w 0x1fc62c986368fdf 0x65412247f3895a 0x19de33b86648feb 0xf7c35947f78afa) (w 0x1fee19987e08ff3 0x1ada3fec17b03a9 0x82413f47ff87ae 0x200e340857c9003))) (q (q (w 0x3a402c1ad03ad 0x1712403c159041a 0x57410085ad0cda 0x171606d81408403) (w 0xf22404c22b0a6d 0x83a405c2fd060a 0xaac099480d8442 0x11fc1d287fa901f)) (q (w 0x204620a841308fa 0x204e15582990ec9 0x19c240ac6fd001d 0x18ac31448178b32) (w 0x206632885fc8c53 0x120240dc1ed0575 0x18ac2ff481d86ca 0x172a40fc5bf0bff)))) (q (q (q (w 0x19e430b45918b22 0x208615581348c2f 0x175a2eec5950bb9 0x177430e48238cea) (w 0x1c06380800e8bbb 0x3a412c6170ce1 0x1c1400748278e2e 0x20a6379800e8e0b)) (q (w 0xaec415c1c90561 0x16342f7482d856e 0x15f2417c5b5058e 0x110c16a467d8cfa) (w 0x73415c4831888e 0x1e22419c2a90af2 0x16f241ac46508ce 0x117c3ba48378b26))) (q (q (w 0x119c3c548398ef2 0x8f241cc83908c2 0x1c24007483b8496 0x3a41fc2d5107b) (w 0x1e24420c10f0226 0x210e23284670dfa 0x173a422c6790b8d 0x12842b948478b2a)) (q (w 0x19a43074849893e 0x182e33c860a8c1f 0x19fa377c6ef001d 0x16f62be85bd0ca2) (w 0x165c2e0484b83b2 0x213630a81d90b83 0xb52427c60f0bf5 0xf4c3a54851887e))))) (q (q (q (q (w 0x19ca429c73f0e76 0x65c0b848558cea 0x215e4248810832f 0x21663c786fd02e1) (w 0x15d242dc5e5058d 0x5c242ec49f0942 0x16d238bc7c90e2e 0x154a2c6c15d0b1a)) (q (w 0x71413f45b58a42 0x65a42fc297056a 0x154c2aa84a10a4a 0x1284283419782aa) (w 0xa6c14048618936 0x5540ac824890c7 0x444086870090cb 0x208c2e44867822a))) (q (q (w 0x21ae11f826f10d3 0x4ea436c5210a0d 0x21c6069886f821e 0x18942fbc6790bed) (w 0x21ce33a86188cf3 0x1df441848758c1a 0x15fc3da487786ca 0x160c3a548798b02)) (q (w 0x1f8c2e5487b8e7e 0x5c23f1c1d90b97 0x154c2aa822f0336 0x79c15c487d8392) (w 0x1e82440c2a910ff 0x3a441c7cd06ee 0x219400748858dd6 0x221e37c800e90cb)))) (q (q (q (w 0x22263d785830f9d 0x222e24d84a10a09 0x1a02446c1550305 0x80c13f46818c56) (w 0x12842a8488f852a 0xf4c3984891893a 0x10943cd48938e42 0x9c244ac6d90f6e)) (q (w 0x99244bc293035a 0x195a44cc16502d6 0xcd419046578cd2 0x1e8244dc413082e) (w 0x172244ec73d02f6 0x228632a889f8cea 0x194e2b388170ca5 0x3a40bc2270561))) (q (q (w 0x137a451c0d901aa 0x89c14048a5893e 0x172c11c48a78442 0x172c0ed48a983b6) (w 0x7ec0d688a89157 0xa1c0e381b49153 0x11943cd48ad8502 0x19b42c248af8ef2)) (q (w 0x57400085ad1163 0x69e0d381af1167 0x19520d7c3df0a85 0x228411d48b58cea) (w 0x6b40ed48b789fa 0x13f4450823e9173 0x161c2c280009143 0x161e080813c8b0b)))))) (q (q (q (q (q (w 0x175c45dc6750b71 0x22fe15882b4917b 0x5940b388c183da 0x1d8c0d687309187) (w 0x1ecc2308782918b 0x1cfc2308738918f 0x232e08a84129193 0x22bc22e84610eed)) (q (w 0x23360fd8272915f 0x177a467c17b03b5 0x144c2b345978b2e 0x6be12981ae8bbf) (w 0x12b2468c0c30281 0x164c2e648d382f6 0x7ec14387568b27 0x133c2b248d583e6))) (q (q (w 0x2366288857291af 0x236e28882890aed 0x1aca46ec8690471 0x14c09e48df84a6) (w 0x214621e885091c3 0x2bc09d48e3881e 0x239e1d7853291cb 0x1952454c17b1151)) (q (w 0x133c46c46559176 0x14442bb48d989f6 0x104a475c41911d3 0x21a413648ed822e) (w 0x191e328864691df 0x164c31b48f18bb6 0x15cc11785328b27 0x7ec13746378af2)))) (q (q (q (w 0x23d60d684ca91e7 0x6b426588f104e1 0x23de33a864491e3 0x118444348f98b92) (w 0x7ac04748fb8e0a 0x23fe2cb826c91fb 0xa1a322c8bb0c89 0x5ec11c48bb822a)) (q (w 0x240e1d985789203 0x24163d784610efd 0x22a44824907919e 0x180e33686029213) (w 0x19b42f9490b8bca 0xa1c0ab88ac8be7 0x24361868098915b 0xba2487c29b0aed))) (q (q (w 0xf2c1e3891185fe 0x24563fd847e9227 0x18d248bc38b082d 0x1fd444646358cd2) (w 0x246621b82d48feb 0x104a48dc3ad05a9 0x43c0a04335866a 0xf841f282d4923b)) (q (w 0x24862e581d4923f 0xe94491c3ed05a9 0x186644f8618924b 0x14d244fc35f08fd) (w 0x249e2a785550456 0x150a494c4351231 0xd7c16a492b87ae 0x24be0f98286925b))))) (q (q (q (q (w 0x7ec149865309fd 0x21a411d46538af6 0x10d440e82d49263 0x23642634933923e) (w 0x164e2c9823c91b3 0x132a49ac19b0aa9 0x1fd412449378c8e 0x1aa6354800e8feb)) (q (w 0x24e63808465110d 0x11943cf493b81aa 0x7ec498493d8efa 0x89c15c4931919a) (w 0x24f4496493f8576 0x242496c3e507c2 0x1e404a81eb0076 0x233c2e5823c8123))) (q (q (w 0x1e8403a81ad02f6 0x250623287230f46 0xb1c00088b10bc9 0x2dc01a80310bcb) (w 0xd607480eb0172 0x8ec2e385990b4a 0x4f4029828703e6 0x50c4a0875510ce)) (q (w 0x1b5c3d382530d2a 0x1e7437f873d0d6a 0x2de01e84650ed6 0x1e0a01ac1430069) (w 0x7cc28885130a12 0x171c335823b0a86 0x16942d485990b2a 0x1b4c3c38253006a)))) (q (q (q (w 0x1ce435886910f0a 0x2dc37b87670ef6 0x20c422483410122 0xb54192892d08fe) (w 0xf341f383e107ca 0xf406d80c30af6 0xba201ac93b127a 0x2de24083c305fa)) (q (w 0x88c15b4035806a 0x22ca05cc80d041e 0x14da2cac1f503f2 0x5c22e3c56f045e) (w 0xadc44c822b0332 0xb5237bc5c70572 0xe9c19c876786ca 0xd41e0848108fa))) (q (q (w 0xe9c23e4035927a 0x247c16a83c70ef7 0x57e0af800e9163 0x24f4458836100f9) (w 0xf2a458c0511016 0x14449c80b305d2 0x4ec458848107ca 0x4fa01ac035027e)) (q (w 0x247c1e0836100fa 0x102c384847f08fa 0x1bca458c1131082 0x1c5428982870ca6) (w 0x55c0ac87130d92 0x194e00786ef104e 0xae415b819904c9 0x22640e482ba8de7))))))) (q (q (q (q (q (q (w 0x1d9a496c6f30562 0xa1c496493982de 0x2c02989390426 0x249a329c13d0ca6) (w 0xb5249dc54f0942 0x194c49d849d060e 0x106421d8439086e 0x36c1e0848108fa)) (q (w 0xe141c688b10276 0x194e01a836f0716 0x228a458c0790279 0x105c09d813d00aa) (w 0x2dc48f87091082 0x2de01a8653086e 0x43c18283e1107d 0x11fc23e833300b2))) (q (q (w 0x194c05b840f0826 0x8541244035806a 0x247c49c8849125a 0x102c23f835f07ce) (w 0x4ec08a81010716 0xa9c09a40b7874a 0x1cf423287388ca7 0x20fe44f891e8e13)) (q (w 0x941e580b7127a 0x9c1e48005000e 0x24b601a80d9027e 0x141c13b82070de5) (w 0x24f411986f7091e 0x1c2410482489273 0x24b4224811b1272 0x2dc49e8397123e)))) (q (q (q (w 0xf2c1e483a507ce 0x4fc09d8025004e 0xc002800701b2 0xce423e4035806a) (w 0xb3c1fa80b78902 0x118c3ba47098592 0xd441ac8350eee 0x4f4055813e925b)) (q (w 0x1e3c233877c9273 0x4ec057889a927b 0x24b44a0c009021e 0x11fc3fd847c9287) (w 0x119c40a47fb8596 0x103409d8023110e 0x250c49680550ff6 0xa1a206c035127a))) (q (q (w 0x20ac15b47fb8412 0xada415c241040a 0x5c4158894584ba 0x96c0c18242928f) (w 0x79c4a3418382ce 0x20ae41586f90306 0xae440b81d109e5 0x3743fd882b0576)) (q (w 0x20ae49e83050616 0x20724a4c2970505 0x119c44380531056 0x10e421d813b0046) (w 0x105c1ca893d1022 0x250c165892d081a 0x20bc0ae482b806a 0xaec43e82b6905f))))) (q (q (q (q (w 0x21f6164892504be 0x249615d81c9056d 0x2494120848f0a0d 0x1bf416589470a6e) (w 0x251c1028182928f 0x14c06e87fb10fa 0xe5441586fd102a 0x105c011843b0872)) (q (w 0x250c496813b1022 0x10341658035127a 0x133c0ee84f28307 0x19c42dc856903ae) (w 0x17542eb85990b1e 0x6b420c830b04e2 0x1e4c206c47f0902 0xa4c390857b06ca))) (q (q (w 0xd436a87990ea6 0x40408a80ed00de 0x1e022c7c92d0306 0xa4c38f8365081a) (w 0x119c36987870ea2 0x3b4037857b0b1e 0x24b40c18101022a 0x11fc182847c8307)) (q (w 0x24b40c18439081b 0x163e1d785728307 0x1fee1af84e305aa 0xb5419083a5081d) (w 0x2044089882b86be 0x24f4496847f08fa 0x60c4948183006a 0x60e4968035127a)))) (q (q (q (w 0x21f638f84670e41 0x20aa4a3c5210ae5 0x24f423f847d060a 0x60c09e892d0226) (w 0x5ec435482b806a 0x35c149873b03f6 0x1e643a987910f2a 0x3b423388430daa)) (q (w 0x5ec3bf494b8186 0xa4c39c81fb10d6 0x1b4c3c3878301ae 0x3b44a188870ea2) (w 0x4f408081150226 0x10e40c1813f0186 0x4fc4a5892d1056 0x60c09e8101022a))) (q (q (w 0x24b44158439006a 0x25361f6881c9297 0xb5405c85090dee 0x119c42186fd01ae) (w 0x24f408a813f1286 0x102c21b8435006a 0x60c09e892d1056 0x6b43c046f79296)) (q (w 0x19c42cc85d504e2 0x2e428485110ace 0x1b4c3c380d70526 0x1bdc44386f90ea2) (w 0x3b44a1857b1296 0x4fc08081150226 0x20ac20584390832 0x60e0c1813d125a)))))) (q (q (q (q (q (w 0x21f22bdc59704dd 0x1b5201ac0350306 0x1c8a0c1c78901ea 0x1af22ccc72108c6) (w 0x126c24745d582f6 0x5a401c82d4891f 0x1e0423087b08073 0x1be605780dc8def)) (q (w 0x115622a82cf08ad 0x104c22bc3b30a09 0x10e42bb46fd8712 0x153c0cf85529057) (w 0xf2c17f83c69087 0xcd619a8416925b 0x150a49ec36108fd 0x144c33bc57d0cee))) (q (q (w 0x252e3f584729287 0x100c4a7c8730cf5 0x95c07549518afa 0x186411d40338066) (w 0x95e1bb81fb080a 0x186618983170bc9 0xc824a9c3e7078d 0x2556209840f00b2)) (q (w 0xa0226fc33f09bd 0x9ac2804957822a 0xc0c01d4959899a 0x1792010c19d0042) (w 0x248a4adc37906e2 0xd7c3b3492387d6 0x894117827e92bb 0x25400e803a92bf)))) (q (q (q (w 0x107c203401d8132 0x13ec315865892c3 0x211c30946598c3a 0x1c6a4b1c23b108f) (w 0xd6423b4965850e 0x25a615582b692cf 0x1a062be86810c25 0x252a4b5c67b0af9)) (q (w 0xa84365496d885e 0x25be20f84210e66 0x1aaa4b8c41f1295 0x19d433d497387be) (w 0x158c339c57d0ce6 0x17be2f782c68cf7 0x11ea4bac3d70d55 0xf54355497786aa))) (q (q (w 0x184e315861292f3 0xebc4bdc3b308f9 0x9cc2cb868292fb 0x178c2e8497f8afa) (w 0x15f411d86830ba3 0x260e02a813c9303 0x261606682531301 0x21024c3c2930d95)) (q (w 0xac1e348418dd6 0x25e4390402b8786 0x262e149826e9313 0xaea4c6c06d0129) (w 0x67c15d498f8496 0x19fe33f857c9323 0x174411f49938ca2 0xac17483c2932b))))) (q (q (q (q (w 0x26661f3847a932f 0x90c12280291119 0x266e19d847e8053 0xee23bdc3a50ef5) (w 0x188c32f497592ea 0x2676163851d0bda 0x267e29282050a0d 0x25aa2f4c5e9058d)) (q (w 0x9c42ebc5d70cea 0x26861d4854e8ceb 0x11ba375c6eb1145 0x30c09f48a392f2) (w 0x26961e6847c9347 0x14da2f6c5ed058d 0x269e282850f044a 0x12da4d4c3f9132d))) (q (q (w 0x26ae25384ad0316 0xb1a4d6c3e7132d 0x18ac30e490b9216 0x26be08c84168c3b) (w 0x4ea4d8c3e1132d 0x175c13749b38162 0x149c22185728baf 0x107c2b98732936b)) (q (w 0x1fac23a49b78832 0x17f64c985fc8fd7 0x253e2be894f0809 0x11fc4c9c3ad0901) (w 0x26ee14c82809373 0x2b409d49bd81fe 0x27064188572937f 0x4ea4e1c2df0699)))) (q (q (q (w 0x14409f49c581da 0x2dc16a49c78276 0x272e138871a9393 0x154a4e6c6810771) (w 0x56c24749cf84be 0x8560ac8214891f 0x14d2299c4a10a65 0x56410945358942)) (q (w 0x6d60ab81b48427 0x842298c4a10a61 0x564107421182b2 0x20262508808841f) (w 0x12fa29bc4a10a6d 0x56440644bf893a 0x239e25088e6901b 0x12d22e3c3b30b8d))) (q (q (w 0x126428e44b5892a 0xc7e160831e8a3b 0x12da18ec2c10639 0x126428f44b7892a) (w 0x146e24c851a8a3f 0x135a0c0c14d0301 0x125c26a44d7892e 0xe0e161838289ab)) (q (w 0xe021bfc2c306fd 0x54c24543818586 0x12260a984888917 0x6ba246c1530919) (w 0x11744b041af8b06 0x2e60ac80b892c3 0x69a100c1510401 0xb0430c41a7829e)))))))) (q (q (q (q (q (q (q (w 0x186623c87fa8583 0x256a3fdc45d12e1 0x1624000495b8586 0x62c580008b13) (w 0x12200dc59b0035 0x16b40ae40498b3a 0x166e2d7815c8b17 0x5722cec5b102b9)) (q (w 0x179c163415d8b66 0xb1e2f582c68b5b 0x15f217dc5f105f5 0x19a42d3457d8d06) (w 0xbee33482fa8b4f 0x16a22d0c6510b41 0x18ac02445a98c56 0x6e2f1801a8093))) (q (q (w 0x166a2d7c66d0c59 0x19bc2d6459b8cde 0x16c6331863e8b5b 0x17a22cec6630b39) (w 0x193c31745b38cc6 0x16de32785b68bc7 0x181a163c64f058d 0x188c2c445e78c46)) (q (w 0x17a631185ec8b13 0x22cfc5e10b3d 0x55400740018bc2 0x58e0b1800e82ab) (w 0x3a0adc15b001d 0x55c007414b8296 0x5660ac800e82af 0x3a0b0c161001d)))) (q (q (q (w 0x1c1c00745e18dea 0x17b6385800e8bd7 0x3a2f8c713001d 0x1c5400746078d92) (w 0x18ae387800e8c47 0x5c2007c689001d 0x2c0b84007800e 0x3600681708017)) (q (w 0x12220b8c2c50915 0xb142464489858a 0x5c624981708917 0x122a244c4930911) (w 0x12842e3448b8926 0x171e1b28618891b 0x95a30cc5810ff5 0xc544e1425788c6))) (q (q (w 0x1412317c71f0c5b 0x153a31fc48f12fa 0x1dec31f464f89ce 0x194639482d50c7f) (w 0x18ba2fcc8730bf1 0x3d44c5462f86aa 0x19a624785048cc7 0x562336c0b50a0d)) (q (w 0xe4a337c00b000e 0x1a0e282866d8cda 0x1014344c41908fd 0x187409d80ed06be) (w 0x119438f46c99006 0x266c4e046f58e46 0x1b22383c733088e 0x1c8c05b83c10dea))))) (q (q (q (q (w 0xb3c05a839306de 0x19a4328848f0a0e 0x1124317847e8d93 0x206441186630d96) (w 0x25aa385c67f12d6 0xc544a8470f90e6 0x1ca42bf87068e27 0x1c5605b86508e0f)) (q (w 0x1cc438a83e70cd9 0x123c36485050e0e 0x227a336c651059e 0x1ca44d386c9888e) (w 0x1c1e32882cf091e 0x1dee25884b3105d 0x4f409d802301b9 0x25462a482b48ff7))) (q (q (w 0x57418d84d3098d 0x129416e85e912b6 0xdc40c3824d02fe 0xeec4c0823f077a) (w 0x17441048719019a 0x15f438d88f70c26 0x1aac385896b1006 0xf341f387210b32)) (q (w 0x1c9c28781f30e2a 0x1cac24786e90e3a 0x1cb43918651064a 0x19b438385210e66) (w 0x11244c3856685bb 0x15c0da431b8832 0xa0413f816b094b 0x20c424685370e0f)))) (q (q (q (w 0x1405787f48e17 0x2405988ac92e3 0xb3c394870a92fb 0xd7c16e847f0a06) (w 0x1fa2385c6510cda 0x1ccc18d86710dea 0x1c6c23f87291062 0x1444328835f0e16)) (q (w 0x25c438c431b8cda 0x200c30983bb019a 0x1c842cc83930d56 0x1c541e6831b07ce) (w 0xb3c16e836f0a06 0x1cca16ec66d0ca2 0xc6e398857f0d92 0x7b433746c98ca2))) (q (q (w 0x151c2a584f3124a 0xd7c394833f016e 0x123c287820d08fe 0x1bd6328835f0a4a) (w 0x112405b854b1059 0x14841af86f508fe 0x1b2632886c90a4a 0xe4c49281ed0019)) (q (w 0x151c1f3854b09e6 0xb3c394833f016e 0x14941af847f06be 0x19b416e86c90636) (w 0xccc23f42dd8ca2 0x194421b889e8637 0x3fc09842dd85ba 0xe9c22b46518532)))))) (q (q (q (q (q (w 0x141c1d4850e88af 0x1bc076813c8cdb 0x4f4025812e8d93 0xa9c15c46f581fa) (w 0x1c5605783928e17 0x3024b8c2cf07e9 0x4bc09980a5045a 0x112449e422d8276)) (q (w 0x270e02981b4930f 0x2c00680071109 0x274e1b7850893a3 0xa0413f84dd0949) (w 0x2756002811a89bb 0x101a4ebc06f027d 0x34c12249d98e1e 0xa6c2bc420b8416))) (q (q (w 0x27761b783ba93b7 0xae24b8c97108f5 0x195c2fd49df8512 0x121c31789e189f6) (w 0x265c39083770e5a 0x119439582dd0e5e 0x144c1d383ad0e3e 0x110c39982dd0e5e)) (q (w 0xb5421a87230e62 0x264c16a49e38e52 0x209420249938e52 0x264e4f18992904b) (w 0xada4f1c6730acd 0x43410949e58496 0x18e24f3c28304fe 0xb7c25384030c3a)))) (q (q (q (w 0x1c7c2438639862a 0x1c824f4c3770e5a 0x153c25789e9135a 0xe9c20c82dd0e5e) (w 0xeb439584350e46 0x264c39482d50766 0x98413189d093d3 0x26b42cc49eb8e52)) (q (w 0x10d41d3899313d2 0x263a2ccc72905aa 0x20942b3499383ba 0xae2412c29301ea) (w 0x23614c8133011a 0xad24f4c59908f9 0x3341dd49ed8496 0x27c616c82c093df))) (q (q (w 0x190a4f9c5e90c81 0x144c4f046438002 0x1cac399862f090e 0x1ca423f85c70e5a) (w 0xb74397872106ee 0x1ca416a83e10b32 0x1caa317c73113d2 0x27d61dc89e185be)) (q (w 0x70c26a85e90c95 0x166c31e84b48c97 0x131c323861093ef 0xc5416f84870772) (w 0x1ec09f461186ee 0x27ee08a841493f3 0xf1c01580ab1109 0x2ac02c888493fb))))) (q (q (q (q (w 0xf1c015840f0826 0x28061d2895493ff 0xb54317872313d2 0x4fa317c5990e52) (w 0xf8443e4a0381ae 0x1ca416a862f08fa 0x109441245998b32 0x209603789a28c5f)) (q (w 0x3b443ec0c30275 0x281614482b69347 0x281e0f382970571 0xb542cc83eb13d1) (w 0x139c4d045998e52 0x15ca4f4c9551343 0x14442a94a098a56 0x283605b85989417))) (q (q (w 0x100a507c22f0a65 0x9c1e546598cb2 0x284e50285669423 0x25ac4a188550496) (w 0x227c1e684190a26 0x1cc416e872f0b32 0x15cc5078578913f 0x1664223899a941f)) (q (w 0x111c16e82cf141e 0x283444f87330b32 0x266e1b783c2913f 0x135a506c2e10bc9) (w 0x285626684c70376 0xe024e8c72913a1 0xc5420143819216 0x21cc4cb872d06de)))) (q (q (q (w 0x25bc2bc4a1792d6 0xd14237496f8832 0x21cc31483b90806 0x19f44b588030c1e) (w 0x131c243872a9433 0x286e3968315099e 0x19dc29f818f0969 0x19f43f3848709ee)) (q (w 0x16cc31e8649142a 0xc5438983750b5a 0xb5227bc96b11ee 0x4e22d6c44d089e) (w 0xfe231ec0ed00de 0x16343264a15859e 0x163e1d6858e8c9b 0x283a50ec1e913a1))) (q (q (w 0x25642044a1f8b1e 0xd641ab84f692b3 0xaac15c44f788de 0xf0c05783969443) (w 0x192426a4a238792 0x28964b9873089ab 0x8740c784d302b9 0x17a429f85630ace)) (q (w 0x13dc1ba85131286 0xd641ab872d0e26 0x1f9c42a8a2508de 0x200c33e896b0c52) (w 0x1cc4374871d0e4e 0x13de0f882b8843b 0x1a2c3658a278556 0x265a514c149028a))))))) (q (q (q (q (q (q (w 0x15cc165858f0752 0x13d43948a1b0c6e 0xddc4fa46378e66 0x184c47b86370e42) (w 0x107c20c880312d6 0x1aaa10eca25043a 0x27d639986379452 0xd5c1c0839f0ac6)) (q (w 0x101c23780a106b2 0x252c43988550c52 0xc54389896b1006 0x1c7439384cf0e5a) (w 0x7c42794a1b876e 0xe7c29f84af1457 0xd5c1ad83810d16 0x11bc050835506b2))) (q (q (w 0x1f9c4398629080e 0x1c4c33e896b1006 0xedc50d872d062a 0x874398871d0e4e) (w 0x541a94a1b944a 0x5c2516c2e1077a 0x28be1a984cd05be 0x28b42c2803f008a)) (q (w 0xd5c2f4885b0c62 0x18a4203846f06b2 0x183c43988f70bfe 0xc5433e896b1006) (w 0x28641bc83710e5a 0x1c743938a1b0e42 0x286e512821d0dd2 0x87e2a2821f0a39)))) (q (q (q (w 0x28c629383870a09 0x15da10fc21f0a7d 0x1ccc33b85110556 0x7c415582bc9467) (w 0xd6c3458a330496 0x197410f84a3069a 0x28c416a82eb058e 0x1cb42478315098e)) (q (w 0x1c9c39484cf09b2 0x107420c872f0e3a 0x1ccc21086cb0836 0x23dc33e87e7083e) (w 0x1cac40185ff12d6 0x28cc15585789467 0x108436584190e62 0x87450d841f0e66))) (q (q (w 0x132c396421d944a 0xa244e54a33899e 0x104519857912de 0xd341a9835912b6) (w 0xee41fe83ff145a 0x165c30788f70bfe 0x15f433e896b1006 0x874390872b05be)) (q (w 0x107420c86e90e4e 0x289450d841f0e66 0x87629485068083 0x6024e5c4d912a9) (w 0x15140c48013046e 0x12c417d83510956 0x1c9c2db82c706b2 0x4e3f386350e3a))))) (q (q (q (q (w 0x15940c0c24b1409 0x18141c185131286 0x272c399842b0026 0x215420c8723099e) (w 0xdbc40185ff12d6 0xee41de809d073a 0x62616f867d0c1e 0x8de19683290699)) (q (w 0xbee50782cf12a9 0x16de27981f10d15 0x24e5c35506b6 0xd441a68043002a) (w 0xee404e89cb140b 0x1c8416f8893077a 0x12c42f7871d0dd2 0x1ccc289853f095e))) (q (q (w 0x18141c184f505f6 0x2740c482370026 0xee41de836f073a 0x200c30787e70bfe) (w 0x1c7439382df0cfa 0x106402087230e62 0xe0a009c8930e42 0x6261dc83bd013a)) (q (w 0x2741c18a050c11 0x283a1c1c3b9077a 0xbee17d85730752 0x622009c0130e55) (w 0x40420943a99216 0x1ec05788848c13 0x104c20a813b00aa 0x5143554893827a)))) (q (q (q (w 0x16cc31084329217 0x18861b785048867 0x13f427d80a306fd 0x272e151800a8147) (w 0x1a2c502c1f10575 0xc7a50dc24b06b6 0x121c1a8834d0086 0x180c50d80a30946)) (q (w 0x12c42d9885b0bea 0x1c9c4a185130a7e 0x19f43f386570e3a 0x109c21588030bfe) (w 0x10641c58608863f 0x1caa251c42f0d96 0x1cbc1db8731063e 0x10439180130946))) (q (q (w 0xb9c01b802e863f 0x5cc42080d900f6 0xd6c1a2868b095a 0xc4420a863708ee) (w 0xb543958487098e 0x13643968955070a 0x106439482fb099e 0x23dc33e86350026)) (q (w 0x1ccc401862912d6 0x13d40208723063e 0x255426c8a2a805f 0x17a432f821f095e) (w 0x1c8c20c871d0e4e 0xb241fc40378e66 0x1a2c01b839912aa 0xd541ac835706b6)))))) (q (q (q (q (q (w 0x1644fe84690e62 0xe2c20c8413081e 0xf2a01bc7230e5e 0xdc1a682d70dd6) (w 0x103c209831100b2 0xc7c017872f0716 0x19f440187e70bfe 0x10439180130832)) (q (w 0xbe16b83c88027 0xde1988329098d 0x4e39889730025 0x192202cc38b13fd) (w 0x7c415e421f8b62 0xaf62b3824b0512 0x1a2c4fa89430a26 0x2154314846f06b6))) (q (q (w 0x1cc44b588031296 0xaf433b42e78026 0xea215ec96b10aa 0x1cac16f82bd0a2e) (w 0x104398871d0e4e 0x19f430782e70e42 0xd6c345835706b2 0x4c401862908de)) (q (w 0xb9e009894b13ea 0x1cbc17dc38b0cd1 0x27d415e85110a26 0x18a4237835b0d16) (w 0x4c39888031296 0x4e020872305ce 0x4a020c90b0d95 0x6d2009c73112e6)))) (q (q (q (w 0xa0a14fc287053e 0x88c10942bd8536 0xc7e143828305cf 0xe522d8c2c91429) (w 0x20422d9c4150166 0x17d600987250e52 0x17d231bc95d08fd 0x18da2fac3950166)) (q (w 0xb2c00987250e52 0x25ce26784f28c93 0x25c62cc835f12e1 0x10dc39183770e25) (w 0x166439689710832 0x1cbc39080130e4a 0xb242fa895492e3 0x92c33b45f58596))) (q (q (w 0xa2424082b7079a 0x144c2fa84190ace 0x1c941b287310e5e 0x215439989710026) (w 0x106432445f592d6 0x17d439183770e26 0x1cbc39089710e5a 0x192616f83b88beb)) (q (w 0x25d24b8c36f0771 0x123c16f89a706de 0x1ca433e860f0e56 0xb7416587210e62) (w 0x17d600987250bea 0xef24bac0b512f9 0xf8423e497d85be 0xbf451149f58c6e))))) (q (q (q (q (w 0xf9440e49fd8596 0x27f4240489f913e 0x1c9444f85f493ff 0xb3c50745f58026) (w 0x103423f85990676 0xf4417082c08677 0x4ec06183bb077e 0x101420180ed01e2)) (q (w 0x19f44b5860f10e6 0x1cc4374872706ee 0xf944ff43d185d6 0x1b2c39183d10e42) (w 0x1064418844b0872 0x1c942fa87290676 0x283a19dc72f0026 0xc8420a43d189b2))) (q (q (w 0xe5400480b30643 0x30c4be49ff92aa 0x3b409d872b12fb 0x25ac3078873080e) (w 0x1c8439683150cfa 0x106440e889f079a 0xb7420684390e46 0x17d400987250676)) (q (w 0xcee10482428027 0x1a2a2fac36f0c11 0x1bac35580790292 0x1826390813b027a) (w 0x131a375c25f0569 0x404449455f8abe 0x13cc25c801c9127 0x98c4f581d1039e)))) (q (q (q (w 0x1a2c0f882bb0572 0x227e009835506b6 0xdbc188855f09f5 0x1b2c0808413082a) (w 0x227c23a4a0f885e 0x195c47b8629141e 0x121c33e896b1006 0x1ccc39687230e56)) (q (w 0x221406a8720913f 0x26ac011807905be 0x17a4320813b027a 0xd6438e8727084e) (w 0x28561ad868b06ae 0x1e444280d51311 0x221609d813d0046 0x4c29c8a151296))) (q (q (w 0x1a2c33e86350e66 0xeac116498986b6 0x12c37a84110757 0x8c1a7807d0622) (w 0x4ec09e888500de 0x227c39748858202 0x224c365489f8e4a 0x224e1ad868b1216)) (q (w 0x283c23788850081 0x195c47b88190c52 0x19f44b5867f1006 0x1cb4449872b090e) (w 0x1bc1a848858e66 0x283e037813c9127 0x1c8c3978885113d 0x13642b948858e4a))))))))) (q (q (q (q (q (q (q (q (w 0x13f41b7851112aa 0xc4446c489f8a02 0x2366209841506de 0x1ec0fd8a030e31) (w 0x236408a88410e36 0x25ac32b88f7113e 0x1a2c39584870cfa 0x85244fc72d06b6)) (q (w 0x280e12482470442 0x12b41e482df0e41 0x35c1248173005a 0x28560f981fb0e32) (w 0x285413788db09f9 0x45442083cd0e36 0x18a446c847701da 0x18d432b882311ee))) (q (q (w 0x121c33e896b1006 0x1cb4397889f0e56 0x404020489f8e46 0x25ac32b88f711b2) (w 0x227c39584870cfa 0x1c8c392872f110a 0x28544c548858e5a 0x2104080871b0d96)) (q (w 0xf34420c0ed022a 0x1ccc23a894b1312 0x25ac411867d0c6a 0x4ea44fc8030c52) (w 0x1b2c080860912fa 0x224a236c46d1216 0x2104304813d05be 0x227c236846f079a)))) (q (q (q (w 0x18d441188190c52 0x25ac33f88030c1e 0x1ccc39584870cfa 0x28aa420c4190e5a) (w 0x1a2c25c854f0ad6 0x252c1aa835b079a 0x18a4009841908ea 0x1104365890b1006)) (q (w 0x1ca4442884110a2 0x1b2e39187250e5e 0xb52420c9790771 0x11ba442c3e907c6) (w 0x1f82449c427079e 0x249a3f0c3ad0672 0x103a44fc2cb0972 0x89c4e845b38b66))) (q (q (w 0x416082841291b3 0xb7c1a2855f0145 0xa742bb455f9356 0xc1c49348db8a5a) (w 0x11f4365490b8596 0x1ca4485848092fb 0x1c8c4be84370b32 0x24ea485c0130d96)) (q (w 0x11f24bec4a7095e 0x1c8c48589898872 0x195c27d490b8d96 0x24542d9498b8cfa) (w 0x248c21b83eb122b 0x242c1f387230e52 0x14d2365c6cb0026 0xabc2bc490b845e))))) (q (q (q (q (w 0xb2c1678598855f 0x11426885e48b33 0x133426382e305b6 0x25843958487094e) (w 0xdf430e863511ee 0x200c33e896b06ea 0x1ba438e87270e26 0x107c39683150e5e)) (q (w 0x265a50ac4af0d96 0xddc39089270596 0x4c394871306de 0x1b2c20f872d0e5e) (w 0x249e3928733142a 0x25640d8837d0001 0x106c4b785ef0e36 0x1ba438e8727083a))) (q (q (w 0x256626384cf099a 0x1c844ac899b0e25 0xb5c16f82e305b6 0x23dc3958487094e) (w 0x25ac30e86350cae 0xc5439788030cfa 0x249c39286cb0e5a 0x97c38c499b895e)) (q (w 0x155428884fd03f6 0x133c4b7871b0a9e 0x23dc3958487098e 0x1cbc33e896b0cae) (w 0x1c94365872d062a 0x249e4cd8013124e 0x13f40f9826b12c9 0x3b40d1854f0a22)))) (q (q (q (w 0x195c47b8407099a 0x200c33e896b0c3a 0x266c493872b090e 0x1cb418a872f0026) (w 0x288c39049278d96 0x25f44b2c2d705be 0x1cac243867d0c6a 0x1b2c396872f07f6)) (q (w 0x25be49385990026 0x135a4bec83108f9 0xcbc0dd89ab043e 0x129c26384cd05ea) (w 0x17fc31a88f7069a 0x2594401867d12d6 0x25bc2ac872b090e 0x1cb418a89270b32))) (q (q (w 0xfec00985390e4e 0x102210fc72f0d96 0xb022ccc3bb1346 0x11ca067c2d9019e) (w 0xddc32449279452 0xb6c4ac89268c93 0x121c39984a705c6 0x12bc3968a15062a)) (q (w 0x18743f486250e4a 0x23dc33e86570c6a 0x1cac40186ab12d6 0x87c39786cb079a) (w 0x5241aa85b692cb 0x107c30c85b788de 0x1aac3f486250e4a 0x133c4b2821f079a)))))) (q (q (q (q (q (w 0x25ac47b8487098e 0x1cb418a872b0e5e 0x249c39249658d96 0xf3435587e90c4a) (w 0x249e4b28733043e 0xc5417182db12b1 0x5c4ac42db890e 0xd341a984ad06b2)) (q (w 0x2594399892705b6 0x23dc3968315090e 0x17fc30e86350cae 0x1cac401867d12d6) (w 0xb6e39786cb0e4a 0x19f2493c6810c91 0x18742cc49598cae 0x1cb418a88030c26))) (q (q (w 0xb6c1f3872106ee 0x1cbc365821f079a 0x13644db421f8026 0x166612f855485b7) (w 0x151c33446cb8026 0xcfc19b840e92cb 0x266e21f894692df 0x22120e5c1cb0269)) (q (w 0x265a4b7c38b12de 0xb524dbc3c30602 0x3b43044a158672 0x200c30c861d12c2) (w 0x1c941db872d062a 0x18c45174609879a 0x256c2f48045007e 0x28b44b0835906ae)))) (q (q (q (w 0x184c30e88f708de 0x200c4b586250bfe 0xdc439683150fd2 0x107c30487211432) (w 0x13d4374871d0e4e 0x18261e68725043e 0x128c4a589650b6d 0x25bc35587e90c4a)) (q (w 0x1c9400987290716 0x87c3048723079a 0xb7c4b885048947 0xe0a2dbc72b091e) (w 0x11b44a543839126 0x11b640186130e4a 0xd5c23684270751 0x1cac16f838306b2))) (q (q (w 0x200c31285ff0c26 0x1c8c25187210fd2 0x1c7439387330c12 0x1c9410f84f50dd2) (w 0xb6c38943a9879a 0x2214247850506de 0x4c29087250e52 0xb6e396821f0752)) (q (w 0x184c16d85b70e41 0x4c29083cd1006 0x266a16dc21f0752 0x2732236c88512de) (w 0x123c16f850506de 0x1c8c23687210e56 0xf341d4852105b6 0xb6e009821f0e52))))) (q (q (q (q (w 0x1cb424786210e25 0x9044c087188753 0x4c25c8a1688db 0x1c84392841f05b6) (w 0xbbc1c044a38e66 0xbbe237834d0736 0x13cc34581991439 0xbbc2dbc35506b6)) (q (w 0x1c4c26889610142 0x158c267872d062a 0x153c2aa85110a4a 0x19c42ff861d0946) (w 0x1c9c3f488030c4a 0x4c10f84f50e3a 0x1c94399841f05b6 0xfc00b85e485df))) (q (q (w 0xdc41bc835906ae 0x1c4c316896106a6 0x18742ff841f062a 0x1cb400bc2df1006) (w 0x1cac31a82df0956 0x1c7439384af0cfa 0x8e201fc7250dd2 0x123c00b850f03e6)) (q (w 0x1b2c12587190e56 0x1cb4389836f0aaa 0x1c74393867d0b22 0xb6c009821f0dd2) (w 0xbbc01f8725083e 0xe2c4db40178e66 0x143c0f9846c807f 0xfc2aa824b091e)))) (q (q (q (w 0x4c1c583c70186 0x87c00b872305b6 0x14141b78840807f 0xbbe16f821f0e4a) (w 0x1a2c27480670129 0xd4c1aa835b00de 0xb544e884c1069a 0x144429185250ac6)) (q (w 0x123c16f84a705de 0x1cb425d84b90e56 0x87c0098729095e 0x1fa433887330e4a) (w 0x18d440186130bfe 0x19e01f87210cfa 0x158c26785b71145 0x153c2aa85110a4a))) (q (q (w 0x19c401f872100ce 0x4c10f87e90c4a 0xfe39982db0e4a 0x1ba438e89e10705) (w 0x1fa4312897909ea 0x1ccc20c80590e42 0xfc40185ff0c26 0x1c9400b82db0e46)) (q (w 0x27840c44067843e 0xd6423582c70c0a 0x10ac02c872100ce 0xfc3098419084e) (w 0x13d438e87271006 0x5c39187330e4a 0x15d200bc21f05b6 0x14841d4403f89b6))))))) (q (q (q (q (q (q (w 0x1660098017043e 0x214416a84d9128d 0x16439140678712 0x12e4247850500ce) (w 0x5c290854f0e52 0x166009821f05b6 0x251c2bb81d111b1 0x210c2a980590832)) (q (w 0x87c16d80170a42 0xa5c15a40178026 0x19e104802880b3 0x5c10f894d05b9) (w 0x268c20240138026 0x4e009871e802f 0x13ec280821b0a3d 0xb6e29582d4843f))) (q (q (w 0xb52177c3d513dd 0x11ca1c1c8511412 0xa944e843898cce 0xb2c22943a98552) (w 0x11b612f82b688d7 0x1412251c0c313b9 0x2742260c3870a46 0xe3c1e345b783da)) (q (w 0xb2416783ee8c13 0x1886111820e87df 0x197a316c7f70a89 0x7cc28346678bd2) (w 0x1b2e1e984768d17 0x412374c1b10999 0xe941cb41058722 0xf4616783d08e4f)))) (q (q (q (w 0xeea10fc667043d 0xddc1dc466786ee 0x2106069813a8fef 0x11fa2eec5dd04e1) (w 0x90a421c3ed1062 0x20c41e8489383e6 0x236621c847e9147 0x15d24b2c52d0aa5)) (q (w 0x151c16a83a9067e 0xeb4394830b0976 0x15dc26c82da8a8f 0x12e425d83a90af2) (w 0xecc16a42db8e52 0xb6c1d483390aea 0x1ca418384ed0976 0x25c62b682b492df))) (q (q (w 0x13a41d489510ae9 0x1542270c4bb09c2 0x7b44f589d10a5a 0x25c42a8495183ce) (w 0x25c64a884db13d6 0x25e62b987e10a9d 0x160c398854b0575 0xddc4fe87209337)) (q (w 0x106419c865905aa 0x155413183a90af2 0x14ac39784871336 0x13cc4bc85110a42) (w 0xc54270895112e2 0x1cc4399872b0e5a 0x1ca439285830b02 0x153a4bcc71f0e46))))) (q (q (q (q (w 0x12024bdc3eb12f6 0x14a42bb48439086 0x26de29485749337 0x121c2ad855d0cb1) (w 0x1c8439783770c22 0xf341f683e705ba 0x120418a857f0e62 0x1576009872b0e5a)) (q (w 0x157439987291085 0x18e429d86588c23 0x14ee18a848706ee 0x15ac27981e70b6d) (w 0x14ec39786830a52 0x20c41f2830b0e42 0x123c23f84190886 0x1844398872b0e5a))) (q (q (w 0x25e42ae87330e52 0x1204391871f0026 0x25ea29dc01312f2 0x15fc398895d09ce) (w 0x171a2aec0130e52 0x16de2ae87330e52 0x18464ae844308f9 0x14ec2ae87330b6e)) (q (w 0x14ee009872912f2 0x13ca12bc0cd04ad 0xb6c2aec95112e2 0xb6c2a3855c85b7) (w 0x160439985830e62 0x136450082d485b7 0x196c0fd857a8a8f 0x85412284fb0e32)))) (q (q (q (w 0xdbc1c683c1090e 0x1cac396871b01da 0x152c2d98415081e 0xa24152829b0a22) (w 0x15e42b983330e5e 0x151c1c1858f128e 0x1ccc16d83050fc2 0x1ca42c185810e62)) (q (w 0x18da16dc53b0026 0x1cc449183eb086e 0x287a1c1c7290afe 0x10e439482dd0a8e) (w 0xe0c46c87328a8f 0x14ec00982db0e4a 0xfac19985b28af7 0xb742a3892307ce))) (q (q (w 0x1ccc21c857b060a 0x1ca416d87250706 0x157216dc53b0026 0x1604398873309c2) (w 0x120439243338b06 0xcce16d80130666 0x1c944ae843508f9 0x4c39487330b02)) (q (w 0xe0e19982db0a76 0x15e41d482630aa9 0x136c4f585548753 0xae21d4c96f0752) (w 0x25bc4a8854f0ade 0xccc1c182db0752 0x15fc4c487328667 0x160c39282db0a76)))))) (q (q (q (q (q (w 0x4e00983330e62 0x14d216dc22b0ae9 0x1542199c551075e 0x34c10a4383845e) (w 0x10121d4c243048e 0xf5435644e181ea 0x1d2c1ef86ac8a6b 0x1d2c1eb86ac8a77)) (q (w 0x15760a286ac8a8f 0x8022bdc2930ad1 0x111416a458f813e 0x2c37745b78892) (w 0x15e231cc743001a 0x1c31c46598886 0x196e07682708c73 0x1c6e1d783a50a09))) (q (q (w 0x2462391c3a50725 0x3fc09e472b875a 0x1c561d287148e5b 0xfda398c20704fd) (w 0x18e21f9c3f30596 0x79438543f78e86 0x1c2e10682808c73 0xfda399c2a3056d)) (q (w 0x7248cc2a70546 0x68604c81a1061e 0xc3e10385250a0d 0xfda4a3c0270791) (w 0x3724a8c297052a 0x16044a5496f8012 0x4c40e7806a92e3 0x3d444b4979825e)))) (q (q (q (w 0x26260fd84fc92f7 0x5624e6c2890ae9 0x104a4eec0ad0046 0x17040eb49e1875a) (w 0xcd44f082d493d7 0x27861e583c705fe 0xf2248ec0d51239 0x36438249ef8e4e)) (q (w 0x285e05681589413 0x105c20a83a71429 0x1414112820e942b 0x134c2b24a198a1e) (w 0x36408988fa9437 0x22bc48e813f027a 0x354437491d9072 0x28761c5850e90df))) (q (q (w 0xe2c28282250a1d 0x2894107850e944b 0x43c47d4a298716 0x1c02515c8af0226) (w 0x9c2516c0d901aa 0x36409f4a2f917a 0x9be46e826e9467 0x9b246ec2491191)) (q (w 0x28d60eb88bd917a 0x235439286f7035a 0xa2441c8917118e 0x92c48486f6946f) (w 0x1bc39281dd0576 0xc7c3ab88c71192 0x23ec0298055122e 0x36c06a891d01b2))))) (q (q (q (q (w 0x242645788390276 0x16ec2c889e50475 0x1c9437b81ad03ae 0x28dc46388d50186) (w 0x245c18f87571212 0x35447d805500a6 0x4ec06d88c901b2 0x22bc48e806f1072)) (q (w 0x85445488dc91ab 0xaec1258227120a 0x1bc39281dd0572 0x9408a8757021e) (w 0x9c1e5838b118e 0x247446a81371456 0x2372454c839115e 0x208c13988cd03e6))) (q (q (w 0x6b445481d70b72 0x1d5c076806f0e4a 0xe2c4638025022a 0x4dc51580270796) (w 0x20e4457891d11aa 0x191426548a98f62 0x233c2e5823e91ab 0x1c7c0d6890502f6)) (q (w 0x7ec37b88a908c2 0x231c029831f0ea2 0x245c06d88c9110e 0x118420b80af1072) (w 0x30c457806f1152 0x23ea2e5c13b0046 0x172c02a877501aa 0x118422f813b0046)))) (q (q (q (w 0x20dc48345cb9152 0x1bdc0d688cd0bb6 0xe2c50188c71192 0x1d4401280270796) (w 0x117c3ba871f1456 0x3b403788a908c2 0x4dc457810f022a 0x35409d45cb8b96)) (q (w 0x1acc06a86a88def 0x20e6089813c8e3f 0x17b22e5c5cb1239 0x85412248a982f6) (w 0x22340b38195115f 0x5dc45941959406 0xcfc229417d82fa 0x24ba463c5770aea))) (q (q (w 0x23260ea823f0346 0x13fa466c8910f8d 0x17040ea48cf916a 0x23ee0fd823891bb) (w 0x241616284931165 0xc0618583010791 0x24422b7c56f1215 0x241e1e583c7004e)) (q (w 0x6560ca80251405 0xba45ec8bd03b5 0x34c40a402f879a 0xc4b7490981ae) (w 0xa7e14f82809217 0x26bc1ca83a70829 0x24464848140882b 0x75413681731125)))))))) (q (q (q (q (q (q (q (w 0x1eba449c5c10b2e 0x64c45f491d82f6 0x35c446816702ca 0x172a45fc2450486) (w 0x26cc1224035806a 0x121c264492f81a6 0x3f409e496f835a 0x17402f88b2935f)) (q (w 0x22ce16f835080bb 0x212a2dec5bd03b5 0x247439f484b82f6 0x279607f813a923b) (w 0xa0a501c42f08e5 0x23fc2be4a2b822a 0x2c00385f091ff 0x1c4144a378f86))) (q (q (w 0xd3a51cc75b0016 0x3451c4a3b8bf2 0x102c1d383969473 0x15d41d98532947b) (w 0x19b44044a3f8af2 0xe242a14a418a0e 0x18be1bb862e8713 0xe4a521c22704fd)) (q (w 0x240c2994a45874e 0x291e05882489207 0x14c2521c2211485 0x108437345319206) (w 0x4343824903883e 0x1a92524c7570222 0x1ad2525c6e507be 0x12fa526c7a707be)))) (q (q (q (w 0x108436743018602 0x17dc1a74a4f8eae 0x1634319817094a3 0x295618a834e94a7) (w 0x4d252bc0fb0ded 0x2966224847f067a 0x1bda52dc38f1225 0x36c4324a5d821a)) (q (w 0x984131800694bf 0x1e403d886494c3 0x27bc4834a6381b6 0x45443289ef804e) (w 0x36c09f4a658222 0x29a60b581b494cf 0x29ae45382130501 0x29b6104848f1481))) (q (q (w 0x240c36b842f0f51 0x1a8c289869e9207 0x4f4029828294df 0x7140da4a718222) (w 0x29d605b845894e7 0xe9c4cb4a7788fa 0x9f253cca770596 0x27741404a7b8442)) (q (w 0x14842ba49dd827a 0x29fe243874494fb 0x1b2540c2df0e89 0x2a0e0478097067a) (w 0x1a324eeca7113b9 0xa5415b4a858286 0xc5c189895a950f 0x2a2e0ac82869513))))) (q (q (q (q (w 0x4b4098834100d5 0x2a3e52182b6951b 0x14444e94a91852a 0xb24165845893a7) (w 0x225648188949527 0xaea54aca930819 0x2cc2844a9784c6 0x10644d2470b8e16)) (q (w 0x2a662058a44934b 0x2a6e1b0836705a9 0xce4418885108a5 0x120254ec3b30b5a) (w 0xb7c4d54a9f86aa 0x2a8614d82b49357 0x2a762ba8a9d0af1 0x11ea25fc4bf09e5))) (q (q (w 0xc542034aa392ba 0xda61b482d4954b 0x1c8a553c2ad0aed 0x6b42644723910a) (w 0x2aae40f81d89553 0x1f7202cc25f00b1 0x21e643c87b70b06 0x19fa556c25f0485)) (q (w 0x27623f9c4870fe6 0xf5c35749d981ea 0xf4c3ff4aaf8ec6 0x1b0c1ea87b48fff) (w 0x1fe43c54ab18ffe 0x2ace12e82ba8ff3 0x291e0698a471081 0x89428180b50429)))) (q (q (q (w 0x2ac43fc8796956b 0x2ade18a87d69563 0x2ae635883d50ee9 0x2aee3d883d50d7d) (w 0x2af636083d50f65 0x2984005800d0c55 0x2afe13182610f7e 0x2b060f681e707ed)) (q (w 0x2b0e0f281eb07ed 0x1202562c43b1021 0xf943954ac7923e 0x1c561e087149593) (w 0x28f21d9c3b30add 0x127c26f456f8166 0x242606d890889bf 0x19ba3fcc7ff0ff1))) (q (q (w 0x15fc2ef466f801a 0x199e23186668bbf 0x19223ffc30513f9 0xb3444f464988ca) (w 0x24462e28910913f 0x269a482c1531209 0xb0c1c049a79116 0x249e23289268703)) (q (w 0x250a048c0030121 0x5340be49438afe 0x5f624a877a829b 0x1fda177c45f05dd) (w 0x834385477b88c6 0x1c4e23287128e17 0xb7c1ad807506a1 0x8ac15a47f788be)))))) (q (q (q (q (q (w 0x28e63ad8a3893fb 0x28f633685370a0d 0x2a32508c0231421 0x2415180bd01f6) (w 0xb6e16d82b6817b 0xe0e1308383056d 0x104a546c06f11a1 0x121c2544acb8832)) (q (w 0x275600189d4959b 0x2b3e3c3835b0d45 0x2b46343835b0da5 0x2232255c2df0955) (w 0x91210ac215000a 0x8c1234ad38446 0x2b5e07d884095ab 0x55a56cc25f0575))) (q (q (w 0x174c12c4adb81a6 0x13a42a842598b36 0x1406b88ae8b37 0x174e1d48193111a) (w 0x1c005800d0c45 0x144c3cc48af8f8e 0xc542664add8f2a 0x1660f3805895bf)) (q (w 0x223c570c4a50501 0x2902447c29502d6 0x123c51e4ae38412 0x2b9e1bb84fa95cb) (w 0xfe26d8531007d 0xcea298c449123d 0x1f22574c0670326 0x2bae3e387c30a26)))) (q (q (q (w 0x188c4138513146d 0x2bac003800b001a 0x2c006815a95d7 0x19ba576c49b000e) (w 0x340aa4aef8406 0x1b9421287a695e3 0x2bd6289874a95e7 0x14122a3c5470e75)) (q (w 0xe2c0154af78716 0xf2c17f891a95f3 0xf5c33342ff878e 0x2b560128ad49237) (w 0xc1e18383050aa9 0x177a2aac36f1595 0x2b2e2bf86738ce6 0x274e20289d30acd))) (q (q (w 0x200c3f4861d0ce2 0x1666199859895f7 0x7ec11d4afd8976 0x2c0614e828095ff) (w 0x16e02b805b122d 0x105a581c3e70901 0x1d9a582c1131306 0x1c7a3b3c437086a)) (q (w 0x1aa238fc3b701b2 0x1c35d800b001a 0x1c3154b078d76 0x2c263df800d0016) (w 0x2c2e006800702ad 0x97c12e8aed1479 0x2c0038886961b 0x1ce2587c77d001a))))) (q (q (q (q (w 0x2012588c77f02f6 0x75246ac1ad11aa 0x201232ac4fd0caa 0xd2c2664b138b82) (w 0x1fc432381db095a 0x6b413685db106e 0x2c24587848702f6 0xa240fd89d10bda)) (q (w 0x21b451b829b1472 0x2c0038aed0cde 0xaa429c88cd001a 0xfda1a5c2b7054a) (w 0x1c0aa834b0486 0x2334005866f001a 0xadc15282a90a72 0x11c633c84708697))) (q (q (w 0x19e63bc83150f35 0xd2c58ac1ed152d 0x153c23c85728697 0x1284295895c962f) (w 0x270258bc4f3162e 0x2c5c24e85490972 0x12024e0c34b0566 0x15d42a582b909d6)) (q (w 0x2a8a4e0c34b1382 0x248c2a7852b0ad6 0x14ae4e0849f09b2 0x12e427688310905) (w 0x127c26c89230a56 0x23e411c44ed9382 0x2742295c17b1552 0xd2c131826109b6)))) (q (q (q (w 0x7ec243852a91f3 0x270614d827e8a57 0x23e42f6852b1472 0x2c2443685f102ae) (w 0x2c337800d000e 0x133c26d83f715da 0x97c130824b093e 0x27ca47cc34b04c6)) (q (w 0x63425b832b073e 0x133428084fd05e2 0x14ac0ea84a9095a 0x1fc441b8487035a) (w 0x172445a85cd0c8e 0xcae0bd81fb0472 0x270451c84b7957e 0x17842f6886d146e))) (q (q (w 0x14e40ac81570bd6 0x2bb412f83f70496 0x14ae1a5826104c6 0x203443684b7146d) (w 0x92c29c8267096f 0x98c576825f07ee 0x15d22f0c34b04c2 0x17843ad89f38536)) (q (w 0x1284248876f0f76 0x98c130852b000e 0x28e2295c8f90696 0x1dbc3dd89f3096e) (w 0x14ac00584a10922 0xfdc47c824b0a72 0x9841318aed04be 0x2bdc3e144b78696))))))) (q (q (q (q (q (q (w 0x2c242b9832b08a6 0xfdc12585390556 0x12441688aed04be 0xb4c1f887bb0ede) (w 0x13b4166849d0a9e 0x3425089f31472 0x98413188f9096e 0x3425085750696)) (q (w 0x98c13088f9096e 0x98c13089d10696 0x1e0a195c8810696 0x6b43a3434b80ea) (w 0x1c38244918e6a 0x1ada25bc00b001a 0x13b634b86d90286 0x14ae0a381450d09))) (q (q (w 0x4d4098804d00d5 0x17862c187ec826b 0x1dbe3a38a550e71 0x12da47cc00b001d) (w 0x16442fd44b78f5a 0x3400385ec8bf7 0xada4e8c7bb0016 0x94c35f49f3854a)) (q (w 0x3451b4a558faa 0x75c40f834e946f 0x2c5e0f98028903f 0x15f246ec8dd0af9) (w 0x2842804b139626 0x27861c589e09633 0xc1617e83050fbd 0x872490c9210471)))) (q (q (q (w 0x66425b4b1b840e 0x2c7e011813a963b 0x153a490c17b1241 0x1f2a590c4a1093a) (w 0xd441a782df062a 0x2c960bd87ca9647 0x2c9e0ec88050e8e 0x101a594c1e50571)) (q (w 0x169c31345dd8bba 0x189e21385e88b4f 0x3fc4eec9dd0275 0x2cb655885449657) (w 0x2cbe21584270bdd 0x259a345c5110d15 0x10ac313496787b6 0x144c28c8a528857))) (q (q (w 0x294e55886768c4f 0x2622081c1031029 0x132240ac79515ba 0x3f445849898c8e) (w 0x2cce30180a29663 0x135259ac2991655 0x111454d44d58b3a 0x3b40a04b3788fa)) (q (w 0xd142534b398186 0x143c33683929677 0x10bc1ad87ea967b 0x130c2034b3f8daa) (w 0x2ac06e44c38ad2 0x215443989d29683 0x2d0e153885893a7 0x2d1615c893f152e))))) (q (q (q (q (w 0x154a5a1c2a31685 0x1cca5a3c52504c2 0x2b44d94b4984c2 0x1aca4d9c223041e) (w 0x13825a5c6930292 0xe7c28f4b4d8842 0x147e1b58482873f 0x2d3e31b83eb08f9)) (q (w 0x1be2529c5cb14a5 0x4ec09e84130046 0x15da37cc0ed0306 0x7ec2eb4b518a42) (w 0x2d56115857696a7 0x21625abc4210fd5 0x98415b4b598552 0x2aa25aec85916b7))) (q (q (w 0x2d862698b5f82e2 0x8e20d0c1a109e5 0x290415b48ef91de 0x2d960bd879096c7) (w 0x10dc4914b6783b6 0x5e40ba859496d3 0x16525b5c1a50356 0x5e40ba89610086)) (q (w 0x7742c381d50f12 0xa4c14882b90daa 0x1b2413982710512 0x1e343b48b6700de) (w 0x208c401861d0df6 0x172c2be85c112d6 0x1e4a4b0c78b0b02 0x1c843a98b67835a)))) (q (q (q (w 0x2dbe46f823c96db 0x1c8439d8b6d12c1 0x2d724b0c7990ea6 0x2d140f681e71686) (w 0x23fe0d688fe968b 0x2db61498b450da9 0x42ca863316c1 0x76c0bd817902ea)) (q (w 0x17043c981ad11fe 0x1da44b5857d11ee 0x3e427a86fb0f1a 0x15fc3c4803501ee) (w 0x3b409e806f0f2e 0x76c0bc858496c3 0x134428b81ad10b6 0x17042b485670f26))) (q (q (w 0x1da44b5857d10aa 0xd42bf86fb0f1a 0xb5407980ef05d6 0x10dc21d84350daa) (w 0x1bc5b088110832 0x1e5c3c780ed027a 0x7644c9823c96c3 0x4f409d806f0186)) (q (w 0x208c5b3827096e3 0x2d843cb857f12d6 0x1cec390879912c2 0x92c11d4b618ea6) (w 0x2dd603781d896e7 0x20ea5bbc899102d 0x77409f82bb0186 0x20ee0ed81d500de)))))) (q (q (q (q (w 0x20d25b0c03516c1 0x30c5bcc13b0202 0x20dc2c8867f047a 0x10c2664b7b8b76) (w 0x16bc11d81710b2a 0x5d409f858b0186 0x754037817b02f2 0x23dc2e085d1100a)) (q (w 0xd40d6896b0afa 0x237c15c81dd0f26 0x2d841448291051a 0x1e343b487970afe) (w 0x1d4c3cc873b0df6 0x2072021c72109ea 0x1bf421b82d51246 0x3b45a281831022))) (q (q (w 0x1e3c2dc882304e2 0x4f4411865a82e3 0x76c41d806f0b92 0x6b40b8865b835a) (w 0x1e440bd8793091e 0x20ee491848082e3 0x5c63cc8b6d02e1 0x11fc24084491245)) (q (w 0x1cec0b88042968b 0x10e4b087530e42 0x175c2e880ed16e1 0xd40bd81718afa) (w 0x23cc4d1823e96c3 0x16e42dd88230b22 0x7ec0bd8b6116fb 0x5c25b0c73b0f2a)))) (q (q (q (w 0x1e642bf879503f6 0xe742f3837e82e3 0x177c31884010142 0x22d442a848909fe) (w 0x2dc406185c91142 0x2dd21bfc0ed0276 0x30c15d813f03ba 0xdfc137886b0496)) (q (w 0x7ec3cc81710cb6 0xaea0b8cadd0f2a 0x17640ee859116e6 0x1e221bfc26d146a) (w 0x3bc07b86d5158a 0x22da077c0ed0f1e 0x162c318824f0912 0x69407785850b12))) (w 0x1bc061837f0356 0x1da4076813d0276 0x3be0fd86fb0f1a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,770094),(11,12765570287955625000983),(13,130868802688602808906743815),(14,7674746351356946292876),(16,13356179593),(20,101167352135848),(21,118761685926023),(23,118207567044679),(25,693282995252667918627511648273),(26,95),(27,1630361895557636173),(28,954875282531164297),(31,9335169527058145902765),(32,85768416903201),(33,9298253505519292956758),(36,129660024460957366941220875),(44,136901748514989),(45,1094495120404078731),(46,16616688715103144019930474951534026758),(51,1094477526137757864),(70,8117508747569197695121),(72,936858683387773067),(81,916177787583101432530488442964),(91,15101264077),(92,102266796662930),(94,815246101091344528),(103,136128068501605072126751663333406916403206),(119,1379406131644598776977425284427171665791488068317880737798),(129,64684431138816591129526358),(130,1094495670428213395),(154,66498447197157976588845200),(165,80273610948643),(166,2089335797133173826439968242941962),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(184,3367755569817468008104271442157510759528390694),(190,2454431560583041301546289728946210),(192,499769),(193,8043744272225300602907),(196,6937420966373282454330931436748870),(202,8929061901821495361679),(203,9187573042176412975271),(208,1062963873081073804),(211,2170465435547780508135207559380998),(215,13872496542762679066649),(218,11544125578),(229,8117414166480538542228),(256,282280554095039643588122443794),(261,133603012305043),(263,837769598330101906),(264,1089973376620331187),(265,1089971177462849682),(266,8929061900174174257319),(270,1139544311555596466),(271,503638508511097500995821946896978467684418),(278,990908476791406732),(283,12322848430735546228806),(299,2332704912893443004169322554933273),(300,247605237042488134778759692312),(311,18136064262251954405949466),(335,1139513522008572042),(343,1139540462862180509),(350,139100771664026),(352,2028466290842674116885172300431366),(355,14794739153262386675778),(365,139104060145845),(366,133605763907630),(371,1089975025887764626),(375,12618009843415447429145),(381,134156727836887),(383,8412710711340798935190),(384,1117020815122301078),(386,1094495120404390089),(387,136903225057464),(391,1121529913046163637),(397,123709823754443),(398,12175256455500821782538),(399,8929066404872709161106),(400,990912328236220554),(405,2072825),(409,76171514204269013099806900),(410,120410617782426),(413,1094477526137757862),(421,1089933785140699151),(436,1026937277300441233),(448,282280555275775397087943393298),(449,16712007861),(452,2596448045819348736855267885908000),(463,13724936103172250427444),(468,8929061902373466046630),(469,8117517738275576651916),(473,134706416558269),(488,1139547061408727245),(503,1117015867454570701),(505,136354476007638),(507,819754099772031030),(518,15101296841),(522,599229175598864247485581377675),(533,122408351372412926619615298),(537,2515266406971510306941989988876316),(554,1135030266232520860),(555,133605831188693),(565,8265136760399987286172),(566,16711647415),(568,101251116484464441448595488),(580,194620672491619),(581,194621209395299),(582,136355885326525),(583,227),(584,837769589873303595),(593,12618523288958145331287),(594,11544125595),(597,13208337187767973437478),(602,1621353597059530792),(603,1008905284121591904),(607,9150648024434629542056),(608,1121529913046393045),(609,517286689427102108695301729244003095109658),(618,269902968788123804504984715298),(619,1639378441399271468),(622,9335119967121279770802),(623,138554371711148),(624,104575551798932480008347677),(630,1008892088102420513),(635,1540241),(653,13724918087124272185396),(654,13724936101522781667380),(655,123709823844497),(661,79171347030045),(664,8412728729038313152669),(665,1117027414004367540),(666,819708464468779062),(667,1135043461982617780),(669,1116992769656299574),(675,1117010367546597430),(682,120406858768467),(686,819708462119526429),(687,1247046469598402444111371694857564723497525701960879218163743306932296),(695,133055739748507),(701,114852675792881974466011165),(702,28992077918),(706,14351864145614343323654),(707,14698127502),(708,14942159955973048975366),(709,14315123789751604543522),(710,15089887040847405711394),(711,282280554095039643588122443803),(712,3449143),(713,1616823056242884630),(714,16616688732438838669006218255830958086),(715,3547451),(716,76171514204269010885206196),(717,136905573728433),(718,14647165183078376472610),(719,3350797),(720,3481873),(723,2892057),(724,3514649),(726,1139536064882999453),(727,3187043),(728,136354476007629),(729,8929215044004330766538),(730,1139547611231617208),(731,1026944424931295389),(734,4722789847075960176654),(736,3547439),(738,118209782169742),(739,1139536065151574225),(741,1835103),(744,3547447),(745,8929061902373466046641),(746,30239724199960),(747,4722789854223926706202),(750,232760536037143348928926007322),(751,14020088512500852293692),(752,4464548966684519170080),(753,3285347),(754,2028448957264014187361744988487686),(756,14942313105852063088706),(757,80273610948709),(758,80273610948710),(759,15052993570294320398402),(760,1089951383434608754),(761,3187019),(762,120960977182803),(763,3383631),(764,2842959),(765,2744631),(766,22482518110),(767,3514703),(769,3187027),(771,702641815480746012),(772,1094493471136465043),(773,3383639),(775,3449175),(776,1139536065151566033),(777,3514711),(779,3383643),(780,563003285842886688),(782,3514715),(784,851282596369686674),(785,1116972981198831736),(787,2535600817310809674953263623241762),(788,3514721),(789,80273610948714),(790,4722911475605470642232),(791,2596457949340327102683570799861789),(794,3449191),(795,125359426863316),(796,11611119761),(798,10066550799),(799,16309297365),(801,13318846477486608433158),(802,2973999),(803,3481963),(804,103367400792108542938767439),(805,269902968788159846498022473789),(806,13466573562360965169186),(807,136905573990609),(808,120958829699220),(809,990887036314615948),(810,287236849347309189185243791398),(811,3449203),(812,1139540463198052540),(813,91277847254384693460983846),(817,11585118278274758623261),(819,12618090910408166268950),(820,16376553682),(822,133605831123122),(823,1026919683100868776),(825,38690238458685344117915708),(826,4722789854223926640666),(827,4722911482202540408888),(828,1008926170479853643),(829,4722929496601989464156),(830,28186771550),(831,28455207006),(832,23019389022),(833,9003105606939157643476),(836,15101198429),(837,133605830336563),(852,80273610948632),(868,221199),(869,871548477747684348347026112544),(884,13355924648406880313355),(885,136901815623856),(887,819735405792378934),(889,136352059801780),(890,120956816359563),(891,14429667475),(892,66498816105009052157173787),(894,1094498968963555482),(896,981864992377716826),(898,1008886590141939808),(899,103366643851442),(900,136354543091917),(901,1099011912359174291),(903,23287824478),(905,4722848418613416312911),(906,119861331779735),(907,1135006073687965820),(909,133605831155925),(911,118207634554904),(913,75264044968212307621019794),(915,1089990971155439762),(917,8412728729038447386824),(918,12550643854),(920,1094478076094881962),(921,12349513885),(947,1026944424931451089),(951,100952020976052764485795854),(957,12618090910408166268998),(1007,1094495120471548102),(1008,125359158403281),(1009,1400645875545718798),(1010,2941231),(1011,3449209),(1012,27717009502),(1013,4722803383716721328160),(1014,4722803383716452892704),(1015,3383611),(1016,3481959),(1017,38689869460746878073749542),(1018,100617260548230),(1019,100949106403997718168330257),(1020,123159664599129),(1021,117659959246994),(1022,11142297321521979711530),(1023,1089990971021205705),(1024,1094478076094898346),(1025,28723642462),(1026,11142315338119512449038),(1027,1094477525801844870),(1028,1135043461982617785),(1029,118211527385238),(1030,837771247731761298),(1031,1139531662541144204),(1032,1026944424864342170),(1033,103914385932346),(1034,7505115548278825726657081645686839),(1035,9298010295746184970396),(1036,3481935),(1037,1507497),(1038,15101264073),(1039,232756908816962640674497576974),(1040,1139531662541095052),(1041,3416379),(1042,188431),(1043,1134987379708313724),(1044,837749804301860922),(1045,1139544861244612796),(1046,1135009373028253852),(1047,2028448957264014187371642338213922),(1048,1139536065151606984),(1049,16980345005),(1050,14631485535),(1051,3481903),(1052,14698004619),(1053,1121521666642018508),(1054,125903880405126),(1055,1026944424864325847),(1056,12282183827),(1057,1139547610225058000),(1058,3383607),(1059,2810167),(1060,16980418780),(1061,38689426680315922522431502),(1062,1544761063621574670),(1063,2810191),(1064,1139536064883155144),(1065,9150593984536427307062),(1066,3416445),(1067,1139534415548604570),(1068,963869287847886934),(1069,14315123807345938333762),(1070,16980418748),(1071,102816686686381),(1072,16309330098),(1073,139100771729562),(1074,824241204979908742),(1075,102814740168794),(1076,2580791),(1077,18136064257745605194104854),(1078,1139547611231699122),(1079,14698602643),(1080,14698340499),(1081,3416411),(1082,2842967),(1083,1139534415615631438),(1084,138555109933185),(1085,1117015865105063990),(1086,1261591),(1087,1540269),(1088,2072749),(1089,1089990963436904531),(1090,1121521666105204940),(1091,80273610948686),(1092,136354475286630),(1093,16309330130),(1094,11275657350),(1095,102816619602098),(1096,16711983288),(1097,1072111691360620170398830813226),(1098,1135030266030686301),(1099,94905289007684416478355482),(1100,136351858475181),(1101,120410617364618),(1102,981884780365078567),(1103,1135044011537137865),(1105,76473708765682324488167624),(1106,138554371571884),(1107,102816753819802),(1108,5387070839942736633895),(1109,1400645325454360590),(1110,102816283836554),(1111,1116991675178483832),(1112,10335953035),(1113,100949106390486919353589774),(1114,3416435),(1115,35063091961344752762634262),(1116,11142315338119445266446),(1117,120409074057386),(1118,18136064235225958058344462),(1119,9297996783847657062556),(1120,76169189653278356986470556),(1121,1135009373028163740),(1122,1116994970223206443),(1123,76473561110659443088392348),(1124,6288294749438710112992674367979542),(1125,120960977617083),(1126,15369437304),(1127,1878064824006098994),(1128,10335928343),(1129,13208332681418425950255),(1130,32644945066125572801159182),(1131,14020592919508079771708),(1132,139103322202320),(1133,1139547609687875765),(1134,4722789847626051567654),(1135,963836846482595895),(1136,11476877451),(1137,9335079442422691348680),(1138,14161232019),(1139,1117027414004408500),(1140,139102986403957),(1141,139100838338653),(1142,990912328639144083),(1143,18136064262251954405982246),(1144,32644945066126123295170586),(1145,11585073225236054728730),(1146,13355929156954310008879),(1147,3416427),(1148,564555065922452710034360025104),(1149,11437499272096421175334),(1150,761188061149233288),(1151,38689574254271261716135983),(1152,11437445227251558137903),(1153,1135026963334570077),(1154,29922832695026112912244742),(1155,118211594076303),(1156,100615448510550),(1157,117659959222411),(1158,8006823787225169404044),(1159,139104597278907),(1160,824243403734728790),(1161,118211594076294),(1162,599231896087867832412541731028),(1163,1094495120404332698),(1164,851280396406726710),(1165,103367622207080622914215958),(1166,1008906378531954727),(1167,1026944424662982860),(1168,31131906138138427236147242),(1169,1121521666642092236),(1170,1507501),(1171,38689869442725882091987023),(1172,1026944424931451080),(1173,113643749955257344492765209),(1174,118211594494102),(1175,12349530259),(1176,34758794281953105021190166),(1177,8412728729038447370444),(1178,1121515066820534441),(1179,1914089222441615402),(1180,1204366),(1181,9298280542513307254996),(1182,123709823754385),(1183,1482928),(1184,1794195),(1185,4612231017210527285304),(1186,12617965737),(1187,972895727079514247),(1188,102815948423322),(1189,4722803383716721393696),(1190,16711950537),(1191,4722789871818260496410),(1192,851283146125410358),(1193,1121520016703504534),(1194,120960977617100),(1195,120409141239986),(1196,24898437214),(1197,2028466291749516060052333485178886),(1198,125359426797777),(1199,134702725243050),(1200,9298167937126372917334),(1201,1544765462205054998),(1202,1139547609419415733),(1203,871548477747684348346489184288),(1204,16980050077),(1205,27918336094),(1206,38690238350587407785787421),(1207,109412029912708484048576559),(1208,4612122919274464084000),(1209,127557308907629),(1210,14161502355),(1211,123709823844433),(1212,66498447057536491931697290),(1213,94905289007702009469853725),(1214,1139536065151566024),(1215,4722789853673566847002),(1216,4722789852024635015190),(1217,13624361099),(1218,38690090763120168722120729),(1219,123708816728209),(1220,1914089222441812010),(1221,4722888963654916227154),(1222,515044718053547159299254501514),(1223,1441849),(1224,15637807273),(1225,466993),(1226,1950088878576943126),(1227,118761685926088),(1228,1121520017039089872),(1229,1139544311153000629),(1230,2515308503280075497729613917339700),(1231,1121529913046130869),(1232,1121515068766970065),(1233,221207),(1234,15100256345),(1235,9298276039463033012434),(1236,9150593985088197378248),(1237,7302553858654304753029742290657352),(1238,1121520016703504584),(1239,10537255051),(1240,1013428127954256072),(1241,103916332564659),(1242,1139544312227045589),(1243,1139544312226742453),(1244,15101239504),(1245,102816283861146),(1246,12550815901),(1247,12013748371),(1248,139100771729578),(1249,11544125583),(1250,1228827),(1251,1228939),(1252,1026944424595849416),(1253,8412566572510404124811),(1254,139104597409853),(1255,136905573990583),(1256,98967590600806),(1257,69290938346567771454956415572857290778),(1258,981886983818403975),(1259,1228815),(1260,38689094629935189449990173),(1261,139104060407995),(1262,12617998490),(1263,1441853),(1264,8966144560948835467414),(1265,4722929496601049923644),(1266,12550643862),(1267,8929070911221921120426),(1268,75263749824810178274009292),(1269,1950085030084952078),(1270,12617908281),(1271,73148055835457595490033799),(1272,16617195862012337906097615151594356742),(1273,16980050101),(1274,125359426863319),(1275,259998239548003133278107533346),(1276,10067517575),(1277,120960977551547),(1278,134702792351920),(1279,8929215044004330766540),(1280,990912329109119180),(1281,871548477895258300936769241117),(1282,1507473),(1283,1532077),(1284,8265109701964690702432),(1285,136903694680181),(1286,136127403826747570550662301185919206703114),(1287,1261583),(1288,118211594018951),(1289,14020354228727829135452),(1290,8412701700842472407194),(1291,98416425255046),(1292,8966135548799832473746),(1293,114852675792886373519163437),(1294,1094498968963571890),(1295,9335169527061367455961),(1296,16979984541),(1297,8929206035155875692742),(1298,1094498968963571893),(1299,16979828881),(1300,73450582456316567458594962),(1301,120409141239978),(1302,981902926401323098),(1303,1364623676401860634),(1304,1139544311555875029),(1305,14429569159),(1307,8929251051358054056050),(1308,837768498281513018),(1309,12802463769505168965646),(1310,9298276039463032750258),(1311,9335169527061367193780),(1312,9298276039463032791218),(1313,102816753819818),(1314,995415378779332754),(1315,12282282131),(1316,1008891537675518010),(1317,1116978476005138460),(1318,1117012560865607769),(1319,8264979100320718872634),(1320,15237433987234829778958),(1321,74961665921292727833493560),(1322,136346555850807),(1323,14429692051),(1324,1013422628717961364),(1325,1094492917018550406),(1326,14429937811),(1327,968374534997622918),(1328,1121521663957368967),(1329,968374534997680271),(1330,599227965676834866890716364943),(1331,14429905038),(1332,12148105354),(1333,73146948904731627220058258),(1334,9298276039460415545527),(1335,9298248963432396005392),(1336,12617998475),(1337,11879669898),(1338,76170628665970186218274972),(1339,9298172442927037055132),(1340,76170628665970186218299548),(1341,6936818046562083356826),(1342,1139547611231781052),(1343,819718361281486902),(1344,819702966239420470),(1345,53199082445646305766228104),(1346,6715263390865646919705),(1347,12550865077),(1348,2028466291749516073564784185065478),(1349,6899847980176219652230),(1350,10334953487),(1351,103366643851434),(1352,12550840490),(1353,1135028616763613340),(1354,1135030815786868892),(1355,16711549097),(1356,995413179554291858),(1357,1026944424327389329),(1358,9335115476167445512380),(1359,15101263953),(1360,139100771778736),(1361,1026944424864317652),(1362,104576031423286146071388186),(1363,1139544860908757149),(1364,13355929156955920621615),(1365,1508732266602610702),(1366,136901480038566),(1367,1116994968142667834),(1368,136354475982937),(1369,12282364073),(1370,134704335896755),(1371,1134975281925840971),(1372,117654254461006),(1373,123152416579671),(1374,1089994262777110615),(1375,136901614207082),(1376,100067639173174),(1377,819754100107386934),(1378,1026944424796725402),(1379,1026944424528707788),(1380,8412728729038447386839),(1381,4612231017210527318076),(1382,13208386729564038815782),(1383,1134986279256858705),(1384,702640713217220636),(1385,851281496925184150),(1386,101167351849095),(1387,12282208403),(1388,16711606448),(1389,824252750187544710),(1390,9298249001915302977622),(1391,13355924648408021327914),(1392,846779546229637291),(1393,76171477315281164759933111),(1394,1135043461848137906),(1395,13651113095330339184727),(1396,1094477526137757873),(1397,76171477310752275358351477),(1398,124806650757288),(1399,8412557571359201657000),(1400,68915413320611904489603206),(1401,9150566931049000927325),(1402,9150404784419448447030),(1403,1099011914909573335),(1404,1094495120471548039),(1405,4929066279031579845472555744329754),(1406,76171514204242622539006121),(1407,11437499272096421175318),(1408,1139513522210095258),(1409,136904298914000),(1410,14698561675),(1411,98967590600728),(1412,98967590600810),(1413,8412526040113959207050),(1414,76171292586608009307111596),(1415,98967590600782),(1416,100060793004071),(1417,38689574254270711222099982),(1418,2039977),(1419,101167352053811),(1420,13651108582381641228307),(1421,1139544311555645621),(1422,8264974609920868843616),(1423,10335936647),(1424,16711983320),(1425,100948774335582793699549198),(1426,58277807644711),(1427,11142653108091565236238),(1428,12617883793),(1429,12617998493),(1430,931005871208527259451974811704),(1431,123315045737123898500644930),(1432,10537279627),(1433,963229180482502800010052812884),(1434,1532061),(1435,8412728726288996737169),(1436,9529679895),(1437,108202698242201285848326219),(1438,8966135553199758000274),(1439,35560013260095101828775018118512902161),(1440,963870386218524806),(1441,963874235381686358),(1442,1121521666642018461),(1443,136905506881717),(1444,16711590045),(1445,963849491604750369),(1446,104575662488404121520398365),(1447,136904500322524),(1448,1139547611231649980),(1449,38689869402176441069002778),(1450,1139531664621772981),(1451,38689205319406831364472861),(1452,9335016375533220200534),(1453,16711647413),(1454,9187442422393251102806),(1455,896375582583995310105178890287),(1456,4908873017431366008219433376899119),(1457,9298276039463032815794),(1458,963817602948653095),(1459,963817603217088555),(1460,9187505493132288155865),(1461,2028404386284037923464322595741730),(1462,9187442387752862588987),(1463,93699646771580146330943510),(1467,76171477072064794515128476),(1468,117658281492575),(1469,91584026749407221671976998),(1470,91580373857193530107510822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546960,get4 s2546960 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546960 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f41e688df0a85 0x1f9c33885df0832 0x23cc07bc5d90fde 0x3be2bf879501de) (w 0x7ec0d680f704d9 0x2df40b840f78afe 0x3ba0b8c79503f6 0x3dc0b8817902ea)) (q (w 0x15fc39d879516c2 0x3be3cb8add0f32 0x1bc2be85871069 0x2dec47d81d90ba2) (w 0x11144ae40f782f6 0x93e23e81718902 0x21143328543079a 0xa4c36a878f11f6))) (q (q (w 0x1e542bf8add11be 0x268c4bf437f8f32 0x205424481ad1302 0x15fc3ca81fb12b2) (w 0x1b2449844018f32 0x122441b81ad100a 0x30c11d88b70b9a 0x1634319840116f2)) (q (w 0x77407b837f02ea 0xa3446f82b90daa 0x3bc14482930522 0x1e343cb857f15ba) (w 0x1e540fd87990df6 0x7ec5be40ef8e76 0x3dc32d879281ef 0x10c39d879502f6)))) (q (q (q (w 0x2db43c887530e42 0x1e644b0804301de 0x1402021c7210ea6 0x198424484fd073e) (w 0x3be2c5858d0b5e 0x2ce21bfc48f0d05 0x76c5b7839f80de 0x17443c981ad04e2)) (q (w 0x25ac2be88230b82 0xa945ac440182f6 0x160c20087908913 0x13fe12589688803) (w 0x1c8439d84010ea5 0xcac3c587970b96 0x6940ea44018086 0x160c59641bd837a))) (q (q (w 0x78a2d7c78b0f2e 0x16742ca85c300e2 0x8f400a85af0966 0x5ec37d878d0ed2) (w 0x7744f681f50f2e 0xa2413481db03aa 0x560bd81bd0fce 0x6b44bf839f03b5)) (q (w 0x174400a823f0f26 0x160c2be867d0b82 0x5ec3c585cb0f2e 0x6f605a820e802b) (w 0x10c3a9832b0029 0x1e44390873b0802 0x78e2938576802b 0x164413889a30479))))) (q (q (q (q (w 0x9a62dc85bb1046 0x196a1cfc36b08fd 0x1e4c5b281ad04d2 0x87413244018e76) (w 0xadc15c848f0332 0x1e540f984010512 0x1d4c46f873b03f6 0x1e5c02187210e76)) (q (w 0x1cec5b288ee8803 0x167639d88df16ce 0xae40ee89210f21 0xa2439d8793035a) (w 0x1cec3a988df0b3a 0x100620087970e42 0x60e37c84390305 0x7640ee82b90556))) (q (q (w 0x3dc076813d00de 0xdfa07bc73b04de 0x12245a8882b0886 0x83a137c52104c6) (w 0x21b434185050722 0x111c5a882a5091e 0x9bc2da892307d6 0x54021878f0a42)) (q (w 0x5ec077426f8802 0x7ec5b280f681df 0x23ea07bc7950e76 0x1dd403a8b650fc6) (w 0x98c42c81e50d26 0xae415b81dd04c2 0x1e5439d80f70512 0x201402f80ee81ef)))) (q (q (q (w 0x50c03a808503b2 0x168441b86570eea 0x7ac2ed85d90d26 0x60c144848911e6) (w 0x25a415b81dd0daa 0x92c12682510576 0x210c1aa86b301ee 0x14e4137879503f6)) (q (w 0x1bec3c7878d0802 0x1564390873b0ea6 0xda200ac0150086 0x6b4136404386c6) (w 0x7bc0f4885880bf 0x3be58b88fe810b 0x3de11582270ae9 0xd3a0c1c4870a01))) (q (q (w 0x81410e426f80ea 0xd8e32684d6843b 0xda62e089d71009 0x2cda1c8c31511e9) (w 0x10064c38b451246 0x11fc1b0892308f9 0xd841b3883086c3 0x25745a243619086)) (q (w 0x28bc40244d7888a 0x97c014459d835a 0x21642448b288b43 0x16be00a825b04ba) (w 0xadc15d81eb0911 0x186439e44898b5e 0xf4c1ad87848b5f 0xefa2dac47308ea)))))) (q (q (q (q (q (w 0x234a2e1c2bf0586 0xf4c35045cb85be 0x1b2a2dac5b508e6 0x1b2a2f3c6e515a2) (w 0x179c21787dd159e 0xecc2a945b58b6a 0x18ce1ad87768bcf 0x19362398477083e)) (q (w 0x1fac4a5835b1571 0x198620f89e28cb7 0x2c2a2d7c5af0e99 0x7bc33746cb8016) (w 0x222c3e141e983d2 0x5ec16f87f28df3 0x1da6570827e8df7 0x1a523f1c7c3146d))) (q (q (w 0x17ba3f3c6a3083e 0x22ca3f7c42d0852 0x175a40ac17b1556 0x125429f483583e6) (w 0xcbc32544958932 0x1da22b1c5630ace 0x2bbc014464b840e 0x40e08381029087)) (q (w 0x41e003800d11f1 0xba2422c8c50fa9 0x5ec255486d8006 0xa0610382808957) (w 0x181a450c7e1025d 0x22de0058007001a 0x1e7437f876b105d 0x20be0ba89f68ed7)))) (q (q (q (w 0x23163eb841f0f45 0x154246fc35712b5 0x71436548ef8a4a 0x23e60bd8acc91eb) (w 0xa6c42e81ed0cdd 0x2566154803e9263 0x25863498b3f0f31 0x278e3eb832b0fa9)) (q (w 0x27b6337800d1679 0x1a724fbc3d30ced 0x1a3a517c7cb0fee 0x2cf251ac75d0fee) (w 0x8bc2834a378cde 0x25864b087749557 0x2ca245ec1ad1179 0x79c15a4acd852e))) (q (q (w 0x345768a3695bb 0x2c0038700946f 0xf7c3c24ae1801a 0x1e7c5704b0b8d62) (w 0x2c5e1ef876295c3 0xd6c35083df0d09 0x2cb623984751616 0x2bbc59cc6cb1381)) (q (w 0x1c0074b3f90ba 0x1a640834b518016 0x1a940a48686820f 0x51445b452b8a56) (w 0xaa45944b59960e 0x1b141ef87dc96c3 0x2c5e58b86ae96cb 0x2d9e369842f0f0d))))) (q (q (q (q (w 0x11dc239841f159d 0x2cb420f8b6496db 0x1b141ea879896df 0x2db65b78b6c96e3) (w 0x16625b7c1eb152d 0x59c0c9819b0676 0x97440d433b84ba 0x1ddc03a86949037)) (q (w 0x1ac40a286d296e7 0x1ad420f86c496eb 0x1f8a5bcc7e70292 0x3fc1414b7b9286) (w 0x2c1c0a286dc96fb 0xed40604b5996b2 0x19ba099c12d0266 0xed62478029133e))) (q (q (w 0x25624cfc8cd0cdd 0x29b4033495982d6 0xf2c016891280cf 0x1c6c4d3402d848e) (w 0xb2c1d789969227 0xc19143af9012 0x11541238343111a 0x7441e0872309ce)) (q (w 0x273c2a882a7039e 0xa40f38ab5056a 0xe3c12f8891076a 0x1ea4526864c8647) (w 0xd0e5968b6d0fce 0xed612d866f1619 0xec010830d0791 0x139e0b38ae48043)))) (q (q (q (w 0x29b2326c25b1619 0x1c8e104824504be 0x202638b8b7b115d 0x1a7a4e5c2a71395) (w 0x1f5a526c78306b6 0x210a536c765035a 0x210e12f889100b2 0x2bf2101c203111d)) (q (w 0x2942447c25d02ce 0x2b72528c62506b6 0x202c54e4ab58552 0x202e26d81e709e6) (w 0x1fd633780070fe9 0x8743fa82a91015 0xc061958301091e 0x202e005800715e1))) (q (q (w 0x2bba527ca4f0ea9 0x2a8412282470326 0x1fd2122c29b10ba 0x223c42147f584ba) (w 0x2a761118028911f 0x85601482150751 0x2b7634788ff0d39 0x2b963ae88ff0f95)) (q (w 0x1fa431285b512c1 0x22de36e88b695df 0x7b451c80ef1611 0xadc15d8289054e) (w 0xe2c19140ef8e66 0x2d9a191c0db005a 0x258432d85ff0fee 0xc8c4018ae515ba))))))) (q (q (q (q (q (q (w 0xa240f9852b08d2 0x14e44cf81e70dd6 0xc8e07788bf040a 0xc56a811b1221) (w 0xb4123838b111a 0x2bbc10583b701b6 0xb6077852b0646 0xb4105c1651181)) (q (w 0xb607788bf040a 0x3be39985d30575 0x91e567842f15a1 0x166a191c94b0fda) (w 0x85411182b5044a 0x166e07788bf1186 0x2cb45b2842f1495 0x1fa4312852b0646))) (q (q (w 0xb601680ef0b36 0x1d42077cabb0f25 0x1d4a191c753146a 0x1b522cdc6af07aa) (w 0x20e232dc6a507aa 0x35c4fc46eb80f2 0xb6502802c9073 0x290245fca6314cd)) (q (w 0x1c02460c15b0482 0x230409d81010c32 0x3c41383df0292 0xb412f86a90c46) (w 0xa9c32648c195ae 0x4f4120804b0266 0x2b5c12d80fd0276 0x2d2c51787809187)))) (q (q (q (w 0xc8c1398343035a 0x1fa440c85970c4a 0x3b412f867f0afa 0x9240f9813b0202) (w 0x230406b813f004a 0xae2012c02d1186 0x114400382a70396 0xfe406082c9059a)) (q (w 0x941e48a11070e 0x97412f825b08d2 0x9c09d810115ae 0x230c46080d7027e) (w 0xe443694025805a 0xeba0e5c6d70dc2 0xc8e2478af70716 0x291a1d7c52b15dd))) (q (q (w 0x46a446c005111a 0x4ec09f88c180a2 0xebc06d83231187 0x974446802504be) (w 0x5841da4025805a 0xea1dac83d04ba 0xc2604780950612 0x29041da8241138d)) (q (w 0x223441c825f091e 0x96012802d04ba 0x17c43118943104d 0x2446153887e876b) (w 0x22bc57583df0ced 0x96c1258911160e 0xb412f802504ba 0xebe016825f075e))))) (q (q (q (q (w 0x22344b0c195027d 0x9741d789c781b6 0xed21d7c025005a 0x28be41c8ad71662) (w 0xc2403c888d0769 0x2ac45178817039e 0x11a427b81f1138e 0xb412e825f0496)) (q (w 0x961d78839004a 0xc1c016c8a509e5 0x12ec0cb83f10592 0x210c02c8aad15d2) (w 0x28f433680db04be 0x824101848f0e46 0x1a8403a878480b3 0xc1e1a5869e832f))) (q (q (w 0x2d321a5c4671165 0xcac4ac43af88ba 0x2f60b580bc876b 0x16821f8c46112cd) (w 0x89c56944618976 0xfe0b5803e8b43 0x1352313c1530c4d 0x5445b544d5892e)) (q (w 0xd8e24b83628e47 0x1652231c4631645 0x1604330459582a2 0x119e23386fa8cc3) (w 0x16d22ccc25f0b31 0x160c1f8445f88be 0x11962328aa487e3 0x19822dac4990c4d)))) (q (q (q (w 0xd6c1a7445d88ba 0x105602a84148c4f 0x22bc45b842f0ce5 0xa540f687170fc6) (w 0xadc15d82890532 0x2d645014661940e 0x55c13e4673916e 0x4cc01182410096)) (q (w 0xa6456b813d0276 0x19ac314867301fe 0x22bc5758ab10a86 0x92c12e825b0e2e) (w 0x11a402c888f0cc2 0x4fa330c025140e 0x36c52e813b14ca 0x9423480590cc2))) (q (q (w 0x16606b8ada804b 0xe541d382cf0641 0x16454543219136 0x4ec4208023082a) (w 0xae202cc115027a 0x19ae0998661810e 0x7340da893104fd 0x19ce14d8203147e)) (q (w 0x19ca37dc66f1671 0xa6c53882b908da 0x5243574673804a 0x283c40248178d1e) (w 0x15f433a85c101da 0x7b451c8b09035a 0xaec14482a503ba 0x17b241cc2b7156a)))))) (q (q (q (q (q (w 0x2c00384cf12de 0x10644248573001a 0x25ac4a5851111ee 0x21643f18b0913ee) (w 0x9741258a39115e 0x19cc41c8ab104b6 0x25ba2b9c469004a 0x15d427b869b099e)) (q (w 0x23dc5ac81490556 0x27dc4b585730a22 0x21643f18b09160e 0x96c4408a39115e) (w 0x9441c824b04ba 0xa942e945738ce6 0x15cc12f846d0576 0x189a2b9c0250ce6))) (q (q (w 0x174e347875100ea 0x200415c8a7114e5 0x7ac55945ed8536 0x210612d89f28ce7) (w 0x2c3c424835b16a1 0x252c12e8419111a 0x220442088390fda 0x210e01285730bda)) (q (w 0x15d4447c4e50571 0x14ac28888b38556 0xf4c125884313ee 0x206c42c88af1072) (w 0x15cc2f688411102 0x1a2c4fb4843804a 0x20e4144824b04da 0x15f40d6859709ee)))) (q (q (q (w 0x28e457688af1612 0x210c2448b610ce6 0x9442085730bda 0x17b60ee8a208ae7) (w 0x15ce012832b0ae5 0xa6c42e87f50489 0x594180803e848b 0xa6c42e8203048a)) (q (w 0x65412e892e848b 0x65606d813f138e 0x1444978ad510c9 0x1a2e06d813b027e) (w 0x2bdc2ba812908a5 0x1284168849f1092 0x2bb40ca83011462 0x4ec4208881048a))) (q (q (w 0x4a6345825d01b6 0x942b9868b04be 0x2420a424588d2 0xdcc0fb817c882b) (w 0x262c27e84d109a6 0x191c28984871552 0x134633e86570cfe 0x26ea2b9c62f0d69)) (q (w 0x10e4341462f8216 0x20e659887048feb 0x206c5038203096d 0x14fc26887b09087) (w 0x1e2c381876d1562 0x19943da87b70a26 0x210c3ab87af0fd2 0x134612287b3048a))))) (q (q (q (q (w 0x210e24089b907e9 0x1b143d486811235 0x24be4d289428d03 0xf5c55785730d49) (w 0x109456545738a26 0x3d437349318daa 0x259e38784e092b3 0x1e9c579876306ee)) (q (w 0x21641eb867692df 0x26965838aeb115e 0x3fc2028425116d 0x246c061813b01da) (w 0xddc332860b0c2e 0x22bc57088591256 0x1f8c38b8b0715d6 0x246a495c24b04b6))) (q (q (w 0x19c43058617002e 0x216421283770bbe 0x1c5c58388af15c2 0xa6414a88b70fc6) (w 0x16449582b70512 0x269200bc81b140e 0xae4125825b03ce 0x1f202cc81b056e)) (q (w 0x4ec56a860b80a2 0x184c48d80c3027e 0x22bc57088591006 0xaec0e4881b160e) (w 0x1ddc1bd8a0c9237 0xf417883310dfe 0x199c2e183bb077a 0x58c29f84950aca)))) (q (q (q (w 0xe6433286710c1e 0x11f41fa87e90cfa 0x30c0698acb0832 0x2a5434085730a26) (w 0x25bc3ee403d8186 0xf42d043318dca 0x4fa01ec3310512 0x1e221bdc0d715aa)) (q (w 0xf43cc87971262 0xdec144891b0e66 0xf6268801700b2 0xc4c01984d50af5) (w 0x27640d285a50ce2 0x1e0c2ce86750fd2 0x3d42128143060e 0x1ccc2d086e30186))) (q (q (w 0x1f8c3d283d7042e 0x1f6434f87610fb6 0xf438886c10f2a 0x206c15d81dd0392) (w 0xf602c8289002e 0xc4e28985730ced 0x1e1c1eb89270fa1 0xcc418986c50f52)) (q (w 0x24c2189c9a51222 0x1e643cb87891686 0x1f4a189c2890626 0x1b8c07a8675035a) (w 0x1d843f187a51222 0x206c125825b0626 0x16602c8289002e 0x16415d81f10079)))))))) (q (q (q (q (q (q (q (w 0xec437a807c807b 0x10ec23e840d07ea 0x2c140b140598b0e 0x1042189c9b9072a) (w 0x1542084331874a 0x1046089813d072b 0x11f41fa83a502c6 0x5bc18983650ece)) (q (w 0x7240f880590562 0x21c415b82bb06f6 0x13cc185884280b3 0x24bc56543138902) (w 0x1e641a587d086f7 0xdec351878700ea 0x11f21bdc31306aa 0x44c21a83110662))) (q (q (w 0x188c198c95d069e 0x20641bd81970f0a 0xdee18983550cfe 0xcc206bc0d712c1) (w 0x17c418387831032 0xc4c1aa837b0cfe 0x74418980d706d6 0x5b40f382b90512)) (q (w 0x164125825b134a 0x206c00b803d10e2 0xa54457401789a2 0xa543f1403d852e) (w 0x5545564059852e 0x267c003800b001a 0x224429c82950676 0x166206bc1c904be)))) (q (q (q (w 0x15420aac1670336 0x97c111822f08c2 0x35c0aa82150337 0x5c12f846d0576) (w 0x199c16f87a0802f 0x182c09d40d7877a 0x239c2bb4155827e 0x259c51c421588fa)) (q (w 0x2b8445b8377167e 0x85420c84390896 0x22043f18245096e 0x215a10ac8411036) (w 0x3b407a8ae10872 0x22dc58481ad0cea 0xa2414d82ab1472 0x206c25b8859042a))) (q (q (w 0x5c42082451102 0xea40c9880a842b 0x11b415d829b0552 0x210410a825f1122) (w 0x128c1244017802e 0x90409f41938a16 0x5cc402806f0326 0x2374288860f106e)) (q (w 0x6b433b867d0cfe 0x216451c8b0907ae 0x79c58388af15da 0xae4125825b03ba) (w 0x5c4a28067056e 0x1ec447f8756842b 0x9061aa8842845f 0x28e4102c2050051))))) (q (q (q (q (w 0x243400e42498392 0x92415d401d8902 0x5c40d8067042a 0xc4c31f895c8493) (w 0xacc51c831383a2 0x1d5c3ad824904b6 0x206c0338215048a 0x8145844249802e)) (q (w 0x5c2be8893035a 0xaec0e481dd0512 0x816124881b042a 0x144446e81730325) (w 0x8bc52981ad03e6 0x1ed43c587b10ff2 0x19320b9c67d0c1e 0x96c58488ff03e6))) (q (q (w 0x64c0b683128327 0x92440d80170512 0x64e10a82050566 0x63428c858f0ce9) (w 0x294c0d681b70c5a 0x12dc3fc822f02e6 0x1ed43d587b70f62 0x914119848f0326)) (q (w 0x19c10a828909ea 0x92c12480171036 0x2cfa033c20504b6 0xa6c40082b9038a) (w 0xde410041739082 0x3d43d0418d8432 0x1fd442441938dbe 0x18da0dbc4a105a6)))) (q (q (q (w 0x343368b3d0872 0x123c25b81b70cde 0x19c42088811036 0x1d5a00bc017048a) (w 0x4a033c75307a6 0x139c01441b7802e 0xa6247820915c6 0x19d2100ca4b0db1)) (q (w 0xf344a3420593be 0x96c088880910ca 0x297409d813f0496 0x206c50380db0d16) (w 0x96c3994209836e 0x6dc1048194842b 0x59c12e820a832b 0x223419188c08413))) (q (q (w 0x36c345813b027e 0x6dc0ca80291036 0x3b40ee82048417 0x6b406d813b06d2) (w 0x28e458482058afa 0x82c48882150433 0x65401480131036 0x80c59f4029836e)) (q (w 0x5cc14d8945007e 0xfe014829b128a 0x216445783d3096d 0x6de0338762832b) (w 0x862105c0f508c9 0x5c40d88411102 0x5e01f80290026 0x58403281090265)))))) (q (q (q (q (q (w 0x1961508b2a807f 0x42608680ff0c0d 0x188a10cc3870a11 0xb7c3c1422f9662) (w 0x5440a98500848b 0x54e1bb818282a3 0x199c1de82450f99 0x2c4059850e8307)) (q (w 0x92600289ee848b 0x269a10cc5270431 0xc4e1f383e10e2a 0x16ca191c3e71641) (w 0x23b2198c2cf066e 0x92c57f4337871a 0x4544ee433b8186 0xdee06c89f886d3))) (q (q (w 0x4ea1c6c0d50c11 0x225c39a43a981ba 0x26b21fac7470d9a 0xbf41e14461870e) (w 0xaec5bb82b885fb 0x134601a87e88947 0x1f5c3c384650f51 0x139e4ac87a889ab)) (q (w 0xf22280c70f08c9 0x1c4a293c0270046 0x149c174457386de 0xba606d85c50792) (w 0x1ac458581491295 0x163e01a87790d22 0x1afc1ad81490fd5 0x167601a87b10d3a)))) (q (q (q (w 0x16743898b731625 0x17722c7c0350b1e 0x167601a80f50526 0x1a9436682530c59) (w 0x16722d0c0350dca 0x197428d459d862a 0x170e06c8a168a37 0x171601a883515f5)) (q (w 0x2032230c46114ed 0xaec51e857f040a 0x1efc3e48b210f8e 0x5c424784eb02de) (w 0x4c1c68a790902 0x1142102c03504ce 0x11d2304c2c90596 0xd41ad807514a2))) (q (q (w 0x28f40ee893e8c17 0x21e400b80b90b1e 0xd424782670026 0x16040a4860a8b1f) (w 0x2c2425b800f062a 0x1c0058b0715c2 0x163c5a48b15161e 0xd40098911071a)) (q (w 0x18fe0f881a08b1f 0xb4419c83410b1e 0x265c22b836f08a2 0x106448884df091e) (w 0x163e102860908aa 0x1e1c567826f0d45 0x67438b426f806a 0x7c4502893f0132))))) (q (q (q (q (w 0xd0430d881904de 0xc5422884030672 0x265c3eb845706de 0x1ea44888013091e) (w 0x10642c787b70f0e 0xd4102860908aa 0xd40bd85bc840b 0x1de428087b08b1f)) (q (w 0x16f627b868c8a03 0xd4280464d9232 0xd401280128a03 0x24445a484b6804b) (w 0xce431f465d962a 0x171231fc341067e 0x12022e2c29301ea 0x126c51e468186ce))) (q (q (w 0xe3c107469182de 0x154c282850704c2 0x24d454b46ff939e 0xe9c4e4470f84c6) (w 0xd43f54753932e 0xdbc38987be8fbb 0x83a3f5c77d1116 0x1a441c7857f002e)) (q (w 0xd40b7888b0f8e 0x1b4c2bf85c48d23 0x72a3fac7770f0a 0x5f400986e109a6) (w 0x94c2a185190a2e 0x1b342d088f70cca 0x1b7c36386d10d4a 0x17144b587e90dca)))) (q (q (q (w 0x1f520e5c035002e 0x15fc42286e50b3a 0x72e3fa82670396 0x12c43b584d30f45) (w 0x151428c85170966 0x1994129857b0ace 0x25ac3f4873d10aa 0x1e842bf8293002e)) (q (w 0x72c3d386b50dae 0x1a44298891f064a 0xf34133841907ce 0xfe20e5c035040a) (w 0x72c10283ad0c12 0x12ce56b88be8963 0x11541d6865d07f1 0x244458745178c12))) (q (q (w 0x3a2a1cb49162a 0x6b41fb858f00ea 0x944e88b09000e 0x2444006800b0026) (w 0xd4168863f162a 0x11542c08b490a86 0x12c428b83ad08a2 0x2742012c2050396)) (q (w 0x72e5a48b6f0c72 0x121414481f316c5 0x29b4266827104e6 0x1f5c27382670026) (w 0x186c2cb8647006a 0x1f5c26a83150c3e 0x14c427387a90f0e 0x1f24102841907ce))))))) (q (q (q (q (q (q (w 0x11c41374273804a 0x2b3c35180130292 0x1f5c18a84190c7e 0xf3401a87870f52) (w 0x9cc3db84510d8a 0x9610283ad004a 0xf22102c95d0901 0xba406d811b10da)) (q (w 0xba610586d884e7 0xf1c50c80ad0a1d 0x11ae164846a88e3 0xc540d682890bb9) (w 0x1b743df857501ea 0xd424f879f0efa 0xa94139820e890b 0x141c5188831118e))) (q (q (w 0x12142478505071e 0x106401282670026 0x20742354273806a 0xaac447427384e6) (w 0x9cc45980248963 0x1de42c1878484e7 0x12dc2c188ae8a2f 0x251406d83008a87)) (q (w 0xc06247847081b7 0x6b442285830f61 0x11c601a82670026 0x15ee3d385830f35) (w 0x94294848d0de5 0x79c27945a184e6 0x123406d85a08b8b 0x36e01282730942)))) (q (q (q (w 0x36c290848f0dfd 0x20c206dc02504ce 0x11ac1fc427387ca 0x168613983f9875a) (w 0x21cc3d882e90ef1 0x10643f5896b04e6 0x128424242e9806a 0x12dc0f384be890b)) (q (w 0x14a41c88363030a 0xa2c30d88c70c8e 0x17742328289051e 0x19e4192833f01ea) (w 0x11ac22986d908e2 0x9cc38187790f62 0x4c17484850fc2 0x36c1d685590832))) (q (q (w 0x1bca0c2c035004a 0xaac4b484b101ee 0xa3e26d85c48517 0x123c4a2821d096d) (w 0xa3c155844b0516 0x1eb416a87e10616 0xeb40c2844b089e 0x36a0c2c02501b6)) (q (w 0x8760c2846907f2 0x11a4094c1290515 0x616012821d030a 0x9406d879f0b41) (w 0x1e7c1398129030a 0x36e0c2802501b6 0x9606d832b0049 0x26c206dc573134d))))) (q (q (q (q (w 0x123c1894129874e 0x11940768a790276 0x1d5420c896b10e6 0x1154012875f0ea2) (w 0x1d943b1857f006a 0x26442794185804a 0x290c118421d897e 0x1c14a895f040e)) (q (w 0x7c409f81551386 0x1c5405f821d03da 0xcfc1c78a0714ee 0x11644d382d10672) (w 0x614549848f0252 0xf9c230412988aa 0x4a609484551526 0x61634d817b0d19))) (q (q (w 0x36a174c8071159 0x1d8c2bf848f08ae 0x10643a8875f0eca 0x36e0948b35004a) (w 0x174a102c3e70409 0x11442c0863f0bfa 0x4c18a82050eae 0x1d6c3a8875f0eca)) (q (w 0x16043c34205806a 0x2cd410243138ef2 0x36c012848f08ae 0x2cd43aa40db8252) (w 0x36e094802501b6 0x265a094c9c30279 0xd3a102c3a7075a 0x1a3c0098075153e)))) (q (q (q (w 0x186c40c8681006a 0x1d7c1b783150806 0x20c43aa84190602 0x1d4401a875b04e6) (w 0x26a2180c02501b6 0x1d7c20c82050ae6 0x1d8c2c187510eaa 0xc0423580250eae)) (q (w 0x36c19580db0516 0x20c4139881c840b 0xc0601a867c8517 0x1bca1b1c4d10c49) (w 0x81414d848f1636 0xd44a7420581b6 0x36c1958204875b 0xc5451d8402840b))) (q (q (w 0xa2c3ab43f9806a 0x1d8c3ad80170b06 0x9410280db006a 0x8144a28172804b) (w 0xcac06d80250536 0xd41c4402581b6 0x5ce01a83b881b7 0x11ca102c03508ed)) (q (w 0xd4203428b806a 0xee601a84048713 0x11d2201c0350805 0xd42374405806a) (w 0xef601a83bc880f 0xeea1dfc035077d 0xd420443bb806a 0xd3e01a834e8813)))))) (q (q (q (q (q (w 0xd321a8c03506a1 0xd41a9434d806a 0x114601a894a86a7 0x2602229c0351285) (w 0xd44c24455806a 0x11be01a867688c3 0x25aa239c0350af9 0xd44014475806a)) (q (w 0x121601a867e88ef 0x622258c03512fd 0xd411b4189806a 0x4e01a8012846f) (w 0x276225fc0350fd9 0xd42704559806a 0x15ce01a87f289c3 0x1dba2bec0351315))) (q (q (w 0xd440f45a1806a 0x174e01a867a8b8b 0x175a2fec0351595 0xd42ee45d7806a) (w 0x182601a8afa8bbb 0x130a2f0c0350bc1 0xd447f44c3806a 0x197601a89d28c7f)) (q (w 0x25c233bc03516ad 0xd446e4679806a 0x19f601a884a8cf7 0x19d233fc0351029) (w 0xd45964675806a 0x1b4601a8b528d23 0x189a06bc03501ad 0xd41a14627806a)))) (q (q (q (w 0x18b601a862c8687 0x5a37fc03512d9 0xd40144017806a 0xd601a81828053) (w 0x60e2c0832b0fb5 0x2c544888b490fc5 0xfb400f803a8e07 0x2c5409f8481012e)) (q (w 0x1bc18381f106d6 0x6b413481da8077 0xa5c3a4876102f6 0x1f8c125825f0512) (w 0x24fc58a82bb0572 0x1cbc01d87cd0fa6 0x98c199870e8077 0x59e19581670976))) (q (q (w 0x98415b83b30aa1 0x13a40f3847f0fc6 0xee0b3803b09d6 0xef20b3c5c70c21) (w 0x17ec1a842698c26 0x1d416f80cd0476 0x1e3c35d877d0e86 0xdac4ae86990f76)) (q (w 0x7cc125847f06aa 0x258c1dd423b87ce 0x267c14b820e8667 0x12ec27482b50446) (w 0x8ee29c823b0aa2 0x8ec12f88910c6d 0x123c28380b505ba 0xef211dc3ed0cd2))))) (q (q (q (q (w 0xb76066817b109a 0x8ee11d84a10c6d 0x13a6341852513d9 0x11ec11d8b2112b9) (w 0xfac23d423b8476 0xfac291864f0476 0x177211dc03b0476 0x137c279452381ea)) (q (w 0x24a22e3c1650332 0x10e41bf45fb929a 0x20c21bfc5210886 0xf9c590854f0972) (w 0x24a21bfc52106fe 0x244453a44b99642 0x115c25c802509d2 0x2c84387881d091e))) (q (q (w 0xdfe01d823b06fe 0x14942a5892513d9 0x123c58a86830942 0xdfc1f383eb0076) (w 0x2b0406683328973 0x92c12f836f03e6 0x1e3c35d850709e6 0x127424f88911116)) (q (w 0x123c5b4816f0942 0xf341f384790972 0xee01d823b06fe 0x7c416e80750d31) (w 0x13cc16f874303ba 0x1e3c35d877d0b32 0x5bc24e849f0f76 0xfb423c872b0656)))) (q (q (q (w 0xec27a83cd07ce 0x227c494423b8026 0x13d4195823b1642 0xb3c4f4423b8076) (w 0xcce5908aa308f6 0xf9c4ff82d11229 0x13d411d833307d6 0x1d416e423b8076)) (q (w 0x118c3c942dd85be 0xd2c3c44333862a 0x179c23d437f8f42 0x926011824887d7) (w 0xf761ec83dd0bdd 0x118e18a81ad0b89 0x12e61ab841d0809 0x2861ce80a10bc9))) (q (q (w 0x13a603d80790be1 0xd541b1c363080d 0x160c1e983628a9f 0x1a7c0a486c086c7) (w 0x23f43f145999662 0x13dc15382a3024e 0x17c409e801f803e 0x1b040a4869f09d2)) (q (w 0x198409645998b32 0x12bc4b985688b8b 0x94c31686710a9e 0x2dbc2c087d909a2) (w 0xaac3f187db03d6 0x171414482a70546 0x107c20987a48a9f 0x106409882ab0fb6))))))))) (q (q (q (q (q (q (q (q (w 0x1d2409e8abd0a9e 0x29406980ab0f2a 0x1a7c2cc80d5015e 0x2ae23486c10292) (w 0x2ac37181450d81 0x2be0f587e28157 0x4ec07d84e9027d 0x51434f86e301a7)) (q (w 0x2ae05586c10292 0x18e439980af0575 0x21c159812c815f 0xe7c0958098810f) (w 0x24fc3f1819d06d6 0x13a405280870572 0x21e0578639026e 0x4f449c801f0be1))) (q (q (w 0x1ecc59880d3010e 0x1c8c11e401f8156 0x11cc33a85d1010f 0x92c00980cd08c2) (w 0x206c2bf82bb0e92 0x3b43f187db03da 0x1d8414482a30556 0x1bd4328813512f2)) (q (w 0x18dc3ca87090762 0x1dcc3e087c313ea 0x1ecc38187d91222 0x7e360801f0156) (w 0x2960f685c70575 0x33423b86130069 0x1e942bf80170e92 0x112c21d87950fb6)))) (q (q (q (w 0x1c0c3ec801f0a62 0x2ac3d987c3079a 0x1ecc3e1824f0d82 0x15c4279401f8156) (w 0xaec0cf80a5006b 0x1f8c0e7801c814b 0xe7c27b893f014a 0x50c34f81f106d6)) (q (w 0x1ecc360801f0dc6 0x6b4258401f8156 0x160c0c187d88157 0x34e2fc834e815f) (w 0x3ee1a5884f0c91 0xef20c1c3770759 0xddc204454f908e 0x166611385768813))) (q (q (w 0x17160e481cf0131 0x1d4c55189a108f5 0x3b41dc45e7932e 0x290c4f345f990e6) (w 0x193e30e84648c23 0x19460bd81fb0ca9 0x6ee0e181bb04e1 0x25f232ac43913fd)) (q (w 0x20744be46618d02 0xabe26d82ae8cd3 0x1cd2341c355069d 0x1c0e593875d0cfa) (w 0x154a38ac377077d 0xefa296c52d1486 0xccc1a743bf8c26 0x154e46784748667))))) (q (q (q (q (w 0x1aca395c8190909 0x15fc014476b8286 0x1e6415d825f0f2e 0xa600a848903e2) (w 0x1e2c1b580a5073d 0x216436a86b3028a 0x2b3427b893f0532 0x1212014c02903e2)) (q (w 0xa6414140a5926e 0x3fc58f872c8913 0x1fa60f388588edf 0x85415c82b704ba) (w 0x50c36a876f002a 0x1fae01486930d66 0x1fac5a1825d15a9 0x1dbc00a8909027e))) (q (q (w 0xc35981430daa 0x1b523f5c0290d26 0x206c5a187ed8ed6 0x1fa23f9c0290d26) (w 0xae415b825d04b6 0x2df436a425d8fe6 0x98435988f50286 0x5401486930f1e)) (q (w 0xae415b819904ba 0x1acc12e86f28d67 0x4ec05e80dc8d67 0x1acc3b586d50206) (w 0x543f580290d26 0xa643f6410384ba 0x1a4c12e80150206 0x107c14540298052)))) (q (q (q (w 0x97604488a08207 0x2162359c26111dd 0x12123b5c295052e 0x1fc424247e98c8e) (w 0x17042e888c88fd7 0x1fce0d186108fdb 0x18423fac29b0571 0x7160e281cd14fa)) (q (w 0x15d20e6c4210711 0x11ba14ec29d12be 0xcac55847f984a6 0x1b54085808c9003) (w 0x1e6420f842f0f12 0x1f7425f84191002 0xa400a836b0f16 0x19f43c8408d86aa))) (q (q (w 0x7740f8869300ea 0x23e2085c7210e76 0x1fae3ca87930fd6 0xcc645284df0661) (w 0xcc40b581d113cd 0x131c0d183150f12 0x1dd400a84cf0992 0x1e543c88793090e)) (q (w 0x13ca198c4850c8e 0x12bc3ba83310216 0x1cec39087910fd6 0x1a4c14e80848217) (w 0x19f40ea80750346 0x5ec3ba81dd09ca 0x1f743c540858f22 0x1e244fd84190872)))))) (q (q (q (q (q (w 0x131c1888315068a 0x42c04284f3099e 0x121c3ba8029002a 0x1e540bd87930ae6) (w 0x1c843c887eb095e 0x191c23985c10e76 0xd9422d4085890a 0x285424482bd0596)) (q (w 0x1e244fd81150672 0xd3c0d18311062a 0x23434980750b1e 0x11dc2ff808506aa) (w 0x543c887930eea 0x216390878f0e76 0x281c58a876b16b9 0x229a046c57f0f2e))) (q (q (w 0xadc085ca43094a 0x2343cc829b076a 0x29aa15ec085002a 0x6d415a800900ae) (w 0xaf442c89e703da 0x2343cc83b50536 0x5202bc015010a 0x21642c81ed0fea)) (q (w 0xcac0dac8991569 0x14243858a98857b 0x81c2948b01121e 0x15c14d82bd010a) (w 0xc540524085802a 0x102c0598392814b 0x192c42c4331874e 0x15c0f681e70ed6)))) (q (q (q (w 0x107c3ee4339802a 0x17444c78238874f 0x2143cc808d08e6 0x7cc39d817b0672) (w 0x283c0ed440b802a 0x197222dc2870346 0xae423a84250512 0x4543c489bd0daa)) (q (w 0x2342e0845b01da 0x2363cc808d08e6 0x23222dc0750cf9 0x5404280570816) (w 0x5639d817b0672 0x5ac2478aab0ed1 0x543c84057840e 0x24a450040158e42))) (q (q (w 0xc9c18e408585aa 0xadc0cc88f4811b 0x10bc3ee431d8572 0x3d40e643398b02) (w 0x9a61348476839b 0x144c2e9440b85be 0x19761f387528c97 0x1a4e3eb84250dc1)) (q (w 0x137a36ac7e90999 0x11ca26fc1d10ae2 0x99415a4571932a 0x1c860fd84b08e17) (w 0x1cee34282530d41 0x1dae2bf803b0fb1 0x25c04c804b00d9 0x1a0e341847e8f13))))) (q (q (q (q (w 0x2408b89751135 0x66411587e2822f 0xc723c5c2b9056e 0xa841418969114e) (w 0x27ac239479181fe 0x1dfc0a987748f2f 0x54e3bb87830f02 0xeea3bac3d50d09)) (q (w 0xc0430784510aaa 0x1c5616f87148aab 0x1e6620588830775 0xc2206bc0d70eed) (w 0x1c92031c00300c6 0x160c06d40418082 0x11c42c1875681b7 0xcac1894471908a))) (q (q (w 0x3341de43138a2e 0x15fc38b43bd87aa 0x1f6a392c8af0a2f 0x21e400b476b8ed6) (w 0x1a5c2c186a08fd3 0x220442085428fd7 0x2c3a3fac32b1036 0x200640d88811082)) (q (w 0x5c401c57f0f09 0x66c0f38b0e900f 0x97c40d846d0576 0x20064008787100e) (w 0x145e14a85170079 0x18aa1e9c3d30515 0x44408448078dd6 0xf4621f83d08213)))) (q (q (q (w 0x40a404c44b08fd 0x10942ce41038b02 0x18e0b280628b3b 0x8228bc29b0a2d) (w 0x67c2e34021833a 0x42e0b5810a8b8f 0x1bfa0e2c1c90389 0x5ac01f480d8b02)) (q (w 0x205626c8578807f 0x192a050c2c30141 0x46420a42c38afe 0x105644c885e8233) (w 0x76a148c2911435 0x1b62265c4cb0c8a 0x1fd400b464b81ea 0x2a7441647e98fd2))) (q (q (w 0x1fd415984f28feb 0x1fa426f84810616 0x79c39242b38412 0x1fd615b82b904b6) (w 0x10ec104c2090566 0x10d43e482d50ece 0x5c21c857f086e 0x25143fa42b38fd2)) (q (w 0x1fa421c80170feb 0x20d625e84f2903f 0xa5c38b884783da 0xacc101881f09be) (w 0x15fc3e482d50ece 0x5c21c8437086a 0x137c42342038fd2 0xb543b387f5007a))))))) (q (q (q (q (q (q (w 0x80c21b84350f8e 0x8243f480170872 0x80c3e382d50ece 0x10e421b843b086a) (w 0x11f201ec7e9002e 0xb3c2068085810a 0x1fa43e3803d0c6e 0x27d438480848407)) (q (w 0x1034101857f0f92 0x2163f48017007a 0x1af2101c1151021 0xd7c500420985be) (w 0xace46c88490c6e 0x1fa404287c788fa 0x15fc3d4403d807a 0x15fc35040858f4e))) (q (q (w 0xccc1bf47f58d46 0xdfe152899a8667 0x4f449c804d0235 0x73c39285170556) (w 0x7c427b8095127e 0xf43f4867306d6 0x1fd44208106812b 0x254400801300ea)) (q (w 0x4a339c81b00de 0x19cc44087f500ea 0x5c03780951002 0xd0403c806c8ce7) (w 0x5c00e80950256 0x1fa41b5881b073e 0x682036c1f109ee 0x1b404ac1cf03a2)))) (q (q (q (w 0x1fa41b581f109ee 0x244454a821c80db 0x79c15c81d11102 0x1d8c2bf87648343) (w 0x34e0698388903f 0x3d4273857f0dc9 0x6b434944e7810a 0x34c300859704e2)) (q (w 0xa243398801069e 0x6841aa81e70572 0x139c00987e9010a 0x220400b8a07103e) (w 0x1f52069c03d1222 0x34c18a81a18afe 0xf44408017010a 0x34c18a87d71002))) (q (q (w 0x22044008017010a 0x13ac42140d3807a 0x96c49f868b152a 0xf43f480170e4a) (w 0x1a0a12dc0d31036 0x148c2ed84191032 0x1192273c0f504e2 0xd542dc88730d12)) (q (w 0x774231c463100a 0x6b427382890572 0x28e407a8b09062a 0xa6c42e86fa89cf) (w 0x2b8445b84e70d07 0xf43f4825b1082 0x34c009881b0ce6 0x17b4392425b9002))))) (q (q (q (q (w 0x19cc400801708c6 0x96c10a8ae10026 0x34c40d803d0fd2 0x139e3928016807b) (w 0xaac099c04b0265 0x5c011872500fa 0x3b456b813d0276 0x1b451c8b09007a)) (q (w 0x34c40d825b042a 0x5c34184e6802f 0x206c069825b042a 0x267c4058242802f) (w 0x5c12f8539119a 0x1b656c8016807b 0x12fc5b883390cb5 0xf40cd846c81a7))) (q (q (w 0x1b400b81e703da 0x12fc1238450802f 0x2dc420f86b4807b 0xedc102840507aa) (w 0xe3c106850e80db 0x85655b87a88337 0x1e1a121c39b0701 0x14a45534247883e)) (q (w 0x91e123877684b7 0x12fa12fc2df02e5 0x33435e439b8292 0x139e00b801488db) (w 0x97c1dd846d0e89 0x8141ac8b2e88db 0x205416a45ed8516 0x247c59b46738b5a)))) (q (q (q (w 0x1202344c987158e 0xc541a744f189e2 0x7ac01c87888d17 0x1a4e0d686748073) (w 0x5c37dc2ab0de5 0x16623f4c22b0f13 0x5fc25645998456 0x21d4270417f85ca)) (q (w 0x92400c3770cce 0x1452d4805922e 0x205627a889e9017 0x163a40dc261150d) (w 0x131a420c1ab00ee 0x12a2193c327065e 0x78a0c3c18f030e 0x16042e941e3889a))) (q (q (w 0x1d7c243875c865f 0x174e53f87468953 0x11fa423c1ad0ff9 0x17fc1a9484b8b6e) (w 0x131431a85ca909b 0x1cac1a9858f0602 0xb8c2f244c585be 0xdf41ba8adf008a)) (q (w 0x11941a9832705da 0xc543458713090e 0x187424286471032 0xa54140404588ee) (w 0xb8e14a87308503 0xbb62eb87230ce9 0xe6a193c41f06c5 0x2c7c2c3437586b6)))))) (q (q (q (q (q (w 0x2b9c3c6437d8202 0x1264249879d0f82 0x124e30983ba8737 0x163e2c1858113c5) (w 0xaa2f2c6eb0c0d 0x1234141472b9226 0xe2c2098a1915ee 0x1c7c0a4800e8e63)) (q (w 0x265a3c6c0d501b2 0x17dc1a642fd85fa 0x1a4329434d8c4a 0x18e03c806280d3) (w 0x24e409f801701b9 0xe9e2c083a68bef 0x17c2329c93313e9 0x4fc09e80d90222))) (q (q (w 0x44412485f08f3b 0x29743ce813b022a 0x17c4029831e909f 0x1e7442781370046) (w 0x1e5a3cec01714ba 0x295c2f84797860e 0xada2f8c37b1662 0x5c17382130442)) (q (w 0x213c08689be909f 0x1bfe2bf86fe909f 0x4b218ecb5b0639 0x1fcc3cb412d8452) (w 0x5c15c82b703ba 0x1f641eb87988fe7 0x1d240668059162a 0x13dc3f94799802e)))) (q (q (q (w 0x183c3ce87950f32 0x1b0439787830602 0x16602c89568f33 0xf341ef87d90e1e) (w 0x12923cec7b30d82 0x12964e08863076a 0x1e74228842f0fb6 0x213c00f87990f66)) (q (w 0x7b425e802c8f3b 0x1d9c4278059005b 0x10e43e18929086e 0x1e643e18203140e) (w 0x18bc3ce86e280b3 0x16602c8799109e 0x2bc3d984a50ed5 0x287a02cc84f00b2))) (q (q (w 0x23c429184cf0832 0x15da252c2b90512 0xaac488844b0f16 0x7c418384628a47) (w 0x19a4252878303ba 0xec3e18315035a 0x148c37180f50f06 0x1d8405787b30ed6)) (q (w 0x16439787d30f4a 0x6ec3188b5e88c7 0x12c40fc85950b12 0x1bc038813d01da) (w 0x211c0eb817902ea 0x1f043b987110cf6 0x17040d680170e92 0x121432384730b2e))))) (q (q (q (q (w 0x5e403981da80e3 0x18fc34980f90b2a 0x7840ef82b90512 0x1f043b9807103ba) (w 0x17040d680170e92 0x171c1cf407188e6 0xaac31c87e306d6 0xa2434980f50dc6)) (q (w 0x1a7c15c893f0576 0x211c3e6407180e2 0x5c3a4807103ba 0x11cc2e087610f4a) (w 0xbb40c0845480e3 0x17040eb81d90e46 0xbb411e41df88e6 0xae415d82890496))) (q (q (w 0x17440ef81dd03c3 0x17440f041df88e6 0x1c43e941e188e6 0x1c623180590e5e) (w 0xebc22883590485 0x18743e084210cee 0x90e23b86290972 0x2934183868b0fa5)) (q (w 0xbb623b85ff0be2 0x90c1a3809d03bd 0x10842ac8677075e 0x7c17686e301ea) (w 0x5c3a487c10ee6 0x2763ca84770c3a 0x77c1a780f911bd 0x90e54484770bfe)))) (q (q (q (w 0xd244ad841d080d 0xb64170824300ee 0x2af406683bd05de 0x1f043b987110d82) (w 0x18a430980170e92 0x1ecc3c1809d08ee 0x1d843d2846300e2 0xfa038c72f00b2)) (q (w 0xdf45a487e3054e 0x1f8c1308964807f 0x1b8c19c87db1066 0x1f64437870f007e) (w 0x1b0455e83df0f2a 0x1f7425f8419079a 0x2bc038801f08d2 0x25c4a084e8807f))) (q (q (w 0x1de0f882bb033a 0x24fc03b80950fc5 0xd5452681f109ee 0x1f1a01fc071007e) (w 0x40456240778872 0x11840438796812f 0x1e540ee81f1019a 0x10dc21d86530946)) (q (w 0x11cc2e887c10ee6 0x1f0c3b080770ed6 0x5c3a487d904a6 0x11c32140878d82) (w 0x7e417882e1096a 0x9a4019834f03be 0x18b4066840b08c2 0xf343ca869f060e)))))))) (q (q (q (q (q (q (q (w 0x11f44fa839f06aa 0x1f64129808708fe 0x16a43e087730e22 0x1dc3b584770bfe) (w 0x1ecc360801f0ec2 0x1f0c02c8071007e 0x7e39780170e92 0x7c019c5fb169d)) (q (w 0x1c401f87b30f86 0xd642f7401f8f06 0xf7422884bf0836 0xfe23b86290972) (w 0x4f2023c2530479 0xa4c2fe40598266 0x7ec0fb825880e3 0x195c148818709fa))) (q (q (w 0x134418086710c6a 0x1b142bf84530a26 0x1a9c00f84871146 0x1b0c35e86bb0d72) (w 0x2760d68012810f 0x2be35d841913e9 0x2bc361857f1425 0x19c41e6846f0496)) (q (w 0xf9c361857f09a2 0x4ce01289f4815f 0x2bc288818795ee 0x1abc043848f0d8a) (w 0xf9435d891f0d7e 0x27d2043c3cd07ce 0x1aec1f280871062 0x20c426c89da810f)))) (q (q (q (w 0x21c35d891f07ca 0x77422d86aa810f 0x235a057c0170d5a 0x2bc15a84f30512) (w 0x14fc50284af0d0a 0x11bc33286710496 0x1af435883cd09a2 0x15fc35d83e112ba)) (q (w 0xf9c36180870d8a 0x144c0c3801e83f3 0x21c36281f90a22 0x1aec1f386c3091e) (w 0xe1c0128aa2810f 0x144c00f8af70a0a 0x1b0c04386bb0a22 0x2bc15d4187891e))) (q (q (w 0x15fc3588a050d0a 0x92c36186bd0d8a 0x1ad41c282fc815f 0x1064212847b1546) (w 0xa2414c85670d4a 0x8e40f984150ed2 0x19c405786ab02f6 0x1ab423984d10ba2)) (q (w 0x15fc04386bb002e 0x1b140c386bd0d86 0xa4c0b886a4815f 0x21c35d84190ace) (w 0x21c268867108fa 0x1abc36186c50afe 0xe1c17e40af815e 0x920b8c47b1546))))) (q (q (q (q (w 0x144c00f817105f6 0x21c35d80af0a22 0x1d4a057c6c30d8a 0xd942f34171903a) (w 0x2bc04386bb1332 0x19a404386bb02e2 0x24a2043c0870d76 0x14b434140af860a)) (q (w 0xa6c18e870f1102 0x2be057802482e3 0x191c2ba84cf0721 0x11942ee861b0512) (w 0x1aa20c3c1ad062a 0x7e61bd8b3114ae 0x7a121c441101d 0xcac3614259943a))) (q (q (w 0x175411f42918b06 0x1abc23981fb0ba2 0x1b1400f831f0b02 0x30c3558243122e) (w 0x14c09d804b00aa 0x21bc2c381010d52 0x5c35686b706fa 0xdec43786a88487)) (q (w 0x1adc121852b0dd6 0xa4614886c48487 0x21cc2cb84750cc6 0x108435f84650c3e) (w 0x1ac400b86ad03f6 0x7c08886af01da 0xb6635b8079027a 0x2862148c5810521)))) (q (q (q (w 0x5c1d6836f091e 0x1aa409e811101da 0x1ad4210829105b2 0xdec35480790d6e) (w 0x156418a86be85b3 0xb6452e86af0d62 0x1adc14886a50842 0x1bca148c2430d6a)) (q (w 0x5c15b82b9038a 0x8c20e2c16b0536 0x42c379423184c2 0xcac14d8017056e) (w 0xb662c182048217 0x52170c32b08e1 0xa4c32e886b019a 0x135c3708a9501ea))) (q (q (w 0x1afc3e5817b169e 0x278c0fd80330f46 0x1d1c29c832b0076 0x163c3d887bf002e) (w 0x19a413989f485db 0x19a421c82b285f7 0xb7c2a7823c8567 0x5406687cb02f6)) (q (w 0x19a417d8781079a 0x1efc00b874704a6 0x29b435f858f0f62 0x1d7c17688450afe) (w 0x2c2455f8a8685fb 0x15fc3ea8b15140e 0xbf617e810b0fae 0xb843ab858114d9)))))) (q (q (q (q (q (w 0x1d72170c2fd035a 0x18042e8823d02f6 0x1d412980cd0d16 0xd541b5868f0d5e) (w 0xbec00a875108fe 0x1d6c1598755002e 0xd1e011807c860f 0x5c09d813d1216)) (q (w 0x27545a0815486cb 0xd21c3c01706ca 0xe1c01ac4f703e2 0x112c41884790616) (w 0xbec1598669060e 0x1d6c00b8491108a 0xc1e19582fd035a 0x81c0cc81c50d05))) (q (q (w 0x270415b82b90c22 0x68c00b83070536 0x5bc0b48724838b 0x1c9428b8a8e840f) (w 0xcfc10e81ed060f 0x81c48f895d13ea 0xf9c1f283e1140e 0xaea19fc1c50346)) (q (w 0x2a4439281ed0b8e 0x1fb21d7c479140e 0x199c30a860d0bf2 0x5ec11d8ae106ee) (w 0x2b0458389d1019a 0x106400b803b162a 0xaec49283bd83ba 0xebc00b8015079a)))) (q (q (q (w 0xf760d181c5067e 0x541e68a070779 0x71419f83af002e 0x137c27943bd8346) (w 0xf742a683bd0572 0x68c0e283af08f2 0x7140d183af1036 0x1f4403a80fa875f)) (q (w 0x1f3a1dec3550f0e 0x15fc3c2819701f6 0x255400f8085077a 0xdac1d2871b0fea) (w 0x11fc31b870906aa 0xf345038207091e 0x2c3a07dc017002a 0x8f42e687f10b96))) (q (q (w 0x3344e8817b090e 0xec5038b0707ee 0x92c07d8263002e 0x541d78a9105fa) (w 0x68c0e28017067e 0x274416e8b0e832f 0x28145608b07020e 0x5454883cd162a)) (q (w 0x24940d18017067e 0xb760cb82bb03ba 0x249416e81ed0e49 0x68c54881970576) (w 0x200c3c34197838a 0xb7403a83f885bb 0x21422b801f06ee 0x1d9c4ae84190fea))))) (q (q (q (q (w 0x120423e835506d6 0xcfe0b48b15091e 0x172a183ca07060d 0x121c0bd80cd0b26) (w 0x9841fb89d1160e 0x155a1d7c0170496 0xadc15d83b309e2 0xecc4bb867e8767)) (q (w 0x254408389d100ea 0xadc50281dd052a 0x281c00b83af0576 0x2c3a1d9c03b09ea) (w 0xcfc18383b31036 0x281c0e282fd0346 0x2c843a94307832e 0xcfc1038752867f))) (q (q (w 0xc1c00a847d103a 0x65c0e28017140e 0x1fc42e58750832f 0x6c31d43078b9a) (w 0x1cc018817f05ca 0x7f450281a70d1e 0x8fc125824d04a2 0x1d640668307047a)) (q (w 0x1abc0bd81ad0e9e 0x6b43ae881f0076 0x27d440e833e8037 0x12a400d801507ce) (w 0x12443ad881f0076 0x6b400b81c5032e 0x160438b401b85fa 0x2c5440d8031896e)))) (q (q (q (w 0x1a0a039ca070656 0xadc15c8a430332 0x281c03988790536 0x6e0d1801b05c2) (w 0x5fe3d785810fa1 0x5020cbc2950061 0xa5c0cb4199920e 0x69e546823e832f)) (q (w 0x23e20e2c58f0f61 0x1d320fec7fd0fca 0x93600b873f0b02 0x884560892113a1) (w 0x7cc00d80170496 0x9460f381ed03ba 0xb863a6857f0e95 0x1bca128c251056d))) (q (q (w 0x94415c42fd802e 0x7654d801c84a3 0x26fa183c29b1365 0x846108821304ee) (w 0x88c00b803b09ea 0xa5c4d943b384a2 0x94411180170e4a 0x147c4bc43bd8766)) (q (w 0x269c22b82cf0e36 0x2405880b5014e 0x88c00b86210562 0xb82053c48f02ca) (w 0x1cc409940b5802e 0x4ec09e802301ba 0x29c13a8277041a 0x123c0b48251002e))))))) (w 0x5c10883b3077a 0x5c18382510446 0xa784a2 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,46),(10,14362787926),(11,183),(13,8657428523),(14,68917073707726921557745804),(15,1982578),(16,968375634777677958),(18,133605495619799),(20,14362001441),(21,118761685926023),(22,9298095874035783401641),(23,118207567044679),(24,9298167918433735606401),(25,136904500322523),(26,1139538263906320529),(27,1630361895557636173),(28,64080743203938902759145617),(29,16711950450),(30,76168082668461356982403104),(31,8275540061166663158907882950623257),(32,123155771670561),(33,125358554357905),(34,174243681686432774924282416076835116040206),(35,11437526291493953937430),(36,129660024460957366941220875),(43,16308986037),(44,6936786505969716838539),(45,1094495120404078731),(46,16616688715103144019930474951534026758),(47,11585037196439035723823),(49,96768634265739),(50,16980074653),(51,8265105217604838694970),(52,990904629574475924),(54,871585958026900365388810944544),(56,4612231017210392829981),(57,136904231575681),(59,16980386011),(66,1135043460169998426),(67,15101255704),(70,12175256457150223441930),(72,936858683387773067),(74,936852638154465425),(75,125359426855069),(78,7181131819),(80,2028471242300489109506482273075206),(81,916177787583101432530488442964),(82,4722852930459380867114),(83,123707071668271),(85,4722848400468722704410),(87,8966144564247773503697),(90,138555109154870),(91,15101264077),(92,102266796662930),(94,99516339609744),(103,136128068501605072126751663333406916403206),(105,76170222544817102818770976),(107,103371200875430372879032342),(109,36574286124867380446691360),(119,123159664476249),(123,139104060121269),(125,5111781306389901393565160003608623),(129,12987070831177367224352),(130,1094495670428213395),(131,810742502202146832),(132,102814740168732),(133,2072763),(139,14698373267),(140,8929210537654111821963),(148,11544125594),(150,6936809037162194616460),(153,1094500068877877463),(154,66498447197157976588845200),(165,80273610948643),(166,2089335797133173826439968242941962),(168,203417369329699),(169,13651680605516021219378),(170,10067509382),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(179,139103523578065),(184,1139547610224984251),(185,1540279456911474758),(190,2454431560583041301546289728946210),(191,138553498542182),(192,499769),(193,4722884447410435317786),(194,819734300173066256),(195,5132053776805204168304699088691226),(196,846853145309220565352855535686),(198,18943527406226800704871739053606010920),(201,981870487519322139),(202,74961665921321318558793817),(203,9298167923382544564353),(204,118211594109078),(205,1094498968694907027),(208,136348099911786),(211,11437674910282462576655),(215,13872496542762679066649),(218,139104865403053),(219,9150593984536695742522),(221,1414190210337841178),(222,950361788171845811),(226,15033442410),(229,136899734937702),(230,12765583798203610259485),(239,2596396037224723877486126872838158),(240,3570021033118331778291167169560598),(241,1139544310683238557),(244,1026919683100909713),(252,118208037265432),(254,284758551638698822890219233322),(256,1117015863359905820),(257,1026944424864342203),(258,12987084341976047943712),(259,1135043460908548225),(260,47834057990168),(261,104576031414278396255363101),(263,837769598330101906),(265,1089971177462849682),(266,1135026961186938955),(268,1139544310817661106),(270,1117022463920242864),(271,503638508511097500995821946896978467684418),(278,990908476791406732),(279,9150292205975515480184),(280,9187577530382676279444),(283,1504253408134668358),(285,16711950555),(288,1117016417008943185),(289,1008926727482908696),(290,133605830647955),(291,1135026959375114318),(292,1089990971020664967),(294,138553498542134),(295,125359426830493),(296,103366106554415),(299,2332704912893443004169322554933273),(300,1017933926738837618),(301,1139544311152943261),(302,564566249851293671611146838159),(303,12618036865563303231567),(308,576509136654090262),(311,100954603745421208274419759),(313,9335079445721964552407),(320,133603213615258),(325,12987084341976316444704),(327,139103791874221),(328,8265109704713401802776),(334,1139540460647653546),(335,1139513522008572042),(343,139102986281117),(345,139103523578075),(350,16980033709),(352,2028466290842674116885172300431366),(353,563016481593196636),(355,14794739153262386675778),(364,12987052816778656350240),(365,139104060145845),(366,138555109154894),(369,133603213615274),(371,1089975025887764626),(372,1094477524124123270),(374,1121467232829268015),(375,12618009843415447429145),(381,139103523578071),(382,16644538548),(383,8412710711340798935190),(384,3440768),(386,1094495120404390089),(388,6494010598407284031622),(391,1121529913046163637),(393,15033442382),(397,123709823754443),(398,136904500019371),(399,8929066404872709161106),(400,8929210537651897254026),(401,136904567431383),(403,4612231007314721300560),(405,2072825),(407,563013732344275036),(408,121510397894811),(409,12323406943609860775950),(410,120410617782426),(411,990912328974688403),(412,563003285104230429),(413,11437814574651831443511),(415,9187491980134047211720),(417,871585959134110359619122241568),(419,83022792745098),(421,12322888959833724805134),(422,1589814654229102662),(423,1504246261309063182),(424,1504246261309030414),(425,1504245711217672206),(432,1139547610225057937),(433,544988887400505424),(434,14362558608),(436,14698381499),(442,4722803380417313579025),(445,14429593735),(446,14698127495),(447,139104530170037),(448,282280555275775397087943393298),(449,16712007861),(451,981902378994466960),(452,1558296054712582170),(454,133605160050835),(456,109411771653779054783848495),(458,8117553796209653702795),(461,1666464917665529957),(463,15101296785),(467,563003285842821152),(468,963870386151374982),(469,8117517738275576651916),(470,576511335945879578),(471,5050778081113810393675186026700847),(474,16980525229),(476,1558296054712647706),(477,1540279456911474710),(479,1932092074401251350),(488,1139547061408719053),(489,106390195037559124419862560),(501,75264561508571018922795192),(503,1117015867454570701),(504,12987052816778052313120),(505,136354476007638),(506,777482566437148365988521435162),(507,819754099772031030),(512,1121521666641600657),(513,1558296054712647754),(514,12987084341976316379168),(515,12987084341976316444752),(516,12765664862997775466522),(517,4722830402015615115286),(518,15101296841),(520,120960977617035),(533,122408351372412926619615298),(537,2515266406971510306941989988876316),(552,576514084792107040),(553,563016481593032760),(554,576491542320398358),(555,133605831188693),(558,563013731606028348),(559,7140032177224344669734709418975264),(562,12765628834750780792858),(563,316947410622438421332469669935),(565,1008927827197239452),(566,12618392649933865500751),(567,576527280542253112),(569,3539072),(570,3408000),(571,3506304),(578,3473536),(580,102815746990234),(581,194621209395299),(582,136355885326525),(583,227),(584,837769589873303595),(585,1932092624492707862),(586,1693423836756484184),(593,9298276008123998535836),(596,102262299713594),(597,108202698242195238399959087),(601,118209782194321),(602,1621353597059530792),(603,1008905284121591904),(607,576514084523606048),(608,1121529913046393045),(609,63145347830456800377835441619514777626),(610,316944992623153177490748727310),(613,32644945066118975328665614),(616,3383424),(618,12766281925968196763674),(619,1121521666642124957),(622,9335119967121279770802),(623,15906611389),(624,12765561280206010277917),(627,1753174),(630,1008892088102420513),(635,1540241),(639,16979828793),(640,8264717858556915441690),(653,14757935755252007075892),(654,13724936101522781667380),(659,118761685377159),(661,85771571437601),(664,8412728729038313152669),(665,1117027414004367540),(666,819708464468779062),(667,1135043461982617780),(669,1116992769656299574),(673,9150593965844059193473),(675,1117010367546597430),(681,576524531696025650),(682,542264285573855104046893105174),(686,819708462119526429),(687,1247046469598402444111371694857564723497525701960879218163743306932296),(689,517250467903347457704092858406200857395266),(695,133055739748507),(696,576490992228941846),(697,4722884455657577693222),(701,1117015867520983130),(702,576524531696156754),(706,14351864145614343323654),(707,14698127502),(709,14315123789751604543522),(710,15089887040847405711394),(712,3449143),(714,2028404386284037923462673126735878),(715,3547451),(716,139102986379445),(717,963872581348958266),(718,37782879876059936313393181),(719,3350797),(720,12323244746403310125070),(723,2892057),(724,3514649),(726,1139536064882999453),(727,76170370235846239772393504),(728,136354476007629),(729,8929215044004330766538),(730,37783396502000237560561704),(731,1026944424931295389),(734,103366307266576),(736,3547439),(737,118209513709706),(738,936852637952909448),(739,1135028616092393641),(741,108202661326189092844003375),(744,3547447),(745,100063276458038),(747,576493741612089370),(751,14020088512500852293692),(752,544988887132012576),(753,3285347),(754,8080376546100734115868),(756,14942313105852063088706),(757,80273610948709),(758,67797767510161627584789409332214644768),(759,15052993570294320398402),(761,3187019),(762,120960977182803),(763,14362460294),(766,563016481593065532),(767,3514703),(769,3187027),(771,702641815480746012),(772,601692661014597148005957599258),(773,316941969902739739749866799121),(775,3449175),(777,3514711),(779,3383643),(780,563003285842886688),(782,3514715),(784,851282596369686674),(785,1116972981198831736),(787,12322861933837510909966),(788,3514721),(789,80273610948714),(790,576527279736946744),(791,120409074057373),(793,981838051121176593),(794,3449191),(795,125359426863316),(796,11611119761),(798,10066550799),(799,4722848401019082522671),(802,2973999),(803,3481963),(804,103367400792108542938767439),(805,8264843959346414444571),(806,819747501694697488),(807,15827788350986566361114),(808,2353044271366085089298874074783786),(809,1026944424797200588),(810,76473487328187297767784652),(811,3449203),(812,1139540463198052540),(813,963856088674541596),(814,9187505493132288123080),(816,1139536065151565969),(817,11585118278274758623261),(819,12618090910408166268950),(820,139103523578072),(821,56826155056903920341360783),(822,133605831123122),(823,1026919683100868776),(825,9335079438573729448093),(826,576493741612023834),(828,563003285909995552),(829,576487143736950822),(830,4722830383871055749134),(832,123709555286161),(833,1139513522142937256),(836,1026944424528289937),(837,12322906976431257542670),(840,106394622359736648907587616),(841,4722848401019082498074),(852,80273610948632),(857,136905507012789),(868,221199),(869,1026919682631098536),(872,4722884429816101527578),(874,576519582752784426),(884,13355924648406880313355),(885,14698029195),(887,819735405792378934),(889,136352059801780),(890,120956816359563),(891,14429667475),(892,15369650290),(893,1139547057381867677),(894,1094498968963555482),(895,4612231007314519523357),(896,981864992377716826),(897,91280762389425426790735886),(898,1008886590141939808),(899,103366643851442),(900,136354543091917),(901,9150431837357522419880),(903,16711876777),(905,4722848418613416312911),(906,103367400792108542871592982),(907,1135006073687965820),(911,118207634554904),(912,4722884429266077171738),(914,9298276004824792498305),(915,1089990971155439762),(917,76171477315281166639186055),(918,12550643854),(921,12349513885),(925,1116971876250738704),(947,1026944424931451089),(948,103366643826860),(951,12550643847),(954,648571678628700176),(957,12618090910408166268998),(964,139104865386653),(966,7932780074412939157537),(968,139103523266717),(1006,576514084792041504),(1007,1094495120471548102),(1008,125359158403281),(1011,9298140877039728304144),(1012,1139547061609767069),(1013,1117015862554927120),(1015,123314123386407213708361757),(1016,3481959),(1018,1135043455203942416),(1019,100949106403997718168330257),(1020,4722911482202137485337),(1021,117659959246994),(1022,11142297321521979711530),(1023,1089990971021205705),(1024,284754017687192385712879280150),(1026,1094496219915960474),(1027,986368592474849386),(1028,139103322112157),(1029,133605092409491),(1030,563003285641101341),(1032,1026944424864342170),(1033,103914385932346),(1034,1135044009792184435),(1035,837748702038147105),(1036,3481935),(1037,16711639221),(1039,1135043458022514746),(1040,1139531662541095052),(1041,3416379),(1042,188431),(1043,1134987379708313724),(1044,837749804301860922),(1045,1139544861244612796),(1046,1135009373028253852),(1047,17448186498066363853450889720930557986),(1048,1139536065151606984),(1050,1062963874759049385),(1051,3481903),(1052,8264848490437457002592),(1053,1121521666642018508),(1054,125903880405126),(1055,1026944424864325847),(1056,38689426612764127604891659),(1057,1117016417009008840),(1058,136351925076011),(1060,16980418780),(1061,1026944424058880157),(1062,1932087675817869326),(1064,1139536064883155144),(1065,9150593984536427307062),(1066,3416445),(1068,963869287847886934),(1069,14315123807345938333762),(1070,16980418748),(1071,102816686686381),(1072,16309330098),(1075,102814740168794),(1076,2580791),(1079,14698602643),(1081,3416411),(1083,1139534415615631438),(1084,138555109933185),(1085,1117015865105063990),(1086,1261591),(1087,1540269),(1088,2072749),(1090,1121521666105204940),(1091,80273610948686),(1092,136354475286630),(1098,1135030266030686301),(1100,136351858475181),(1101,120410617364618),(1102,981884780365078567),(1108,5387070839942736633895),(1109,1400645325454360590),(1110,102816283836554),(1112,10335953035),(1114,3416435),(1115,810742502202245148),(1116,11142315338119445266446),(1117,120409074057386),(1118,32340979549720044529565710),(1121,981886983818363026),(1122,1135026959979126877),(1123,76473561110659443088392348),(1125,120960977617083),(1126,15369437304),(1128,10335928343),(1129,13208332681418425950255),(1130,32644945066125572801159182),(1133,1139547609687875765),(1136,11476877451),(1137,9335079442422691348680),(1138,14161232019),(1139,1117027414004408500),(1140,139102986403957),(1141,139100838338653),(1145,11585073225236054728730),(1147,3416427),(1148,108203104088588605979025455),(1149,11437499272096421175334),(1152,11437445227251558137903),(1153,1135026963334570077),(1154,29922832695026112912244742),(1155,118211594076303),(1157,117659959222411),(1159,139104597278907),(1160,1417373),(1163,1094495120404332698),(1164,851280396406726710),(1166,1008906378531954727),(1167,1026944424662982860),(1169,1121521666642092236),(1171,38689869442725882091987023),(1172,1026944424931451080),(1174,118211594494102),(1180,1204366),(1181,9298280542513307254996),(1182,123709823754385),(1183,1482928),(1184,1794195),(1188,102815948423322),(1192,851283146125410358),(1193,1121520016703504534),(1194,120960977617100),(1195,120409141239986),(1198,125359426797777),(1204,16980050077),(1209,127557308907629),(1212,66498447057536491931697290),(1213,94905289007702009469853725),(1217,13624361099),(1220,1914089222441812010),(1222,515044718053547159299254501514),(1223,1441849),(1225,466993),(1226,1950088878576943126),(1227,118761685926088),(1230,2515308503280075497729613917339700),(1233,221207),(1235,9298276039463033012434),(1237,7302553858654304753029742290657352),(1239,10537255051),(1242,1139544312227045589),(1243,1139544312226742453),(1244,15101239504),(1248,139100771729578),(1250,1228827),(1253,1026924630164873355),(1254,139104597409853),(1256,98967590600806),(1258,981886983818403975),(1259,1228815),(1261,139104060407995),(1264,8966144560948835467414),(1265,8322482282),(1266,12550643862),(1269,1950085030084952078),(1272,16617195862012337906097615151594356742),(1274,125359426863319),(1278,134702792351920),(1279,8929215044004330766540),(1282,1507473),(1283,1532077),(1284,8265109701964690702432),(1285,136903694680181),(1288,118211594018951),(1292,8966135548799832473746),(1294,1094498968963571890),(1295,9335169527061367455961),(1297,8929206035155875692742),(1298,1094498968963571893),(1299,16979828881),(1300,73450582456316567458594962),(1301,120409141239978),(1302,981902926401323098),(1304,1139544311555875029),(1305,14429569159),(1307,73450656238788712510881960),(1308,837768498281513018),(1310,9298276039463032750258),(1312,9298276039463032791218),(1314,995415378779332754),(1316,1008891537675518010),(1317,1116978476005138460),(1319,8265123232005697019962),(1322,136346555850807),(1323,14429692051),(1324,1013422628717961364),(1326,14429937811),(1327,968374534997622918),(1328,1121521663957368967),(1332,12148105354),(1335,9298248963432396005392),(1337,11879669898),(1341,6936818046562083356826),(1344,819702966239420470),(1345,53199082445646305766228104),(1346,6715263390865646919705),(1347,12550865077),(1353,1135028616763613340),(1354,1135030815786868892),(1355,16711549097),(1357,1026944424327389329),(1360,139100771778736),(1365,1094498966950027442),(1368,136354475982937),(1372,117654254461006),(1375,136901614207082),(1376,100067639173174),(1377,819754100107386934),(1379,1026944424528707788),(1380,8412728729038447386839),(1382,12550774929),(1384,702640713217220636),(1391,13355924648408021327914),(1392,981883686357368922),(1397,76171477310752275358351477),(1398,124806650757288),(1402,9150404784419448447030),(1403,1099011914909573335),(1404,1094495120471548039),(1407,11437499272096421175318),(1409,136904298914000),(1411,98967590600728),(1412,98967590600810),(1415,98967590600782),(1416,100060793004071),(1418,2039977),(1419,1116994968679555130),(1420,13651108582381641228307),(1422,8264974609920868843616),(1424,16711983320),(1426,58277807644711),(1427,11142653108091565236238),(1428,12617883793),(1432,10537279627),(1433,963229180482502800010052812884),(1434,1532061),(1437,108202698242201285848326219),(1438,8966135553199758000274),(1442,1121521666642018461),(1443,136905506881717),(1444,16711590045),(1447,136904500322524),(1450,1139531664621772981),(1452,6641602578040792817697),(1456,16979959953),(1458,1135043453861503065),(1463,16711491729),(1466,85768417165345),(1468,9298140877039728304161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546960 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8463ab85830ec5 0x88e3ab85810ec9 0x5ec0d3c1a71179 0x9b42ec85911112) (w 0x188443d82110162 0x7cc00b829b0656 0x21a40d342758512 0x188411180b104da)) (q (w 0x93414481f3002e 0x9340bf817b00e6 0x29c0e2827510f2 0x21e2039c01b04a2) (w 0x264c47d40a7962a 0x176441b85910ffa 0x5ec0fd826d0bb6 0x76c412823c834f))) (q (q (w 0x176c2ec88370b22 0x1bc455823c84a3 0x3b409d813d0186 0xaec125825104e2) (w 0x29c0cb822302f6 0x94600d824d0512 0x9440e48aab0061 0x1cc00d81a7003e)) (q (w 0x88c2478289049a 0x65e0bf80a7032e 0x144432887690445 0x121c0b580730aa2) (w 0x5fc0e286b3003e 0x21e413082b503ba 0x72600d824d032e 0x142c1d280a9017d)))) (q (q (q (w 0x7c2928b470462 0x5fc0e484af03fa 0x1ccc15a81dd091e 0x714039801b04c2) (w 0x2a60cb824d10f2 0x65c053887f0061 0x290400f40318152 0x6c05a81a7014f)) (q (w 0x1ce2054c48f00e6 0x1b3439e80bf8b3a 0x1d0c3a689190066 0xec13182ed034e) (w 0xc400d80170152 0x19741c340a98512 0x28e41538b4f152a 0x207c3ad82630066))) (q (q (w 0xaec01882270152 0x541b7895282ff 0x156c06180cd09f6 0x22d42c884c9047a) (w 0x5c2dc85bb11ee 0x76c03a8b0e832f 0x2c1c243817b032e 0x2afc4a88717020e)) (q (w 0xa5c00b803b04c6 0x5fc15d824b052a 0xcca0cbc01b0062 0x4541248a950482) (w 0xb740aa813b027e 0x16442ff823d0186 0x29040ed85bb0b7e 0x1fd40bd82dd00ea))))) (q (q (q (q (w 0xaec1258197016a 0x6c247817f0532 0x1f3a0bfc03100e6 0x27420cbc7d10afe) (w 0xa5c14a8197162a 0x13cc25d89d08393 0x1b7c2678355054e 0x1d42ce83910d16)) (q (w 0x2064323893f0efe 0x7ec3d0826d0bb6 0x1d743a287cb0066 0xec3dd87d10d36) (w 0x724144801b002e 0x128a111c03102fe 0x88c0cb4231802e 0x2a43e8417f82fe))) (q (q (w 0x120a111c2bb1026 0x171c15889f501f6 0x99407dc03102ca 0x25438b4241802e) (w 0xaec1118241162a 0x5fc1b587c9127e 0x2c0c00a42238062 0xec15d8b0f075e)) (q (w 0xdac00b87251612 0x24fc1b580950062 0x3ea120c03102fe 0x24fc1b582bb162a) (w 0x9040b4803102fe 0x1f3c054876281f7 0x88c2bf82bb162a 0xae407d82990482)))) (q (q (q (w 0x1b7c2ce877e8153 0x1f2c3ae82b70546 0x7b44e882610fa2 0x3ee00d80a903ce) (w 0x984019889d150e 0x79c0f689d10f76 0x5fe05480170062 0xa8c39a80bf0d99)) (q (w 0x98444e82b7052a 0x1d1c560874d0066 0x2a40bf817b0e86 0x2fe00b80310036) (w 0x133439e83150e71 0x1d0c3a385d30066 0x1d7a0bfc03b002e 0x2c2455f82ed150e))) (q (q (w 0x2c3c56f8ae08447 0x93611d881b0483 0x1c5c51c855b0ca1 0x1324257824d0706) (w 0x23dc01d848703fa 0xada01dc1d50b72 0xcc3d080fb0392 0xec4e887bb04c2)) (q (w 0x16e447b817f0446 0x79c0f680bf03aa 0x6c054803103ba 0xee0d087d68067) (w 0xb7c00f81330029 0xc5456f8353090e 0x5205fc01707f6 0x11fc4fa83550696)))))) (q (q (q (q (q (w 0x143c00f40fb802e 0x172c1b784870267 0x2b1c1e6801504be 0x3ec3b384370902) (w 0xb7403a80bf010a 0x23dc30786350bfe 0x1ff42dc85bb0b7e 0x1cc00b848f032e)) (q (w 0x2d400d803103ba 0x7c43fa81e7040e 0xc6019803b0152 0x13cc247856b0a0d) (w 0xcc0f883868067 0x3343a88801003e 0x9cc18580150216 0x1b4c3588669079a))) (q (q (w 0x5c41887390eee 0x112c21c841900e6 0xce3be803110ee 0xcc424816708fd) (w 0xa942a140338062 0xed43b4403b8552 0xce0198312810b 0x15ea054c1ed0571)) (q (w 0x3b400a8311122e 0x9c41a5834f0d16 0x16e42df88230bfe 0x10c3f5807503b6) (w 0x5c43d817b06aa 0x13cc25e821c816b 0x5a4039866d016a 0xa24444848f03da)))) (q (q (q (w 0x714054829b0422 0xc4195801b0066 0x5c0d3887a816b 0x2fc05a801e817f) (w 0xa6c10882891112 0xc4195801b0152 0x141c2b682b88153 0xc405481ed00e6)) (q (w 0x2ac412f40b5891e 0x121c44440bf86de 0x9b42ed86470992 0xa2414d821103f6) (w 0x3ee00b832b10f6 0x121c0ed86450991 0x3ec15c416782f6 0x2a426780b5003e))) (q (q (w 0xc40e2801b03da 0xad407b82648153 0xec00b84eb09c6 0x2d6018832b0152) (w 0x150c29480bf0a19 0x5425584af051e 0x183c31a857b143a 0x132c00f85bb062a)) (q (w 0x22240bd816703b6 0xcc039801b091e 0x2a400b887b038a 0x2d605a80310656) (w 0x1d415c81f10fd5 0x1da43288210817f 0x222424385750a22 0x5c43d81c500e6))))) (q (q (q (q (w 0x26dc00f801b03ba 0x2d426781e70a86 0x2a401d8033017e 0x150a00dc0310656) (w 0xec1da857513fa 0x150a07bc4f50656 0x3dc00f89b7036a 0x2fc05a84cf0036)) (q (w 0xcac00b80a90076 0x1c2a00dc0330062 0x26dc195803b802e 0x2d608d813c8153) (w 0x34003800b00fa 0x42c05481f103ce 0x15e44db84390896 0xacc57040a990ba))) (q (q (w 0x28e403a88d5062a 0x2a205fcb09020e 0x2a6018801b09ca 0x14241c9833111c9) (w 0xdfc4158443004a 0xc400d80730a52 0xc419580a90076 0x2a607a81868077)) (q (w 0x13bc40482fb070d 0x127c26d80730ed2 0xc400d82b903e2 0x247c297865481ef) (w 0x3dc21c882b08f6 0x7c42778769017e 0x136c26c82b903ba 0xc4039849f099e)))) (q (q (q (w 0x1ce01d801b0066 0x19642ba82db0a65 0x1cc018801b0656 0x27d41c3403b8076) (w 0x21241cf82b300e7 0x12340548ae0817f 0x22dc05f84190872 0xaa41528b091472)) (q (w 0xcac01d829b0556 0xce00d80330062 0x137c418895d1069 0x7b40b4801b0886) (w 0x1ca01dc0310066 0xcc00d8169073e 0xc401d82ab0536 0x5a4018801b0566))) (q (q (w 0xcc0f682b90066 0xc649c80b48037 0x4a019c2210569 0xee239801b8036) (w 0x202c00f40738ba2 0x2d60a486a88153 0x1a3a05fc01b08ed 0x74c2b840f780ea)) (q (w 0x3ee00d872103f6 0x59e0c280751621 0xf7c3fc88eb08a1 0xe2c00f417f8036) (w 0x65e292801e830f 0x7a0d0c529003d 0x141400f41a78a0e 0x716284801e836b))))))) (q (q (q (q (q (q (w 0xe5a0e4c4f50425 0x6c10241d589ea 0x7b600d828a83b7 0x15120fec521003d) (w 0x6c29f42058036 0x84600d8540840f 0x7a109c38f003d 0x6c2b4421d8a06)) (q (w 0x93600d85648447 0x101a128c01b0809 0x6c2b342638036 0x836106801e84db) (w 0x239a13ac917003d 0x13d449d428b89ea 0xa5600d8450851f 0x7a154c6fd003d))) (q (q (w 0x6c22a42b5934e 0xb764da801e85b7 0x7a170c4f51445 0x6c26842ed9462) (w 0xc4e00d846e860f 0x11d2180c01b0601 0x6c24243318036 0xd2e00d87128667)) (q (w 0x7a1c1c457003d 0x130400f43878cda 0xe3e3ef801e8717 0x16ca1c9c4f513fd) (w 0x13d43ff439789ea 0xece00d8926875f 0x7a1dac4f5143d 0x28a400f4105820a)))) (q (q (q (w 0xf76512801e877b 0x7a1f2c01b097d 0x13d418f430f861e 0xfe627a856e863f) (w 0x15f2202c01b0ae5 0x13d453744078036 0x110e51e801e882b 0x7a228caf9003d)) (q (w 0x6c3ee445595ee 0x116e27a8aea88af 0x7a230ca19003d 0x6c2eb405b80b6) (w 0x6c304801e88c7 0xc16182801e88df 0x130a238c9e1003d 0x6c31f44738036))) (q (q (w 0x11de59e801e88eb 0x125223cc01b0cf5 0x6c33e447b8036 0x121600d85628907) (w 0x117a24ac01b0ce9 0x6c233445f8036 0x128e00d869088cf 0xd0a252c01b0da1)) (q (w 0x6c31643438036 0x46627a81188957 0xf4210cc219003d 0x13d412443d189ea) (w 0x916122801e8493 0x7a258c01b0c15 0x13d41734025804a 0xeb600d83ac85cf))))) (q (q (q (q (w 0x7a1c6c38d003d 0x6c0c142e985d2 0xc8627a83208307 0x1c0a25cca37003d) (w 0x13d41f544bb8036 0x12f65a3801e87d7 0x102a25fc01b0e41 0x6c36a440b8036)) (q (w 0x29600d80a48983 0xf4a02bc057003d 0x6c2aa43d38036 0x9a600d82688987) (w 0x54a036c01b00d9 0x6c069415389ea 0x132e27a872681a7 0x154a01ec01b0079))) (q (q (w 0x218400f44d18036 0x137e402801e89b7 0x7a1bfc37f003d 0x6c055425b84b6) (w 0x138e00d87f88157 0x7a274c01b0bd9 0x6c420419b8336 0x78e0f1801e89d7)) (q (w 0x7a140c281003d 0x6c0f042e385c6 0x13be00d869283c3 0x112278c01b0a01) (w 0x6c26240458036 0xe6e27a839a898b 0x77a01fc01b007d 0x1cac00f41df8036)))) (q (q (q (w 0x6e00d83748a03 0x21200fc0af003d 0x193c05f408589ea 0x61c44d40af884a) (w 0x13d652f86ee86eb 0x1094149847304e1 0x7ec16d447381ea 0x29605287388a07)) (q (w 0x141619984871311 0x1cd2052c0a50e8d 0x141e3af875d11f2 0x20e2284c4190529) (w 0x293c14a450b86f6 0x7ec055450d8eae 0x145e2ae82948a1f 0x1cfa28fc0f50305))) (q (q (w 0x1d32290c3e70a2e 0x1ab40a28523901a 0x149639f83cd0d9a 0x1b341e684190a41) (w 0x1cfc1e685088a43 0x1cfc2ae874304e6 0x2032284c74304e6 0x6042fe4529828a)) (q (w 0x14243a6852d88a6 0xf3420c85210e96 0x13744ed45098d9a 0x236c19b81c90536) (w 0xa5219bc743110a 0xf3419b873d0842 0xf9c39f81450a12 0x51429186cd0d5a)))))) (q (q (q (q (q (w 0xf341f386ad0e7e 0x92409f43378d9a 0x1d0c41f44dd81b2 0xa242de45218a12) (w 0x10bc37f85fd028e 0x51e3a586cd079a 0x243c14582250e0d 0x1cfc0a3874d0536)) (q (w 0x51e28483370a42 0x1454046817d1675 0x28c26381b10352 0x1bb43a285d30a0a) (w 0x191c18086570c6a 0x17cc16386050666 0xedc39b874110b6 0x1d1c17583cd07ca))) (q (q (w 0x1d1c2e984c6811b 0xb541c288e30622 0xed426785b1011a 0x108421684290e7a) (w 0xa54323874d0832 0x1d0c3a583330a52 0x5140a38735079a 0x23636685210e7e)) (q (w 0xf34294832b0e99 0x23436685210e7e 0xe941c9408d8d5a 0x11a404683ef12aa) (w 0x1b34210873d0832 0x1d142e989aa8147 0x543a083010c6a 0x190439c8539011a)))) (q (q (q (w 0x1d0439c83590bd2 0x28c214842d0e6e 0x28e36683cd03b6 0x157405183070c49) (w 0xf3428b40a38d9a 0x1ab2051c0a30d9a 0x27c439c4147950a 0x1d0435680c702fb)) (q (w 0x102400a80190dda 0x1cd428f80f50846 0x1874333877b0216 0xf3439e80bf0c26) (w 0x6c604680150d9a 0x89620783a5072d 0x1cfc0d887430565 0xc6c11241b18146))) (q (q (w 0x1cf43a18923086e 0xf3405f86130cce 0x1ab2112c08d002a 0xf34112873f0a52) (w 0x8960d8874d0d9a 0x80c07683f50025 0x165c21b87430276 0x27140c142038076)) (q (w 0x248c101873d084a 0x1d0c11280c30a4a 0x540d8874d0d9a 0xdac3464203811a) (w 0x48c20c805d08fe 0xadc0768289024a 0x38412a80df0276 0x1d0435680c70196))))) (q (q (q (q (w 0x92c3a587370dda 0x63c2d586cd0186 0x2bd41838665040e 0x1d2c229808d002a) (w 0xf340d8874d0406 0xa4c1b4873480bb 0x3cc05040df8512 0x163425a81bb05ca)) (q (w 0x1cd432086ad04aa 0x10c446585ef0bd2 0x37c2ef824d0832 0x1b3439b86ed0e82) (w 0x63c01d85970ce2 0xbc4333873d08a6 0x19943a5820704d2 0xdbc1018af5060e))) (q (q (w 0x1cfc02e83bb06e6 0x1d3405f86130146 0x23400a83cd0362 0xb5419e822c80bb) (w 0x242c12e8978811b 0x23416783e10762 0x103423f813d0276 0x1aa050c1010876)) (q (w 0x4e40e7804b0112 0x1022035c12f0262 0x31c03580ed02fa 0x5cc1dd80190186) (w 0x2fc1bb86130c3a 0xe641f083b1002a 0xf343768741059e 0x1d0c050873d0d5a)))) (q (q (q (w 0xc0200cc05d08fe 0x18da035c6670c1e 0x1d2a00cc7430032 0x112c5a2874d0a5a) (w 0x1d0c00c84190fc2 0xc4a00cc05d079a 0xaac15b824b11d2 0xd142664089879a)) (q (w 0x12bc00984a70922 0x13cc3a287470ba6 0xccc32383010c6a 0x6439f83e506aa) (w 0x246415c40a3879a 0x51439f40c796de 0x1d0c2d688310d9a 0x295c59886ee81bf))) (q (q (w 0x289c366412386f6 0x4960a481450d1a 0x1a0454d830b0069 0x112c36681430d1a) (w 0x37c16581250e7e 0x1cfa01ac7430d5a 0x1b3406fc145073e 0x2b0a092c6ad006a)) (q (w 0xaac4b482b916aa 0x1fa2092c125006a 0xaac23e85770a96 0xd435681490e7e) (w 0xd64b481250d1a 0xd436681430d59 0x1cfa01ac1250d1a 0x37c35641258aba)))))))) (q (q (q (q (q (q (q (w 0x37e36681470d9a 0x72092c1250d99 0x9438481f1152e 0x10dc1a080b70032) (w 0x49406f8743059e 0x1d0c1b5883a803b 0x26e2097c01d024a 0x37c01a845906d6)) (q (w 0xe2098c01d024a 0x4c4494843506ce 0x24fc097889904ca 0x49406f87430576) (w 0x1b340a381f1003a 0x1e403d86ee803b 0x4963a1884a81bf 0x492097c1f30389))) (q (q (w 0x49600e836b081a 0x2b0c04c812b0de5 0x16dc3f083ed061a 0x26600e8743024a) (w 0x16dc22487e10059 0xb600e80350e86 0x3b413884910e31 0xec37a859712f2)) (q (w 0x1cd41af86370762 0xa9c016847f0532 0x7415c82891232 0xb604c8ac10e86) (w 0x7404cc743049d 0xdbc0da402d805a 0x184c288848f08da 0x2ac400a80bf0626)))) (q (q (q (w 0x1ce4125874b0246 0x1a3456180c70576 0xb439f801d0292 0x1d2c12584530d5a) (w 0x48c06382bb1562 0x1cfc0a4868d1586 0x7401a874d005a 0x31e49f802d8d5a)) (q (w 0x10ec1d7854708a5 0x1d0c23e84810b6e 0x1d2c12580350e9a 0x7415182b704c2) (w 0x114a091c019005a 0x1d2c091873f07be 0xa8c15b824b04c2 0x1ab400e80350e9a))) (q (q (w 0x7c43464123805a 0x1cfc06386ad0292 0x2b1c52281c4818f 0x2f409a844512ba) (w 0x8ac1148a5903e2 0x1d0c15187330442 0x48c016816b003a 0x25c016893f018e)) (q (w 0x76063801d0e86 0xb041a9863d0711 0xdc41bc80c30196 0x1d0423682df0816) (w 0x184c2ff86ad0dda 0x1ce43a280bf0c3a 0x10ec39e80150a8e 0x11fc20c884305d6))))) (q (q (q (q (w 0x1d0c344840106d6 0x14c45408014805b 0x16841a9835508fe 0x1d1c18a80bf0bfe) (w 0x28439c87430e7a 0x1d438c40978e86 0x1ce4016868d012e 0xd54131402d8132)) (q (w 0x26607684a4812f 0xaf205ec7f10665 0x19c28640c78466 0x192c3cd40678ec6) (w 0x60c4d182da8197 0x92c35781fb0d6a 0x1e4400b8969006a 0x7ec3aa41238d76))) (q (q (w 0x1d5a092c2db00d6 0xf543ab412b902e 0x174427f812515fe 0x42c01a80cd0076) (w 0x11040148123002e 0x1aa091c4190896 0x30c17f413181ce 0x1e4441481fb05b6)) (q (w 0x113c598837b107a 0x11042268a5703aa 0x1c1209ac9690496 0x28cc09f81398f1a) (w 0xbfc5088138828f 0x754227844b028e 0x4d4220844d14ae 0x4e60918017006a)))) (q (q (q (w 0x1eb435d81490d31 0x12c0968058828f 0x51c09c80fd135e 0x112c52b8969026a) (w 0x5c01a82ab0246 0x4b606a8a088247 0xa40c189a300d5 0x106433083cd123e)) (q (w 0x39c4004135888e 0x39e07a80cd04ae 0x3d40fd89cd08c5 0x127c36e86831472) (w 0x48c0b781690942 0x4d45b08017006a 0x94c0668124826b 0x247c3d380290216))) (q (q (w 0x1ad43308361079a 0x5c01a81350f3e 0x1ad2092c4470872 0x4d634a86d70286) (w 0xa408580e70d1d 0xbec0a18017006a 0x4d420c81430d32 0xbea073c1230872)) (q (w 0x4e607381230dba 0x7ec066813105b5 0x4e4014810b0d9e 0x4d400b803501ce) (w 0x39e0918439024a 0xa4085851f0d5d 0x4d407380870d4a 0x10e40918419024a)))))) (q (q (q (q (q (w 0x49612582da81cf 0xd4098c2a5056e 0x10c01c4139802e 0x1b3c0fd813916b2) (w 0xd4014810b019a 0xb240a286dd002e 0x21bc30341478596 0x11ac375814706f6)) (q (w 0x51409180e716c2 0x5ae14484f6828f 0x4ec0fd80ed08c6 0x51452e80d50d9e) (w 0x23c0ce82ba82e7 0x4e45ac81eb011f 0x13406186cf03f6 0x1e409e813f0222))) (q (q (w 0xd41bd81730c0e 0x5ce0a28b61002e 0x2d6457f81eb131d 0x7ec30a81390ba2) (w 0x196c06686cf0cce 0x1b5c0b980290216 0x51436e814710a2 0x48c5b08017006a)) (q (w 0x7ac09282ba8273 0x49409884b6824b 0x42c066875703f6 0x2d8400b80350052) (w 0x1c12092c0e70272 0x4c61bd86eb10de 0x4b409d80ed09e1 0x77a0a3c1310f36)))) (q (q (q (w 0x5c01a804101f6 0x30c01ac76d0f56 0x4f409f80ed1492 0x4941bd814700f2) (w 0x48c07384190272 0x1b0c1aa83628083 0x2d640f58a970072 0x10f421f84f7054a)) (q (w 0x42c357851f0d6a 0x1adc35282910052 0x39c20c8b610082 0x14ac27640398246) (w 0x48c07380390083 0x444094831e8073 0x914056847081cf 0x29ca07dc3bd04b2))) (q (q (w 0x92c550828300b6 0x123415a873f01b6 0xf34442891f0e96 0x3ec22a8511003a) (w 0xcd424782a90e86 0x48e0c384130832 0xd6c34681e90125 0xd3412840938e86)) (q (w 0xad2049c01d0126 0x24c39f84391076 0xc0c39c8055009e 0x11441c786ef05ae) (w 0x106418883050246 0x104c13a833505aa 0x8341ee81870552 0x1d0c24780fb04b2))))) (q (q (q (q (w 0x1d0c08a80fa809f 0x1444097404f809e 0x13e247804e8127 0x1cf439c85f508d9) (w 0xa5420c805d0c32 0x6439f83cd003a 0x221400a83010c1e 0xdcc21941238e86)) (q (w 0x1d043a2846d0c92 0x4741e683590e6e 0xcb400c873f00ba 0x1ce43a18885002a) (w 0x741f282950246 0x183c00c873f079a 0x22402e41238602 0x48c3a582950832))) (q (q (w 0x6439f86190e9a 0x22600e83cd0e7a 0xdf41e0839509e9 0xfcc52b85870276) (w 0xa5409184190202 0x1cfc02e801d079a 0x13ea044c0890032 0x10cc1d1839d0ba6)) (q (w 0xc9408e87370e82 0xa541fd808900ba 0x741e680190e7e 0x1ce2091c3010cae) (w 0xf341f2812306b2 0x48e00c873f003a 0x49604480190b61 0x106c32b83fd043d)))) (q (q (q (w 0xa5418084c106ba 0x1cdc3a085d307ca 0x1c642488747003a 0x28a097c539064a) (w 0x15e415683f703de 0x113c00e82af09b2 0x1a3439c808900ba 0x1cf409283cd025e)) (q (w 0x1cfc044874d0246 0xa8433940a38032 0x1743a680a3059e 0x28e3a180890592) (w 0x14e43a3855f0e89 0xc0432b8635024a 0x19042e9833111ee 0xd6416386050856))) (q (q (w 0x1d041f286190e72 0x741e68295084e 0xc9405180190e7e 0x24fa00cc7370112) (w 0x94c229408983e2 0x1ac3d487a70147 0x8d42684123819a 0xddc035851308a6)) (q (w 0x1ab435a86c50d86 0x4be20c84a2824b 0x1a5a09ccab90ef1 0xefc05f41478eea) (w 0x43c089882882e7 0x63e21c884882fb 0x1be20d8c1f309b5 0x6d60b784db037a))))))) (q (q (q (q (q (q (w 0xa2400984750f7d 0x1d0c0da885d03f6 0x5b400b86830eb6 0x101a0dec16902de) (w 0x6544cb848706de 0xb342898453079a 0x1efc0de871708d2 0x5bc0b4816d13a2)) (q (w 0x6c411c41958a72 0x5ec01d85d1032a 0x5bc0b4816d13a2 0x65600980170e86) (w 0x1d427981dd0905 0xb44166869906da 0x5c3a1849f093a 0x5b40b489d108d2))) (q (q (w 0x1d6a0d8c72902de 0x23ec15c86dd0532 0x7cc1e681a70a52 0x92c13282391642) (w 0x7c40bd84a10936 0x1c5c01d85d10362 0x5a40b689d1037a 0x5c3a1872902de)) (q (w 0x94c0ca41b18d76 0x1d0c35d81b1119a 0x6d20cac77d002e 0x5bc0b68683002e) (w 0x33442c41b182d2 0x92c132823d0646 0x1d0c0b6816902de 0x1aec00b81950f5a)))) (q (q (q (w 0x45407388ac837b 0x72427e81fb0eb6 0xc0432b84870a26 0x25043df80170e86) (w 0x6543d6818f0e2e 0x39e0b7816d02d2 0x7cc08a887d047d 0x126c07381a7036a)) (q (w 0xec2e8817b0942 0x39e00b80130e86 0xdbc36e84250695 0x6d437c8717166a) (w 0x5b40b4816f0362 0x138a0c7c77d002e 0xf3434186bb08b6 0xb5c0d682e10eb6))) (q (q (w 0x121c202878f0482 0x39c3cf818f08ce 0x5b40b4816f0f7e 0xcc447b817b05a6) (w 0x1df400b80130e86 0x6f446640e78a72 0x5ec01d85d101ce 0x1eec00b80130e86)) (q (w 0x920b4c9cb01cf 0x39c344416d83aa 0xec0b389ea82df 0x16bc39f416788f2) (w 0x4960928123003a 0x20420c7c0e705a9 0x39c48f419581ce 0x6d6073895c8363))))) (q (q (q (q (w 0x2a006c0e70019 0x39c003400b81ce 0x6f60738884800f 0x18da0eac0e713e9) (w 0x39c33741e981ce 0x80e0738a6083df 0x9ca103c0e70d95 0x39c298421f81ce)) (q (w 0x8a607385b6844b 0x12e2021c0e70085 0x39c330422b81ce 0x8d607386688467) (w 0x194a120c0e70cb9 0x39c18e424581ce 0x93e0738b4e849b 0x5c2128c0e705f5))) (q (q (w 0x39c00f417181ce 0x95607384d6803f 0x282046c0e70119 0x39c07d40a181ce) (w 0x39e0738ac881f7 0xadc2478221014d 0xb2411481e884af 0x5c48e425d859e)) (q (w 0x33402342698026 0xa2407684ee808f 0x1a5c27b813d04e7 0x22e4037877900ea) (w 0x170400987b104d2 0x12b2134c7570076 0x1dc438e817b017a 0x1cda05ec2c5057e)))) (q (q (q (w 0x50205ec0bd002e 0x50608a80d900f6 0x8be52b837b045d 0x2672141c3df0529) (w 0xa2e05e841d0836 0x51a150c93d0361 0x34e069803d06b6 0x11a0a3c07d0279)) (q (w 0x113c41042a982f6 0x605e8000855b 0xb1a157c0bd0865 0x2f42f442b3817a) (w 0xaf605e885a856b 0x53215fc0bd0b09 0x2f4215414d817a 0xb1e05e8594858b))) (q (q (w 0x1212164c0bd0fdd 0x2f427442cb817a 0x78605e81e0859b 0xfa022c0bd0089) (w 0x2f40ef403f817a 0x77e0f982da817b 0xb6a167c0d90275 0xf04049c3130126)) (q (w 0x2e2168c0c3079a 0x5b452240b9802e 0xb4e00b831e82db 0x93a16ac0170c99) (w 0xa6c042425584aa 0x1660048058810b 0x1a740c284050d35 0xb860c38412830b)))))) (q (q (q (q (q (w 0x124a172c19b01f5 0x138c16d80bf09f2 0x1ba2175c253019a 0x52435e42f18632) (w 0x2d400742fb8d36 0x524502873a816b 0x67c4b942ff8496 0x24fc14482650446)) (q (w 0x162a0cfc2bb0572 0x7c40cf4303857e 0x98c1aa835b0d0a 0x2fc18386290ce2) (w 0x67e36286b5083e 0x2fa160c3cf0581 0x115a182c2df109a 0x17fc1ab834f0652))) (q (q (w 0x107c161430b817e 0xc3624784428587 0x5c52b82a30c42 0xc460f882308547) (w 0x95c17e43198a56 0x240212bc3190546 0x110c36f81f305fe 0x123c0098b3500ae)) (q (w 0xec2e8814504ae 0x1c0212bc017003a 0x2cc41bd8827083e 0x56a151ca570fce) (w 0x2cd420b80fb00aa 0x5c080858706fa 0x179217fc86f030e 0x78218cc37b10de)))) (q (q (q (w 0x30c09e801301da 0x1b6c30388c300f2 0x241c54141e18d9e 0x78400480d50426) (w 0x7ac14d82bb033a 0x941bf8b5905fa 0x14ac1bd8b610632 0x95c00b801d028a)) (q (w 0x71417f816c833b 0x2e40f181a10b32 0x25a403282ab0f12 0x5b612b819d14ae) (w 0x25a40cec5990f11 0x138a0f0c039038b 0x78e350841507be 0x8bc41383df0145))) (q (q (w 0x7840f1837b1662 0x52400b801d14ae 0x6ac18141e382da 0x4c25284bf0372) (w 0x3140c5813b01da 0x2bfc47d80c30192 0x145401c890f0d9e 0x12ac37385d10a22)) (q (w 0x94c229803b0626 0x292c36386db0dca 0x740a2816d03c6 0x38411f4039802e) (w 0xb6a070c1fb11f6 0x5b60fd84a50302 0x1b3c566881b16b1 0x3fc244418196de))))) (q (q (q (q (w 0x2d2431c82071472 0xe45b781450302 0x5d40df82c68303 0x88c11e81d702f2) (w 0x17042e880f904d6 0xec16d80bd0ce2 0x1c0415180f9860e 0xaec125850305fe)) (q (w 0xa24155882703e2 0x30c03780130cd6 0x17ac5a4813b027a 0x62e1bd8a571662) (w 0xdbc099816b0949 0x5ae00b801d075a 0x1c040b5832b0545 0x2bb40c580ed0202))) (q (q (w 0x295c31c8b3103de 0x52400b801d1692 0xe40c08b6f06f6 0x38c04b85c482d7) (w 0x4c06a80f90042 0x2254125806f0c0e 0xaec18480630dce 0x73c0f28b610512)) (q (w 0x22431288b71652 0x11a400b801d060e 0xe40c08b6f06f6 0x51418c86d70db6) (w 0x26bc3c6402182d6 0x2c540834089827e 0x14ac5a480979222 0x860a480390042)))) (q (q (q (w 0xe623482910a55 0xf6c0ec8483105d 0x85c22982110026 0xae417e824b03ba) (w 0xb0c14481c3056e 0x1b145bc85130bfa 0x1a9c35c86c303c2 0x170418386650d6a)) (q (w 0x38e00b801d0076 0x2de438783cd04c5 0x1641ad82ab02d2 0x92405a80510d62) (w 0xc1c31280e31692 0x1a1452b84690486 0xe40fc808900de 0x14402c40e38042))) (q (q (w 0x149c58380b5054e 0x7e40448a570e1e 0x3e601080391692 0x98c31286170771) (w 0x49c15686b516f2 0x4ec1b782b701da 0x2d43c68a110406 0x6f406086f500d2)) (q (w 0x2d2407c83cd07c6 0x11a412180e3004a 0x295c04486b106b6 0x8401c81f90d0a) (w 0x1bd41d583c280d3 0x2d416b804b00a2 0xf342ff852706a2 0x1a40e2819f017e))))))))) (q (q (q (q (q (q (q (q (w 0x38c358802506b6 0x7e4342808900de 0x84121803914ae 0x1ada010c01708d2) (w 0x295c2854039810e 0x8407f826880d3 0x12240108268810f 0x4ec09e812d00a6)) (q (w 0x1c12043c021010e 0x99c52e8a491162 0x1294237408986f6 0x1e6c36c8293084a) (w 0x231a05ac7570196 0x1edc01a82190342 0x32c00b801d016a 0xd605c80210eae))) (q (q (w 0x2d8415c8b1d056d 0xd410780b50f6e 0x2240988017003a 0x1e409f80c30012) (w 0x21c36c81430d2e 0x1eda01ac0210072 0x79425b80b5054a 0x23c18440b583d6)) (q (w 0x13401a8621016a 0x740048079027a 0x224098837b002e 0x21c36c81430d2e) (w 0x1ec201ac0210072 0x1c1400980a90a1e 0x1d5c0658035025a 0x1a5c1bd81310112)))) (q (q (q (w 0x7404386d90286 0xd60108039002e 0x21e119821f0541 0x13f415f84990b15) (w 0x53c0fd81a50356 0x1d8c05187648113 0x6ac4828088811f 0x5e40ba808f034a)) (q (w 0x170432b81d703b2 0xc0410b8025079a 0x3423f84810076 0x7740f581e50116) (w 0x2cc4a980870462 0x46c03781370136 0x143c31540898062 0x21bc0be815b01f6))) (q (q (w 0x222047c0ed003a 0x5c00e808f02de 0xdec01a80210072 0x11f41e081328113) (w 0x5bc303408f804a 0x28b4047816d01ea 0xdec414815b0186 0xfaa047c0d50172)) (q (w 0xaec311808b07ce 0xb6c1258253056e 0x20a404780fb03f6 0x4f406180d502b6) (w 0x5c00e80890276 0xdec01a80210072 0x22e2e1813a8113 0xa1a047c1151176))))) (q (q (q (q (w 0xdec52e81570116 0x221c057862a8117 0x23c38089c1104e 0x4240768a5d02ae) (w 0x7ba051c37b0116 0xae415b81eb0442 0x2b3404580a304ee 0xdac04840898112)) (q (w 0x22c4043804d152a 0xd40448b310dd6 0x1a3c0a186ce809b 0x22603a80bc810f) (w 0x30c36d86870da6 0x1cec049408b827e 0xf341e083e70d42 0x246061816d08fa))) (q (q (w 0x5b40458143004a 0x44c09f80c3010e 0x7407680fd00a2 0x1340108039002e) (w 0x3d40484051806a 0x7413a84df026a 0x15401a813b002e 0x21c0a18051027a)) (q (w 0x8401c804d023a 0x1cec11d86948117 0x7ec0b682db01ea 0x4740a180870116) (w 0x8401c8017003a 0x14409d80c3009a 0x94c168408b806a 0xf841f3808d0dca)))) (q (q (q (w 0x137c23e840d08fe 0x22c09d80210072 0xd4028813d00aa 0x1b7a046c017003a) (w 0xec2e880e102f6 0x21e00b801d010e 0x2461f082250459 0x120421d83af0451)) (q (w 0x234043809108fa 0x13401080390116 0x14409e804b006a 0x94124807c8097) (w 0xb3a028c0e70062 0x914018807d13aa 0xd40ea8051016e 0x6c2018c04b009a))) (q (q (w 0x11140da404b84ba 0x12e025847d0902 0x1b9a018c0350062 0x23a028c6a30286) (w 0x21e08a82cf02ae 0x14c02a82d309bd 0x45409e8195010e 0x17f4028405594ba)) (q (w 0x7cc13e82890532 0x30c20c805305b6 0x9440ea8025027a 0x154001811102aa) (w 0x21e00b801d04a6 0x114a045c2cf028d 0x4dc01383c5079a 0x50c084402780fa)))))) (q (q (q (q (q (w 0x9c09f80d9001e 0x22c07f83f900a2 0x5c00e825314ba 0x21c12881d5004a) (w 0x15402680210072 0x1a82007c0350062 0xcfa013c6e50286 0xf9c23e81711526)) (q (w 0x1340108039004e 0x3c01a803100aa 0x14c53d8058801f 0xa643b782b700fa) (w 0x134007872d01fe 0xea007c0130062 0x572010c91d132a 0xdbc0994027858a))) (q (q (w 0x110a018c15b075a 0xf2a01ac15b02b2 0x12ea01cc3c90996 0x940ea404d83ba) (w 0x10ec050847c80a3 0x1f6496818e80ab 0xa643358a7b056d 0x364598813d02ae)) (q (w 0x21e4f28a5d01fe 0x1c0407680b90061 0xdec5988a570202 0x7140b180348063) (w 0x94c28180fb004a 0x56c41486ef0c46 0xcac15180308117 0x62c076810102da)))) (q (q (q (w 0x1c7c061807f0116 0x295c41484b30dde 0x182018cb3106f6 0xc5c02484950382) (w 0x3142cf80010356 0x2fc185803f0192 0x47400780bd03f2 0x17ac25986ef00fe)) (q (w 0xdec52b8b310296 0x1bc44387010026 0x4ec09f80ed0202 0x295c59888290062) (w 0x21c034803186f6 0xbe0178350807f 0x1e04024c40b0f95 0xa4066846901de))) (q (q (w 0x1afc00b8747001e 0x9e28c802680c3 0x1e8c210806108ad 0x3bc066804880d3) (w 0x5c3a384690f26 0x201a024c7810d7e 0xce41ad869d0282 0x45c59a86e113c6)) (q (w 0x1243c0853900c2 0x416689e2810f 0x8fc06480c501ca 0x5ec27581fb11f6) (w 0x1c3424787cb01f6 0x5c3a380610f7a 0x1243c085390d7e 0xc1c31280870ebe))))) (q (q (q (q (w 0x21e009803b0ba2 0x162031c0630d39 0x18a02cc16901fa 0x1b84034835b03ce) (w 0x1e04043816500b2 0xa541e6870e80b3 0x25a4370406380c2 0x2c2403188c50842)) (q (w 0x21c3d18059157e 0x278c50582ca80b3 0xa5417983cd07b2 0x2d24370842100d2) (w 0x19c429c87bd04c2 0x1afc04387a3060e 0x254594408b80c2 0xd6c584869d03ce))) (q (q (w 0x1084034806306aa 0x22c3c080870f46 0x6c06c802e80c7 0x1a74315807506b6) (w 0x18c370803f14ae 0x2fc2ff808b00b2 0x1afc23487810092 0x18643eb402f8026)) (q (w 0x1f541ef80610f12 0x12637086bf005e 0x144c170810501b9 0x19940f681af0832) (w 0x1e243eb83070c4a 0x1e8c080837d0276 0x5c3a380610092 0x1afc01787d507be)))) (q (q (q (w 0x27c24a40498dc2 0x168c0d280bb05b6 0xabc15980270ac2 0xbdc19683a30322) (w 0xb640f681af040a 0x189433280e901d6 0xc1c1ef82530b4a 0x1843de870d07f6)) (q (w 0x1afc01787d50026 0x12410b80170e8e 0xbe4281828a804f 0x40c0f681af040a) (w 0x1694312866501d6 0x1ef401387a3060e 0x5c3a3825300c2 0x1afc01787d507be))) (q (q (w 0x36a013c049042e 0x1f5c46282810a26 0x94c030806501fe 0x1f541ef80170e8e) (w 0x12437086bf005e 0x77c31740498ebe 0x94c013875f0092 0x1d1c35f802f0faa)) (q (w 0x1e02013c6e1002e 0x1e4c01f869d0036 0x11a43708027019a 0x1f541ef80170e8e) (w 0x9c2013c6bf005e 0x1d7c14480f30356 0x208c000890f02fe 0x144420c82c90fae))))))) (q (q (q (q (q (q (w 0xa54406833105ea 0x1c342f084e30956 0x94c00980610f7a 0x9c01787d507be) (w 0x5c3a380c50192 0x86c16d40018d7e 0xfe15a865f0a3a 0xbe40ed85a701d5)) (q (w 0x94c255803f05ea 0xbc3ea800107be 0x18400b87470d7e 0x10bc21684290f7a) (w 0x1f541ef84e3004e 0x5c3a386bf005e 0xbc3ea83df052a 0x1f5201fc0610d7e))) (q (q (w 0x18435f802f0506 0x47c09088f28093 0x17242d4882301d2 0x5fa02ccaff0b9e) (w 0x1f5c02c875f0536 0x401f8049085e 0x1f5412983df004e 0x5c3a386bf005e)) (q (w 0xecc3a2400180c2 0xaf2013c7390e7a 0xd64017c1890c06 0x183c40c8237084e) (w 0xc04199829507ca 0x12644a8294807f 0x334307806b01ad 0x1b7a013c0270602)))) (q (q (q (w 0xa2404c40598816 0x18e23d87c480c3 0x1963ab81b70205 0x1322034c4f10f35) (w 0x1d92043c1a909a6 0x265a045c755074e 0x2052046c38507c6 0x11cc369408f87d2)) (q (w 0x11c35740918f02 0x208c04840478ec6 0x1ec2048c85510e6 0xa3423a40938002) (w 0x24444e8409983ee 0x112c12d86fa813f 0x5ec02340a1802e 0x1ddc0488786808f))) (q (q (w 0x171c11382648123 0xe7c15d82b90896 0x95400b836b03e2 0x4ec19d82b68147) (w 0x143c02f80ed0512 0x18409d405f83f6 0x8fc12580c3056e 0xf92030c1fb11f6)) (q (w 0x1943b240a9962e 0x12f404f40658eaa 0x11cc1e686df162a 0x1d743e887a10206) (w 0x1d942cd8102813f 0x9cc15c40b38eaa 0x11e403781dd027a 0x6b401d85c11172))))) (q (q (q (q (w 0xf41e68526816b 0xdf406c837b027e 0x2ee0bd8192816f 0x117a060c35b074d) (w 0xaf2062c37d0622 0xe8429e80371666 0xc0432b83e508ae 0x25ca01bc33111ee)) (q (w 0xd1434784c703e2 0x12bc01b835506b6 0xfec009850711a6 0x23dc1808635002e) (w 0x12a43ae87590662 0xedc05f862907e2 0x2a60548268806f 0xd541a4804d09e5))) (q (q (w 0x141c46984af0152 0xc5426384cf0026 0x24c00b80370eaa 0xc0431a803b0b82) (w 0x1d44134833111ee 0xde3b184a90eba 0xdc27384670025 0xde04987510eba)) (q (w 0x24c01b805f0025 0xde01d85970ba2 0xf34357801b0d1d 0x234414828f0dd6) (w 0x1363a880b710de 0x22c20f83490089 0x12bc047804d0eaa 0x119c28388d309ce)))) (q (q (q (w 0x1d443ae84a90eca 0x18d400b87590de2 0x17c18080130656 0x165c01b82690026) (w 0xde049803b0ba2 0x1163c2824707a5 0xd0a026c1010751 0xaa4009408b8062)) (q (w 0x139c3c2877f0d62 0x5c07d803b0ba2 0x712046c32b091e 0x2a6195808f8882) (w 0x118205bc17b0169 0x234558846d06de 0x139c4a080bf0c26 0x123c195801701f6))) (q (q (w 0x1d4458880b4811b 0x2c5c28640c9802e 0x2d405d84ee8197 0xbf414480cb0177) (w 0x941bf81c50026 0xa2405d40cb8656 0x71400982fd00ce 0x2ac414a841906fe)) (q (w 0xcac049808d0196 0x13600b804c80cf 0xaec11381610561 0x117c27b81f10dd6) (w 0x13627380c5009a 0x161c4e8806f0989 0x10c04a408d9222 0x34c58384f703e2)))))) (q (q (q (q (q (w 0x65c17780c9011a 0xe1c0d3836f0026 0x139c0268b150266 0x2fc12c86130c52) (w 0x24c4a080b9091e 0x10e01b826900ce 0xd0a026c0910ea1 0x2fc314808b0622)) (q (w 0x11b41ff889c8117 0xa2400980b509de 0xd0c55884f7052a 0x184c3148065008a) (w 0x9a40498017017e 0x9a4033808b09ce 0x1c5c0608ae0808b 0xc45a48097161e))) (q (q (w 0x41a018cb151222 0x13ca032c2b109ee 0xae40e881a70a92 0x2e4247806503ce) (w 0xd6c25e838d105a 0x115c02683cd06aa 0x240c58a8331052a 0x72c36f40318062)) (q (w 0x5ec04f408b92f6 0x2cc2cb8671016a 0xc1c30e86290026 0x11405f80310076) (w 0x24c13480670086 0x186401f4031806e 0x1cfc29d83e4806f 0x37c155898c807f)))) (q (q (q (w 0x1a3427b81f10dd6 0x220400b835506b6 0x1cfc4a083d1007e 0xfe00b832b0e72) (w 0x1ab434683df0035 0x73436682ab09ee 0x187401f873d062a 0x1cd4195874b017e)) (q (w 0xc404987390e7e 0x2c64055403f802e 0x2d404c814d03fe 0x174c009808705e2) (w 0x195c00b87410e8a 0x1d3419888f70602 0x24c39c8735007e 0xba01fc0170062))) (q (q (w 0xb7c1e98429085a 0x2a427388530d9a 0x1d143a083fb009e 0x2fc31483f10c26) (w 0x1cfc39c832b0e96 0x4bc0e2402f802e 0x73436682ab09ee 0x18a4017873d062a)) (q (w 0x1cd419580bf0c3a 0x5c04987390e7e 0xb7c29a8036805f 0x1d0402784e70e8a) (w 0xbc3a687390e7e 0xde00b8031007e 0x1a3416a8b6f0a75 0xe9c239835b0d9a))))) (q (q (q (q (w 0x19c401b873d0c32 0xec183861d0b2e 0x1ce439f8735017e 0xfc017874d0126) (w 0x4e2017c0170062 0x1b4a018c03d01a6 0x1a9434382010036 0x2d9421784a28037)) (q (w 0x2fc314803d0036 0x25a4225819c8037 0xf61eb82ea806f 0x174402f8b2500c1) (w 0x1f2a01fc03b0b2e 0x10e3d0819308ca 0x4c06680ed0111 0x152022c4e706ca))) (q (q (w 0x198c3d14055802e 0x17da030c7d70dc2 0x1aba033c13d13aa 0x21e3a8840b019a) (w 0x2263ea82a90d7d 0xec2e88087016e 0x10640f4408d8026 0x284267804305ba)) (q (w 0x1dfc3e5803f0722 0x4c046875d0f42 0x2fc198861d11ee 0x94403b83cd09ce) (w 0x1aba048c02f046a 0x8f452a8253013a 0x1bc0e9813f0186 0x7740b384bb108a)))) (q (q (q (w 0x15400982310622 0x5c01d85d10b82 0x119436484c480ab 0x12ea04ac7550ebe) (w 0x4c0ee803f01ee 0x12c02682310622 0x170419881d5004a 0x25e02a80170076)) (q (w 0x5ec02380b50111 0x4c023c03b0ba2 0x1a6a044c09709ce 0x1b7c051804b008a) (w 0x1f443d084730d7a 0x1d743dc877f0f96 0x165c33880550112 0x2fc01d83070c3a))) (q (q (w 0x1d72022c091005e 0xdc428d404b812a 0x13840fa85e304da 0x1e8c030848b0526) (w 0xfc2e587d70dc2 0x1340258043016e 0x139c2cb86710c6a 0xc04198861d0026)) (q (w 0x2fc120803b060e 0x93c11d84191526 0xfe195853904aa 0xa2021c02f008a) (w 0x2040ec4029801e 0x23c36f40458106 0x192025c6bd028a 0x43c080815f02c2)))))))) (q (q (q (q (q (q (w 0x1fc09f813b00f6 0x1360f8893f0dd6 0x1af2022c045064d 0x2472030c6df028a) (w 0x5c05a80b70096 0x12e01780130126 0x12c0db80870eb9 0x12e0178029001e)) (q (w 0x1744233805f0eb9 0x29a02fc03b0b2e 0xaec02f89410172 0xa402580c903e2) (w 0x24c009848f005e 0xa402382fa8097 0x1fdc05b868e80cb 0x9a203dc0bf0bfe))) (q (q (w 0x4c017804b00ca 0xaac02380608097 0xbc014826909ee 0x1d431340478026) (w 0x1ec3d0869b062a 0x17fc064804704d2 0xbc014804b017e 0x252023c0930026)) (q (w 0x2dc3aa8765083e 0x16d2030c33110e6 0x11740ba8adf09a6 0x1e8405a81ad0722) (w 0x1843ae87cf0fa2 0x32413484f70512 0x4c025833111ee 0x11c01780290126)))) (q (q (q (w 0x1d94022868e80cb 0x5ec05b87630eaa 0x116014803b0b82 0xc9c0418081164d) (w 0x1f3c3e887a10d36 0x19413480450eba 0x12c01d85c1008e 0x4c0178029002e)) (q (w 0x8240b940458126 0x1341b780c305de 0x17c4a0846104d2 0x183c24780170192) (w 0x4c022832b0602 0x11e01780290126 0x1d743e8808b0f41 0x1d5c03087508097))) (q (q (w 0x165c023804b016e 0x4c022832b0076 0x11601780290126 0x9a409580b705f5) (w 0x24c009802f008a 0x11e0cf86b0808b 0xba025c00f0ff5 0xbe00b8045003a)) (q (w 0x64c03780cd0179 0x1d7401b86bd00ce 0xf34031808d0026 0xc1c3328077046a) (w 0x10c014800f005e 0xf5c2da84e2806f 0x2b7c0ba86bd09a6 0x1f440d680b50722))))) (q (q (q (q (w 0x1f3c3e5877f0f42 0x15404480130eba 0xa4017833111ee 0xba01bc0370086) (w 0x1ce201bc037007e 0x1d3403b873d0416 0x17423e841900e2 0x5c3a3802d0d9a)) (q (w 0x13bc0dd818c807f 0x3d4052825f0156 0xf3424880b502ee 0x8d400980150e7a) (w 0x1d0439a825100ee 0x1d1c017802d0d9a 0xec2cb80bf0c26 0x10e01b80170e72))) (q (q (w 0x3b4027831106c9 0x4c23983f50e7a 0x165c01f80430e9a 0x2fc01d86710c3a) (w 0x1cd43a58747060e 0x1d14017802d0d9a 0x1cf201dc017006e 0x1ce43a6809d0b3a)) (q (w 0xec3a3832b0476 0xdc01686cd0e6a 0x130a016c02f002e 0x1c5435e402f90fa) (w 0xb201bc6b10d6a 0x454016403b84ce 0x10e088802c807f 0xb2022c27b0059)))) (q (q (q (w 0x3fc016404d84ee 0x176086802c80ab 0xb202fc27f0059 0xa6c0164061850a) (w 0x19614b802c80c7 0xb2033c20d0059 0x9e4016406f8366 0x1de433802c80e3)) (q (w 0xb203dc85f0059 0x276c016407f940e 0x20e187802c8103 0xb2043c29f0059) (w 0x2a8401640899456 0xee01d8a488117 0xb2046c9490059 0x2b34016408f9382))) (q (q (w 0x25608c802c8123 0xb204bc1090059 0x22b40164099966a 0x27e174802c813b) (w 0xb2050c29d0059 0x15c01640a38ed2 0x29618f802c80af 0xb2053c9570059)) (q (w 0xb8c01640a98336 0x2ce085802c8157 0xb2042c0850059 0x22ec01640b59036) (w 0xf742808034805b 0x104201ac18705ca 0x61c01a85370706 0xcba01ac3dd08aa)))))) (q (q (q (w 0x221a05bc499092e 0x3b404b8077015e 0x9a03bc05d0086 0xde01b802787aa) (w 0xce17380330391 0x28204bc24b03bd 0x1140e4803309ca 0x292019c0850162)) (q (w 0xd1c09d404582ae 0x68c0b34085827a 0x29453481c88143 0x119c3d840b1813a) (w 0x55c0ac80608173 0x294470804480c3 0x100a05dc941008b 0xecc1bb841f0582))) (w 0x1ad436280d106b2 0x1a9c35686b10d7a 0x184c013803700da 0xde05f86290c3a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,868449),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1761313),(9,46),(10,14362787926),(11,183),(12,119309226369078),(13,76171477229674286046519328),(14,12214255649),(15,1013431426623348850),(16,67706560945637868213493782),(18,121510666362994),(19,8043600134497974804505),(20,704545),(21,118761685926023),(22,14698299562),(23,8080367511959618904096),(24,623989487541639182043847516192),(25,139100435996787),(26,76171477238716124682961010),(27,5111707016987717366650438877970450),(28,8043748798918967836787),(29,123155705282656),(30,544998782669348889),(31,1794203),(32,123155772473377),(33,1269899),(34,819739804375761011),(35,76171477202666978779267096),(36,76170591758937147069628448),(37,100065894088737),(38,12685041819),(39,986406528108871734),(40,123709689618546),(42,1286299),(43,1482866),(44,5755780515598646345750),(45,986406527370879090),(46,1269907),(47,12617924778),(48,846761402140016774),(49,2072765),(50,1548461),(51,12013690994),(52,1008926169741623322),(53,517963990832963606),(55,11611234443),(56,12684976283),(57,311),(59,85221144764523),(61,12349489325),(62,968390482211733654),(63,173),(64,16980476124),(65,136904365744242),(66,10335944842),(67,139100167553162),(68,14698381482),(69,16980050096),(70,11611226266),(71,16980000938),(72,1417361),(73,1835114),(74,986405975736017011),(75,101716838506518),(76,157),(78,11946639498),(79,84671657459826),(80,819749150089674799),(81,12617924780),(82,819748601005752435),(83,14698381490),(84,124259243548786),(85,12148097138),(87,4612167953620597448730),(88,819739804375793779),(89,253),(90,2039989),(91,68726255525980),(92,554631898017625956326033514543),(93,986388384288129139),(95,428),(99,16979959863),(103,136128068501605072126751663333406916403206),(111,819735406262214710),(145,623996741243946144036853047321),(146,623996741465770995361912651863),(148,11544125594),(153,124258908258418),(168,203417369329699),(169,13651572516919297294386),(171,94018043199622),(172,98416089710726),(175,92918531571846),(176,95117554827398),(177,99515601338502),(193,517964540790104090),(194,6715263424403234742288),(199,14228750536),(204,118211594109078),(254,139104933027954),(266,1135026961186938955),(270,134704335839346),(277,8043744285425212391538),(294,16711647403),(311,100954603745421208274419759),(314,986406529451376754),(321,544988887400054809),(330,53332488683552),(340,93696215596118192817561625),(365,30790016974870),(374,1139534964968824946),(382,16644538548),(384,420),(386,463918595677175822),(390,1135043457620263026),(400,8080637759277235257459),(408,416),(409,424),(421,481935743771099215),(424,1504246261309030414),(434,14362558608),(442,986406526230020210),(445,14429593735),(448,282280555275775397087943393298),(453,1121520566459342962),(461,1666451723256750181),(470,50583642456090),(476,1558296054712647706),(507,819754099772031030),(516,12765664862997775466522),(517,463919145969901590),(554,1099002568590942322),(555,53332488618016),(563,34760565381070958293868591),(571,8338910223695174844530),(583,227),(600,29319845682389375690997777),(610,32342566095827116572925966),(618,12766281925968196763674),(622,119861196939379),(659,118761685377159),(675,1117010367546597430),(712,3449143),(777,3514711),(782,3514715),(789,80273610948714),(793,981838051121176593),(811,3449203),(828,563003285909995552),(891,14429667475),(900,136354543091917),(903,16711876777),(907,1135006073687965820),(957,12618090910408166268998),(1030,563003285641101341),(1036,3481935),(1043,1134987379708313724),(1057,1117016417009008840),(1081,3416411),(1098,1135030266030686301),(1108,5387070839942736633895),(1123,76473561110659443088392348),(1128,10335928343),(1157,117659959222411),(1166,1008906378531954727),(1184,1794195),(1217,13624361099),(1259,1228815),(1354,1135030815786868892),(1368,136354475982937),(1384,702640713217220636),(1409,136904298914000),(1415,98967590600782),(1416,100060793004071),(1418,2039977),(1463,16711491729),(1466,85768417165345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546960 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1ab435e84670d7d 0x1cfc066802080db 0x195c0a9806d004e 0x1eba036c0150602) (w 0xdc3bc873f0172 0xe6c03681f3010e 0x5405d83010cae 0x114004809b0dee)) (q (w 0x2ac409240378026 0xc0584045802a 0x272001c037000a 0x1606e8009015a) (w 0x264a080950641 0x8f201bc0530149 0x30c06f80791152 0xaec09d813d0496))) (q (q (w 0xa029c01703e2 0x1dc0004003802e 0x58c0b0808f0e2e 0xec0ac815702be) (w 0x6001805d0086 0x18ca019c0170065 0xb5c1b78185075a 0x115c1e68039078e)) (q (w 0x225426a80690cf2 0x2fc30e837b0066 0x3b400b801301b2 0xc01f805d00aa) (w 0x9c35a40018002 0x5444a81830f36 0xfc02a80010166 0x600b800301da)))) (q (q (q (w 0x2d45b780910019 0x12c4858045010a 0x4ec00780b3002e 0x3601b80b08007) (w 0x4f400780090005 0x51435a40038002 0x2601481830dae 0xa400481830f35)) (q (w 0xfc02a889501da 0x600080030166 0x1cf435a803d0f4d 0x5c06a800c8007) (w 0x5c002813b027a 0x1609d813d0046 0x10c3158077104d 0x1fc003400980ba))) (q (q (w 0x2dbc003400d962a 0x22003c0b50122 0x2cc00280b5001a 0x1dec06786b0801b) (w 0xf3400c812300d6 0x60c0a8841908fa 0xe6c00183770812 0xc04309861d0cae)) (q (w 0xe6400b8015017e 0x2a540768709031e 0x4400680550002 0x1401f80b30012) (w 0xfc059800909ba 0x1c41264001800a 0x9d44c183748007 0x16c1ba4005807e))))) (q (q (q (q (w 0x1f2006c03f0112 0x7cc10e82db0186 0x15e42bb80a309b2 0x4600080c705da) (w 0xb405381c70251 0x1cc1544019807e 0x64033804a804f 0x1ec0514019807e)) (q (w 0x8fc11e81f30496 0x2d45b7822a805b 0x9c3da40338122 0x52013c6b70f5e) (w 0x12401f8017005e 0x854137402f804e 0x115446340378f0e 0xe61c5806303fa))) (q (q (w 0x14a002c0010009 0x3c41c0403b86f6 0x1a141a580af07b2 0xbcc1ad83570d2a) (w 0x18429388d0807b 0x194046806f005a 0x2dc01e8b11161e 0x1c3c01d803715a2)) (q (w 0xa542c88819079a 0x5c180833308ae 0x2a41db80830126 0x123c01c8005112a) (w 0xb600980010132 0x2dc01e83b90eed 0xac26a8ad106de 0x2443983cd06f6)))) (q (q (q (w 0xedc1988457052a 0x24c016802b81da 0x123c01c8005112a 0x82016c0010132) (w 0x66409980c303e6 0x1a41a580ed06de 0x5c01687790f36 0x1444a80130126)) (q (w 0x404c848f0072 0x1de403a84c4800b 0x8601886970f5e 0x2dbc004800b013d) (w 0x4c01080070122 0x123c04180930132 0x1400a80b30002 0x18c01a4005802e))) (q (q (w 0x1e00b8001001a 0x44272824b0115 0x8e2004c0630102 0x1adc48e87b504a6) (w 0x6c015803a8017 0xc3444a81f30016 0x15c00380250012 0xc042c88099002e)) (q (w 0x123c05480130126 0xba004c001000a 0x2405980151562 0x26400b8013000a) (w 0x242c011809e800b 0x5c000813b027a 0xadc04b805e8013 0x1a9405786b48017)))))) (q (q (q (q (w 0x11f2006c6b10d8a 0x41f38b03003e 0x33400686be8023 0xc23b804d0016) (w 0x24076803f00ba 0x123c00880b3002a 0xe0008099002e 0x123c000800700a1)) (q (w 0x77405040078006 0x4c17e82b90156 0x11da005c0170002 0x123c1b5800b009a) (w 0xfc54a884300ba 0x2cc00080990012 0x14001c003000e 0x2445b783f6800b))) (q (q (w 0xc542584007802e 0x20c003868d0e72 0x13c39e84210026 0x404c86cd0e7e) (w 0xa0c3a5400b802e 0x1084049848f0016 0x1b34356804f0e7a 0x5c39f80010132)) (q (w 0xf54406400b800a 0x2c05980150e9a 0x1436686ad0e7e 0x142005c0170132) (w 0x2c0008005009e 0xc543a3400d802e 0x1d401f83050e7a 0x2d4003868d06ca)))) (q (q (q (w 0x3400a87450026 0x1e00280170e72 0x206406189d706a1 0x210c199840b06aa) (w 0x5416f80b3152a 0x22008c0170a8e 0x1ce40038011007e 0x143a2800b0132)) (q (w 0x62002c017001a 0x1e00280170002 0x11c066814500b1 0xcc558802716ea) (w 0xa400780b30026 0x1040038017003a 0xc00280010132 0xb8005003a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h56 h59 h61 h76 h79 h80 h95 h96 h97 h111 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2546960 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1259,Z2289,Z3688⟩,⟨Z362,(R (R Z1496 u95 95) u125 125),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3885⟩,⟨(R u79 Z648 79),(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61),Z3998⟩,⟨Z938,Z2088,(R u63 Z3267 63),(R (R Z4109 u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1316 82),Z2333,Z3745⟩,⟨(R u1 Z424 1),Z1536,(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨Z690,(R (R (R Z1901 u97 97) u103 103) u117 117),Z2992,(R Z4023 u87 87)⟩,⟨(R u82 Z1012 82),(R u34 Z2128 34),Z3395,(R Z4127 u115 115)⟩⟩,⟨⟨(R u1 Z206 1),Z1370,Z2365,Z3799⟩,⟨(R (R Z509 u66 66) u76 76),(R u34 (R u1 Z1666 1) 34),Z2706,(R Z3937 u76 76)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1949 98),(R Z3093 u59 59),Z4042⟩,⟨(R u18 Z1093 18),Z2200,Z3543,Z4147⟩⟩,⟨⟨(R Z273 u2 2),(R u96 Z1433 96),(R u63 Z2390 63),Z3849⟩,⟨Z571,Z1764,(R u120 (R u119 Z2886 119) 120),(R Z3956 u117 117)⟩,⟨(R u82 Z902 82),Z2052,Z3196,Z4062⟩,⟨Z1188,Z2250,Z3613,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1274,(R Z2302 u61 61),Z3706⟩,⟨Z383,Z1500,Z2511,Z3899⟩,⟨Z653,(R u98 Z1838 98),(R (R Z2961 u123 123) u125 125),Z4004⟩,⟨(R u18 Z973 18),Z2096,Z3325,Z4114⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1328 82),Z2342,Z3762⟩,⟨(R u65 Z441 65),(R u96 Z1541 96),(R (R Z2616 u55 55) u59 59),(R Z3921 u76 76)⟩,⟨Z707,(R u34 Z1910 34),Z2998,(R Z4027 u87 87)⟩,⟨Z1032,(R u98 Z2151 98),Z3437,Z4132⟩⟩,⟨⟨Z218,(R (R Z1393 u95 95) u123 123),Z2370,Z3813⟩,⟨Z520,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3942⟩,⟨Z795,Z1965,Z3112,Z4047⟩,⟨(R u82 Z1113 82),(R (R Z2221 u111 111) u123 123),Z3574,Z4152⟩⟩,⟨⟨Z293,Z1452,Z2435,Z3861⟩,⟨Z588,(R (R (R Z1795 u97 97) u103 103) u115 115),(R u120 (R u119 Z2892 119) 120),(R Z3981 u87 87)⟩,⟨(R u82 Z909 82),(R u120 Z2056 120),(R Z3201 u61 61),Z4081⟩,⟨(R u120 Z1224 120),Z2257,Z3635,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨Z88,Z1283,(R Z2324 u111 111),Z3721⟩,⟨(R Z401 u80 80),Z1509,Z2541,(R Z3906 u103 103)⟩,⟨(R u79 Z658 79),Z1852,Z2965,Z4011⟩,⟨(R u18 Z986 18),Z2109,Z3333,(R Z4118 u115 115)⟩⟩,⟨⟨Z146,Z1337,Z2349,Z3773⟩,⟨(R u65 Z449 65),Z1551,Z2655,(R (R Z3928 u76 76) u103 103)⟩,⟨(R Z720 u80 80),(R u34 Z1922 34),Z3013,(R Z4032 u87 87)⟩,⟨Z1043,(R u98 Z2158 98),Z3491,(R Z4136 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),Z1402,Z2376,Z3830⟩,⟨Z532,(R u98 Z1740 98),Z2761,Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1983 u55 55),(R (R Z3119 u123 123) u128 128),(R Z4053 u103 103)⟩,⟨(R u82 Z1120 82),Z2226,Z3579,(R Z4157 u115 115)⟩⟩,⟨⟨Z303,(R (R Z1471 u31 31) u61 61),Z2457,Z3873⟩,⟨Z625,(R u34 Z1802 34),(R u120 Z2904 120),Z3985⟩,⟨(R u82 (R Z916 u66 66) 82),Z2065,Z3223,(R Z4091 u115 115)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z2271 u76 76),Z3654,(R u120 (R u96 Z1228 96) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1293 18),Z2329,Z3735⟩,⟨(R Z405 u80 80),(R u96 Z1529 96),(R u34 (R u18 Z2561 18) 34),Z3911⟩,⟨Z664,Z1868,Z2978,(R Z4017 u87 87)⟩,⟨(R u82 Z1007 82),Z2117,Z3341,Z4123⟩⟩,⟨⟨Z186,(R (R Z1363 u31 31) u59 59),Z2358,Z3791⟩,⟨Z472,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u120 Z2690 120),(R Z3932 u76 76)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1942 98),Z3071,(R Z4038 u103 103)⟩,⟨(R u18 Z1081 18),(R Z2191 u59 59),Z3538,(R Z4141 u115 115)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1415 u32 32),Z2380,Z3840⟩,⟨(R u79 Z556 79),Z1751,(R u120 Z2793 120),Z3952⟩,⟨(R u82 (R u65 Z864 65) 82),Z2016,Z3177,Z4057⟩,⟨(R (R Z1154 u31 31) u55 55),Z2236,Z3593,Z4165⟩⟩,⟨⟨(R u79 Z328 79),Z1481,Z2472,Z3881⟩,⟨Z638,(R u34 Z1815 34),Z2922,(R Z3994 u103 103)⟩,⟨Z934,Z2077,(R (R Z3227 u125 125) u128 128),(R Z4105 u103 103)⟩,⟨Z1247,(R Z2275 u76 76),Z3682,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1262,(R Z2297 u61 61),Z3697⟩,⟨Z373,(R (R Z1497 u95 95) u125 125),(R (R Z2487 u80 80) u128 128),Z3886⟩,⟨Z650,(R u98 Z1829 98),Z2948,Z3999⟩,⟨(R (R Z966 u87 87) u115 115),Z2089,(R u63 Z3270 63),(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1319 82),Z2336,Z3756⟩,⟨(R u1 Z426 1),(R u96 Z1538 96),Z2597,Z3917⟩,⟨Z692,(R (R (R Z1904 u97 97) u103 103) u117 117),Z2994,(R Z4024 u87 87)⟩,⟨Z1023,(R u34 Z2134 34),Z3417,(R Z4128 u117 117)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1389 u95 95) u123 123),Z2367,Z3800⟩,⟨Z512,(R u34 (R u1 Z1668 1) 34),Z2710,(R Z3938 u76 76)⟩,⟨Z788,Z1955,(R Z3094 u59 59),Z4043⟩,⟨(R u18 Z1094 18),(R (R Z2217 u111 111) u123 123),Z3547,Z4148⟩⟩,⟨⟨Z276,(R u96 Z1438 96),(R u63 Z2394 63),Z3854⟩,⟨Z572,Z1765,(R u120 (R u119 Z2888 119) 120),Z3958⟩,⟨(R u82 Z903 82),(R u120 Z2053 120),(R Z3198 u61 61),Z4063⟩,⟨(R (R Z1208 u32 32) u56 56),Z2252,Z3620,(R (R Z1208 u32 32) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1277,Z2309,Z3716⟩,⟨Z389,Z1506,Z2512,(R Z3900 u87 87)⟩,⟨Z654,(R u98 Z1839 98),(R Z2962 u123 123),(R Z4006 u115 115)⟩,⟨(R u18 Z974 18),Z2102,Z3327,Z4115⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1329 82),Z2343,Z3763⟩,⟨(R u65 Z443 65),(R u96 Z1542 96),(R (R Z2619 u55 55) u59 59),(R (R Z3922 u76 76) u87 87)⟩,⟨Z717,(R u34 Z1911 34),Z3003,(R (R Z4028 u87 87) u115 115)⟩,⟨Z1037,(R u98 Z2152 98),Z3451,Z4133⟩⟩,⟨⟨(R u65 Z221 65),Z1394,Z2371,Z3816⟩,⟨Z521,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),(R Z3943 u87 87)⟩,⟨Z830,Z1971,Z3113,Z4048⟩,⟨(R u82 Z1114 82),(R (R Z2222 u111 111) u123 123),Z3575,(R (R Z4153 u115 115) u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1464,Z2446,Z3863⟩,⟨Z590,Z1799,(R u120 (R u119 Z2895 119) 120),(R Z3982 u87 87)⟩,⟨(R u82 Z910 82),(R u120 Z2057 120),Z3220,Z4083⟩,⟨(R u96 Z1225 96),Z2261,Z3637,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1285,(R (R Z2325 u111 111) u125 125),Z3722⟩,⟨Z402,Z1510,(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨(R u79 Z659 79),Z1854,Z2966,Z4012⟩,⟨(R u82 Z997 82),(R Z2112 u97 97),Z3335,(R Z4119 u117 117)⟩⟩,⟨⟨Z158,Z1341,Z2354,Z3774⟩,⟨(R u65 Z450 65),(R u96 Z1643 96),Z2656,(R Z3929 u76 76)⟩,⟨(R Z721 u80 80),(R u98 Z1932 98),Z3015,(R Z4033 u87 87)⟩,⟨Z1057,(R u98 Z2160 98),Z3495,Z4138⟩⟩,⟨⟨(R u65 Z232 65),Z1404,Z2377,Z3833⟩,⟨(R u79 Z550 79),(R u98 Z1742 98),Z2762,(R Z3949 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1984 u55 55),(R (R Z3120 u123 123) u128 128),Z4054⟩,⟨Z1141,Z2229,Z3582,(R Z4159 u117 117)⟩⟩,⟨⟨Z306,(R (R Z1473 u31 31) u61 61),Z2458,Z3874⟩,⟨Z626,(R u34 Z1810 34),(R (R u120 Z2911 120) u128 128),Z3986⟩,⟨Z917,Z2067,(R (R Z3224 u125 125) u128 128),Z4097⟩,⟨Z1235,(R Z2272 u76 76),Z3661,Z1235⟩⟩⟩,⟨⟨⟨Z113,(R u18 Z1297 18),Z2330,Z3738⟩,⟨Z406,(R u96 Z1530 96),(R u98 (R u82 Z2577 82) 98),(R Z3912 u115 115)⟩,⟨Z669,Z1872,Z2989,(R Z4018 u87 87)⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),Z3349,Z4124⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1364 u31 31) u59 59),Z2359,Z3792⟩,⟨(R Z484 u2 2),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u120 Z2691 120),(R Z3933 u76 76)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1943 98),Z3082,Z4039⟩,⟨(R u18 Z1083 18),(R Z2193 u59 59),Z3539,(R Z4142 u115 115)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1421 96),Z2381,Z3841⟩,⟨(R u79 Z557 79),Z1752,(R u120 Z2794 120),Z3953⟩,⟨(R u82 (R u65 Z866 65) 82),Z2020,Z3188,Z4058⟩,⟨(R (R Z1155 u31 31) u55 55),Z2240,Z3594,Z4166⟩⟩,⟨⟨(R u79 Z331 79),Z1490,(R (R Z2482 u111 111) u128 128),Z3882⟩,⟨(R u79 Z645 79),Z1824,(R (R Z2933 u59 59) u61 61),Z3995⟩,⟨Z935,Z2080,(R u63 Z3235 63),(R Z4106 u103 103)⟩,⟨Z1248,Z2276,Z3683,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1265,(R Z2299 u61 61),Z3703⟩,⟨Z377,(R Z1498 u125 125),Z2488,(R Z3895 u76 76)⟩,⟨Z651,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125),Z4000⟩,⟨Z970,Z2091,Z3317,(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1323 82),Z2339,Z3758⟩,⟨(R u65 Z434 65),(R u96 Z1539 96),Z2610,(R Z3918 u76 76)⟩,⟨Z694,Z1905,Z2995,(R Z4025 u87 87)⟩,⟨Z1025,(R u98 Z2145 98),Z3432,Z4130⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1390 u95 95) u123 123),Z2368,Z3803⟩,⟨Z515,(R u34 (R u1 Z1669 1) 34),Z2719,(R Z3939 u76 76)⟩,⟨Z790,Z1959,(R Z3096 u59 59),(R Z4044 u115 115)⟩,⟨(R u82 Z1103 82),(R Z2218 u111 111),Z3553,Z4149⟩⟩,⟨⟨Z281,(R Z1444 u76 76),(R u63 Z2396 63),Z3858⟩,⟨Z575,Z1766,(R u120 (R u119 Z2889 119) 120),Z3959⟩,⟨(R u82 Z906 82),(R u120 Z2054 120),(R Z3199 u61 61),Z4064⟩,⟨(R u96 Z1222 96),Z2254,Z3632,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1280,Z2311,Z3718⟩,⟨Z395,Z1507,Z2513,Z3901⟩,⟨(R u79 Z656 79),(R u98 Z1840 98),(R Z2963 u125 125),(R Z4007 u117 117)⟩,⟨(R u18 Z983 18),Z2103,Z3328,Z4116⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1331 82),Z2344,Z3765⟩,⟨(R u65 Z446 65),Z1545,(R (R Z2620 u55 55) u59 59),(R Z3923 u76 76)⟩,⟨(R Z718 u80 80),(R u34 Z1916 34),Z3004,(R (R Z4029 u87 87) u117 117)⟩,⟨Z1038,(R u98 Z2154 98),Z3488,Z4134⟩⟩,⟨⟨(R u65 Z225 65),Z1397,Z2374,Z3817⟩,⟨Z522,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1979 u55 55),Z3117,Z4049⟩,⟨(R u82 Z1115 82),Z2223,Z3577,(R Z4155 u115 115)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1469 u31 31) u61 61),Z2453,Z3866⟩,⟨Z618,(R u34 Z1800 34),(R u120 Z2897 120),Z3983⟩,⟨(R u82 Z912 82),(R Z2059 u103 103),Z3221,Z4085⟩,⟨(R u120 (R u96 Z1226 96) 120),Z2266,Z3639,(R u120 (R u96 Z1226 96) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1286,(R (R Z2326 u111 111) u125 125),Z3724⟩,⟨(R Z403 u80 80),(R u96 Z1527 96),(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨(R u79 Z660 79),Z1866,Z2969,Z4014⟩,⟨(R u82 Z998 82),(R Z2114 u97 97),Z3337,Z4121⟩⟩,⟨⟨Z159,Z1344,Z2356,Z3787⟩,⟨(R u65 Z452 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2670 u56 56),(R Z3930 u76 76)⟩,⟨(R Z723 u80 80),(R u98 Z1936 98),Z3016,Z4034⟩,⟨(R (R Z1072 u87 87) u117 117),(R u98 Z2161 98),Z3496,Z4139⟩⟩,⟨⟨(R u65 Z233 65),Z1410,Z2378,Z3835⟩,⟨(R u79 Z551 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2776 u56 56),Z3950⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,(R (R Z3122 u123 123) u128 128),Z4055⟩,⟨(R (R Z1151 u31 31) u55 55),Z2230,Z3589,(R Z4160 u117 117)⟩⟩,⟨⟨Z310,Z1478,Z2459,Z3875⟩,⟨Z628,(R u34 Z1811 34),Z2912,Z3991⟩,⟨Z922,Z2070,(R (R Z3225 u125 125) u128 128),(R Z4103 u103 103)⟩,⟨Z1236,(R Z2273 u76 76),Z3665,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1299 18),Z2331,Z3739⟩,⟨(R u1 Z421 1),Z1533,(R u98 (R u82 Z2583 82) 98),(R Z3913 u117 117)⟩,⟨Z671,Z1874,Z2990,(R Z4020 u87 87)⟩,⟨(R u82 Z1010 82),(R u34 Z2122 34),Z3368,Z4125⟩⟩,⟨⟨Z194,(R (R Z1366 u31 31) u59 59),Z2361,Z3794⟩,⟨Z491,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u120 Z2692 120),(R (R Z3934 u76 76) u115 115)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1944 98),Z3085,Z4040⟩,⟨(R u18 Z1087 18),(R Z2195 u59 59),Z3540,(R Z4143 u117 117)⟩⟩,⟨⟨Z249,(R u96 Z1425 96),(R u63 Z2385 63),Z3847⟩,⟨(R Z562 u76 76),Z1754,Z2799,Z3954⟩,⟨(R u18 (R Z900 u2 2) 18),Z2029,Z3191,(R Z4059 u115 115)⟩,⟨Z1182,Z2241,Z3595,Z4167⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R Z1494 u95 95),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3883⟩,⟨(R u79 Z646 79),(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z3996⟩,⟨Z936,Z2083,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4107 u103 103)⟩,⟨Z1251,Z2281,Z3684,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1268,(R Z2300 u61 61),Z3704⟩,⟨Z382,(R (R Z1499 u95 95) u125 125),Z2499,Z3896⟩,⟨Z652,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),Z4003⟩,⟨(R u18 Z972 18),Z2093,Z3318,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1325 82),Z2341,Z3760⟩,⟨(R u65 Z440 65),(R u96 Z1540 96),(R (R Z2615 u55 55) u59 59),(R Z3920 u76 76)⟩,⟨Z705,(R u34 Z1906 34),Z2997,(R Z4026 u87 87)⟩,⟨Z1027,(R u98 Z2148 98),Z3434,Z4131⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1392 u95 95) u123 123),Z2369,Z3806⟩,⟨Z516,(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3941⟩,⟨Z792,Z1962,Z3111,(R Z4045 u117 117)⟩,⟨(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),Z3572,Z4150⟩⟩,⟨⟨Z289,Z1447,(R u63 Z2399 63),Z3860⟩,⟨Z584,Z1781,(R u120 (R u119 Z2891 119) 120),Z3960⟩,⟨(R u82 Z907 82),Z2055,(R Z3200 u61 61),(R Z4079 u103 103)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z2255,Z3633,(R u120 (R u96 Z1223 96) 120)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1282,(R (R Z2323 u111 111) u125 125),Z3719⟩,⟨(R Z400 u80 80),Z1508,(R (R (R Z2537 u97 97) u115 115) u117 117),Z3902⟩,⟨(R u79 Z657 79),(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),(R Z4008 u117 117)⟩,⟨(R u18 Z985 18),Z2106,Z3331,Z4117⟩⟩,⟨⟨Z139,(R u82 Z1332 82),Z2345,Z3771⟩,⟨(R u65 Z447 65),Z1546,Z2647,(R Z3924 u76 76)⟩,⟨(R Z719 u80 80),(R u34 Z1917 34),Z3010,(R Z4031 u87 87)⟩,⟨Z1039,(R u98 Z2157 98),Z3489,(R Z4135 u115 115)⟩⟩,⟨⟨(R u65 Z227 65),Z1398,Z2375,Z3823⟩,⟨Z528,(R u98 Z1739 98),Z2753,Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1982 u55 55),(R (R Z3118 u123 123) u128 128),Z4051⟩,⟨(R u82 Z1119 82),Z2224,Z3578,(R Z4156 u115 115)⟩⟩,⟨⟨Z300,(R (R Z1470 u31 31) u61 61),Z2456,Z3868⟩,⟨Z624,(R u34 Z1801 34),(R u120 Z2901 120),Z3984⟩,⟨(R u82 Z914 82),Z2064,Z3222,Z4088⟩,⟨(R u120 Z1227 120),Z2270,Z3641,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1288,(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨(R Z404 u80 80),(R u96 Z1528 96),(R u34 (R u18 Z2560 18) 34),Z3909⟩,⟨Z663,Z1867,Z2977,Z4016⟩,⟨(R u82 Z1000 82),(R Z2115 u97 97),Z3339,Z4122⟩⟩,⟨⟨Z174,Z1349,Z2357,Z3789⟩,⟨Z460,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z2673 u56 56),(R Z3931 u76 76)⟩,⟨(R u79 Z761 79),(R u98 Z1937 98),Z3017,Z4036⟩,⟨Z1076,Z2170,Z3503,Z4140⟩⟩,⟨⟨(R u65 Z237 65),Z1414,Z2379,Z3837⟩,⟨(R u79 Z555 79),Z1746,(R Z2779 u56 56),Z3951⟩,⟨(R u82 (R u65 Z862 65) 82),Z2013,(R Z3123 u128 128),Z4056⟩,⟨(R (R Z1153 u31 31) u55 55),Z2233,Z3591,(R Z4161 u117 117)⟩⟩,⟨⟨Z316,Z1479,Z2460,Z3880⟩,⟨Z637,(R u34 Z1812 34),Z2920,(R Z3993 u103 103)⟩,⟨Z924,Z2076,(R (R Z3226 u125 125) u128 128),(R Z4104 u103 103)⟩,⟨Z1242,(R Z2274 u76 76),Z3680,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1303 18),Z2332,Z3741⟩,⟨(R u1 Z423 1),Z1535,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨Z678,Z1877,Z2991,(R (R Z4022 u87 87) u103 103)⟩,⟨(R u82 Z1011 82),(R u34 Z2125 34),Z3380,Z4126⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1367 u31 31) u59 59),Z2363,Z3795⟩,⟨(R (R Z507 u66 66) u76 76),(R u34 (R u1 Z1663 1) 34),(R Z2697 u115 115),(R (R Z3935 u76 76) u117 117)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1948 98),(R Z3092 u59 59),Z4041⟩,⟨(R u18 Z1089 18),(R Z2196 u59 59),Z3542,(R Z4144 u117 117)⟩⟩,⟨⟨Z261,(R u96 Z1427 96),(R u63 Z2388 63),Z3848⟩,⟨Z568,Z1763,(R Z2804 u117 117),(R Z3955 u115 115)⟩,⟨(R u82 Z901 82),(R u120 Z2051 120),Z3194,(R Z4060 u117 117)⟩,⟨Z1185,Z2242,Z3596,Z1185⟩⟩,⟨⟨Z353,(R (R Z1495 u95 95) u125 125),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3884⟩,⟨(R u79 Z647 79),(R u98 Z1827 98),(R (R Z2935 u59 59) u61 61),Z3997⟩,⟨Z937,Z2086,(R u63 Z3265 63),(R (R Z4108 u103 103) u115 115)⟩,⟨Z1254,Z2283,Z3686,Z1254⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
