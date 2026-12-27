import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2561523 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 548894) (lf 90119) (lf 90119)) (lf 12416589993) (lf 129207314768011) (lf 64329148424243)) (node (node (lf 113259362508938) (lf 15704342595) (lf 113259362508938) (lf 113259362508938)) (lf 3288719405) (lf 102157552558725185994768402) (lf 3326223)) (node (lf 31338296188951) (lf 828762948696850582) (lf 119311374647448) (lf 3342663)) (node (lf 2214846481) (lf 811075) (lf 1089999767986790562) (lf 3506553))) (node (node (node (lf 92919001391241) (lf 13825064995) (lf 92919001391241) (lf 92919001391241)) (lf 90068884532266470469812234) (lf 15906480331) (lf 7852679221)) (node (node (lf 1812111379) (lf 15369715802) (lf 1812111379) (lf 1812111379)) (lf 32439150206995) (lf 1744981) (lf 3227941)) (node (lf 17044376608787) (lf 466969) (lf 120960977617098) (lf 3408215)) (node (lf 811043) (lf 56630687883271) (lf 1612345298024710182) (lf 95667175669776))) (node (node (node (lf 11476885643) (lf 113261375242286) (lf 11476885643) (lf 11476885643)) (lf 4094009387) (lf 113813078204559) (lf 2007261)) (node (lf 7748434236364146507923) (lf 133602945163411) (lf 9003002018649834406036) (lf 3162419)) (node (lf 120409073868947) (lf 103916399583387) (lf 121510733389981) (lf 3162467)) (node (lf 1368103) (lf 7047159881) (lf 1925227) (lf 95667712540696))) (node (node (node (lf 43432789811215) (lf 128655075131446) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349391) (lf 5436416017) (lf 3318163)) (node (lf 47830836371475) (lf 12148170901) (lf 118211594469526) (lf 3350935)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 6241853473) (lf 3457393)) (node (lf 1035923583082487970) (lf 58829979639883) (lf 7315742797) (lf 100066027552796)))) (node (node (node (node (lf 1335435) (lf 827422) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 1053962173263995018) (lf 1666395641519685682)) (node (node (lf 82209907429036952849072136) (lf 13825253454) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 401455) (lf 133605092925651) (lf 3211543)) (node (lf 84122774184073) (lf 101167352037526) (lf 51133398278219) (lf 3293515)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 893029) (lf 3416479))) (node (node (node (lf 1812045835) (lf 14630469667) (lf 1812045835) (lf 1812045835)) (lf 129205167038635) (lf 14027432077) (lf 16443662517)) (node (node (lf 3422773267) (lf 15435874405) (lf 3422773267) (lf 3422773267)) (lf 63225610002451) (lf 6241853525) (lf 3162407)) (node (lf 32437673615379) (lf 101716906541208) (lf 990912328639266970) (lf 3359067)) (node (lf 1859747) (lf 118211393167559) (lf 127558852821158) (lf 113259361976336))) (node (node (node (lf 9887797121271134789642) (lf 15369355310) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315267629) (lf 114363102478478) (lf 1810621)) (node (lf 117108525670547) (lf 8929061900174174208146) (lf 12617996333166656897046) (lf 3359031)) (node (lf 981886983818403986) (lf 103366643826842) (lf 995415378645057692) (lf 3424615)) (node (lf 30239724199943) (lf 15638012103) (lf 1630362445917470794) (lf 113259898847256))) (node (node (node (lf 43433863536651) (lf 117660227125306) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899417102) (lf 114912791199944) (lf 3449251)) (node (lf 47832447049751) (lf 16443187381) (lf 729175) (lf 3506497)) (node (lf 18144022454295) (lf 12684992669) (lf 1585318752055656480) (lf 3359091)) (node (lf 3288670247) (lf 99739700883462732043010058) (lf 15906726061) (lf 117658213859356)))) (node (node (node (node (lf 2617319431) (lf 16241279006) (lf 2617319431) (lf 2617319431)) (lf 58827026571307) (lf 6241755211) (lf 134706483585203)) (node (node (lf 114910844690577) (lf 133054732320846) (lf 114910844690577) (lf 114910844690577)) (lf 401425) (lf 133605361377491) (lf 3359007)) (node (lf 119307280490633) (lf 3825655849) (lf 12765570287955625001034) (lf 3440975)) (node (lf 270361) (lf 1745101) (lf 1941733) (lf 3441023))) (node (node (node (lf 2885902347) (lf 15436374118) (lf 2885902347) (lf 2885902347)) (lf 129204361715851) (lf 1695823) (lf 7852466233)) (node (node (lf 12013707411) (lf 16241279077) (lf 12013707411) (lf 12013707411)) (lf 102816619602099) (lf 14564368595) (lf 3195179)) (node (lf 50031738740763) (lf 33539064422427) (lf 6241869901) (lf 3293533)) (node (lf 1482915) (lf 117661570236615) (lf 860263) (lf 15369109520))) (node (node (node (lf 95118293082253) (lf 102266795671606) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 5436465229) (lf 3129438)) (node (lf 954862087519248530) (lf 4094107701) (lf 119311441748119) (lf 3506487)) (node (lf 51129237069837) (lf 4094124085) (lf 778271) (lf 3457387)) (node (lf 88858040197222780681601030) (lf 14027399305) (lf 130307900334283) (lf 15369175064))) (node (node (node (lf 43433863667727) (lf 126456320278586) (lf 43433863667727) (lf 43433863667727)) (lf 96218744414351) (lf 1728595) (lf 3383707)) (node (lf 100615582834835) (lf 31339772698647) (lf 729173) (lf 3195205)) (node (lf 10551960966121102950414) (lf 3825606689) (lf 1859683) (lf 3277173)) (node (lf 3288670217) (lf 129206509478091) (lf 7315529777) (lf 126454307012636)))) (node (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 58827026554891) (lf 5436448781) (lf 134156727763122)) (node (node (lf 7674638256168252850316) (lf 126458199326806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318323159184) (lf 981902380739747986) (lf 3490079)) (node (lf 7969822186296669536392) (lf 3825639449) (lf 121510733439179) (lf 3162451)) (node (lf 10805772432) (lf 56630151028807) (lf 57731273482279) (lf 83572547584016))) (node (node (node (lf 13624254603) (lf 16241680498) (lf 13624254603) (lf 13624254603)) (lf 8633859947400709554314) (lf 12322848423588720590862) (lf 206715971371064)) (node (node (lf 14161207443) (lf 133056611369066) (lf 14161207443) (lf 14161207443)) (lf 133603213615283) (lf 14832836821) (lf 3408175)) (node (lf 120407060603027) (lf 1414163272302936090) (lf 12839352759550854397980) (lf 3473761)) (node (lf 1482925) (lf 5436416071) (lf 860233) (lf 85772107743256))) (node (node (node (lf 1171471) (lf 119858981978166) (lf 1171471) (lf 1171471)) (lf 11879686285) (lf 5436465169) (lf 3227907)) (node (lf 30238650343447) (lf 7852236853) (lf 972895731106496662) (lf 3506491)) (node (lf 103914386186389) (lf 4094009373) (lf 6376054863) (lf 3342701)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 129758144512170) (lf 10469228572))) (node (node (node (lf 113809185431691) (lf 14362001475) (lf 113809185431691) (lf 113809185431691)) (lf 96768768688270) (lf 63228026216531) (lf 3326221)) (node (lf 100065759912082) (lf 1396146124410372118) (lf 729113) (lf 3162439)) (node (lf 2214846493) (lf 175925618933792) (lf 106994141370980030466244642) (lf 3375481)) (node (lf 11879653543) (lf 129206375243915) (lf 202317387923504) (lf 1335326))))) (node (node (node (node (node (lf 548871) (lf 13825064990) (lf 548871) (lf 548871)) (lf 11879653513) (lf 1053962173398221003) (lf 63228563054643)) (node (node (lf 113261375774858) (lf 16241279043) (lf 113261375774858) (lf 113261375774858)) (lf 3288719401) (lf 102158438002440724053245970) (lf 3490065)) (node (lf 48929945346057) (lf 101167352135846) (lf 119311374549144) (lf 3162443)) (node (lf 2214846481) (lf 598083) (lf 1876069) (lf 3539321))) (node (node (node (lf 110511187435657) (lf 13825761358) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 13758980237) (lf 7852433461)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (lf 63225878454323) (lf 5973385299) (lf 3260709)) (node (lf 32437673631771) (lf 101717107974297) (lf 990912328639266970) (lf 3424599)) (node (lf 1368227) (lf 98530627489893313900199942) (lf 128108608643271) (lf 100065222246416))) (node (node (node (lf 13624369291) (lf 117659421818926) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 114363102478534) (lf 2007229)) (node (lf 46732801122323) (lf 133603213598867) (lf 1761367) (lf 3277107)) (node (lf 120409073868939) (lf 102816351084699) (lf 14832853149) (lf 3309923)) (node (lf 30239724216359) (lf 5973286921) (lf 59930565173323) (lf 100065759117336))) (node (node (node (lf 43433863553039) (lf 133053121708086) (lf 43433863553039) (lf 43433863553039)) (lf 26941189316623) (lf 663569) (lf 3326211)) (node (lf 47832446984211) (lf 16443154611) (lf 1777753) (lf 3375425)) (node (lf 8117414157133615939724) (lf 12685107373) (lf 6241787937) (lf 3482023)) (node (lf 1035927981128999074) (lf 50033081278475) (lf 7315742765) (lf 102265050841116)))) (node (node (node (node (lf 1335443) (lf 1875998) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 1053962173398212746) (lf 1666395090623021106)) (node (node (lf 114908697059465) (lf 15369617486) (lf 114908697059465) (lf 114908697059465)) (lf 3288719377) (lf 118211795902611) (lf 3277079)) (node (lf 119307280507029) (lf 100617260679318) (lf 51133398278171) (lf 3342667)) (node (lf 2214830097) (lf 1679561) (lf 958565) (lf 3359103))) (node (node (node (lf 1812062219) (lf 14631067738) (lf 1812062219) (lf 1812062219)) (lf 129204227498123) (lf 15906611405) (lf 1103514964915290292)) (node (node (lf 5570256915) (lf 15436914790) (lf 5570256915) (lf 5570256915)) (lf 63225878437907) (lf 7852466261) (lf 3211559)) (node (lf 50029859659795) (lf 1531963) (lf 120410617757850) (lf 3391835)) (node (lf 10773348927599370633250) (lf 127007486189767) (lf 127558852591782) (lf 117657408552976))) (node (node (node (lf 86321394720907) (lf 126455514972206) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 114363102445710) (lf 16443613405)) (node (lf 99516339658901) (lf 3825639475) (lf 12617996333166656798742) (lf 3408183)) (node (lf 981886983818403978) (lf 103366643761306) (lf 778331) (lf 3457383)) (node (lf 56628540203047) (lf 13490512009) (lf 1630362445917470762) (lf 117657945423896))) (node (node (node (lf 25840603750407) (lf 119859250413626) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899384334) (lf 114912791199888) (lf 3482023)) (node (lf 47832446984199) (lf 16443220149) (lf 5973401625) (lf 3522881)) (node (lf 17044242358287) (lf 4094107697) (lf 1585318752055590944) (lf 3391859)) (node (lf 3825541159) (lf 99740291179273090748661770) (lf 1067481769849749676) (lf 119857237147676)))) (node (node (node (node (lf 1543626759) (lf 11677319203) (lf 1543626759) (lf 1543626759)) (lf 58827831877675) (lf 7315497035) (lf 133605898215603)) (node (node (lf 6493974569610265067656) (lf 119861129461846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524526737) (lf 120410953375891) (lf 3408159)) (node (lf 6789122479188201341064) (lf 466999) (lf 12765570287955625000986) (lf 3457359)) (node (lf 270353) (lf 1876181) (lf 2007269) (lf 3473791))) (node (node (node (lf 9597722763) (lf 15704342563) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 43435743043599) (lf 7047159865)) (node (node (lf 14161191059) (lf 16242221170) (lf 14161191059) (lf 14161191059)) (lf 100617462112403) (lf 14832804051) (lf 3244331)) (node (lf 50031738707987) (lf 32439015923739) (lf 6241869853) (lf 3318163)) (node (lf 1417385) (lf 126457663258823) (lf 7047274569) (lf 126453501706256))) (node (node (node (lf 112710479126669) (lf 12214362166) (lf 112710479126669) (lf 112710479126669)) (lf 11611234445) (lf 5436465225) (lf 3162371)) (node (lf 1237015) (lf 3825639445) (lf 119311441649815) (lf 3522871)) (node (lf 51131384569883) (lf 4094124077) (lf 6376087639) (lf 3178861)) (node (lf 88859811084653856798556166) (lf 15638143177) (lf 130307900137643) (lf 126454038577176))) (node (node (node (lf 81605370651179753903570950) (lf 128655343566906) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 792729753094504590) (lf 50033618231379) (lf 3211529)) (node (lf 118207768879251) (lf 1396146674501828646) (lf 5973385241) (lf 3227973)) (node (lf 10551960965571011592206) (lf 175925887434800) (lf 63229100089443) (lf 3309941)) (node (lf 7046832169) (lf 113813212455051) (lf 7047094321) (lf 128653330300956)))) (node (node (node (node (lf 4764917767) (lf 12482723875) (lf 4764917767) (lf 4764917767)) (lf 58827831861259) (lf 7315628109) (lf 133605831098546)) (node (node (lf 7674638256168252850312) (lf 128657222615126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 1089988771796639890) (lf 3522847)) (node (lf 7969822190145161576584) (lf 466997) (lf 121510733439131) (lf 3293523)) (node (lf 319523) (lf 56630687899719) (lf 1612345848116297798) (lf 85771570872336))) (node (node (node (lf 10403045515) (lf 100067235512366) (lf 10403045515) (lf 10403045515)) (lf 8633913990596238000266) (lf 12322848423038629232654) (lf 206715166064696)) (node (lf 12013756563) (lf 133602810945683) (lf 16443449557) (lf 3457327)) (node (lf 102814874558603) (lf 1414162721943142426) (lf 14832853205) (lf 3490145)) (node (lf 1876141) (lf 5973286983) (lf 860201) (lf 10200793112))) (node (node (node (lf 17043571204107) (lf 12214640694) (lf 17043571204107) (lf 17043571204107)) (lf 15906250925) (lf 5436465169) (lf 3260675)) (node (lf 47830836387863) (lf 93091568025198314593337364) (lf 118761685926038) (lf 3522875)) (node (lf 121506572181645) (lf 11658617006051033448476) (lf 6376054815) (lf 3285391)) (node (lf 127005875314855) (lf 1663051) (lf 129758144315562) (lf 10469269532))) (node (node (node (lf 113811198713999) (lf 14630469699) (lf 113811198713999) (lf 113811198713999)) (lf 96768768655502) (lf 50033618214931) (lf 3162383)) (node (lf 117657945956498) (lf 101717107957927) (lf 119311441764505) (lf 3211591)) (node (lf 18144022437905) (lf 581699) (lf 133606435250403) (lf 3424633)) (node (lf 12416524455) (lf 129207314800843) (lf 202317119488048) (lf 11677319198))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001438) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 981897982156300426) (lf 1666395641519816786)) (node (node (lf 1187857) (lf 117661569302606) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 102158438020455122562727954) (lf 3522833)) (node (lf 84628054252200188107210772) (lf 101167352135830) (lf 119311240331416) (lf 3195211)) (node (lf 270367) (lf 630851) (lf 827491) (lf 3187075))) (node (node (node (lf 109962438246537) (lf 14362001443) (lf 109962438246537) (lf 109962438246537)) (lf 129204361732267) (lf 14832771277) (lf 13724904574675183108148)) (node (node (lf 3422740499) (lf 128657491050586) (lf 3422740499) (lf 3422740499)) (lf 32439284424723) (lf 6241820755) (lf 3309861)) (node (lf 50029859676187) (lf 101717107875993) (lf 120960977617050) (lf 3473751)) (node (lf 1400995) (lf 98531217785703672605851654) (lf 127008828350631) (lf 102264245534736))) (node (node (node (lf 13624500363) (lf 119858445107246) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 936862535504150670) (lf 1941725)) (node (lf 86321931657363) (lf 6863008549520194945170) (lf 48934106587159) (lf 3309875)) (node (lf 837755303000948874) (lf 846779546229620890) (lf 14832803997) (lf 3342691)) (node (lf 56628003282983) (lf 14027399367) (lf 59930564976683) (lf 102264782405656))) (node (node (node (lf 25840603750411) (lf 12482797626) (lf 25840603750411) (lf 25840603750411)) (lf 25841409253391) (lf 114912858316945) (lf 3350935)) (node (lf 30238650327047) (lf 12685090997) (lf 5973401685) (lf 3440961)) (node (lf 8117414155484147122316) (lf 12685107357) (lf 5973352481) (lf 3506545)) (node (lf 1035927981531652258) (lf 58829174300683) (lf 13429720636300764741676) (lf 10469531676)))) (node (node (node (node (lf 10872832138) (lf 15435874334) (lf 10872832138) (lf 10872832138)) (lf 1400875) (lf 1679437) (lf 134706483716307)) (node (node (lf 114909770817679) (lf 126457662455886) (lf 114909770817679) (lf 114909770817679)) (lf 401453) (lf 133605361361107) (lf 3490073)) (node (lf 119307280507017) (lf 1515577) (lf 51133398212635) (lf 3359055)) (node (lf 270365) (lf 1745097) (lf 1876195) (lf 3383707))) (node (node (node (lf 2885804043) (lf 1876003) (lf 2885804043) (lf 2885804043)) (lf 102816082649227) (lf 15906480269) (lf 7852597337)) (node (node (lf 5570453523) (lf 15704342629) (lf 5570453523) (lf 5570453523)) (lf 92487031301390908245950482) (lf 5973385237) (lf 3309863)) (node (lf 32437673615371) (lf 33539064487979) (lf 1810525) (lf 3490139)) (node (lf 1384611) (lf 127008023060679) (lf 127008761233574) (lf 119856431841296))) (node (node (node (lf 112709673787531) (lf 128654538260526) (lf 112709673787531) (lf 112709673787531)) (lf 7315234829) (lf 113813011087502) (lf 16443482301)) (node (lf 117108525703317) (lf 4094074931) (lf 12617996332616565440534) (lf 3424567)) (node (lf 981886983751221386) (lf 102816283967642) (lf 778327) (lf 3539303)) (node (lf 56628003266567) (lf 14564335817) (lf 1630362445917274154) (lf 119856968712216))) (node (node (node (lf 43432789794823) (lf 12483076154) (lf 43432789794823) (lf 43432789794823)) (lf 1360112928808026126) (lf 114912791167120) (lf 3514795)) (node (lf 84022336846697872777953286) (lf 1499191) (lf 5973401673) (lf 3547567)) (node (lf 10551960966121102983190) (lf 4094107681) (lf 1585318751787155488) (lf 3424627)) (node (lf 2751782921) (lf 99740291233316286277107722) (lf 7315726417) (lf 10469810204)))) (node (node (node (node (lf 2617368583) (lf 11678277678) (lf 2617368583) (lf 2617368583)) (lf 32438747488267) (lf 6241787981) (lf 134156727894226)) (node (node (lf 7674566190327676371080) (lf 14362124374) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 133605092909203) (lf 3440927)) (node (lf 7969714099905612644488) (lf 3825655849) (lf 12765570287955624935450) (lf 3490127)) (node (lf 88521223381137) (lf 125358554317000) (lf 1892455) (lf 3506559))) (node (node (node (lf 10403029131) (lf 15704809578) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 12322848423588720623686) (lf 206715971502168)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 133602945179827) (lf 16443416787) (lf 3309867)) (node (lf 50031738707979) (lf 1414163272303001642) (lf 6241820701) (lf 3375457)) (node (lf 1482921) (lf 126458200129735) (lf 7047274569) (lf 128652524994576))) (node (node (node (lf 112711552868493) (lf 113261912113206) (lf 112711552868493) (lf 112711552868493)) (lf 15906218155) (lf 5436465225) (lf 3187075)) (node (lf 17044108140563) (lf 7852204085) (lf 118211661586583) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 4094124061) (lf 6376087631) (lf 3244397)) (node (lf 88859811120682653817520134) (lf 14564270217) (lf 129207851638955) (lf 128653061865496))) (node (node (node (lf 81605370723237347941498886) (lf 133053390143546) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96768768688294) (lf 63227757764691) (lf 3227913)) (node (lf 118209782161559) (lf 1396146674501828630) (lf 729161) (lf 3293509)) (node (lf 1318945) (lf 175925887434784) (lf 106993846205060452603936802) (lf 3342709)) (node (lf 7046897705) (lf 129207314784459) (lf 202317388120144) (lf 133051376877596)))) (node (node (node (node (lf 4765048839) (lf 12483584058) (lf 4765048839) (lf 4765048839)) (lf 90067113590792198824411146) (lf 14027432139) (lf 2007157)) (node (node (lf 7674638256168252833928) (lf 133055269191766) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32439284441139) (lf 1089990970819895442) (lf 3178789)) (node (lf 7969822190145161560200) (lf 3825541145) (lf 121510733373595) (lf 3342675)) (node (lf 352291) (lf 56630687948871) (lf 1612345848116297766) (lf 9663922192))) (node (node (node (lf 11476787339) (lf 102266258800686) (lf 11476787339) (lf 11476787339)) (lf 1417261) (lf 114912858300615) (lf 1693417238545760312)) (node (lf 14161240211) (lf 102816619585683) (lf 14564368533) (lf 3506479)) (node (lf 120407060603019) (lf 103916399648939) (lf 121510733455517) (lf 3514795)) (node (lf 1876149) (lf 5973352521) (lf 128108541542568) (lf 10200834072))) (node (node (node (lf 17043571204103) (lf 15369420854) (lf 17043571204103) (lf 17043571204103)) (lf 15906349229) (lf 663629) (lf 3285391)) (node (lf 47832447000599) (lf 12416622771) (lf 972895731106496662) (lf 3277117)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 6375989279) (lf 3375473)) (node (lf 127005875364007) (lf 50033081294923) (lf 129207784521898) (lf 10940022812))) (node (node (node (lf 113811198697611) (lf 1876035) (lf 113811198697611) (lf 113811198697611)) (lf 96218677297294) (lf 63227757748243) (lf 3211535)) (node (lf 117659959222418) (lf 101717107859607) (lf 119311441666201) (lf 3260743)) (node (lf 2214846489) (lf 614467) (lf 1053968771944571042) (lf 3449251)) (node (lf 11342766217) (lf 120410416439435) (lf 1990771) (lf 12214255646))))) (node (node (node (node (node (lf 1204363) (lf 14630469662) (lf 1204363) (lf 1204363)) (lf 12416524425) (lf 1053955576194228362) (lf 1666395641519816754)) (node (node (lf 82209907429036952849072140) (lf 119860592590926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288719377) (lf 120410953392339) (lf 3162391)) (node (lf 84628054252200188107210760) (lf 828762948696850582) (lf 1794139) (lf 3244363)) (node (lf 2214830105) (lf 630857) (lf 860261) (lf 3219847))) (node (node (node (lf 1138699) (lf 14362632278) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 15906513101) (lf 16443662549)) (node (node (lf 5570224147) (lf 133055537627226) (lf 5570224147) (lf 5570224147)) (lf 63225878470707) (lf 7852433491) (lf 3326245)) (node (lf 50031738724379) (lf 101717040857256) (lf 120960977551514) (lf 3490135)) (node (lf 1466531) (lf 98531217821732469624815622) (lf 127558852821190) (lf 9664225296))) (node (node (node (lf 7453250302387237781643) (lf 11677769774) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288702989) (lf 936862535504150670) (lf 1941693)) (node (lf 117108257235091) (lf 8929043885775664726162) (lf 12617996333166656897094) (lf 3391797)) (node (lf 981870491076804746) (lf 103366643826858) (lf 14832738461) (lf 3359079)) (node (lf 56628540153895) (lf 14564270279) (lf 58830516477995) (lf 10201096216))) (node (node (node (lf 43432789794827) (lf 113262180548666) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417126) (lf 114912858284177) (lf 3416479)) (node (lf 47830836371463) (lf 12416622741) (lf 5973401673) (lf 3473729)) (node (lf 8117414157133615890572) (lf 12685058205) (lf 1585318752055656528) (lf 3539313)) (node (lf 1384489) (lf 58829979607051) (lf 15906726093) (lf 113260167282716)))) (node (node (node (node (lf 1006706695) (lf 15704342558) (lf 1006706695) (lf 1006706695)) (lf 32438747504683) (lf 5436448843) (lf 134706483716275)) (node (node (lf 114910844559497) (lf 128656685744206) (lf 114910844559497) (lf 114910844559497)) (lf 401449) (lf 133604958691475) (lf 3490077)) (node (lf 119307817394325) (lf 3825655861) (lf 50033349713947) (lf 3408207)) (node (lf 2214797329) (lf 1876169) (lf 1908965) (lf 3408255))) (node (node (node (lf 5033287691) (lf 15435874339) (lf 5033287691) (lf 5033287691)) (lf 129205167055019) (lf 8707854109071898132620) (lf 7852597305)) (node (node (lf 10403094675) (lf 15705350250) (lf 10403094675) (lf 10403094675)) (lf 92487031319405306755432466) (lf 7852499029) (lf 3326247)) (node (lf 50029859659787) (lf 33539064487963) (lf 6241869909) (lf 3244381)) (node (lf 1417379) (lf 127008023109831) (lf 1908841) (lf 9664503824))) (node (node (node (lf 112710479093899) (lf 133052584837166) (lf 112710479093899) (lf 112710479093899)) (lf 11879686315) (lf 1712209) (lf 134156258083004)) (node (lf 954862087250813074) (lf 7852171315) (lf 119311441748167) (lf 3473719)) (node (lf 1286173) (lf 1548349) (lf 778319) (lf 3391851)) (node (lf 56628540137479) (lf 15638077641) (lf 1630361895557480490) (lf 10201374744))) (node (node (node (lf 43433863536647) (lf 15369453626) (lf 43433863536647) (lf 43433863536647)) (lf 97318524510351) (lf 114912656949392) (lf 3547567)) (node (lf 84023517546404981246148614) (lf 31339772796951) (lf 5973401625) (lf 3178821)) (node (lf 10551960966121102983182) (lf 4094042145) (lf 1585317652275527712) (lf 3178869)) (node (lf 3825606697) (lf 120410416455883) (lf 7315726385) (lf 15369207836)))) (node (node (node (node (lf 4764852231) (lf 12214255651) (lf 4764852231) (lf 4764852231)) (lf 58827831894059) (lf 7315529805) (lf 134156727894194)) (node (node (lf 7674638247921714299016) (lf 15369683030) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318457409704) (lf 133605361344659) (lf 3473695)) (node (lf 7969822190145161576596) (lf 3825655833) (lf 12765570287405265141786) (lf 3539279)) (node (lf 10805805200) (lf 1630279) (lf 57731273482311) (lf 3539327))) (node (node (node (lf 11476770955) (lf 16241279011) (lf 11476770955) (lf 11476770955)) (lf 8633913991695816810658) (lf 12322848423588720623630) (lf 206715971502136)) (node (node (lf 12013723795) (lf 133056342933606) (lf 12013723795) (lf 12013723795)) (lf 102816485367955) (lf 14295916693) (lf 3359023)) (node (lf 102814874558611) (lf 1414163272303001626) (lf 6241755165) (lf 3440993)) (node (lf 1876137) (lf 1646665) (lf 7047274537) (lf 133050571571216))) (node (node (node (lf 918828892453707914) (lf 117659958689846) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685025453) (lf 663631) (lf 3195139)) (node (lf 17044108140551) (lf 4094074901) (lf 118761685926086) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 4094074909) (lf 6376087583) (lf 3309933)) (node (lf 100617059377319) (lf 15638012041) (lf 129758144512202) (lf 133051108442136))) (node (node (node (lf 96216999387275) (lf 13825065027) (lf 96216999387275) (lf 96216999387275)) (lf 792729753094504590) (lf 63228026200147) (lf 3244301)) (node (lf 118209782145171) (lf 1396146674501730326) (lf 5973286937) (lf 3342661)) (node (lf 2214846493) (lf 175925887369248) (lf 106994141352965631956762658) (lf 3252619)) (node (lf 7046766601) (lf 120410282221707) (lf 202317388120112) (lf 286750)))) (node (node (node (node (lf 9740205152083657170950) (lf 1335363) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 90068884478223274941366282) (lf 14832738507) (lf 7852679253)) (node (node (lf 1204243) (lf 14630559834) (lf 1204243) (lf 1204243)) (lf 63225610018867) (lf 1089990970954113170) (lf 3195173)) (node (lf 1269787) (lf 466985) (lf 120410684874907) (lf 3359063)) (node (lf 417827) (lf 56630151012359) (lf 1612345848116068390) (lf 10939924496))) (node (node (node (lf 13624270987) (lf 11677491246) (lf 13624270987) (lf 13624270987)) (lf 3288703019) (lf 114912858300559) (lf 2007277)) (node (lf 14161436819) (lf 133603213631667) (lf 16443482325) (lf 3522863)) (node (lf 120409073885339) (lf 103916399648923) (lf 14832853197) (lf 3539297)) (node (lf 1026919682631073954) (lf 7047094345) (lf 128108407095464) (lf 10939990040))) (node (node (node (lf 25840603766799) (lf 126456051843126) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 663625) (lf 3293443)) (node (lf 30238650327059) (lf 12685058227) (lf 118761685827734) (lf 3309885)) (node (lf 8117288054694580748428) (lf 12685107381) (lf 6241853521) (lf 3441009)) (node (lf 819750800968704162) (lf 58829174317131) (lf 1941613) (lf 95667980976156))) (node (node (node (lf 95667176464522) (lf 15435874371) (lf 95667176464522) (lf 95667176464522)) (lf 1450033) (lf 63228026183699) (lf 3244303)) (node (lf 1253401) (lf 100617327796375) (lf 119311374647496) (lf 3293511)) (node (lf 2214846489) (lf 680003) (lf 1089997568963535010) (lf 3473785)) (node (lf 15637749927) (lf 129206509461643) (lf 64329148555315) (lf 12482723870))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179245dc49109ad 0xa243d048bd8b12 0x9242f248bf8522 0x10d2460c5f50bf6) (w 0x231622b88c38a9e 0x23062fa85891181 0x231e1bd83810b35 0x23260cd81a10b39)) (q (w 0xfc4465c3cd0729 0x1122466c44d0896 0x32467c44d078a 0xea426b88d1892a) (w 0x234e1ff83f1072a 0x9a246ac8bf0bf5 0x212c3d988d780be 0x1adc3a3859b101a))) (q (q (w 0x22fc2fd875d0ce2 0x236e3c6874691b3 0x1b8c46ec78d0d21 0x4c41bc816d11bf) (w 0x2034438854b030a 0x22fc31985b11146 0x1124227846511b2 0x3401e82310466)) (q (w 0x8341d7839701e6 0x190429085710bb6 0x175c30684db01a6 0x189c1d4839507e2) (w 0x2386271863f0b26 0x16c4471c4f90fa5 0x239e3c686e291cb 0x1fa474c13102d9)))) (q (q (q (w 0x113c46c48eb807a 0x236610688eb0892 0x8d4476c0b50691 0x10bc01e8055001a) (w 0x239446c84650892 0xfc42ed85d70ae2 0x2366232844880ab 0x19ac3bf48ef80f6)) (q (w 0x1baa478c74b0c6e 0x23ce1bc86eb8cde 0x61418982910e9a 0x1eec3e187990b36) (w 0x1ba23a6c4f90fa6 0x23d634c83790cda 0x23bc47185b10e99 0x154118800d01ee))) (q (q (w 0x183430784db11c2 0xfc42ed85d70ae2 0xe5c1d783a9072a 0x190c320863f0b26) (w 0x1dea02ac4e30c4e 0x2386372874d8efa 0x175c47bc3ff0019 0x15426b84950c1a)) (q (w 0xde202ac63f09c6 0xf3428248f98522 0x175c221860d09ae 0x1e0a47dc6270c7e) (w 0x15ec2d348fd8cde 0xfc401e85da91ff 0x23340798395001a 0x240626b84e109fa))))) (q (q (q (q (w 0x234c481c4fd0729 0x240430685d707e2 0x234e313863f0b26 0x1de2480c78d0d6d) (w 0x1df439b490591ba 0x15442b649078ef6 0xa442fd4909830a 0x2424406879d0b62)) (q (w 0x18f2485c7370ebe 0x20343dd85b10642 0x243e2d88634921b 0x234c47d83ff11a1) (w 0x186c05b800c91a3 0x23ec1ff88d109c2 0x237439a48d191a6 0x2424489c1711223))) (q (q (w 0x20342a58191122b 0x1fea48bc8a30fa6 0x24242fd807b0512 0x19a439b875f1216) (w 0x242e2d8890f0ef6 0x19b448cc7950ca1 0x5c448ec6991237 0x614490c551123f)) (q (w 0x24963c586509247 0x24a63bc89278ce2 0x248c403890d0a96 0x248e3c68778921b) (w 0x233406980591219 0x15ec30684d709c2 0x234c47d83fb11a2 0x154313861d0b26)))) (q (q (q (w 0x23463c68734919b 0x1e2a469c9111211 0x23ee32887350f1a 0x236c3bc490d8ada) (w 0x16c4487859b1257 0x1b563c686d4925b 0x1e72497c4630f65 0x1ccc352493188c6)) (q (w 0xe24499c1ab0dea 0x24de4948638926b 0x24b249cc54b0626 0x24e442f493b8c3a) (w 0xe5c30e893b1146 0x18fc2eb8571075e 0xe541f886410a42 0xde249cc5930752))) (q (q (w 0x1d2a49dc63911c2 0x24f62d0874b8cd6 0x78249fc1fb0609 0xc140fd81bf044a) (w 0x234c0b649418616 0x245c02f87b291a7 0x1194496884b101a 0xf41188449089e)) (q (w 0x34c07a80f7001a 0xe5c30e89391282 0x175c2b885db075e 0xfc432085210c7e) (w 0x183c2c983a9072a 0xe541f885d70c1a 0x164c02a88cd0752 0x15631486270c7e)))))) (q (q (q (q (q (w 0x23360d281a90bb1 0xb140e5822f1085 0x24a4487491790ae 0x77c160800c925b) (w 0x169c0ff81bf044a 0x226449cc3ab0b5a 0x1764314861d125a 0xfec449854b07fe)) (q (w 0xfc41ca88cd00aa 0x164c313863f0bae 0x1afc47e863c9287 0x77c182826d061a) (w 0x112c11280591086 0x7fc2d783cf037e 0xeac2d685a70382 0x18f6106861d0b26))) (q (q (w 0x2e431e892d1131 0x18744a1861b0932 0xfc41ca85d90c52 0x224c2a585930c4e) (w 0x233402a85d707f6 0x1de431b463d8c7e 0x215c3c583130ce2 0x16c44a088fd8ca2)) (q (w 0x250e30e85930b2a 0xde44a2c8e70d6d 0xc34421828904da 0x464112805902ea) (w 0xf5c0df844b022a 0x169c0e081ff079e 0x250c44c83ab0b5a 0x126430880b30172)))) (q (q (q (w 0xe542ec820d0c52 0x152c2c9862707e2 0x1542eb83fb1126 0x23f24a1c63f119a) (w 0x248c36448fd8582 0xc4c17986371247 0x245e14d8857122e 0x1b5c19d81311009)) (q (w 0x21a4328878f0cce 0x16c447e8917057e 0x186c14d89391132 0x138c27c87cb1286) (w 0x224c1ca854b0c7a 0xffc1fd83f1041a 0x18742c985d70bb2 0x233402a86290c4e))) (q (q (w 0x4c4434463d8c7e 0x176c34a823302da 0x1d240c283ff0cd2 0x34c2ce8805001a) (w 0xc3418183050382 0x24a42d888cd0c6e 0xfec29046678ae2 0xc4c494863691fb)) (q (w 0x18dc482816c922f 0x64419088690262 0x2d43e58349100a 0x250e2a580d301e2) (w 0x70418688f10b39 0x199c4a1830b060a 0x224c2a5891710ae 0x183c44c85b111fa))))) (q (q (q (q (w 0x18f42b8857b0c1a 0x190c320861d00aa 0x242202ac63f119a 0x1f54407844f09f2) (w 0x18f626a80f50886 0x199e22784e31215 0xe5c226844309be 0x165418581c10b3e)) (q (w 0x6440b848f18b62 0x11343ea880f00b2 0x23c406984d501ea 0xc12478c6910e8e) (w 0x18f431b890b861a 0x23c433887350ef2 0xf3c2df463d8b62 0x16b42d3844303b6))) (q (q (w 0x164c31e88b5075e 0x7fc2df463d8c3a 0x169c22183cf11e3 0x21824a1c3af0b5a) (w 0x187430d863d122e 0x226c4a188b50b62 0x18f602a854b0b26 0x135c22686670885)) (q (w 0x1f5407a88608ccf 0x138c27c831309b6 0x245e2d8890f0c6e 0x14bc40781850ad1) (w 0x230422f838909e2 0x1d0432a86ef0ea6 0x1cdc3af859b0af2 0x1dec33886690e8e)))) (q (q (q (w 0xe5420689170ef2 0x184433383970752 0x17f430e854b0c7a 0x22b444088330c4e) (w 0x226c4a188b50b62 0x148231ec0550b26 0x18f445286678922 0x18f602a889b0c82)) (q (w 0x14941fe80bb0019 0x230601f800c8ebf 0x112c4a1c41d1195 0x138405b88c1128f) (w 0x24a448b494989ae 0x152c4a483af116a 0x164c30d875f114a 0x20d431386410c3a))) (q (q (w 0x1d7e31e80551136 0xe5448bc3f30019 0x20d448b49498752 0x252e3c6875c922f) (w 0x16c432885fb0f16 0x169c14888b5129b 0x113c23383cf0f6a 0x10241ca803f0896)) (q (w 0x22942a58949122e 0x18f43af8491092a 0x226c41a86270b26 0xe2c204463d80aa) (w 0x3cc05a85050a4a 0x250c225803f1182 0x24523afc4e109ae 0x11943da880f0326))))))) (q (q (q (q (q (q (w 0x113c1e6854b072a 0x113422188a500b2 0x138c069875f0a42 0x18341d784d709c2) (w 0x20d444d863d0afa 0x189c320859300aa 0x774135884c80ab 0x16bc43085ab0382)) (q (w 0x18e431a88b50626 0x19a435b877b121e 0x15b439a87370ce2 0xe5231ec1930522) (w 0x1ed435bc46508ce 0x110c02c844f0c7a 0x18f630e8593089a 0x1a940df823d0355))) (q (q (w 0x1bd4184866103b6 0xc6c2dc838910c2 0x22d40fa830d0626 0x18e431a847301a6) (w 0x1dec26384cb121e 0x1cdc33886690e3e 0x1ed40c9856d0e6a 0xf141ca840d08ca)) (q (w 0x20cc30e8593089e 0x13a44568881106a 0x2422330c3970a9a 0x13a4407875f91f6) (w 0xb0418248c18a9a 0x218448bc0f1122b 0xc3419083130faa 0x19c437183791293)))) (q (q (q (w 0x341448185124a 0x1ec03c884d101e 0x112446084630f6a 0x1484452863d0cc2) (w 0x20d431486270c82 0x198602a854d09d2 0x108c00680c502cd 0x1f540ca839507e6)) (q (w 0xc843da87f30756 0x18e42318533116a 0x1de42b68569121e 0x20d430e85930e6a) (w 0xc4c48a88609183 0x16941854915861a 0x2302492c2c10c36 0x189c3218641124e))) (q (q (w 0x198402a854d09d2 0x3405d861a9183 0xfbc1ca83ab0afa 0x203a4a7c52507fa) (w 0x22944608951830a 0x189c3208593129e 0x2432460c661106a 0x113c23387b50326)) (q (w 0xfc1f9844b072a 0x241c31c494f8b26 0x2d440789151212 0x113c20e84090a4a) (w 0x18e4069891492a7 0x19a4348877b02e2 0x242439a87370ce2 0x245602c880f030a))))) (q (q (q (q (w 0xa240c289491275 0x1ed403d884d101e 0x254c225891508c6 0x1984460894f001a) (w 0x20d431386410c3a 0x198602a854d09d2 0x13a430e8949126d 0x15b2460c0550a9a)) (q (w 0x61422786710e6a 0x131c40784490e3e 0x18f429383970076 0x230424c800d07fa) (w 0x13a42a6866108e2 0x130c3138641106a 0x233c1da463d80aa 0xf42bd8661889a))) (q (q (w 0x23061ff85db0bae 0x1a6a48ac4c3001a 0x1ddc3aa469b8cde 0x6ac2f286a11277) (w 0x179449d86f29293 0x1cf434145e58712 0x9f249dc7650d07 0x72c133494f845e)) (q (w 0x255615f830492a7 0xd1a4abc44f1219 0x245402a4959857e 0x245631e863f119a) (w 0xdd40a982890fbd 0x1a2c076816f06f2 0x6c1d286fd0cba 0x131c264856906f6)))) (q (q (q (w 0xde20a9c54d09d2 0x1cdc0a946fd8512 0x19a4348871f0dca 0x18dc3bc877b0ce2) (w 0xca407f811502ea 0x5941768305061a 0x894129805903be 0x2cc05e81bf0896)) (q (w 0xf5c1e984710172 0x186c2d781ff079e 0xeac49c85a70b5a 0x175c1f88395076e) (w 0x18742c985950af6 0x189c32186410862 0x130c46088cd0c52 0x25020a9c09f0c7e))) (q (q (w 0x1f4c42f80f10582 0x13a449b83210626 0x18a430e85930a9a 0x54e0a9863f119a) (w 0x54c274861d1259 0x19bc3cb41538a9a 0x1d8c34b46718ca2 0xe5c22646918d76)) (q (w 0x23061cb844a8ef7 0x23361ba83550fd5 0x1f4c42f80f10609 0x18e418683210626) (w 0x15342748929121e 0x54c2ec857b0c1e 0x18fc02a861d122a 0x1e4432840558c7a)))))) (q (q (q (q (q (w 0x18f63a4866902a7 0x61448ac13102dd 0x25064a3844c9273 0xff4226803b0a4d) (w 0x16ac1048302928f 0x16c446a495b83b6 0x152c2a8880691ab 0x257e10b826892bb)) (q (w 0x24324b0c7fb0ffe 0x17ea4b1c86909d2 0xde42b689658c66 0x259e37187350eba) (w 0x25a60d382c30019 0x1a74360c7850d81 0xbca156c1ab055a 0xf3426f496b8626))) (q (q (w 0x252c3a3496d878a 0x5ba4b8c5f512df 0x3640b849738d22 0x1b54371497582fe) (w 0x25e6258894292ef 0x5c24bdc1dd0b51 0xd2246fc37711be 0x209c006497d86ca)) (q (w 0x260639e873a92ff 0x1d8c38949838dd2 0x1c5639e8714930b 0x19a436649878d7a) (w 0x1b36488856a8cd3 0x324c4c553100d 0x1ca24c5c139027a 0x263639a87298f1a)))) (q (q (q (w 0x1b5a4c7c66d0db1 0x263c39649918f12 0x20744c5886a931f 0x20ae415800c9317) (w 0x262c09f81370276 0x207640e800c9317 0x1a9c1c486650ded 0x26561d784429327)) (q (w 0x149a338c6710da5 0x240a4cbc53f07de 0x19ac35d490389f6 0x266e373826b1333) (w 0x5260a580070291 0x52e401855b1109 0x52c2ae85591009 0x26763c686c88297))) (q (q (w 0x1b8a4cfc8e10c71 0x19b436849a1933a 0x1c8a368c69905ee 0x269634a89a38efa) (w 0x1e3438f49a78996 0x1a524d5c7791353 0x19bc3b349ad8cd2 0x2d407e49af8bf6)) (q (w 0x206640c800c9363 0x194435d87630f25 0x1afa4d9c26b0d77 0x268c38849b58cde) (w 0x26e61898856936f 0xe524ddc1dd0615 0x13a442b49bd8a7e 0x27064d48734937f))))) (q (q (q (q (w 0x1b0a336c66d0d31 0x197635182af0cba 0x1b0e44b8827037d 0x1a9a413c6ef0711) (w 0x24ca332c1ab0cca 0x9f2169c38905a6 0x2ec17d800d0076 0xbee111834b068e)) (q (w 0x1634353c5930c2d 0xd2402083469267 0x9ac48087349387 0x271e4c18376938b) (w 0x136a4e4c54d10d1 0x69c18549cb8926 0x8bc13a49cd8346 0x274611785da939f))) (q (q (w 0x1c324e9c57b0bb1 0x275e39a89d58f1a 0x1e2439549d98872 0x112a390c72113b7) (w 0x261434b49dd8752 0x110c01f807e93bf 0x1df438849e18896 0x21042ae87fa93c7)) (q (w 0x26264c4880493cb 0x26242ad85571125 0x279e1fe85209313 0x1144f4c1dd04f9) (w 0x1f42258449076a 0x22dc23c88a293d7 0xddc473878a93db 0xd543f848e78ca2)))) (q (q (q (w 0xd5443a49ef90e2 0x16c42cf49f18fea 0x5c24fac80d13e7 0x25bc2fd49f791ea) (w 0x27d640685b113ea 0x324fcc8150019 0x208c00649cd939a 0x15342a888049047)) (q (w 0x27f62a8880c93f7 0x20444ffc573101d 0xb840684a018aa2 0x28162a8880a9407) (w 0x1852503c5510ff1 0x9e2504c58d0b26 0x283603e8a0b845a 0x1a46135869102e1))) (q (q (w 0x283e27d848b09b5 0x1e520f0c1a303c1 0xe4c27f47958e7a 0xaf4182438f871e) (w 0x19ac3b044ff81e2 0x284e27488429423 0x2856128825d0bb5 0x285e1c6839108dd)) (q (w 0x10223b6c77d0ed9 0x2866225844d083a 0x286e01b803d0125 0x101a3b4c78d0ed1) (w 0x2876292852b083e 0x287e42c81cb1145 0x28863b587890d95 0x112a511c7790c75)))))))) (q (q (q (q (q (q (q (w 0xb941a44a25889e 0x25dc19b4a2785ba 0x1e143294a2986ea 0x6ac002869d1457) (w 0x28be1088219145b 0x18e2518c5af0c6d 0x13e431c4a338c3e 0x1dae3c4876a946b)) (q (w 0x34251bc21704d9 0xf5401240d1897a 0x28e63718376897b 0x28ee134894506ed) (w 0x194e32a86530009 0x195617b89230c75 0x1ae2491c24f0475 0xce251ec6d70f12))) (q (q (w 0xc4c41d4a3f92ee 0x19be33786da9483 0x15fa36dc3171469 0x17722bfc1a90b1a) (w 0x113251ac0410086 0xfc2ee4a4387f6 0xc4c1bc4a45807a 0x288e2d88a22948f)) (q (w 0x2926231828b0bf5 0x1c32525c5b10c75 0x1b9a4a5c5fb1296 0x1544401466b8cd6) (w 0x25741fd8a4d8a9e 0x28a61aa8a28949f 0x19ae1bc866b0ec1 0x1eea514c2a71451)))) (q (q (q (w 0x15443fe4a518aa2 0x2956153860a94a7 0x14844dec53b1379 0x504249852a94af) (w 0x281e503800c94b3 0x1fea52dc4bb0c55 0x5042924a5d8aa2 0x29861d489bc94bf)) (q (w 0x15444074a638a42 0x1d463b1875094cb 0x299e128825704f1 0xcda534c1f904f1) (w 0x85c2e64a6b854e 0x1d3e3c4874e94db 0x1c62537c66f0669 0x29c637787198f0a))) (q (q (w 0x14aa381c7850e05 0x26a43ae4a7387f6 0x136c1e383b294eb 0xea426f4a7789c2) (w 0x29ee248852a94f3 0x78253ec77d0e91 0xebc226493f927e 0x2a0601d844894ff)) (q (w 0x136c541c4b90729 0x136a542c42512da 0x107c2924a87878e 0x2a2e0dc82989513) (w 0xca24bcc97909bd 0x25bc2cf4a8d8366 0x1d442e64a8f8bf6 0x1afe4d786be9523))))) (q (q (q (q (w 0xc2a4d7c1fb03c1 0x1efc0064a93927e 0x1451586ee8f7f 0xa9451646ef8712) (w 0x6b40064a2b853a 0x2a5615f830a835b 0x211254bc2bf0699 0x15f254cc8430aa6)) (q (w 0xf1c1d8457d8b1a 0x271e4e385689537 0x113254ec4630ad9 0x1cf43b24a9f8086) (w 0x2a8624884da8ecb 0x110a551c4bf0c29 0x2a1c2704aa587f6 0x20ec02f87a2950f))) (q (q (w 0x197632e81aa954f 0x2aa60b689110ad1 0x29ec290811f0a5a 0x2a242954aab8922) (w 0x2ab615f861a9513 0xc12557c5a50afd 0x1e243494ab18566 0x2ad647d85689567)) (q (w 0x144455bc9db0f1d 0xf8c3774ab98ca2 0xf142d543dd87ba 0x15ec30a43e3879e) (w 0x148402184069577 0x18443154abd8a4a 0x267c1ba4abf85c6 0x173c199860a933f)))) (q (q (q (w 0x1cae559872a9583 0x11ce23d84730ddd 0x1d8c23dc7930ca1 0xf8409285149567) (w 0x246e48d872c9587 0x2b1617182eb068d 0x149a563c12302d9 0x11240208ac9884a)) (q (w 0x2b2e1fe807d04f2 0x2b361ca84870809 0x1862567c3af09c1 0x29a413e4ad180aa) (w 0x2a060218a8094d3 0x15a23c7c78f0ca1 0x1c2a569c513131a 0x141f586630dc2))) (q (q (w 0x2b5e15f883c95ab 0xfc456cc5e70bad 0x2b76494863a95b7 0x1cea56fc5b10642) (w 0x2a7446a873b8eca 0x1d963d084630326 0x185a570c3ef11b1 0x12ac4c94ae3857e)) (q (w 0x6143fd49938356 0x19c633882f495cb 0x2b9e2b689d70869 0x2ace21d8ab30e25) (w 0x20f2574c5330fbd 0x24740b64aeb8692 0x2bbe1a7834a95db 0x247a578c9ad05e9)))))) (q (q (q (q (q (w 0x115c2fa4af380c2 0x269e4d3816c95eb 0x2a5a57bc17f0ff5 0x114c2b64af98466) (w 0x1cd4230856c95f7 0x1e2c298878d0712 0x1b8437b8651156a 0x39c07080050cc6)) (q (w 0x11864238813107e 0x1e3439a84570ad9 0x2ad257ec6510f16 0x7e40f04aff8a5a) (w 0x2c0e3c4878e9603 0x1c9a582c17f0f81 0x132c3cac6510f2a 0x2c2648e88e8960f))) (q (q (w 0x1f7a585c7fb107a 0x2c3e2998b0d86ca 0x17d2588c1851569 0x1bdc1c44b138e76) (w 0x5d408b87c08def 0x189c30a41018202 0x2c2a58bc57b162b 0x2c663fd855702fe)) (q (w 0x14c456a891b0a2d 0x1b8438e848315a6 0x35c06a80050cc6 0x13ec3e08b1902fe) (w 0x1704409883f09b6 0x4c42a584c30942 0x1f0238ec83d0ff6 0x1c7406980f51632)))) (q (q (q (w 0x166a38ec0270862 0x1f0231ec5b10c7a 0x13e426d8ad381ea 0xafc006871d09c6) (w 0x205431386190582 0x24ac31d471d8bfa 0x2c6e42585b10b36 0x2c6a364c8d10d91)) (q (w 0x234618b84e1072e 0x1f0446880b701f1 0x186441d84e309f6 0x234631386150ae2) (w 0x135c1cb8a411635 0x112402c81709637 0x1d742fa844f0aca 0x1cf43a386990f1a))) (q (q (w 0x177c2d889190b36 0x2c6c3fd854b1096 0x135c26d839701a6 0x189c30a857111a2) (w 0x166a34cc8450e3a 0x1b3c17a471d92e2 0x1d84074830d0ec6 0x22c2fa87fb0226)) (q (w 0x212c23785b1011a 0x22e14d85df089e 0x1f02046c0b701f9 0x25a40588b190116) (w 0x1fec0748815001a 0x1e840c1890c8117 0x113c3fd808b00f2 0x284c421883b011a))))) (q (q (q (q (w 0x60c2308b0a8117 0x9c03c87fb0f42 0x22c16082bf001a 0x12841c888150c32) (w 0x113450986271086 0x1a6454c83b50886 0x64457e408b908a 0x138c27d87c10aaa)) (q (w 0x25bc2cd408d89ae 0x16c422b871c88c3 0x1b3e39e87268d33 0x1a6238ec0e9160d) (w 0xe7431386150ae2 0x8cc4b446998bbe 0x1a6634c88428e4f 0x1a6231ec63d1095))) (q (q (w 0x22c42083b3011a 0x1e5a045c84b108a 0x236328833b0cde 0x22e045853b0a41) (w 0x22e04585d11629 0x2ad234cc6ed0da5 0x23ec2b346d38322 0x159a468c44f0e8f)) (q (w 0xbe24b7c5f50e76 0x2c5c04549718d32 0x2c1e1d984d68117 0x5ba585c3b50885) (w 0x118c0c1856b1222 0x1e43fd87a10262 0x20542248059001a 0x15a258cc83d0a96)))) (q (q (q (w 0x115c2fc4b1b95ca 0xf43938234963b 0x2c862f38394963f 0x15aa045c8490116) (w 0x29d42634b2395ca 0x29d622b839d0bea 0x15b418680d30201 0x1c9439c863b0992)) (q (w 0x17d43b087630efe 0x29d44208b0b089e 0x12dc25888431426 0x16c42f383950912) (w 0x22c23885df1092 0x2102080c54b1096 0x284c2d88a7511ee 0x152c23885df102a))) (q (q (w 0xe542448843091e 0x212c04588490842 0x3a40b641018202 0x29d458588408eff) (w 0x10842138a130b62 0x123442183950a9a 0x212408088450922 0x212c04584710bbe)) (q (w 0x15362d8859a8203 0x132253ac2010611 0x1fea592c7371346 0x2c9e5098b119622) (w 0x16a2594c0b90609 0x1bcc1c44b2b83b6 0x2c6e39a8b1a8de7 0x2cb60ed87270589))))))) (q (q (q (q (q (q (w 0xec2597c8491641 0x17742d3800d07fe 0x2cc60d982550b7e 0x6fc2d482b503bd) (w 0x2cb42d44b338b7e 0x159a596c1b50af6 0x2c643c6844f0e6a 0xe5c26387270e3e)) (q (w 0x2ccc59681ff0b5a 0x17742a58849102a 0xec42d34b198af6 0x115c4b785af166b) (w 0x23dc58c4b379082 0x152c23885df166e 0x12d430b8a131086 0x2cbc24784891662))) (q (q (w 0x2124080857b0116 0x5d42b64b19902a 0x1e34227815f0e6a 0x1c7c2248041006e) (w 0xe5c2638b1f001a 0x177459681ff0b5a 0x15ec59988f70af6 0x1d8c39284c68e3f)) (q (w 0x17d42d68761072e 0x2cd42d785bf03fe 0x1f7c38f884108ae 0x185c5988b190a66) (w 0x12d425988431426 0x2cbc2478489096e 0x11c42ef8849102a 0x152c080857b0116)))) (q (q (q (w 0x169c47885ac8e3f 0x149c020800c8e4b 0x10842ee842b092e 0x21142bd848d072a) (w 0x40404588150e3e 0x2c0c36b408b9092 0xd2236bc3390203 0x2c143fd471f85d6)) (q (w 0x1d8640a800d01e6 0x1372478c1310675 0x4c428a44dd872e 0x110c23288ea91ef) (w 0x166c1cb84d71282 0x19443c8877d0e92 0x175c2b885db1092 0x22c424839507e2))) (q (q (w 0x138407a85049607 0x152c5814b0589ae 0x1bd637a83889607 0x1f0258cc3f50a41) (w 0x15c430a4b1f8642 0x1d24487859b0c3a 0x1e443c6877d0ef2 0x212c32885b10f16)) (q (w 0x1d7c3fd4b2d8a96 0x2c1c22b84e30ebf 0x16c42a58b031082 0xfd452b4b039096) (w 0x2c2c2328764965f 0x2cb23b2c84b07e2 0x284c3b28841073a 0x2a6442188451096))))) (q (q (q (q (w 0x21145818849165e 0x1d964248395165e 0x18d254cc2490bc9 0x3cc3e04b03920e) (w 0x2c2e27184f909b6 0x20f2596c8fb0ad5 0x2c360988125161a 0x1c4c3b1869702dd)) (q (w 0x29c65388388965f 0x27642b64b31890a 0x1cb639e872c93b3 0x1e2c3c687351645) (w 0x50c295478b8ca2 0xd0c046883c9667 0x176c295820d023e 0x24b44254b378536))) (q (q (w 0x2cee06684c09673 0x1f02080c101066d 0x13043ef80cd15be 0x284c588852d0a66) (w 0x101256fc7651096 0x2cf62ec85d7008a 0x2b7e3b2862715bd 0x1fec41e8b0d0201)) (q (w 0x193c1a78b11161e 0x12ec25c86190536 0x1d940458adf09c6 0x2cfe2a6884a95bf) (w 0x2b4e520832115a5 0x2b7c26b83970c79 0x1d9431386150ae2 0x18ec47083749683)))) (q (q (q (w 0x1f041a783210322 0x138c25c89030c9e 0x2b7c31385b11682 0x1d941c8808b1092) (w 0xfec59b4adf9096 0x1f7c0c68ae69683 0x21040ac839d08ae 0x149447e864f07b6)) (q (w 0x22c29d84c10a42 0x21144218a131096 0x2cc20acc76515be 0x10d405385b508a2) (w 0x1c4c26584c70b36 0x1df43b187230e92 0x19441ce87910f26 0x211c41f8b3707b6))) (q (q (w 0x1c4e42284a10bfa 0x5663b2862702b1 0x1c8e46289e30e91 0x1c4c4204749967e) (w 0x185430c88fd0ae2 0x56427184bb0972 0x1d94425808b1086 0x2c1a0accadf108a)) (q (w 0x5fc469471391fa 0xe5c27080d30ff6 0x1f041ed811f0e92 0x12e448185210a4a) (w 0x2104583845709c6 0x21140ac83911092 0x18542b8876515be 0x2b7c422808b1682)))))) (q (q (q (q (q (w 0x12fc38947498c32 0x21140ac87490976 0x56652e876515be 0x1c4e3288ab70a25) (w 0x1d2619e82510469 0x284c3b1c5af0c69 0x113c2b64765966a 0x1e461d784d68efb)) (q (w 0x2ba23c9cb1702b1 0x2ec058856702ca 0x1de43b2800d1616 0x2314386878d0e6a) (w 0x212440a8725072e 0x185430e884108ae 0x279440a861b0e92 0x107c1f88423108a))) (q (q (w 0x21243c9839507ea 0x15ec2eb804507b6 0x566045815913a6 0x15f2386c0b11405) (w 0x69c164457d8352 0x77e0d181de8593 0x18aa0f2c1a303c9 0x6a42c0462b8b26)) (q (w 0xb1e0d382c68b03 0x8da11ac1a50469 0x69411d4237834a 0x8e60d282388477) (w 0xb120f1c1a303c5 0x16442f542c5834e 0x16f62c785bc8bd7 0x296a2dfc58f0b7d)))) (q (q (q (w 0x69449147498b26 0x1e362c98abe8ecb 0x189210fc19d043d 0xdec1d346258b16) (w 0xfb61be83ec874f 0xfa21f5c37d07d5 0x67411043e986fa 0xabe0cf82ae8443)) (q (w 0x12120e8c19b03a1 0xdfc240448586fe 0x120e1bf84828903 0x75210ec19d0439) (w 0x66c0e941d58336 0xe961bd83a483a7 0x15da1d1c37b0745 0x6842ba45778342))) (q (q (w 0x15e60d085788aeb 0x283a3c9c55112e9 0x155c474481581e6 0x248e2a8893891d3) (w 0x2b52156c19f0559 0x674517493986fa 0xf761be83dc92eb 0x234a239c37f08e5)) (q (w 0x6bc17d48d38aa2 0x197e32f800485f7 0x12331c6630009 0x196400246578cae) (w 0x1632d80048cb3 0x6aa32dc69d0355 0x1a840d5469d8d3e 0x1a8635181aa8d3f))))) (q (q (q (q (w 0xb6a0d5c6a50355 0x1bc41c442db8d8e 0x19463cb86508713 0x1a3216dc78905b5) (w 0x1cf4347468d8e7a 0x1a1637686848d1f 0x1be2351c7850e81 0x1e1433d46a58f0a)) (q (w 0x1a1e3c286868cf7 0x1ac2354c7850d51 0x1e1c38246b18f0e 0x195e3c386568d8f) (w 0xe2234ec7870d39 0x1ddc33a43898f0e 0x19663bb86588ceb 0x1bca34fc7770d3d))) (q (q (w 0x1d6c00246ed8eee 0x1a863ad86a0800b 0x1c22378c7330dfd 0x1ccc38d46f38e66) (w 0x1bfe39987308df3 0x1bd232fc7330cbd 0x1b8433c46f58e66 0x1a0637086808cf3)) (q (w 0x198a357c6e10d5d 0x68c00646638dc2 0x6c60d8800c8347 0x320d4c1a90019) (w 0x69c00641a5834a 0x6be0d7800c834f 0x32370c81f0019 0x20c400647058ff2)))) (q (q (q (w 0x1c6e41c800c8e13 0x32398c7dd0019 0x1e7c0064733906a 0x2600481be801b) (w 0x15da005c00b037d 0xe042ba41bf8702 0x15de1c085788aeb 0x15d20dfc585037d)) (q (w 0x16142bb45758b0a 0x15e62c685808aef 0x1dfa2c0c4b50f19 0x156c38e473d8ab6) (w 0x1d064e489628e3b 0x69a3adc3970885 0xd541ba47778012 0x126405f86168eff))) (q (q (w 0xd2412882388f0b 0x1c05e8787869a 0x1e3649386e28f13 0x1322362c65f0d89) (w 0xcda3cbc6391356 0x2a8a3cfc3550246 0x12d430d47dd8966 0x2cbc21d47f98c2e)) (q (w 0x20c60b787fa903f 0x110c41ac03f0811 0x4ac3fd48398896 0x26ae50885f892c7) (w 0x8e24e4c78d06f1 0x7cc33249e39386 0x280e13f837693cb 0x23861bc88e10c75))))))))) (q (q (q (q (q (q (q (q (w 0x283e004800b13f1 0x1492517c0f713f1 0x10d252dc11f08e2 0x1bac1ba4aa3872e) (w 0x1e5e06e8796956f 0xdd255fcaed0ff5 0x5b43fd4ad58f1a 0x2b9e1a788e695bf)) (q (w 0x11c42848aa309ad 0x1e5e18b87969547 0x27e2574c03f13f1 0x10c585c4db016a) (w 0x121c58bc5210a4a 0x2cc654089f8965f 0x2cd633187010749 0x136a59bc11f0a4d))) (q (q (w 0xf8455c4b3f88e2 0x283e4248a0e9573 0x120a5a0c18d138d 0xf842884a7194e2) (w 0x2d1600b83a69687 0x115c5a3c437118a 0x2d2e22b87469693 0x2d362a285470729)) (q (w 0x26045a7c4571645 0x15c43054b519232 0x23142cb85f496a7 0x1c543ae85c91692) (w 0x1e3c48c89270e9e 0x177c045884d07c2 0x2cea5a4c4e909ea 0x2d125aac6270912)))) (q (q (q (w 0xe2421b84350df6 0xdd25a2c4f50abe 0x24243fd4b578322 0x1824166837496b3) (w 0xa3c0d586210636 0x2a8c37a8967051a 0x138c50984f50ac2 0x2d3c298852f16b2)) (q (w 0x260438a892708ae 0x1db432886eb1232 0x211c41f881302a6 0x2d3e0f481aa9547) (w 0x137c26b80b90939 0x120c37c874296b3 0x23fc4264483837e 0x212c5a283ad07c2))) (q (q (w 0x28442fa85af0b62 0x2d2448c847b0e2a 0xe2437d855f09d2 0x14c441f884709ea) (w 0x2afa5a4c5df0a5e 0x175a285c50b014e 0xf844268abf8af6 0x211c4258b4507b6)) (q (w 0x13a42978531107e 0x211c2858a7096b7 0x258c331450b907e 0xe7c28585170056) (w 0x22f41f088c5086e 0x16c42fa85fb0492 0x276c38a8a1116b6 0x204c3c7891908f6))))) (q (q (q (q (w 0x1bdc2af856109d2 0x211c27a86ed0eaa 0x2d242978531107e 0x2d445518a13109e) (w 0x18ec16a86248493 0x142e22b875e85ab 0x122430a42498492 0xb5431a475f8c4e)) (q (w 0x258e07a84de85ab 0x185a551c3ad0b55 0x76c1844b498c52 0xdd4507830d15a6) (w 0x2d6e1a7836906ce 0x10d25aec60d1609 0x198a5afc4150822 0x10e421a802f0026))) (q (q (w 0x2d8e18f81aa96c3 0x14e25b2c421080d 0x142a397c6ed0e5e 0x2b42404b679426) (w 0x2c2a056c6070c0a 0x149420083f51206 0x27e2585c8490a42 0x14842938493027a)) (q (w 0x10d401783ec96d3 0x10044fc4b6b8872 0x2dac00083a696db 0x2d1437d870707da) (w 0x13c427a83890dda 0x2da43ef43ed8abe 0x124c5b683ed0a6e 0x20fc42385c11616)))) (q (q (q (w 0x211427c87c10986 0x34c56f43ed8a5a 0x182c2e3808c95bf 0x20f45768b610556) (w 0xe5c4fc81430ff6 0x124c08f8adf09be 0xf6c290852708e2 0x20fc42386f7168a)) (q (w 0x138c261852d1026 0x157c2b084f109ea 0x54c3b686510d36 0x8722b0c9190e2a) (w 0x182435881ab0546 0x1bec378802d047e 0x1734238862d0b76 0x17d42fc8437168e))) (q (q (w 0x103420d8411157a 0x211c1f6884d0ac2 0x13d426184311026 0x1d3c0a9876d0abe) (w 0x284448c87150f1e 0x14b45b3850b08f6 0x2a62151c249108a 0x16c42fa85fb0836)) (q (w 0x20fc42385c107db 0x171e1cb84de8ac3 0x1ac620d84110b91 0x17d42fd85e3169d) (w 0x2b4310862d0b3a 0x1ac437a88270e32 0xa8c2b0884d0ae6 0x29f43b6874f1422)))))) (q (q (q (q (q (w 0x211c0a9878f08f6 0x2d9c2618813107e 0x157c27884f50492 0x124458b42a38a16) (w 0x2c2c151884e9617 0x14b45b3850b09c6 0x135a124c249108a 0xf4c26b42a3875a)) (q (w 0x142e0ac83ad11fe 0x29ea124c24916a1 0x10042934b17827a 0xb8c3154b458286) (w 0x2d463868118969f 0x2d862d683c90b51 0xd22592cb250ad1 0xd545a04b67827e))) (q (q (w 0x2afc20f8b3c9683 0xb7c1634b698af6 0x5b25b5c34d0696 0x4ec1a54b6d8d9a) (w 0x27e25b8c23316df 0x3140604b7381e6 0x1014003849896eb 0x1e2605f878896ef)) (q (w 0x2de61c683ad16b1 0x149a5bdc0d3167d 0xafc1814b7d87b6 0x150429e839496ff) (w 0x1a7c359821e9703 0x1ace22b8b2c843f 0x16a25c1c2ab0c11 0xb741644b8583be)))) (q (q (q (w 0x2ad25c3c30b0612 0x10944654b8989c6 0x40c0b848cb8972 0x4e42924b8b8112) (w 0x2b661fa8ad8971b 0xd1c1a580bb058d 0x54c3b68604971f 0x2e4e2d785a69723)) (q (w 0x46a5cac2bd0615 0x263c2894b978042 0xd9c1b48a0e931f 0xafc1148346941f) (w 0x2e6e24b861a9733 0xe525cec73b0ad5 0x14b459b4b9f884a 0x2e8615f8348966f))) (q (q (w 0x1d6a3c2c7850c29 0x1ca4263851107b6 0x5a43fd475b9352 0x1b3c39684c90a26) (w 0x2e8e1d785a682d3 0x2ad25d2c4b111f9 0x5a623c891902d2 0xe525d3c0591061)) (q (w 0x47c4184ba987e2 0x2eae12a82349063 0x2eb61ca881513f1 0x27e25d7c0790899) (w 0x1c0c1f54bb180f2 0x1440ae4bb3904e 0xaa43314bb5832a 0x1c04305883b004e))))) (q (q (q (q (w 0xe8c23880f50ec2 0xeec00e84d709be 0x20fc2cd859d072e 0x2c8a154c8431026) (w 0x2ba42254761889e 0x2e9a574c3af132a 0x1cec2fc4b23823e 0x2ee65c08526976f)) (q (w 0x138406981710ff5 0x1a6c394851108e2 0x2bdc2b4873f0e6a 0xfc402c89030f82) (w 0xebc4ca844b07b6 0x138c12488411092 0x131c00d83a49777 0x2e426f43a58992))) (q (q (w 0x2ef63c883af15d2 0x2d625dfc4e30e8d 0x11225e0c38d0752 0xffc2ee8bc3807a) (w 0x2e9625c8ba4978b 0x9244208bbb1779 0x122c5d88a169777 0x2f1e1d7879116b2)) (q (w 0x1fec56780d302e1 0x11945d883950916 0x193a5e4c0591092 0x2efc5e34bcb8b02) (w 0x2eec22782491082 0x2dcc3e04bbf908a 0x2f3627184f909be 0x2efc53f83ff0e8e)))) (q (q (q (w 0x21041d78bbb089e 0x1f023a3c8450492 0x138c27c8bc1175a 0x2f1456d8ae50ad2) (w 0x15fc12488411092 0x26043b089191302 0x27e23a3c7471232 0x2c8c2934761978a)) (q (w 0x23ac2ed4bad87f6 0x2eb44de864508ce 0x2b942b5873f0d36 0x26542278a7f1092) (w 0x1d1c124884107f6 0x8d452c89f8975b 0x175c2ee8255178a 0x2b945ce4a5987f6))) (q (q (w 0x177c42585b10bea 0x15fc2eb8a59089e 0x21043a383fb175a 0x1d6c58d47478492) (w 0x1d6e124884108f2 0x149c52cc0bd1661 0x26f458dc3fb11fa 0x21141fd84430756)) (q (w 0x210442788490eb6 0x1dea3adc8430492 0x11c408f84c7174e 0x1dee1fd88fd0a4e) (w 0x2c6a3adc8d10eb5 0x23461fd85d70c8a 0x234422785b112dd 0x21141fd85d70bbe))))))) (q (q (q (q (q (q (w 0x1d6c425857f02d2 0x21043a388431426 0x2b3a0b4c84f0492 0x27e40ef848701ee) (w 0xf4c1f783fd072a 0x7fc4248bbd132a 0x1d6e06380c08e8f 0x1c92468c43d0a41)) (q (w 0x2cc65de896f87a6 0x2e761d78ba31092 0x2e8c5ce83cf0e49 0x15a25cec849075e) (w 0x2e745934907920e 0x5a42bc82491082 0x7437d83a2964f 0x117430f859d0712))) (q (q (w 0x18f459c85b108be 0x212c124883f108e 0xe225cec15314fa 0x172a5d6c6fb08ba) (w 0x6ac2f185f7047e 0x18ec2ce86f503d6 0x117c22e861f0c42 0x20fc4238b390b62)) (q (w 0x1de43ae85731026 0x1d3c0a98a7d124e 0x159a5ddc84b0f1e 0x2efe4938735173a) (w 0xe8a5e0c3890df5 0xaa400e856b175a 0x211c31e85b10b3a 0x1cd44258249107e)))) (q (q (q (w 0x54c3b68a7d124e 0x1f0427884f509c6 0xaa62618bbf09f2 0xaa45098bbb0acd) (w 0x212c2b989270e6a 0x213c0b4884d164e 0xaa61c6854882d3 0x2c9e146828f0cc9)) (q (w 0x16de2db81c70b39 0x11225d6c0e902e1 0xe525dfcbb107b6 0xeac4fc8159091e) (w 0x107c54141599092 0x1fec57b8aaa979f 0x3d451787c107fa 0x28be06982491082))) (q (q (w 0x1c9424a83cf0ec1 0x21242bd850b11fe 0x2b5c30c450b875e 0x1fec3138af711d2) (w 0x34c07a8b050f82 0xebc3c88acf079a 0xe440ac87248ec3 0x5662bd8849071a)) (q (w 0x1122555c0bb0a49 0x2ec44fc8ad787fe 0x125407b84da95ef 0x125c0a0852a97a3) (w 0x2ef4227878a97a7 0x92442084e31426 0x23661f888d897ab 0x167c0b881cf00e9))))) (q (q (q (q (w 0xe5c3fd883b004e 0x135c06980f516e6 0x2efc28841cf89b6 0x1a040e78471092a) (w 0x118c22e87a10dee 0x211c3c5844f0aca 0x13c442585b1107e 0x2464396866d09ea)) (q (w 0x13e43e0815314fa 0x92442084e31426 0x298458541cf97aa 0x21123c5c8491176) (w 0x138c509878b039e 0x5a412488411622 0x73e1f8844282d3 0x1e2e3c8860d1745))) (q (q (w 0x1cfa530c49509b5 0x20d422548f391e6 0x1fea41ac3af132a 0x2c4656780d311d2) (w 0x20e25b9c0e911d1 0xb0c1a64bbf8752 0x2f5e14d860a97ab 0x2baa5ecc6f50ee5)) (q (w 0x2bae08f8b0d0262 0x1dea5edc73b0ad9 0x1cfc39a869b1352 0x14b458d844f0ada) (w 0x1dee124884102d2 0x2e324d4c21b0b9d 0x119c45f4b8d892e 0x2f7e258849c97bb)))) (q (q (q (w 0x5940b1810f0a09 0xcc1e68b0d142e 0x11345e38ba71762 0x2ba41d7884507fe) (w 0x193c587883c821f 0x12c425d85d11622 0x21241e689410e4a 0x113439f869b0a5a)) (q (w 0x43c4fc4b0f875e 0x14cc3ef873f0d36 0x210442281690a5a 0x2baa087c7fb0492) (w 0x1e4c41e883b057a 0x1fec3c9c16f122a 0xfc448180590f82 0x21244ca8bbd0896))) (q (q (w 0x2c461248841075e 0xebc26f80b90f21 0x2c3c5e4807e97c3 0x1c5888be1079a) (w 0x5a439f869b021e 0x211412488411086 0x1f0448e8792821f 0xfc402c87fb1206)) (q (w 0x26545de844b15d2 0x2124087856d089e 0x9244208843075e 0x113c598410f908a) (w 0x169c49387350ada 0xebc424810f0af2 0x43e42182491082 0x2c4605e80b5159d)))))) (q (q (q (q (q (w 0x10742048b0f0f21 0xf6c021851708e2 0x1a6c3948ba7089a 0x113c2b6873f0e6a) (w 0x43c08f8b1115d2 0x210c0b48845075e 0x582087c2491082 0x1f0458680c5032a)) (q (w 0x1643fd879302de 0x13044818b1e8f27 0x2ce42d8861d0c76 0xea41ca848b0192) (w 0x1e4c224844b07e2 0x1f7c296884915ee 0x92442081690a66 0x246433687791096))) (q (q (w 0x2a743d0856d089e 0x2e72064c9270e6a 0xb428b833b0c06 0x4c224866307b6) (w 0x1fec0b788e900b2 0x27c09b811f107a 0x2eec4268af70192 0x113c22f87a10dee)) (q (w 0x1cb44c8856d153a 0x24643c787350cda 0x204c41f8847124e 0x14cc3ef852f0a62) (w 0x924420884302d2 0x326422884f021e 0x2f1c22683ff1799 0x43e27183af177a)))) (q (q (q (w 0x1d742af84f507d9 0x1704087884b124e 0x2114297883f108e 0x43e124884102d2) (w 0x21241d78b790e49 0x15cc31e44c189c6 0x16c42ce4ae99096 0x209c35283a3003a)) (q (w 0x20fc4238ae90776 0x9240b4852f0a62 0x212c0a98a7d0ae6 0x43c42685790982) (w 0x92442088430192 0x169a064c845109e 0x2c0c2b6410f92de 0x2ec441887928983))) (q (q (w 0x1a941d2479380b2 0x4bc3314831904e 0xf6c28b87fb0146 0xe5c37b8793088e) (w 0x113c22f87a10036 0x15b454e84c9098e 0x1cd433686cf0e5a 0x20fc42389271232)) (q (w 0x14b412488411026 0x14cc3ef852f0a62 0x213c064847902d2 0x117c4184447908a) (w 0x246439a86cf0ada 0x92441f8847124e 0x130c50984468f27 0xec4fc40c98192))))) (q (q (q (q (w 0x124c2938447889a 0x5a429688fd07f6 0x20c61248841075e 0x1494567811f15bd) (w 0x265c591844c92df 0x25bc243839507de 0x265a4b7c3af1092 0x2f841ca83ef088e)) (q (w 0x1cd42b684e3165e 0x113c1e7896f11ba 0x15e45d185ad0e8e 0x14b442483af1062) (w 0x92442080c902d2 0x324509877a888f 0xce23a3c4471086 0x1d410d883186aa))) (q (q (w 0x5040b780e7107a 0x1a0426589f90ff6 0x112c37b872f072e 0x2c8c227841508be) (w 0x1b3c4c8856d153a 0x24643c787350cda 0x279c292811f124e 0x20fc423847108ea)) (q (w 0x32428381690a5a 0x111c42182491082 0x1a064278747109a 0x1e4c2d3861f0ec5) (w 0x15b42638415072e 0x246439a87790d9e 0x16540b48681124e 0x1d1c2bc84471086)))) (q (q (q (w 0x111e2238a13109e 0x175c2b685df1625 0x1a0658d83fb089e 0x1a044268bbb1219) (w 0x14b412488410b62 0x212c2bf80c902d2 0xe52340c84f088e 0x1a6c56f4747884e)) (q (w 0xe543b3811f12da 0xfec56c85610a4e 0x210429688491636 0x251c5e645618492) (w 0x21342b9863d072e 0x284c27a8b2f0ac2 0x924420884f0a5a 0x111c2bf884b0192))) (q (q (w 0x1a04254855f09c6 0xc6c33240c982d2 0x109c2108994888f 0x184c4ad8a0f0c9e) (w 0xe2c1c88725160a 0x17e22b0c3af1092 0x12242ef839517ba 0x28445ad87610c9e)) (q (w 0x1cfc39c86eb0d36 0x158441a844f0ada 0x14cc3ef852d1092 0x3242858169108a) (w 0x1c922b0c2491082 0xf3c3c5463d96ba 0x18f41c58835079a 0xebc42485610c4e)))))))) (q (q (q (q (q (q (q (w 0x92442080c90a16 0x18ec2f983788a17 0x26043a686e30ada 0x158648c8153124e) (w 0x2baa285c50b1482 0x20ec57686710536 0x34c56980f50ff6 0x138c27c84df0f82)) (q (w 0x92442083af0a16 0xffc55f450b908a 0x1e141c681590116 0x22e2e0857b00aa) (w 0x6fc16a85ed0b91 0x209c37a86a30ee6 0x1d343a7856d08be 0x54c3c785091302))) (q (q (w 0x22c42687931232 0x165428588431426 0x924420883f108e 0x14bc29880c90bfa) (w 0xb52045c169108a 0x117c37a87731252 0x18da0acc8fb0ada 0xc6c1ba850b85b2)) (q (w 0x259c146828f0cca 0x54c493874d0dc6 0x14c42af84f50dee 0x16c40ac85b10a5e) (w 0x14c4297808b1096 0x204c41f8847108a 0x22e06485fd02d2 0x1b6a0accb1113f1)))) (q (q (q (w 0x1fec41d816d120a 0xea427080d3145e 0x1d7c30a85050c3a 0x240c3e081590afa) (w 0x149447e83ef023e 0x1244271852113ce 0x5a429688491616 0x924420808b0192)) (q (w 0x265c52c852082b3 0x2474591463d87de 0x1e845d884970a4a 0xeac22588fb153a) (w 0x14b4424863d072a 0x210404580c902d2 0x189c4ab863d8492 0x1b6e05d89f88d03))) (q (q (w 0x12344f385250c32 0x3240b4852d0c7a 0x255c12488410116 0x56450980c90d02) (w 0x1a0639d85fa8c7b 0x22fc39dc463153a 0xff44fc47618f42 0x2ec45708395119e)) (q (w 0x1d8e424848d092e 0x279c29286db0c35 0x15f42d887610ec6 0x3240b4852d0ef6) (w 0x212c12488410116 0x284c0ac88430c7a 0x11e4264408b82b2 0x56623c84c68193))))) (q (q (q (q (w 0xd22045cae50115 0x249c511416992d2 0x18f61d488ba8493 0x1672360c6c1055d) (w 0x172a36dc1c10ae2 0x49c2894761841a 0x1dce2d785fa8ec7 0x1f823bdc0b90345)) (q (w 0xb4a3c5c53306ca 0x7bc1238419095a 0x1ff20aac15702aa 0x249c4b34157830a) (w 0x91e1aa88e683df 0x1384271839713b1 0xd32169c54f09b6 0x15ec2ee4419845e))) (q (q (w 0x1e4e27c8ab4895b 0x1e86094812d0cc5 0x1f0614082830cb5 0x204e095812f0cbd) (w 0xdd241ec5331681 0x6aa420c3510632 0x23ba140c2810506 0xb7c1a6484587e2)) (q (w 0x2440c48478696 0x1992424c85d0016 0x4fc1a5484b863e 0x12ec2588614909b) (w 0x2476117834a920b 0x1132482c57b1209 0x12c424c492980fa 0x29a40f1827c928f)))) (q (q (q (w 0x25be017893892af 0x9f24ecc5fd155d 0x14823b2c27b0eca 0x16a24fcc527017a) (w 0x26342884a0f83b2 0x1c84263498d8ad2 0x108420247218a2e 0x10da509c5dd0bb2)) (q (w 0xe342814a2393ae 0x2f6416a45018a02 0x28be16183488a07 0x29061b2813702c1) (w 0x238252cc07b04f5 0x167a470c2890b62 0x59a495c63b1256 0x2062557c163015e))) (q (q (w 0x25a45cd4ad380f2 0x76413a4adf9032 0xd2c05d834695c3 0x2d4540881895cb) (w 0x4942ab816e95d3 0x2bde1d5839495d7 0x2c0e01d89bd0a4d 0x28a608f81891451)) (q (w 0x28a43ec8139140d 0x240c528831707fa 0x27ec4ae8a4d07de 0x281a514c551140a) (w 0xff451487ff14be 0x2574526851f0a3a 0x2ec5034a298aa2 0x15f451488110c36)))))) (q (q (q (q (q (w 0x147c1fe8a4f0b2a 0x147e2a8895d149a 0x147c4068b11140d 0x257452689fb07fa) (w 0xec503451f8aa2 0x27ec58883af089a 0xd3c1bb4a29949a 0x16c423088d49617)) (q (w 0x281c01d844d072e 0x11bc212852713f2 0x257452689fb12da 0x1186231808504be) (w 0x11241d48b0300fd 0x27ec50284610886 0x21412f895d149a 0x25b4564846e88c3))) (q (q (w 0x29344fd89951452 0x1fc2244ac992ba 0x14842958a851502 0x25b4213846e9607) (w 0x11845008bc50bae 0x124c2488a070afe 0x21456489fd1606 0x257452689fb140a)) (q (w 0x2a14468446184be 0x121c52b48d189c2 0x28144fd895d072a 0x2b2605a8a0693fb) (w 0x10f426b88cb0a4a 0x293446889fd07fa 0x27ec5028395090e 0x2934232846712ba)))) (q (q (q (w 0x25745028a56887b 0x1e4564852a91a3 0x23441d484e1088a 0x10f44ae8a4d13f6) (w 0x293403c844891a3 0x124c46849fd887a 0x281a468c9fb12ba 0x1492468c8d113fa)) (q (w 0x12e429249fd937a 0x7041354b03872a 0x1b8c40689010b56 0x2974144837911c2) (w 0x10f4225805900f6 0x29344fd84d709c6 0x14942a187d90312 0x27ec26b851f062e))) (q (q (w 0x281a0c4c95d11a2 0x294a21ec9fb01ee 0xf4c528843d0312 0xff426b84e109fa) (w 0x29341d4895d11a2 0x10f4529418993f6 0x6242498a06961b 0x29344ae83fd13f6)) (q (w 0x147c586418991a2 0xff44fd84d709c2 0x292a586ca4d12ba 0x166c46d87791216) (w 0x15f43af8a010b62 0x121c26d84e30b2a 0x2032525c95d13f6 0x147c5298a4b075e))))) (q (q (q (q (w 0x281c05a80bb09b6 0x121c2928b0d072e 0x28140c48395137a 0xff41f78a4f13f6) (w 0x626526895d11a2 0x1134465803b0a45 0x2f12468c3fd0886 0xea45038395084e)) (q (w 0x29342eb89fb140a 0x232c26b4a4b949e 0x298c586c8fd154a 0x113401e8a0694c7) (w 0x121c2bf85dd1496 0x293c53184930922 0x257452689fb140a 0xd3c14d89c29497))) (q (q (w 0x1bac3b483770c16 0x113c46a87670eba 0x235617182c68ed3 0x264a3b4c7691021) (w 0x17842f182cf03ee 0x182c044856f1492 0x26043ae85cb0c0a 0x24043a7876b0d06)) (q (w 0x258410b86b90d7a 0x62c14587690ffe 0x14b42a183b70fb2 0x29744cb8527072a) (w 0x164503807d0076 0x2814221844d089e 0x202440087f7149a 0x11c453281890f3a)))) (q (q (q (w 0x280440884870926 0x292c4fd895d0922 0x1a7c383418b8b2a 0x15be2ef85f8859f) (w 0x13540c484610f39 0x27d2230c9fb0316 0x2b2c13e827f0382 0x118452e8a81089e)) (q (w 0xe5429380410076 0xe5c1d48a07137a 0x16545268a050316 0x25744fd84870926) (w 0x62c1fe8a068317 0x257452689fb0926 0x147c56484da8317 0x27ec4f385210a4a))) (q (q (w 0x2a3a230c95d149a 0xc2427081c1072e 0xc4c5288a5301ea 0x1bac47c830d0642) (w 0x64c14885fb0ece 0x1e744fd84630b62 0x18620c5c18b0312 0x15e40d480b70c82)) (q (w 0x11844de83d31746 0x2c34468843d14a6 0xebc5028acf0f22 0x27ec526818b101a) (w 0x15e4087443d92ba 0x20341d78a05149e 0x27ec2488a4d0316 0x232c293446192ba))))))) (q (q (q (q (q (w 0x281423089951452 0x62c4068a4d13f6 0x15ba230c43d12ba 0x15e448085db0eba) (w 0x7045d1828b04d6 0x1f41f183cf14ba 0x265c5038395007a 0x1134514844f00b2)) (q (w 0x6243ce8a05132a 0x29340c5880d075e 0x10f424384910926 0x2d820c4c95d13f6) (w 0xff42bc83950ef6 0x137c0c48a4f07de 0x10f4248848708c2 0x20341d7895d140a))) (q (q (w 0x6264fd8a4d0316 0x62e26b877b09bd 0xd220c4c5510311 0x1afc135443d8c92) (w 0x147e51f837688c3 0x2e7a2b7c0b7034d 0x1a7e29585270966 0x6cc11d46b9878a)) (q (w 0x185417182c48d7f 0x25e422547078c36 0x23e6248861a8ed3 0x124430a82e30c35) (w 0x25e61208a2c92bb 0x12444ae82c50c35 0x264e1168b6a92bb 0x136c54483c71605)))) (q (q (q (w 0x2a2458149f589c2 0x28060ee830893f7 0x28160d281a304f9 0x11241d7804512ad) (w 0x7fc0ef4a078896 0xce20efc5a70b5a 0x2eac2eb4a29947a 0xf4c2d54a3d8bba)) (q (w 0x292e1d785ac947f 0x1ae622686b90891 0x77a526c3ad0729 0x11c43054a4f875e) (w 0x7ec164830494a3 0x294e5c381e1036a 0x29760e681c51459 0x298e1bd8bc10745))) (q (q (w 0x99a532c76b0c11 0xa9c1794a8f936a 0x163c5d188aa9593 0x1da45674acb8b1a) (w 0x25023b4c3af14fe 0x99a581c4b1099e 0xebc2d54945928a 0xf4c1e484de961b)) (q (w 0x171e27185c6961f 0x138426d83ad13f5 0x2c4e1d684de93f7 0x2efa58dc50509b5) (w 0x24d24b6c38b12da 0x150c2934b1f859a 0x126c25985269647 0x2cc61fe8b2f9666))))) (q (q (q (q (w 0x186259cc4b30935 0x1aac0ea4b418172 0xf1c1da4b5b8cae 0x2e762b988a696bb) (w 0x2e7e2ec84210bb9 0x18e03180710f39 0x18c401805f0f51 0x2eae1ce8438974f)) (q (w 0x247a5d8c6bb04d9 0x288c2b64bbb80e2 0x48c3f34a2388ae 0x10da5dec8671006) (w 0x29bc3284bbf88ae 0x87432f86b494df 0x22cc004871a843b 0x6940d182749783))) (q (q (w 0xec0d14bc78012 0x2b945e4c27904ea 0x2f1e0058bc6979b 0x88c5e6cbcd0695) (w 0x146c259849c97b3 0x202c00487048a37 0xbea5eec80b0016 0x2fc29542fb86c6)) (q (w 0x2f965b083b097c7 0xd1a5f3c57b0b51 0x7ec13a4be985ca 0xd8c5c74beb8402) (w 0x2fbe259849897db 0x2fc611285e90bb1 0x2fce1118a670695 0x9ca5f4c2dd17d1)))) (q (q (w 0x1ee25fac20103f6 0x13e43e64bf789f2 0x2fee29987e297f3 0x10d25fec745037d) (w 0x125453b4bff87c2 0xe4424e8b1a9803 0x15cc42f4b1b8716 0x46c06881129807)) (q (w 0x30162b885ac81a3 0x284a603c35f068d 0x8bc2ee4a13845e 0x302e11681a49813) (w 0x9e413a80770345 0xc0d9816 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(4,1026919682631073931),(5,1026919682631073939),(6,80274013634576),(42,134706483552362),(49,79170139185167),(69,11677712430),(70,423370803921633306),(86,916177787583101432530488442964),(100,103367400751576146292432918),(104,455616342022563348727372857480),(128,423371354281492506),(135,1040456873416532166),(164,119859250954395),(165,14362984543),(169,3440734),(170,212523165492200682788326650029407069528578917757329434),(171,12214255649),(172,103367400751576146292432966),(180,1094478076094660746),(196,95),(197,972895730300936330),(209,11208376458),(210,11476811914),(211,12013682826),(212,15234908298),(213,14905419600110310195234),(214,11342594186),(215,11611029642),(216,12147900554),(223,194621209362531),(231,1058460275534569670),(232,10846928735012546469894),(233,10847144907794660253702),(234,10847144912192706764806),(239,1040455772025569454),(240,126455515512999),(241,126456052383911),(242,126456052433063),(247,51682415607840),(270,1338782648789837784812605715595270),(271,2150183021712667094620374800023562),(272,10994736881380184383498),(282,837765199746654346),(283,1053944579064430763),(284,1053937981860438154),(285,1053944578930204810),(291,423370803787333661),(292,56631157784632),(320,14905419600110645796898),(337,1040450275608510665),(340,995415378108162204),(342,282280554095039643588122443794),(343,11289920815357093109778),(354,837769598330101906),(355,1089971177462849682),(356,1089973376486105234),(359,12212194965348715659298),(361,64987511112381206024683534),(362,13873626945170107465812),(365,126034796609696959604080660),(381,842274847426207917),(452,14499591248083033849922),(455,15369707734),(465,12027664488512367419398),(466,6937391252185562137352696987500616),(467,12027736550504451858438),(494,2028466290842674116885172300431366),(497,127007620407462),(500,12175256455500821782538),(501,12175328513094859710474),(502,7464189208565672839403260449718338),(524,1058448728716075162),(542,121508585685146),(547,15089887043596184780834),(560,3837283081693209870350),(569,2028466291749516060052333485178886),(573,3473502),(576,12470404365078758055954),(577,34458149440711615975153682),(578,12470512453668838203410),(598,1094503917571096746),(606,119308287082633),(608,4280113051144815247392),(622,972895731106103367),(639,842274297670213779),(640,14564376728),(641,7626468292737746201264895734382658),(645,1693410638590050357),(653,1089992620019769490),(655,2213875027614258954266),(678,196819494387782),(688,51682952544288),(695,12013723786),(698,194620672491619),(699,194621209395299),(700,16242262243),(702,15705358563),(703,16242229475),(704,16443400371),(731,1612345298024587305),(734,15638249640),(735,15638003880),(739,118207567044679),(754,269902968788159846498022473772),(757,130307833036972),(786,1675403390463148084),(789,134706416484532),(798,8966104026902922125513),(808,3539038),(809,14351864145614343323654),(810,3837319114888812216342),(811,14499438098204019736582),(812,14647012050793696149510),(813,14315123789751604543522),(814,2312442300355490579888528234397714),(815,14942159955973048975366),(816,1035945575932575886),(817,15089733908562725388294),(818,15089887040847405711394),(819,1094495670428688586),(820,3449143),(821,202863653814304),(822,3514655),(823,3547451),(824,423369154989801494),(826,3252489),(828,3350797),(829,3186959),(832,194070782279728),(833,3514641),(834,3547409),(835,3186967),(838,3514649),(839,3514653),(840,232747236229651964539936358414),(844,3547447),(845,3547423),(846,14499591230488700059682),(847,8412701700842472407194),(848,14794739135668052885538),(849,3187043),(850,3187015),(851,133606032556210),(852,3186983),(855,3350823),(856,1630361895557636173),(857,51683221168160),(859,1026937277300465809),(860,8412701699742960402574),(861,2482270),(863,1053944578863079562),(864,14352080331592878678034),(865,963869287847886934),(866,11326598117525976858630),(867,3219787),(868,2892087),(870,1292584776276508704),(871,3514711),(872,1292563883072208918),(873,51683221241881),(874,3383611),(875,423371354281426970),(877,1612413472376422503),(880,9799024707),(885,3547457),(886,14647165200672710262850),(887,2028448957264014187361744988487686),(888,3318087),(889,3318091),(890,14942313105852063088706),(891,15052993570294320398402),(892,3318099),(894,175925618925600),(895,3318109),(897,3187019),(898,9799024670),(899,8966135548799832473746),(900,126453636218982),(902,116560246309013),(905,423388948615282714),(906,3514703),(908,3187027),(909,133050705985650),(910,396364600662482975),(911,1103484725191131290),(912,232760233695066539720165605402),(913,197367639392326),(914,1040456873416392902),(915,1094503914618118315),(916,3383643),(917,2842911),(918,3514715),(919,247616118703174372530829410332),(920,85771705991196),(921,128652659474538),(925,3837346154078292672529),(926,10551929453568162258970),(928,963872580207853600),(931,1067478470241165512),(932,134706416525492),(933,3481959),(934,3449209),(935,3416427),(936,3481963),(941,64383048328715367900954771),(943,133605831139541),(944,1630397080600928354),(945,104575551798932480008347677),(946,8633913992245169733770),(948,8523422700980246069390),(949,3416435),(950,3449203),(953,202325776531504),(955,8412526043962317013138),(957,116009685147786),(958,1585381974108471328),(959,1441184320109936669),(962,9003105606939157643476),(963,8633918497494601515146),(964,1053958323832209555),(965,6973711533054328791094),(966,2629726),(967,3407966),(968,1040450275608510671),(969,51683220783129),(970,2809950),(971,35062317153074704929972249),(975,1414162721943052317),(976,123615100291544634567647238),(991,83572682735640),(992,14315123789751940145186),(1006,133605831188693),(1020,133605831123122),(1033,122407096840658888262115334),(1034,118211795427475),(1036,100065357152310),(1038,102264380407866),(1039,232756606401022273084432007182),(1041,113259496685646),(1043,14315123807345938333762),(1045,119856566452314),(1048,1414162721406165018),(1050,70730683825120790760251596),(1052,8634058125577939419334),(1054,3468397761805957857309),(1056,1441184319908610073),(1058,1058459725644292241),(1059,102816485294234),(1060,819754099772031030),(1061,15089887043596721684514),(1062,986391685037899933),(1117,1094495120471548102),(1118,1639370194860736556),(1119,11678122033),(1120,114363101986887),(1121,1504246261309063238),(1122,183623744045126),(1123,196819561537603),(1124,196819561537571),(1125,125359158403281),(1126,96722109052197495193927712),(1127,113813011112078),(1128,68916852369334729495330955),(1129,3246987262537337356310),(1130,1103514961828012178),(1131,11142049619144025038865),(1132,1058459725644046478),(1133,3383655),(1134,3383583),(1135,28411970586423007132172302),(1136,463919143889264672),(1137,126454038577241),(1138,126454038601817),(1139,51681073430560),(1140,10551947470165694996502),(1141,95668988412047),(1142,846779546229465235),(1143,932357836364963985),(1144,11584965138294637936671),(1145,194067560792096),(1146,157783677075488),(1147,104575551798932479471476767),(1148,1094498968963571890),(1149,2891870),(1150,1058466873409683663),(1151,1094503917638443206),(1152,3383599),(1153,1026940026482163865),(1154,1094503917571219669),(1155,1697908742739918880),(1156,193519952723999),(1157,100617260548153),(1158,51682952740896),(1159,206715971493976),(1160,2892063),(1161,13023824671998182866958),(1162,86441664500191847218667534),(1163,1094475876802961555),(1164,3506270),(1165,2842718),(1166,1058449279075868826),(1167,423355959239426062),(1168,17594266599438),(1169,1288079525166702606),(1170,73450766883216111613165715),(1171,3383390),(1172,932356186829086859),(1173,3837386686476415598630),(1174,63778587394136),(1175,126453501706321),(1176,9664339998),(1177,16309330098),(1178,2028448957264014187371642338213922),(1179,63777983365176),(1180,262466865186225991416331452422),(1181,3023121),(1182,1914086473058533414),(1183,8486326530506415726742),(1184,8412692695292820635790),(1185,1026940026280878283),(1186,1445681871819456550),(1187,981904030141407378),(1188,269902968788123804504984715298),(1189,184175177629744),(1190,56631157719088),(1191,1058448728514674830),(1192,15704342561),(1193,11142297321521979711530),(1194,1094477526137757846),(1195,1035927981598785678),(1196,1094478076094898346),(1197,1040440377856114857),(1198,73450582456316567458594962),(1199,11142315338119512449038),(1200,91280762353385084899541006),(1201,972895730301067417),(1202,1657373596508954672),(1203,1855534728892252192),(1204,133603213598858),(1205,170427993702438),(1206,8634058129426230091926),(1207,262466865186225991416331493382),(1208,1950088878576943126),(1209,11179150264627227738126),(1210,2170465435547780508135207559380998),(1211,2629947),(1212,16616688737389691836617105506075492358),(1213,1044962122311065775),(1214,102816283861146),(1215,117657543196758),(1216,3514721),(1217,2892097),(1218,3481935),(1219,2744623),(1220,14631485535),(1221,86322065391674),(1222,28413151371729298268962848),(1223,11621872155385632800794),(1224,3416379),(1225,73146911988719982226849931),(1226,1040449725382910154),(1227,120410416455834),(1228,3481903),(1229,1445681871819423758),(1230,3383607),(1231,522465939313590304),(1232,2629943),(1233,3449175),(1234,2810143),(1235,232759326963731751916523438102),(1236,13355924648406880313355),(1237,233653469315120),(1238,2547999),(1239,126456253759655),(1240,117659959255191),(1241,423364756406321166),(1242,3547439),(1243,2810191),(1244,117659958689849),(1245,1040432131183337622),(1246,125359158419656),(1247,117659958714422),(1248,2892119),(1249,103366643826827),(1250,1589797059895279630),(1251,3468402265405652336672),(1252,51680804995104),(1253,986407080079573139),(1254,100615381467274),(1255,1058448728581857446),(1256,1062978718233223343),(1257,1094504467595583658),(1258,3383631),(1259,2892111),(1260,124807925784691),(1261,3416411),(1262,968388282987126926),(1263,2744607),(1264,936862535235518608),(1265,70729097265498520043225259),(1266,123616539322239865447612450),(1267,990912328639307915),(1268,1040432130981970062),(1269,64685206127272410331078795),(1270,8929260079443331440723),(1271,1035930179346415677),(1272,1089973374874959933),(1273,196819494158374),(1274,8412701704141543784598),(1275,28411823012470417455759374),(1276,120960977551507),(1277,69823878784448976383066262),(1278,1026941125658214554),(1279,1053905541636317214),(1280,1040432681274695830),(1281,175933739204640),(1282,96217066487946),(1283,64987437582166171482964107),(1284,16309330130),(1285,842269899086741643),(1286,932347939015483531),(1287,1044962122311000233),(1288,3481969),(1289,71032730812578761746538634),(1290,129206173802669),(1291,14295900304),(1292,8634058125027579117706),(1293,6494024117452704669832),(1294,8634062630277010899082),(1295,8486484158686758821927),(1296,3039543),(1297,3468384246060279922702),(1298,113812742193233),(1299,102816753819802),(1300,1364623676401860634),(1301,16616688732438838669006218255830958086),(1302,2028404384168011861222355525255174),(1303,1094478076094660755),(1304,206723823337528),(1305,1693416687716180024),(1306,129207784136843),(1307,11142315338119445266446),(1308,226503422246944),(1309,2213825487468602064910),(1310,8670987639222433071242),(1311,1040450824424702118),(1312,8117409653533988520083),(1313,1058466322848465038),(1314,129207784038539),(1315,175925551824928),(1316,202317119217681),(1317,1040455773166624934),(1318,8523422700980582056135),(1319,8523413693780991590574),(1320,1666447868322136114),(1321,73148498426729119146492050),(1322,13651108582383788974135),(1323,1026941125658230984),(1324,932341891634348177),(1325,120960976576539),(1326,17115838850114959986196219847254360074),(1327,990912328639144083),(1328,1094493471136465043),(1329,247614002861602096447494873094),(1330,1878064824006098994),(1331,103915594293390),(1332,96218677321870),(1333,11585073225236054728730),(1334,13355929156954310008879),(1335,423371354281492522),(1336,2312442308819152052944432278290450),(1337,1058466323049865370),(1338,824256049930616982),(1339,1035946125889749142),(1340,972895730905194646),(1341,1094495120404332698),(1342,3449191),(1343,1040449725315760270),(1344,114363102093451),(1345,1026942225639637192),(1346,8412710711340798976150),(1347,118211594494102),(1348,120410617782426),(1349,99517681959056),(1350,101716906582168),(1351,1950085030084952102),(1352,1914089222441615402),(1353,1035928531555958934),(1354,1094477526070509718),(1355,1094477526070542490),(1356,269902968788159846498022473777),(1357,119311374598343),(1358,1585318751786762257),(1359,932353984919879819),(1360,1094495120471548054),(1361,1044962121573015718),(1362,1058466322915647686),(1363,6715398548333900587023),(1364,28413151358187709638328342),(1365,990912328639078547),(1366,1094498968359362743),(1367,8117414157133615882380),(1368,828762948898046099),(1369,423381800648753166),(1370,51683221241888),(1371,238048294404128),(1372,3948026620722459328591),(1373,1099011915513651410),(1374,8634067138824709456076),(1375,1094504467595583690),(1376,7505387856700126030729720984199195),(1377,856686849419560108616812060701),(1378,134702725243050),(1379,86441664356061815668711446),(1380,11437499272096421175334),(1381,125908511481958),(1382,564565645462391544464620978314),(1383,1040449725517127830),(1384,1094490172064940138),(1385,7637771781922016583734),(1386,51681073496096),(1387,1058460275534053515),(1388,129207784661197),(1389,129207784562893),(1390,57180913598520),(1391,73450582456301174027010102),(1392,1040428282691272873),(1393,1099011914909311159),(1394,103366643761299),(1395,103910157451296),(1396,7674777879852000403510),(1397,10551947455322220896270),(1398,423355959239458838),(1399,102815746965565),(1400,1292563883072307222),(1401,3468343687822224572433),(1402,202317388120143),(1403,8523422699330979070151),(1404,8966176068551893532811),(1405,12986931214640310984736),(1406,51682952732704),(1407,121502343823392),(1408,126455716888743),(1409,8412692696942356586638),(1410,7933054830278254051511),(1411,8486475169637500305608),(1412,3468397745861227175958),(1413,175934544412704),(1414,1044962121573064870),(1415,128107534688406),(1416,1040449725315375251),(1417,1040450275608436886),(1418,133605831123154),(1419,8966104026352293486731),(1420,1058466873409683661),(1421,73148055835487832462508178),(1422,202317387915312),(1423,16617053857906804222989030279853965346),(1424,1067482319605629128),(1425,120410080518298),(1426,28413151358217949630693398),(1427,1842027226665984034),(1428,950360688727310483),(1429,1044962122311065769),(1430,51683221176352),(1431,599229175598864247485581377675),(1432,599229175598886765483718230155),(1433,986403780672577675),(1434,2068998919981883390543564107759622),(1435,120410079993883),(1436,1089992620221554834),(1437,73752592536779443454320793),(1438,8707921672962785788108),(1439,118761685434451),(1440,1099011911687790739),(1441,104576031423286146071412815),(1442,1058466873409495179),(1443,6775131975356348764950071230414920),(1444,133605830860978),(1445,51683221241935),(1446,125359158263965),(1447,134706416484531),(1448,534854176828931903333271257224),(1449,1666456664415027250),(1450,73450361081876885873598617),(1451,175925887434777),(1452,8929206035155875692742),(1453,2068969203979630533421375311396870),(1454,126458401571015),(1455,12322848430735546228806),(1456,127008761258150),(1457,14905419602859626168354),(1458,1067481768373346442),(1459,986391685037965469),(1460,73450951463264434129682638),(1461,8929066404872709161106),(1462,28413151322158912619364374),(1463,846779545692643467),(1464,1058449279075721355),(1465,86441553801713007995387935),(1466,63475173277808086433841299),(1467,65894353330339971014951115),(1468,8929264583050610270409),(1469,118761684885527),(1470,120960977158219),(1471,1094477526137757862),(1472,1026942225773822109),(1473,13651113095329265180691),(1474,8560329705972183711912),(1475,8929061901822569136274),(1476,119303320600608),(1477,389328223416177169592316521737857825644558),(1478,1094495670428213395),(1479,8929070911221921120426),(1480,522480785271013458),(1481,127008761233513),(1482,842273746773524627),(1483,65288783422205408773849233),(1484,8966176069101918019757),(1485,1094498968963268755),(1486,8929205975224974860378),(1487,129207784546474),(1488,1094478076094898330),(1489,1044962122311327951),(1490,1058466323519676623),(1491,113259361722383),(1492,8670996651920655474888),(1493,100949106390486919353589774),(1494,86441664482175249685929998),(1495,932356186828841099),(1496,423364206314962958),(1497,2150183031385254387290908018622474),(1498,56825896802486888877424785),(1499,194071050715184),(1500,8412701696994047139994),(1501,3468343696068628963350),(1502,927843788289327131),(1503,1504253957890457614),(1504,8929034874177625145458),(1505,936862535503929483),(1506,1058470171206344843),(1507,8412526042313250930856),(1508,792729753094414482),(1509,1062970472500002995),(1510,846779546095444138),(1511,1026942225639629000),(1512,1094493471136735379),(1513,1094495119531794579),(1514,1094477525197996179),(1515,1666430276136091730),(1516,846779546095444141),(1517,1661879945452453920),(1518,98967590600734),(1519,1089990971155439762),(1520,1040450275608486035),(1521,986399381082292371),(1522,8523413693231168807078),(1523,1094503917638443174),(1524,102816753819818),(1525,101716571013289),(1526,8929066404873380405418),(1527,995415378779332754),(1528,129207784300717),(1529,842269349196808334),(1530,833262149740863630),(1531,85772108242972),(1532,119856968712281),(1533,837755298839748666),(1534,224308023312483),(1535,100949253964441708053258310),(1536,8966153565948462940307),(1537,8486321992267675230262),(1538,127006881923171),(1539,102816485359786),(1540,1058470170803527855),(1541,102816082649234),(1542,842269899086774417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561523,get4 s2561523 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561523 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149a607c0770e09 0x175a608c401027a 0x7a609c5d9008a 0x11b2008c3c30022) (w 0x249a235c46b0716 0x115c2b5446d8312 0x305e2d885f6982b 0x8c08a4c198512)) (q (w 0x131c4db84349837 0x21361b2884c886b 0x5124dbc6a50cb5 0x1db43054c1d8086) (w 0x30861f08806983f 0x1492611c3e10a29 0x85c2e54c25827e 0xf4c1e388fe984f))) (q (q (w 0x11ec4c288c49853 0x2afc40383db0aaa 0x30ae2bd85e715b2 0x30b61f885e7157d) (w 0xcd43ec834f02c9 0x1e3c0468991024e 0x1c9c02080370ffe 0x1c141ff85dd041a)) (q (w 0x12dc24788071312 0x1fe414d87dd091a 0x16fc5c2448f8af6 0x2c52393c1b3044a) (w 0xeac6168395091e 0x123e2bd880b075e 0xe5c2838c2b0809 0x201a4c4c48f1006)))) (q (q (q (w 0x2d841d8898913f6 0x202c5ee823503b2 0x2626022848f0af6 0x8945c283c90e4d) (w 0x2ec05b89890366 0x15ec05f82bb0582 0x1144b480450e0a 0x27ee24a87049313)) (q (w 0xe2c59e84970e09 0x262430d89fb0762 0x123c2bd85d3008a 0x125c20087049313) (w 0x9aa58acb7713f7 0x18c45f843b130e 0xf6c5228039012e 0x1014555870480c7))) (q (q (w 0x7e40ec87fb00c6 0xb8c2f4864b17ba 0x70458a86150c36 0xeb41e58b610296) (w 0x200c1cb838d078a 0x26245cf85d9091e 0x1d7c1d840638af6 0x26245cf8063072a)) (q (w 0x18e247857b1016 0x202c590857b0ebd 0x123c1d88063157e 0x2e9c13f809685c7) (w 0x1fec35d826d04ce 0x8345228231006e 0xf2c1e280630bba 0x7041d6848f0296))))) (q (q (q (q (w 0x1fee2bd82e316c2 0x186c05d864b0a51 0x1e5a294c4970c2a 0x2cc08c87bb09de) (w 0xb0c30d84710ef6 0x76c0ec87fd147a 0x9543148bdd03f6 0x18742bd85dd157e)) (q (w 0x1fec38285290f0a 0xf2c5b088050296 0xb8c1c683c7075a 0x123c2bd8063157e) (w 0x52e15a8b4880c7 0x8c411581df17ba 0x23fc2bd85ad03fe 0x2fc382422b80c6))) (q (q (w 0xb8e31486150c2e 0x16b40ff825517ba 0x8ac03188ff0af6 0x8ac2bd82e2891f) (w 0x1c1416081de85c7 0xe2c02a8b3c8a53 0x185c24785c10b7e 0x894294861b092e)) (q (w 0x7fc1718bdd0456 0x18c47f857b0b5a 0x77a115c22b0e0a 0x25c3ce42e384be) (w 0x17dc2fa827f08b6 0x200c2aa89270eba 0x29141ff8039100e 0x18a430a870513f6)))) (q (q (q (w 0x16fc5ee83cf07ae 0x16b40ff85af0bd2 0x177c2ee806311fe 0x116e2bd822b0bb2) (w 0xaec247c5e917b9 0x18c47f85ad03fe 0x116c2bd822b0bb2 0x185c314848e88b7)) (q (w 0x7fc11585d908b6 0x15ec03188ff0b5a 0x8ae021814c80c7 0x11ea22dc3fb0891) (w 0x16fa247c573127a 0x13e43e54529879e 0x1e5e27c87ba8c97 0x136a325c4e90c95))) (q (q (w 0xf2458347fb817a 0x15f430d48ff89ae 0x262601e8274927b 0xc2418180b70591) (w 0x2aae07a880493f7 0x9ea503c07d140d 0x18c40849899312 0x8140ff827a962b)) (q (w 0xe2c20488ce9693 0x2dde15b83488813 0xd241a5822d0add 0x6140c9879c970b) (w 0x30ae22b8854974f 0x198a616c07110a9 0x146a617c6f700ca 0x7b4008451b817a)))))) (q (q (q (q (q (w 0x7b62ab88f68023 0x3223bbc00b0eed 0x155456140c98aa6 0x2b0e27d8b5491ef) (w 0x2eb248ac5571229 0x154448c455b8ab6 0x29c61bf8a7096ab 0x8725d6c37d1765)) (q (w 0x154c390421d833a 0x29760cd8a5c8e43 0x2b0a21ac5590869 0x154c0ac4ac38a8a) (w 0x154e2a78bbe82b3 0x20f25d9c54f1829 0x153c511483d8a96 0x264e00389929447))) (q (q (w 0x2ae25a5c54f1695 0x9542f54ab98aaa 0x196433f807484ab 0x19fe29685248cb3) (w 0x16725dfc24b1269 0x740e84c158ae6 0x1640e0827a9863 0x30d62c88b3c9867)) (q (w 0x186a61bc3b309bd 0x10241da4c39817a 0xe5c1ed87209877 0x1045e44c3d8892) (w 0x16a45b085be987f 0x175c02282349883 0x1f438242358bb2 0x31162d888b69887)))) (q (q (q (w 0x16b2623c00b1409 0xffc3304be597ca 0x312e1f085ce9893 0x31c06084b10231) (w 0x31361178bcc818f 0x136a483c9070c75 0x2d40a344b5896a 0x314605a80f8989f)) (q (w 0x202629c07b012d 0x75c1804c558076 0x315e07a83048603 0x1812555caab0f75) (w 0x24ec0444c5988f2 0x2400581a89277 0xac43bb4c5b8b1a 0x2400581a298bb))) (q (q (w 0x1b7635086dc98bf 0x2b941a58043028d 0x318e2d8863698c3 0x2f8e0a08be30691) (w 0x149a632c4910c29 0x10045994c67827e 0x31a659386f69667 0x136c27083c71505)) (q (w 0xd3401d8a669507 0x2d41a64c6b868e 0x31be2ef85f698db 0x1eea638ca45129d) (w 0xa2c3ce4c7381ea 0x31de1028c4098eb 0xc1263cc3db0a55 0x7741814c7b81ee))))) (q (q (q (q (w 0x19fe238867e98fb 0xc1418481db18b9 0x32060a08bc898ff 0x2044031c063101d) (w 0x321615382f49907 0x2fa65f48beb18b5 0x31fc643c56f0605 0x32260ed85a90412)) (q (w 0x2b8a645c35f0691 0x11453d471f8e3e 0x88c5724c8d8082 0x324600581a4991f) (w 0x222c00580091045 0x22340e588549927 0x325e1598302992b 0x228a64cc1230fd5))) (q (q (w 0x4c464c4c9b8ae6 0x3a406c87ca9933 0x214410b8860993b 0x6243c987d6993f) (w 0x1cc4299882a8f27 0x49c09887d89943 0x329609287e29947 0x32743e180db10ad)) (q (w 0x329e004800c993b 0x22ac004800b0e11 0x2f060058bc09953 0x32ae1348987086d) (w 0x1942656c3db0b99 0x12444fa4a8f951e 0xf241e988ba93eb 0xf141e688ba8793)))) (q (q (q (w 0x69c1fe88fe87a7 0x22ec30c85a3016e 0xe545e784bf0fba 0x2a244fa8a7b0792) (w 0x244a1e4c4910a4a 0x207a25fcbb300e2 0x3a417b45a38aba 0x99c01689788fbb)) (q (w 0x19ac60c481f84d6 0x9fc637466b8512 0x244e144837691ff 0x31be1608b410609) (w 0x6925a0c56f1681 0x17c4fb4caf81e6 0x80c14b4cb1850e 0x2032659c099012a))) (q (q (w 0x272265ac7d302fa 0xafc30c49c98626 0x2fc05b84da996f 0x2a360dc8a8c9973) (w 0x226a65dc52d02c5 0x15c42ef85c30bae 0x1a644b54cbd87b6 0x33060c28804997f)) (q (w 0xdda5abc32116ad 0x330e32886eb1982 0x11dc2bb4cc58312 0x1a8c376852f0a22) (w 0xfec3a987551126 0x92c44285d7117a 0x117422b85df197a 0x1cb42fd85f708be))))))) (q (q (q (q (q (q (w 0x21e423d89191422 0x62444d8571112a 0x17dc22e8bbe88ef 0x11dc66246ed8bf6) (w 0x11b437147538b62 0x19446608ab68eab 0xfb42b54ab78312 0x13c427a86f708ba)) (q (w 0x117c22e86f6997b 0x32f4487890d0c3e 0x54c50889810e9a 0x15dc0c4847b1232) (w 0xc6c1b88b270e8a 0x209444a8879156e 0xb643324ab78ea6 0x1d3431d8637197a))) (q (q (w 0x24640a98a111302 0xdbc1b5818908f6 0x209444a8879156e 0x1d4c147828d0b62) (w 0x17643238bcc8ea7 0x13d437a4ab7845e 0x8346564cbd89e2 0x32b603d82790892)) (q (w 0x13c448784af1569 0xde4168831f0dda 0x225443c8cc11986 0x1d3432886eb104a) (w 0x16c42fd845f02a6 0x18ea661c47b1422 0x330a663c3790aca 0x2c9c3ba4cc38312)))) (q (q (q (w 0x13c416c86251993 0xdd431d86371997 0x24342f08cbc999b 0x32f623d8a110bea) (w 0x17c422b8cad1109 0xc6c0d58cbd089e 0x210c3d58cc1199a 0xa24148828d051e)) (q (w 0x1bac3a68cc304fe 0x11ec32881530ea2 0x15cc412889510f2 0x1d4e0c485b10ea6) (w 0x1dea667ccc106f1 0x255455686431386 0x26e45bf8ae3057e 0xb0c5cd4cd1861a))) (q (q (w 0x3356660837499a7 0x32b266bc02d0441 0x1772656c885089e 0x335c1354cd98802) (w 0x13d457d4cd784ce 0x336e0e1896a95f7 0x1afa66ec5fd13f5 0x1afe62082751312)) (q (w 0xdd41868c7d1371 0x6cc6444cdf9982 0x32260ee8c411312 0x33860ee898912fd) (w 0x32b65d98cad0ad5 0x32244bd81dd18ed 0x9a400a81d498ef 0x4dc5bb4c8984ce))))) (q (q (q (q (w 0x280405b830296ef 0x3104102820919c2 0x22642b8897b03ba 0x1d541bc4ce38ea6) (w 0x330467189b919cb 0x33a600c81d299cf 0x2674675c96b05ea 0xd4414e83750dc6)) (q (w 0x1abc673828f164e 0x209444a85750e8a 0x215c660825f0ea6 0x2ff214ecce31372) (w 0xd440e08b271592 0x1b8c13f83750d7e 0x54c49389c90cd2 0x215c4dc829d0b82))) (q (q (w 0x209444a8cc119c6 0x6243a988990ae2 0xa24662429d90d2 0x11da357c29d1086) (w 0xd4c1a886650b76 0x22542ba87450d5e 0xa244348753104a 0x15ba23bc29d1086)) (q (w 0x25c18183090072 0x22143d589b90892 0x113c22b8463198e 0x81410582090bf6) (w 0x7042d48c410b5e 0x26d44af826700b2 0x1944371875d0ef2 0xa2423b8217124e)))) (q (q (q (w 0x15c4434829d1086 0xa760c487531132 0x2f1423bc4ff12fd 0x26e419088850f96) (w 0x333c2278457061a 0x15c423686e312ce 0x226c14e8cc10312 0xa2455b88428d5f)) (q (w 0x15c444d86af04fe 0x187c31a46af853a 0xd2a35fc6ed09e2 0x99c4bf820d1502) (w 0x1afc2d785a90382 0x1f2c27f8651136a 0xc7c1a78885113a 0x33444dc83210636))) (q (q (w 0x113c22f8457061a 0x1de44b38ccf06ee 0x210c23686e30eba 0x209444a887919ce) (w 0x6243a988990ae2 0x33a2376c29d1982 0x196c4b582f50d52 0x18dc16c85ff156f)) (q (w 0xa3c144828d199a 0x13c458f896a8bff 0x173448681c10822 0x17bc2f985a9195a) (w 0x1d442ff85af0b72 0x21e4328847b0d32 0x33040c48825112a 0x215c147828d0d5e)))))) (q (q (q (q (q (w 0x2f3410687790e6a 0x11b43718cd5069e 0x1d4c44c8c771372 0xa443d588970ae2) (w 0xa24421829d04fe 0xd44425429d8dda 0xa241bb86fd06a6 0x16a45a48c408bff)) (q (w 0x1bb627886f48d5f 0x28023a9c22d18d5 0x824425c989190e 0x25ec0ee8c41040a) (w 0x2d262908892963f 0x2ff658f8cc31131 0x3304635c1891391 0x5725fecbfd10ae))) (q (q (w 0x14bc55a4c778096 0xfec37b889309e2 0x21e44348a3d0bfe 0x11dc4218825112a) (w 0xc8444287cb178a 0x117422f8457061a 0x33044b38379089e 0x1bf223bc6e30312)) (q (w 0x1b8c23b89b91982 0x226c5fe884308da 0x196c3548c8888ef 0x3224257890e978b) (w 0x26d427886a9156a 0xd4c32886f70cb6 0xc6c1bb82170bfe 0x2d222ffc6fd063e)))) (q (q (q (w 0x14b4238850907b6 0x1dac55a86050b92 0x18cc31785ed0ea2 0x227435f847b0f1e) (w 0x21e42ff886919a2 0x62414e8825112a 0x1bf418f831b06ee 0x259c22f845d1982)) (q (w 0x1d7437181891982 0xc4c66745098ef2 0x11dc23686e30a12 0x106223bcbfd1086) (w 0x17542244509816a 0x118c3d5807b13d2 0x138c4844605889e 0x112c03d87aa921f))) (q (q (w 0x116a5a4c44f08c6 0x18144424bfd80f6 0xbec361460588ae 0x6a217dc323064a) (w 0x2fa430e822d1682 0xbec3258a8d0c72 0xc341bc86e50e9a 0x15e40ee8a9516fe)) (q (w 0xbee66084770afa 0x297a643c0590895 0x27ac3b24c89892e 0x7745a4807b0756) (w 0x1eac22b8885089e 0x2d43c349eb88c6 0x129455a4b498352 0x18bc31986f51722))))) (q (q (q (q (w 0xd4c18f86bf0356 0xde422e845f05a2 0x21e4660896706ee 0x1b8c14e8825112a) (w 0x252235fc7790eba 0xc7c660837706a6 0x17dc22e8cc70636 0x15ec44c85b10bf6)) (q (w 0x209444a86bf113a 0x1de43ae86e308ee 0x1afe44d818908da 0x6a4661c07915ad) (w 0x1f2c44287ab09fe 0xc84227845708c6 0x333c4b3830d1372 0x62435f88691982))) (q (q (w 0x226c23686e308ee 0x17fc4f588428d7f 0x272422e845f1372 0x21a4660896706f2) (w 0x1b8c412889510f2 0x17042be846d0ef2 0x17fe0c486bf08ee 0xbec15f89c31691)) (q (w 0xc344dc834f12aa 0x17fc6608ccf06ee 0x17042bc846d0dc6 0x167217dc4770d7e) (w 0x11de2d8854d1862 0xe640e08a591109 0x16c414e854d0b3a 0x196c35481d28bff)))) (q (q (q (w 0x2b241a880190d7f 0x19c4375869906ea 0x22124aac2a70ca2 0xa6c5af861700aa) (w 0x704278896b0dee 0x16a44868b2d072e 0x17cc2dc8b270b4e 0xdd466683510b5e)) (q (w 0x1bac34c89850e9a 0x21e4328847b02a6 0x215c4dc8955113a 0x210c6608595163e) (w 0xa34144828f0312 0x27ae44a882505f6 0x9e22f2c41b0bc9 0x13c42f24a598462))) (q (q (w 0x2bd45d9890d1693 0x9ec03d888508ae 0x1d2c2ce85ff0382 0x249c23d87350eba) (w 0x9fc14e889510f2 0x62414887ab051a 0xbec14488431982 0x2d242b54c318b62)) (q (w 0x26042ff863b0bea 0x1ba446d874d1422 0x21e437186e50dce 0x2262372c5b1112a) (w 0x236e4f586e79862 0x221437b84110aa5 0x16403d84f109ea 0x2c9c13d890d165a)))))))) (q (q (q (q (q (q (q (w 0x215c1a881dd0c0a 0x225443c895506ea 0xa3c146827f104a 0x210c66082910f56) (w 0x1bac2ca82fb0512 0x227423d89850ca2 0x3c43e546058af6 0x26e41908ce11402)) (q (w 0x210c13f8605061a 0xe8a302c2fb0512 0x181437349eb88ae 0x181644d818911b6) (w 0x22644dc86e519a9 0x22140ec81d708ae 0xd8c1af807b0d86 0x2f3413a8279069e))) (q (q (w 0x33043028869045e 0x210c146827f0312 0xbec14887ab0512 0x1ec1d846059136) (w 0xec613d8b610b5a 0x1ab437889eb1979 0x17fc23b859d003a 0x11ec660874b0a9a)) (q (w 0xa7444a88790312 0xa443d5828f04fe 0x22642d882ed0c0a 0xbec1448843163e) (w 0xcb42f785ca88ef 0x25541ba896b199a 0x1bac34c87510e9a 0x194423d81531982)))) (q (q (q (w 0x22641d881c10312 0x9fc14e8825112a 0xa24421828f051a 0x215c17d82910f56) (w 0x1b9630284771372 0x6ac37b845d1979 0xd44373c61f164e 0xdd42ff8ccd0c6e)) (q (w 0x3304375874b0e9a 0x624328847b02a6 0x225443c86e50b62 0xa3c146827f104a) (w 0xa443d582891086 0x11dc4dc860505f6 0x1bc62998b2c8dcb 0x172c3f488930be2))) (q (q (w 0x8344bf81370282 0xa6c5e689c30692 0x1d4466a896b069e 0x194423d86eb0d32) (w 0x26e442b8605053a 0x704372886908ee 0x9fc14887ab0762 0xa244218cc10312)) (q (w 0x188437343b185f6 0x1d342ff8ccd0c6e 0x11ec0a986eb0e96 0x209444a88790ca2) (w 0x1eac147828d04fe 0x11dc4dc86050522 0x6241d888990b62 0xbec14488431982))))) (q (q (q (q (w 0x243435886ec8763 0x17cc2dc81ab195a 0xdd466683510bde 0xa74412889510f2) (w 0x1eac147828d04fe 0xec42bc85fd0522 0xa244218cc10b82 0x1d4432886eb05f6)) (q (w 0x26040a9874d08f6 0x11de30281891232 0x26e467082c119bd 0x1944375847706d6) (w 0xa24421827f0312 0xec42be857905f6 0x2f3223bc6050b82 0x33341a785ef0ec2))) (q (q (w 0xa74412889519aa 0xec42bc85fd04fe 0x330423b88690b82 0x1bac17d82891086) (w 0x1d3423d87510ca2 0xa760c4860502a6 0xc344dc81dd16fd 0x1b9603b8a0a8bff)) (q (w 0x11dc43485ff0539 0x210c1d885790afa 0x18142e082fb0512 0xbee3a885ca853b) (w 0x27e21d8c07d04f1 0xff43bd447787f6 0x181609686528bff 0x1b9e2a8818515a9)))) (q (q (q (w 0x1262376c3f10bb5 0x9ea3b0c61b0ff2 0x704139484380b2 0x194a46dc05910af) (w 0x83413b495581ca 0x4b403686529373 0x29c428949eb8252 0x28c630e8a309417)) (q (w 0x26e25a4c45d18d1 0x14cc3b14c3180b2 0x32f61538100995b 0x196c302c1290c09) (w 0x255606f89549983 0x29ba662c4f50acd 0x1be42404a6f842e 0x15d431086068903))) (q (q (w 0x197a663c7430356 0xb12666c06b00ca 0x327440242c5817e 0x291402086b8999f) (w 0x96c2ed4a458bba 0x7744254cd1849e 0x33562b9860a9097 0x252266fc0f112fd)) (q (w 0x8245954ce1863e 0x1e363c686fc9657 0x52a671c1c1060d 0x12ac3124ce78af6) (w 0x239a674c6370c76 0xf6c2224ced8512 0x2b9e1448ae699df 0x33c616f82e50605)))))) (q (q (q (q (q (w 0x29b2140cccd0501 0x75c4fd4a6d87c2 0x2df62968b7c99e7 0x28a610b8a2912bd) (w 0x452668c03f19a1 0xc4c3f04cf587a2 0xabe36282ae99ef 0x1332362c22d16dd)) (q (w 0x22a5b7c37b06fe 0x1640e0826304f6 0x2a41574cf984fe 0x2bc439e42af833e) (w 0x1b741ad4af181d2 0x29a267dc2cd0dbb 0x17c46f4cfd80fa 0x466010811899ff))) (q (q (w 0x247a680c30f0cb5 0xa1c67f4d0380be 0x341602f879a99ff 0x341e23184570f51) (w 0x2ad2554c1251551 0xa4c13c4d0989d2 0x1ff2686c2231a17 0xc843e14c2d985a)) (q (w 0x3743dd4d0f8626 0x5c206ec4c3193a 0x75c13d4d1180e2 0x246484d13852a) (w 0x1bb62f386ec9923 0x131639684c50a25 0x34560058009028d 0x2c865908ba90bad)))) (q (q (q (w 0x26ca49cc4111271 0x1ac61749b38396 0x2bac23f84a3081e 0xef434d85130a2a) (w 0x2cb43288ab513b6 0x11fe09285330f1e 0x19925d4c4630f45 0x13145764c2f86b2)) (q (w 0x2aa2262cab51232 0x28244594aa98a66 0x278e4f183469a2f 0x1e8a5e0c8b31781) (w 0xc4c56a4d198626 0x1142e98b649a37 0x2c761448b1c8ba7 0x1c12181c1a30605))) (q (q (w 0x1a045d94b6595da 0xec0a3468188ae 0x347644f872e828f 0x347e6488d150699) (w 0x14de29b85350ded 0x1992690c35706e9 0x348e1ba86f706ae 0x131268dcd1b0ff9)) (q (w 0x76c4fd44c58262 0x162c2c3863493f7 0x14dc22383749a4b 0x19d633a86769a4f) (w 0x70433bc30d0611 0xcc619882689a53 0x34a61358d2906f1 0x1b641bb82610671))))) (q (q (q (q (w 0x157c28946d98dd2 0x224c07488589a57 0x34be09586ee9a5b 0x1f72698c66d15d5) (w 0x26860c283791342 0x2cb44ed840f0a29 0xd2a207c5310f1e 0x11fc3f44d33844e)) (q (w 0x21e444a88251126 0x1440b14d35913a 0x2462e8c8a9a6f 0x347e3bb8d1e9a73) (w 0x208a57fcaff02c5 0x329a69dc1430282 0x4c44284ca78016 0x34fe029815e9a7b))) (q (q (w 0x8aa69bc3691a6d 0x57a115c42f155e 0x4e44114d41819a 0x69c1814d43827a) (w 0x35160fe83088607 0x3ba5cbc325172d 0x66c13646898d12 0xad462b426d833a)) (q (w 0xa244e44d478646 0x1f0435481d49393 0x44c1ea8b4c9a93 0x12c04a43d5822e) (w 0x8ae11581629a97 0x35360c681930f35 0x83418481c1151d 0x354607887049a9f)))) (q (q (q (w 0x18ea662c4531989 0x2f7231dc31309d2 0x21526a9c36106ba 0xc4c4244d558626) (w 0x2400587309093 0x356606681169aaf 0x312a123c18d048d 0x6343f34d5b842e)) (q (w 0x20a443d89349abb 0x16404c4935913e 0x14bc37b4d5f84fe 0x358e0fe81e09ac3) (w 0x46a6b2c1350cbd 0x4cc6b24d459a8a 0xe5c5c98af48267 0x1e563ca80c89727))) (q (q (w 0xb526b2c4750ddd 0x85c47842d58b6a 0x23de29988f691e3 0x359e09783e70a2d) (w 0x1f8a127c24f1921 0x30526b4c87311ee 0x143c3054d6b8396 0x35b663188708a1f)) (q (w 0x1b3629986cd15d5 0x2d4607a8b5118ad 0x35be43380710ffd 0x1eea6b8c179158d) (w 0x1f226b9c1850322 0x66c5ad4d7589f2 0xa2c2fd826b0b76 0x1a6c3428b8a96b7))))))) (q (q (q (q (q (q (w 0x35de1cb85aa9717 0x1e923d8c7b1194d 0x13e43e24ca780be 0x15ac22b8d749af3) (w 0x63c3dd4d7b8ad2 0x5fc3cc418f8306 0x28f20c7c18f0f3a 0x12bc2814d7d87f6)) (q (w 0x5b40388bbc9aff 0x107c0234d8182e2 0x36162d284e09b07 0x361e6bc8d7117ed) (w 0x1e926c4c10f09bd 0x5b402f87ad0262 0xe442824d8b82e2 0x363607b81a88a0b))) (q (q (w 0x3622511c0711445 0x2eba6c4c3af1596 0x17fc4ca4baf87fe 0x1c94294879116f2) (w 0xebc5658ba3021e 0x3622294cc410b2a 0x6d44fd45ff8b2a 0x27ee2c785a68e4b)) (q (w 0x17726c4c3af09bd 0x2aa43f34d8f8466 0x21aa554c457110e 0xf641ca4bfb97f6) (w 0x1d2425a862a9b23 0x117422f8d7e896b 0x243455a892d0ef2 0x21aa315c5b1124e)))) (q (q (q (w 0x2ac23a4c7e3024a 0x645ad4ab181e2 0x29262d88a4896b7 0x9ac096812916b5) (w 0xa2c231891f02de 0x2464336818300be 0x19443ae89b51492 0xa2c39d4b5b924e)) (q (w 0x2b1c47487ea8e77 0x76c10285a89aff 0x36560d285dc9b27 0x355a4b9c97304d1) (w 0xff41814d578fde 0x3666231879a9b2f 0x2dda1e4c58f0791 0xbb406e4b7786ba))) (q (q (w 0x15662ac8baa81bb 0x32b25d5c55517fd 0x15446b84bff8a96 0x155e2ab8d66995b) (w 0x1c7a476c0b711d9 0x153c57d42b18562 0x17962c485e48e3f 0x33fa57dc87b1a39)) (q (w 0x6046584cff8302 0x15462a88b6c9963 0x28aa25fc54f097d 0x15745dd4a2b833e) (w 0x1b362a586cc8abb 0x2e2a559c5551565 0x3494281417b82f6 0x11fe2a5847e8a07))))) (q (q (q (q (w 0x308a2a5c54f1989 0x5e4366454f8aaa 0x11fe0bc847e8aab 0xd32366c459086d) (w 0x14cc3cd4b6d834e 0x365c2934b8b8f5a 0x2dbe5b788789847 0x69a4e7c1d7139d)) (q (w 0x7746204cc5857a 0x21a627488689a3b 0x359e2ce801d14c5 0x1e62380c7010745) (w 0x33ca6b8c4f908c6 0x7fc2944cf3836a 0x7fe5d18a4b0bfe 0x2cfa151c2a30729))) (q (q (w 0x24b4406452989c6 0x25864b0880e967f 0x27ca6cbc4e90d85 0x36761cb8d9b8382) (w 0x6926cfc2bd18f5 0x36861a489c3016a 0x32426d1c1831539 0x1dc52c4da58446)) (q (w 0x369e144826694b3 0x24fe15f893f1529 0x36a603d8c3b0895 0x36ae15e80f71525) (w 0x3c427f89af1729 0x36be1a783449b5b 0xa726d8c0f51399 0x36ce06980f50996)))) (q (q (q (w 0x36d618580bf170d 0x6146dbc94d1019 0x149a6dcc2890aca 0x11457187610c9a) (w 0x2be41a4834d0afa 0xd2c1b18d389b77 0x75c5fa8b7e9b7b 0xd8c0a1803b1a2a)) (q (w 0x8b44ac834d06be 0xafc6dd4dbf857e 0x26f423384449b77 0xff4295852709aa) (w 0x1ac6974dc180f2 0x2bb430f853108be 0x24b455a890d123e 0x6540258afe9a5f))) (q (q (w 0xc9408c4aff86ca 0x36f41138d388233 0x1cec19087989a73 0x36ea6dec5b111c2) (w 0xff44464dbb800e 0x20341908cb09b87 0x32c66de87d30f66 0x1f5a6dec8dd02e1)) (q (w 0x1f1c3de87cf1a5e 0x177c3274d2f8f9a 0xd3c6e3cc191b8b 0x239c3ae861d0a5a) (w 0x3726493892d156a 0xc843c64dcb8512 0x37360458dcb0fa6 0x1ee43e6847f0fad)))))) (q (q (q (q (q (w 0x1f3c3de87c70f76 0x228c23f88b68f7b 0x21fc454880d0fe2 0x298c2cd4dcf905e) (w 0x29f4035857308ba 0x54c48f87d512ce 0x1f5c1b28b71124e 0x2eec3e782890f7a)) (q (w 0x2b9c1a44dd18f76 0x13e42748dd1057e 0x374606984f509e2 0x1e644b3805f1b79) (w 0x35c627c82891ae2 0x35d43e88dc11ba1 0x192c3dd8d711776 0x28e26dec0d309f2))) (q (q (w 0x1ef44ac88dd069e 0x4ec0a1804102da 0x34c3dd8dbd023e 0x193a51cc4f90512) (w 0x2dc4259834b04aa 0x2c6c3de849d06ca 0xea44cb83949637 0x10e44ea89669b7b)) (q (w 0x36f46ba845700e2 0xa243dd8b1b090e 0xe5c26d84f90fa2 0x2c6e271864b09be) (w 0x2c6c09d81430f79 0x24fc26d8a930b02 0x23946d587bf1472 0x138c27c864b11c6)))) (q (q (q (w 0x1ef66b9808b1b9a 0x1edc3d587950f59 0x20143ca88068f57 0x198455447959022) (w 0xd2c022803d121a 0x3d46dd879515ce 0x2bfc04580d30f7a 0x3d46dd80d30f56)) (q (w 0x2b9c1a547ab8f7a 0x1cec3d58b2f008a 0x36ec003808b0b62 0x1eaa39dc7bd01ea) (w 0x2034069808b1a06 0x2eec4468b310e76 0x3d46dd873b101a 0x1c3de808b01a6))) (q (q (w 0x1eae6a7834a8e77 0x238418688e595ce 0xc944724a398512 0xa2451c88ab1a72) (w 0x1cee3de873b0116 0x3c40d2856f0699 0xd2415e89cc91cb 0x271c6d68ca09473)) (q (w 0xa2451c834f06ca 0x692472c8e50116 0x28e61a58349057a 0x23841868dad0605) (w 0x1e241fd888c9553 0x2aa42b6870908ae 0x14b44c085250a4e 0xd3c1bb89c70dd2))))) (q (q (q (q (w 0xa2439d88e51472 0x1e5239dc7bd0116 0x115c40148e595da 0x26040b6856d15ff) (w 0x312437186e911ba 0x1d841a7857d06ee 0x3d447282bf12b2 0x2396003828901a6)) (q (w 0x1d7430e852d1b8d 0x22c493892d156a 0x239449f8dcf15ce 0x4ec0a1803b0082) (w 0x1cec08f87bd0116 0x34c0788b6491cb 0x4dc6e74b1b823e 0x2c6c49f8aa90e12))) (q (q (w 0x37243844aa98116 0x1cec4728aa90282 0x1cee3de808b0512 0x1e32472c0f50539) (w 0x2b9c14487ab061a 0x13a43de808b11ca 0x4640cb478d8e76 0x337a08cc3251a8a)) (q (w 0x2bb440247ab81ea 0x2012472c0d301ea 0x19dc3354aa99a6a 0x193c08c85df03c2) (w 0x127428d8581096e 0x2aa454984db067e 0x50c472893f1b9e 0x47c04580070276)))) (q (q (q (w 0x50409b8aa88233 0x1eac49f89cd1b56 0x138c274878d0232 0x4663de808b0e76) (w 0x233c6dc8b4b1005 0xf40b1852d169a 0xd2c51c8045006e 0x22c3ec880b06ca)) (q (w 0x4640c2818d02ea 0x78609d87d8806f 0x7843ec81370e09 0x4640c68185006e) (w 0x4664a28376806f 0xc843e787c70c55 0x27bc676433f91c2 0x17f469787ba8cd7))) (q (q (w 0x19de470833f0642 0x21c44068b091145 0x2fe458487ba8e77 0x1cec33b84f91af2) (w 0x37045dd87c88cef 0x238419087d10f76 0x35d23c6c0d31962 0x1eec6b88bbb1b82)) (q (w 0x1ef606984f90fa2 0x20346e08bbb1119 0x1ef4658878d1156 0xdc04580fb0cee) (w 0x1e360698027000e 0x1ef62748dcb0e75 0x149c238852d1649 0x13a46e547cf8a56))))))))) (q (q (q (q (q (q (q (q (w 0x1f4457e888c8fa3 0x13a43de87cf07fa 0x34c3c680f5053a 0x35823c6c0370116) (w 0x15a433187bd88be 0x1f3e27c80d50ada 0x6540258d371965 0x23962fe8a528fa3)) (q (w 0x34aa19fc08b067e 0x246423889670e5a 0x1eec26d8131124e 0x13e46bc864b17f2) (w 0x22c144833f09c6 0x242422e87ce867f 0x35c37e86e91302 0x1f4c40688a30642))) (q (q (w 0x20bc43f88a911c6 0x1c0458677067e 0x2f6c2fd433f804e 0xc6c2c48bbe8cef) (w 0x117446388c9063e 0x259c53e86fd1832 0x54c67686e30eba 0x13d42d88289124e)) (q (w 0x1f424a2cdcb09e2 0x14b4227888d00f2 0x2ad44868afd0f66 0x1f4643f808b16b6) (w 0x8c554cb4d1a6d 0x12c573c0951966 0x113c4978079032a 0x1f443f84b1b9156)))) (q (q (q (w 0x1f460458289107a 0x22d439686d91451 0x2c6c661851313de 0x21c4227855f125e) (w 0x7be14481ee8db3 0x7bc22b86d91119 0x13a414e84db08e2 0x228c09887d109c6)) (q (w 0xcfc4a28871101a 0x1e3404582ed0512 0x2514045433f806e 0x150c4f789c68db3) (w 0x288c44647d18a5a 0x1f4429383db07fa 0x115c0f7483d8512 0x137c2438dbd111a))) (q (q (w 0x138c274829d09b6 0x1b64455880d107a 0xdc045878d067e 0x2d346a08394867f) (w 0x1e4573846708ca 0x115c6db478d8096 0x1f64405878d1006 0x6340c28d73174e)) (q (w 0x22c19f81750512 0x13143de856c867f 0x1434580ef09d2 0x1ac03287cf0cc6) (w 0x103c39a866d122a 0x4c458489271232 0x1ef607a89ca8f1b 0x1f3e06281950225))))) (q (q (q (q (w 0x20bc176878d1019 0x27c43888a910fe 0x6543e9478d9146 0x24bc37e81610642) (w 0x2434371834f13de 0x1494059892719da 0xa723e8c2890fa2 0x138c27488e30f7a)) (q (w 0x1b64384878d0fa2 0x1b66045833f006e 0x34dc0b083670015 0x84011878d969a) (w 0x3c43e787bd818a 0x35cc5d3880b0fb2 0x5d456e830d0e0a 0x20344a685650b62))) (q (q (w 0xa2436c818d030a 0xfb219fc08b067e 0x144c2af85f50b86 0x13d427885b10a2e) (w 0x13a426d829c8db3 0x2d3432747d189c6 0x25465982570046 0x305c22785df0132)) (q (w 0x20f6493875d129a 0x117c37a8b630df9 0x1b8c1a983510a5e 0x33b455a890d081e) (w 0x47c45189c7924e 0x21c4454887f105e 0xdc045833f128a 0x272c09e866a9397)))) (q (q (q (w 0x22c01b833f128a 0xcec4c788a29397 0x85c14d858118ca 0x15f445a8a9314a6) (w 0x136c44684711986 0x113c22b892f0abe 0x238c0f7829d01ea 0x21c44e584e309d2)) (q (w 0xcfc08f808b128a 0x271a0f7c007006e 0x21c4454887f105e 0x19aa4c7c08b128a) (w 0x1f444c788a30272 0x251438480b5017a 0x22c01b833f023e 0x1eac3df41ef83de))) (q (q (w 0x187441e466b816a 0x524406880b167e 0x22c1448d73174e 0xdc0f7818502ea) (w 0x20f619f803b006a 0x1f624a2cdb90115 0x6140c6883d027a 0x20f619f81ef128a)) (q (w 0x145428984a71759 0x1f6409c8806931f 0x85410b898f0e0a 0x117422f872d0dae) (w 0x24641b6856308ae 0x202459f8249129a 0x251441e880d0ffe 0x6340458289023e)))))) (q (q (q (q (q (w 0xdc19f81ef030a 0x1dc48f879c806f 0x34c17f827300b2 0x1fa42998bb283df) (w 0x14da139c8851126 0x1f9c22f833f964e 0x2ad4692882110ee 0x249c3bc8afd121a)) (q (w 0x225419f8bb2907b 0x22143f4882510f2 0x75c4f98ca8867f 0x137c18483970382) (w 0x138c27484f5067e 0xdd4186831b107a 0x1cd453e8a0d03de 0x54c13f82910dc6))) (q (q (w 0xd8c11688e7124e 0xd341a7836506be 0x209a0f7c22d0696 0x1d422f852f0cf6) (w 0x2bf44868ab5153a 0x305a19fc9270e6a 0x2c9c33288e70496 0xc7c18d84af0dee)) (q (w 0x231c4648249125a 0x54c53e875d0b62 0x19ee49387791a4a 0x245419f80130e75) (w 0x21fc438880d1146 0x349422e845f0cf6 0x249c3bc890d156a 0x1eea19fc9190cda)))) (q (q (q (w 0x209606980f51b0e 0x1eec6bc88e917f1 0x33a241ec0d301ea 0xde416c891f9992) (w 0x17f4186863706ea 0x7042c28b870612 0x16c446489f30a9a 0x2c9c1a88336928b)) (q (w 0x157c3298967014a 0x103c28988270dee 0x1cec48a81310026 0x22a4438880d1146) (w 0xe5c4a2882f10fe 0x20f43e884df08e2 0x13e427884f5053a 0x1c19f84e309d2))) (q (q (w 0x249c3bc86e3004e 0x19bc48c872d0cda 0x20f60a98a7d0ca2 0x14b433d8dc30a4d) (w 0x243455a845d08be 0x15cc560498f95fa 0x11c424887d50fae 0x149c29283db0802)) (q (w 0x1eec6bc854315da 0x19b406980f5104a 0x1e3c3b5874f1232 0x137c1cb89448fab) (w 0x1de437180070faa 0x138c0a98a7d124e 0x1f56274829d09f2 0x22345d98b7d1189))))) (q (q (q (q (w 0x137c24383971b7a 0x22ac47180f50fa2 0x138c274829d0faa 0x1cd438a883d131e) (w 0x7bc12f89271232 0x1f561188cd883df 0x25120f7c1ef006d 0x54c371877914fa)) (q (w 0x117c33d4825924e 0x19ee4868ab508ba 0x25160698aed1555 0x2292139c66104e5) (w 0x1b646388a95173a 0x15340e085710b0a 0x137c238839713e6 0x13e44a2827309b6))) (q (q (w 0x231c33d84e309d2 0x1cd43ae872d14fa 0x16c4493891902a6 0x115c540888c84e7) (w 0x14cc59686d9889e 0x50c13987f11146 0xec021811f0276 0x137c1cb882484e7)) (q (w 0x13a427c829d128a 0x1b9a412c67b09c6 0x1fc44f78537088e 0x259c09e828f051a) (w 0x20bc493883d165a 0x209440688a910fe 0x243427a8007023e 0x97c13988250db2)))) (q (q (q (w 0x7bc08f8007006e 0x2c186830083df 0x322c1a7836306ea 0x225c15e8a390f56) (w 0xc0a139c97f0f96 0xd3c1ba830d1b3e 0x13a427c82731472 0x9ce49386e30cf6)) (q (w 0x1b8c146845f1a4d 0x249c473890d156a 0x22641928c568603 0x79c18084e911c6) (w 0xd941b18c910fe2 0x28e41a68c8b069e 0x22a44558709057a 0x9ce139882f10fe))) (q (q (w 0x1f4426f8d9d1b69 0x1efa223c0f717a2 0x13e414e84471b62 0x29f433d84e309d2) (w 0x2dd44f7444782a6 0xb404683390536 0x1f4c302866302de 0x1bdc40680db01ce)) (q (w 0x34c23884a5104e 0x112c1cb84cb098e 0x117c497888d00f6 0x1b3c337844f08ba) (w 0x243455a8afd0cda 0x20bc14e89190ca2 0x27c43888a910fe 0x1804190893681b7))))))) (q (q (q (q (q (q (w 0x29c4343808d01de 0x248c28b8827005a 0x1cec00081350a5e 0x22a443f833f1146) (w 0x1cb43368ab510e2 0x243422f845d1232 0x124c4fe4001901a 0x112c1ed83a90002)) (q (w 0x24bc446807b0892 0x97c4868afd089e 0x36c261809f1156 0x2ed43d9400185da) (w 0x32a43f88291069e 0xc8c5ff837906ea 0x228c371872d061a 0x249c48c81d718f6))) (q (q (w 0x11c405980bf0926 0x3d45e887d11b6a 0x138c27488e3053a 0x111c38488710002) (w 0x60f7803704e6 0x8bc06dc2bd0699 0x112c39a877c826b 0x1c8428b83970e52)) (q (w 0x2732139c66107b6 0x19ec27484f90cd6 0x1a1c077433f8e12 0x2bac57688270026) (w 0x22543f48805081e 0x136c48c866d1126 0x13a427c84f109ea 0x29f4463867b09c6)))) (q (q (q (w 0x3be17685b102a6 0x136a335cd091131 0x1fc4299866b1712 0x50409b80ef1146) (w 0x2f405a809f023e 0x3be00081ef067e 0x36a44f685c115a1 0x24bc446807b04e6)) (q (w 0x228c4868afd089e 0x2d43e880bb023e 0x2264000833f017a 0xdc0f780ef088e) (w 0x91c147830084e7 0x9cc09c87f113de 0xcfc05e80b50fa2 0x22a443f882f0002))) (q (q (w 0x3bc0f7844710e2 0x31ec186856081df 0x2d405e87d101de 0x40f7833f0176) (w 0x6340c287d88003 0x7be0c2870481df 0x9ce07783650d8a 0xb840ba8c7701dd)) (q (w 0x1e52180c2c905be 0x200a19fc4e9030a 0x150c2924447830a 0x132419f84710cd7) (w 0x2e9c180830501a6 0x19ee14e84e901de 0x15c42b386b107d9 0x129c281861508ba))))) (q (q (q (q (w 0x36cc264839b08e2 0x13a469285b101a6 0x3562343c5fd0c3a 0x1b6630a8785128e) (w 0x149c69b83fd1925 0x15c436c814b0a86 0x75c2cf859d073a 0x19ec34383090382)) (q (w 0x5d40778ba71ae6 0x249c3bc875d0e6a 0x1e3c3a789190d9e 0x16c40a98a7d118e) (w 0x24b430e8249061a 0x92233dc29d09d2 0x704186859f0b8e 0x16c41808b87060a))) (q (q (w 0x2f72180c15314fa 0x13f40c2880b1552 0x75c2cf839709be 0x3bc5d381750382) (w 0x2622394cd7301ea 0x9242b285fb04fe 0x351c3948309061a 0x29f433d80f50602)) (q (w 0x16c449381530eba 0x9ce5d38d7304e6 0x9cc180c1851019 0xd9451c427383de) (w 0x8c1c7878c8cf7 0xc343e781170042 0x31414e84e90492 0x2ac43948308871f)))) (q (q (q (w 0x36d239dcd7301e2 0x1ca427187d117a2 0x1cec18683230492 0x16c40a98a7d071e) (w 0x35cc07880ef174e 0x3bc33d830102ea 0x401b8273000e 0xe3e09d80ee84e7)) (q (w 0x35cc0698687067d 0x249c3bc875d0e6a 0x1e3c3a789190d9e 0x16c40a98a7d118e) (w 0xcfe14e84e9125a 0xb7c17083d502cd 0x5d418282c9037a 0xb7e0778d73000e))) (q (q (w 0xb7c18486db0db1 0x24b4186861d067e 0x5d414e84e90492 0x16c40778d73000e) (w 0x1ffa16fc15314fa 0xa6c0c2836d0202 0xcfe6b9830d18ae 0xe5c13f88570b3d)) (q (w 0x138c2b284df0bf6 0xb7c07a833f0492 0x249c0a9875d14fa 0x4f41808d730b62) (w 0xec020838f01de 0x44a16fc11f006a 0x7ba19fc117097a 0x9221c7c0ef026e)))))) (q (q (q (q (q (w 0x2f43e883011216 0xb7c0f780bb016a 0xde000803704e6 0x252139c0a50ca5) (w 0xb2c63442df8046 0x103c080845f0946 0x1bc45ff8375156a 0xd542998247024e)) (q (w 0x246439689270dc6 0xf560538a70824f 0x2e6a25ec3530cc9 0x14a4289459f8582) (w 0x34c48c872d156a 0x12c461b452995da 0x182a343c49d071a 0x2f0a36cc19f0342))) (q (q (w 0x11e466a46db808a 0x4d41178b6c8de3 0x1a1e3438a76826b 0x1ca64018ab9101d) (w 0x2ca239dc3230609 0x9fc5e4477d817e 0x1e3605d8c388f0b 0xe3a202c43f0809)) (q (w 0x312a1c7c0ef0276 0x61440547958ae6 0x20961868ce28f97 0x1ae223ec47d1ac9) (w 0x5f43e4483d87f6 0x9f41008da490af 0x125430d489384f6 0xaf43c348998582)))) (q (q (q (w 0x50c59748c78282 0xfdc29048e3800e 0x1bf4144899a9217 0x43e4fd810e9247) (w 0x2f840c581a91495 0x242c55e492f875e 0x251614485f69217 0x238a4a3cb2b0e49)) (q (w 0x374667497f87fa 0x68c0d68c4081bb 0x266e52688ba931f 0x346a4e3c22d12ad) (w 0x1ca440349cb8312 0x62409885128e53 0x27be2388ab893db 0xab2294c1310a51))) (q (q (w 0x61440349fb814a 0x288e0c4891a941b 0x201c514c1770fd5 0x294e0be87b8949b) (w 0x30d2554c1891569 0x72c5d84aab8b1a 0x28241514abd8312 0x1ca2560c4710547)) (q (w 0x6245964ae793da 0x294e0bb8a5295d7 0x221a58dcb43101d 0x1d8c3f94b2588ae) (w 0x1e3c4ed81891572 0x34c6bf4b298312 0x153c238880f09b6 0x1e3c4ed8ca31652))))) (q (q (q (q (w 0x2ca60c489190cda 0x2cae40181810f51 0x1f9a369c6d30f91 0x2ca2597c88717fe) (w 0x111c0934b2981de 0x222443b88210fce 0x221a093cb290312 0x14b407781270d66)) (q (w 0x2dc30d41278312 0x3d4594c4db0e0e 0x2ca2598c47109b6 0x136c15180f50afa) (w 0x26046bd8ae708e2 0xcac3c7891913b6 0x27b458d4b298312 0x14b459449ed8312))) (q (q (w 0x27b258dc5450a8e 0x14b415184711236 0xa8e0c485450a8e 0x276c5738b311ae5) (w 0x15f40c4832b0f1e 0x14b458d84470546 0x28343594127824e 0x6242968127110e)) (q (w 0x624368816c824f 0x31407981148547 0x246e3228b688da3 0x15ec215875f0a91) (w 0xe2c154442b96d2 0x2bfc0c485288553 0x1aca294c189165a 0x14a444381890a5a)))) (q (q (q (w 0x2a642fd45298a5a 0x2d2c2d884f115ea 0x1f943f8854b08ae 0x1cb43b18b2f0fda) (w 0x249c48c87350eba 0x15242068a4d0312 0xaa458384710966 0x14a42e0852d1236)) (q (w 0x1f2c5a649ed824e 0x2b9e14483729533 0xa240458a5903dd 0x16c43ae85fb04fe) (w 0x1b440c28aff124e 0x2e9c6b983010046 0x27b454c891b02ea 0x49e0c481270a52))) (q (q (w 0x222c50489ef115d 0x2ad45a58d5c8a53 0x49c271852d0312 0x138c5a586d293db) (w 0x2d2c44546d38312 0x14b427186d31206 0x49e4f68547024e 0x239a369cd0f06f1)) (q (w 0x62456a48e78312 0x1eec0c387d893db 0x72c3d1418794a6 0x1b140b449ef8f66) (w 0x1aee0c486ba82d3 0x2f22504c1850ffd 0x294e09d8137034a 0x137254cc9690f0d)))))))) (q (q (q (q (q (q (q (w 0x13c453844dd88e2 0x12c028823895ab 0x10409b81a49637 0xd1a594c9591742) (w 0x5a44b48137034a 0x115c21c41698d8a 0x4dc4114b2f8312 0xd3c5e64b318276)) (q (w 0x2c1a59fc37504fe 0x363225cc4b30972 0x114456a4b078462 0x1ffc0c2856b0ad2) (w 0x1cb42a5854f0156 0x2ae449389190e6a 0x21cc436852d0986 0x21ac2fe818910ce))) (q (q (w 0x1bac691454b824e 0xa3414784f109ea 0x2ecc34089070e7e 0x206c296840d0b62) (w 0x634432886d10ce 0x49c21588710fc6 0x12e42a4454f8312 0x152c154842b0a9e)) (q (w 0xaa609388510626 0x35b4215c2d90db9 0xa3c375874d06ea 0x1a0439f8737051a) (w 0x1ffc0c285b11766 0xc4c43688671036 0x14b4438814f10a2 0x49c2a582a91236)))) (q (q (q (w 0xaa629488a0824f 0x282a0a9c18902a5 0xef427889db01be 0x2ad43c78aed081e) (w 0x200c0928189165a 0x12e644488870fce 0x3bc294c1890d65 0x14b426180ef0972)) (q (w 0x63435944b98bfa 0x14b425c88550fc2 0x2cfc1bc44b98312 0x153e47d8d7a8a93) (w 0x35cc39484fd1581 0x2722340c52d030a 0x5a404587378312 0x215247dc18906ca))) (q (q (w 0x49c29688fb0d66 0x2d32359c1890972 0x14b45b482a90d02 0x1acc32285450a8e) (w 0x61439442a98972 0x14b42be861508e2 0x8c36881ee8c2b 0x2aac5a68d7309fa)) (q (w 0x2e9c154861516e2 0x151c32086b302ea 0x49e25c812706ca 0x1c4a154c1890a9d) (w 0x308440744b98312 0x2e8402089588a9f 0x363424a89cc8c2b 0x19044e18ae3196e))))) (q (q (q (q (w 0x49c2a582bf0c92 0x49c48d80368a97 0xda093c1890a96 0x9fc46d40378312) (w 0x1a641bc817105ee 0x152e0c486eb0d36 0x5c20b6c18902d9 0x62426341718312)) (q (w 0x15b60c4856c898f 0x5ba2b4c1890ad1 0x6240b9416f8312 0x14560c4851482e7) (w 0x1442289c1890a25 0x6242b545118312 0x159e0c485668ad7 0x1332265c1890995))) (q (q (w 0x62426444cd8312 0x145e0c485168993 0x10da340c18912cd 0x62421c44378312) (w 0x10ee0c4843a8873 0x1a42359c18911bd 0x6244fb46918312 0x236e0c48a9c8e27)) (q (w 0x19c246fc189158d 0x62449b46718312 0x19460c4865091f7 0x24623c7c1890f1d) (w 0x62423d49078312 0x24660c48b4688f7 0x2bb2046c1890119 0x6245af491b8312)))) (q (q (q (w 0x22e0c4808a924f 0x24321d2c1890749 0x6243b1490d8312 0x123e0c4848e8ec7) (w 0x130249bc1891721 0x62449644c18312 0x259e0c48caa925b 0x29ba080c1890201)) (q (w 0x62454749c98312 0x13160c484c4939b 0x33e24d9c1891365 0x62420749f78312) (w 0x1b5e0c486d6881f 0x2bca505c18919fd 0x6241234a6f8312 0x5ee0c4817a848f))) (q (q (w 0x32f2547c18919d9 0x6243154a9d8312 0x25ce0c489728c57 0x1b32124c1890491) (w 0x6246bf46cd8312 0x2ad60c48d8a9557 0x360255cc18915b9 0x6245b74ac18312)) (q (w 0x19de0c48676958f 0x2bf2000c1890001 0x6242b04ad58312 0x25360c4894c8ac3) (w 0x2c224d3c189134d 0x6246884add8312 0x2bce0c48da295db 0x241a0c4c1891319)))))) (q (q (q (q (q (w 0x9e4045498d9a62 0x2c2636784ca95fb 0x37664e80dd0ff9 0x2982596c27b0115) (w 0x26942664a6181e6 0x5b44748ca4934b 0x8bc63085dc967f 0x2446488856a9687)) (q (w 0x1bda5a3c04b02bd 0x259a279c4f309ee 0x22a27bc3e1042e 0xc3413f8b5b9096) (w 0x2d7e1bb891306ea 0x9d45f282250af1 0x1e42254b638526 0x15ac20d85f896cb))) (q (q (w 0x2da622e87350eba 0x2db622885310ad5 0x3ea5b7c12302dd 0x2ac37740fb800e) (w 0x7ac13340ab894a 0x640f5897896fb 0x9ac13480a30062 0x1a6c4da817102de)) (q (w 0x124c567497985a2 0x275e4eb856a9713 0x2f125c8c2171179 0x25e41bb4b7d96fa) (w 0x5b24bcc6eb06f2 0x28606a81050142 0x35637589b51a51 0x6ac187835106e5)))) (q (q (q (w 0x72410782150cbe 0x26d413582690386 0x11b439a4b9b8dd6 0x20422b3c567173b) (w 0x13a42b34bb1830a 0x57c465811c8acf 0x454465809c976b 0x2efe34d86509777)) (q (w 0x109c2ed4bc382e6 0x2f8603c8d4a97b7 0x218a3aac75506e5 0x11b43ae4bff8626) (w 0x30d60038c3e9843 0x14c0af81110139 0x30e61a78754986f 0x193a5e0c3231781))) (q (q (w 0x85c0464b4f969e 0x31c61a78dc4987f 0x101263bc34f11cd 0xf1c5524405883a) (w 0xa2c46b4ca1879a 0x329603e81a691af 0x9f2636c2bd18d9 0xbfc62e827519a2)) (q (w 0xaf40d14cab845a 0x16b2658c309060a 0x11e425c4cbd83ba 0x332636781588973) (w 0x145a667c4790a2d 0x1a6c0b7472b8e56 0x2462347178e2e 0x1b6c03e8046988f))))) (q (q (q (q (w 0x22a668c3fd1502 0x1144714cd584fa 0x1c5c21b48e38472 0x8de47182368e2f) (w 0x1822471c11f02dd 0x17c0b74b7b96f6 0x337e02c892099b3 0x21aa671c11f1235)) (q (w 0x2efc555caab167e 0x175c20e8b3c967f 0x33e61a789ec99db 0x15aa67fc76d02a5) (w 0x25540b64d038a5a 0x17ea684c17700ca 0x8bc2a44c219842 0xe6e1cd859a9a23))) (q (q (w 0x241a68dc17719c9 0x28444b24d238d9e 0x182a4b2c47b19ca 0xa9c3384d2799fe) (w 0x8961128d0a9a53 0x342e0e085710b51 0x246a695cd230999 0xa246724d2f81d2)) (q (w 0x2996532878e9a63 0x22a69ac98508f5 0x2a4423d4d119a22 0x350658d834a9523) (w 0x11ea6a2c0c502bd 0xfbc57b4d478ea2 0x2bde35b84490896 0x15aa6a7c0bf058d)))) (q (q (q (w 0x29432e4d5988c6 0xdd417982f7059a 0xa3c14686eb0d32 0x15b232ecce50ca2) (w 0x113c4864d5d88ae 0x2a461f08a909ac3 0x145a6b2cbbf02dd 0x35ee23c8d7187c2)) (q (w 0x35fe42c885510c2 0x201c4078d7b1021 0x5c43fe4d7b9006 0x128c01786ee9b03) (w 0x103c3b181ed014e 0x19b40b780130e5a 0xef4091891b120e 0x28b2377caeb1552))) (q (q (w 0xce401680130426 0x241c336891b02de 0x1bda109c78f1322 0x106219cc4e509ce) (w 0xa4447344e58ade 0x361e1aa88e68ec7 0x28b2584cb09120d 0x7c4007824505ae)) (q (w 0x41c1bc80a1020a 0x11cc263400f82e2 0x112c1e38bce8143 0x307429241058892) (w 0x5dc3bf41078a42 0x3e007837483e3 0x8b45fa803b0699 0x9f403b829885af))))))) (q (q (q (q (q (w 0x15f4556477f9312 0x8bc5bf81dd0ef6 0x351c2e74a2d845a 0x132c69688068b9f) (w 0x1aec1354bcf82b2 0x6b414b4bf58382 0x29344664297835e 0x106404548cd90d6)) (q (w 0x25c64b88650949b 0x11ba6a3c2a70119 0xd44593446f879a 0x133425184849b17) (w 0x85c4e644858996 0x2482251c8751172 0x2efc48a44cd81d2 0xd4c660816e922b))) (q (q (w 0x1a6c072830f0622 0x19444908ce511ce 0xcdc1a8865a861f 0x34026cec16b12aa) (w 0x367448d86710c0a 0x3406328866f1456 0x36761ff82310bb9 0xc44033806d1a01)) (q (w 0xddc1bc830f06a6 0x2912187c46d0dc6 0x65460d4a4587f6 0x367e1fd88ce9837) (w 0x253a6d1cd791ab9 0x3696117827903f2 0x10120a3c0bb028d 0x4dc0ae4405807e)))) (q (q (q (w 0x36ae038843a9b53 0x2cda348c05f0d21 0xa245964b3787b6 0x16443274dad84fe) (w 0x26942ad4db18b26 0x19fc2644db381d2 0x19fe0a989a31552 0x36aa5edc41d17b5)) (q (w 0x2d1a4efcaed13be 0x5d40778ba70276 0x5d40498ba69b6f 0x29fc1ff85789b73) (w 0x50c6114dbb9496 0x370611785d89847 0x1bf239dc2b50e75 0xa4c0454dc38dd6))) (q (q (w 0x7ec5138c909b8b 0x24844f5891a9b8f 0x30d40488a8093d7 0x113420e844a8123) (w 0x372e08f815e9b93 0x131a6e6c07b0895 0x3dc2704dcf88e2 0xd326e8c3af092a)) (q (w 0xc2a6e9c6db1502 0xafc5a08c6f1b8e 0x2f45d08a9704a2 0x224c4f14c6f996e) (w 0x185c3148643151a 0x30e430a4629857e 0x32dc2bd87891046 0x22c144830d15c6))))) (q (q (q (q (w 0x1e2617e82bf1376 0x200a449c6430c29 0x2a6459887e71a36 0xafc4dd808b0512) (w 0x2e6412e89d2951b 0x317c4498a8d0452 0x7ec01b878905d2 0x1e26445830d05fa)) (q (w 0x2a36636825111d9 0xc1454688931045 0x2b12449c2bf0f12 0x224c64982eb1b42) (w 0x76c15f8789060a 0xd8c1af8c9285d7 0x76c65b877b0c2a 0xafc3c4830505d6))) (q (q (w 0xddc3c2808a85d7 0x5b446e86e31226 0x2cc43f3880302ee 0xafc636834d023e) (w 0x286c595478581a6 0x215c401489382ea 0x4644498823122e 0x22c6b18b010512)) (q (w 0xd3c3c2820d145a 0xafc3c483050382 0x23b441142eb85d6 0xc1417588579386) (w 0x267a175c2bf0f12 0x1874442817d09de 0x208c63780f71006 0xafc42b834f1116)))) (q (q (w 0x3234409888689df 0x21dc40180fb02da 0x75435680d31042 0x28ec00a859511ba) (w 0xa2408c857d0dc6 0x224c04586291226 0x13bc16b8233007a 0xc9410082070f92)) (w 0x8341288c9303ce 0x215c1a782e50f0a 0xbac54a8b7f061a 0x46615f82ed1116)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15436537888),(2,14794586003383372562438),(4,1026919682631073931),(5,1026919682631073939),(6,80274013634576),(7,29233222134314316329596796922178171858345584148490),(8,1188999232510689289),(27,1884343),(42,134706483552362),(49,133606165790750),(69,1425454),(70,32438948806682),(72,7637740264971633303691),(80,465522895143708307142464802077541291606022),(85,16617236416925606785221221818539524102),(86,916177787583101432530488442964),(99,527418073891008798754985894024),(100,12618090910408166268950),(104,455616342022563348727372857480),(106,130872972157180921396854798),(109,842273747041992851),(110,117659959230487),(119,1277985),(125,117657945956491),(128,32989308665882),(130,8412710712440176369806),(131,8117553796211801292946),(135,127008761389254),(140,1094487971699548238),(147,1094496220117393614),(153,122407096840672632358789126),(154,8670811988390866796682),(163,981883135527706767),(164,119859250954395),(165,133605830877365),(169,420),(170,212523165492200682788326650029407069528578917757329434),(171,12214255649),(172,12618090910408166268998),(180,1094478076094832797),(182,1288047087694594070),(183,1288047087694594062),(184,1288047087694561294),(185,1288046537603203086),(189,1072082975572320985181528924174),(195,10470228001),(196,3394610785512663367712),(197,972895730300936330),(199,10201727009),(209,11208376458),(210,11476811914),(211,12013682826),(212,15234908298),(213,14905419600110310195234),(214,11342594186),(215,11611029642),(216,12147900554),(223,194621209362531),(231,1058460275534569670),(232,10846928735012546469894),(233,10847144907794660253702),(234,10847144912192706764806),(239,1040455772025569454),(240,842258351797813276),(241,126456052383911),(242,126456052433063),(246,12765561280205473407007),(247,9799024673),(248,1441184320109928477),(255,1089998118585032911),(265,1193225992035504769351963476334033625973735442),(270,163425616307353245215308726278),(271,2150183021712667094620374800023562),(272,10994736881380184383498),(274,1058442131310518414),(277,39216688545572550453213186462837874828),(282,8707921672960638042284),(283,73148646149317538956542123),(284,1053937981860438154),(285,1053944578930204810),(291,3959816221),(292,6912933944),(295,1026919682966642856),(298,130307833036971),(310,166029410197518),(313,117570471157442691138142214),(320,2028404384168196360188290884845583),(331,97318457196682),(334,1753174),(337,16926990787607296603275286),(340,113259898961952),(342,282280554095039643588122443794),(343,282270278373146871828672757766),(344,8966135536155247419546),(354,950361788171845811),(355,1089971177462849682),(356,1089973376486105234),(359,12212194965348715659298),(361,64987511112381206024683534),(362,113652751934832970604118089),(365,126034796609696959604080660),(367,62871558931738411075223692),(369,1040455772025569327),(381,1914089222441812010),(384,15435874337),(385,101167351873674),(391,2028436574840827119644608366379039),(408,91276150149420264703877134),(412,15052993573043837698114),(415,55616786528941771532173456),(452,14499591248083033849922),(455,12550627361),(461,13208337187768711700553),(465,12027664488512367419398),(466,846849518089030855946956030024),(467,12027736550504451858438),(472,932341891634380939),(484,1094502817254269082),(489,1094495120404390089),(490,282280555275775397087943393303),(494,2028466290842674116885172300431366),(497,127007620407462),(500,12175256455500821782538),(501,12175328513094859710474),(502,7464189208565672839403260449718338),(514,119860794843279),(516,8634058125027780444298),(519,50032946708506),(524,1058448728716075162),(533,289708194589033360018655952924),(538,26599578134329822517215302),(539,1504246261309063182),(540,1504246261309030414),(541,1504245711217672206),(542,121508585685146),(547,13825064993),(557,1058466322915647630),(560,3837283081693209870350),(565,14027440272),(566,413),(567,119311039037584),(569,2028466291749516060052333485178886),(571,1058466873409659027),(573,424),(574,19109680895795185690677187267669344262),(575,284756435538732513787516280861),(576,14942268070955837972498),(577,34458149440711615975153682),(578,846853145309220564801958363154),(583,517972787932479526),(593,73148646000643767215185958),(598,1094503917571096746),(602,1103514964042612886),(604,517964540790104090),(606,123616354679162591376637986),(607,3394556719773790756886),(608,522474737285857312),(610,3394610784961363705887),(611,1540279456911474758),(612,1540279456911474710),(613,1540279456911376406),(614,391843406298734606),(622,972895727079022663),(626,8670811983991410974858),(633,15052993573043099418649),(635,264946674421302480245042307086),(639,842274297670213779),(640,14564376728),(641,930965367765784113939005112386),(642,119310770569368),(644,8670811985642087702675),(645,1693410638590050357),(647,111829881506892948152139803),(648,1558296054712647754),(649,1558296054712647706),(650,1558296054712582170),(651,1558295504352788506),(653,133055739748507),(655,2213875027614258954266),(660,6174662688),(667,15052993575241854238749),(676,11806758476523107713056),(677,1072108970797892674968132771862),(678,196819494387782),(679,1053962164874338334),(680,3394561215127013769238),(681,183623744045070),(682,409871548636438542),(683,12765628834200420605963),(684,12322888959833724805134),(685,10551929453568162258958),(686,355810211233259542),(688,5906038816),(691,6174728272),(692,193520221224992),(693,193520221159456),(694,193519952724000),(695,12013723786),(698,194620672491619),(699,194621209395299),(700,16242262243),(702,15705358563),(703,16242229475),(704,16443400371),(719,1094498968963309715),(721,23879015370781403396653070),(731,1612345298024587305),(734,15638249640),(735,15638003880),(739,118207567044679),(743,58830449360938),(745,130305953980587),(754,32947139713123221101887532),(757,130307833036972),(767,1040455773166624918),(770,117570471193471488694116358),(778,1094478076094898315),(786,1675403390463148084),(788,40380047020383043253189525130079043726),(789,4206321574548884439072),(797,206715166056503),(798,8966104026902922125513),(805,14362542169),(808,432),(809,14351864145614343323654),(810,3837319114888812216342),(811,14499438098204019736582),(812,1582191371073917348503010435743750),(813,14315123789751604543522),(814,282280554242631612774928891936),(815,14942159955973048975366),(816,1035945575932575886),(817,15089733908562725388294),(818,15089887040847405711394),(819,1094495670428688586),(820,3449143),(821,120410617389210),(822,3514655),(823,3547451),(824,30790016974870),(826,2203913),(827,468422745127256096),(828,3350797),(829,842273746169577610),(831,8080367507011749019670),(832,226504764424224),(833,3514641),(834,3547409),(835,73148498570861901555875986),(836,118477903405421912725274630),(838,3514649),(839,3514653),(840,14508844000472858901004305),(844,3547447),(845,3547423),(846,14499591230488700059682),(847,8412701700842472407194),(848,14794739135668052885538),(849,3187043),(850,3187015),(851,133606032556210),(852,3186983),(855,1040455770481934478),(856,1630361895557636173),(857,2213825479221526577166),(859,1026937277300465809),(860,8412701699742960402574),(861,303),(863,2069053383298060412922936460328966),(864,14352080331592878678034),(865,963869287847886934),(866,846779546028187787),(867,3219787),(868,2892087),(870,1504245711217238030),(871,3514711),(872,65289927079803932852248712),(873,1441251946517626912),(874,3383611),(875,32989308600346),(876,203417369329699),(877,114363102224523),(878,247606446115881701997610811420),(880,9799024707),(882,842269899086766219),(883,4026990623),(885,3547457),(886,129206509478058),(887,2028468768837893184546921813106717),(888,111829881547431942942285874),(889,3318091),(890,14942313105852063088706),(891,15052993570294320398402),(892,3318099),(894,175925618925600),(895,3318109),(896,15052930516600733884422),(897,3187019),(898,9799024670),(899,8966135548799832473746),(900,126453636218982),(902,116560246309013),(905,2066251526631850164238),(906,3514703),(907,24181431311140196295327758),(908,3187027),(909,133050705985650),(910,396364600662482975),(911,193519348686880),(912,27506309415048039130251290),(913,197367639392326),(914,8929264565456276480169),(915,71032915316044996990574763),(916,8634058124470709272606),(917,1292583126337929242),(918,3514715),(919,247616118703174372530829410332),(920,85771705991196),(921,128652659474538),(923,3691372576),(925,1094475326912929942),(926,10551929453568162258970),(928,963872580207853600),(931,1067478470241165512),(932,8043618171433854951451),(933,3481959),(934,3449209),(935,3416427),(936,3481963),(937,842270998598623371),(938,4026990640),(941,64383048328715367900954771),(943,133605831139541),(944,8966135553199758000274),(945,4026794001),(946,8633913992245169733770),(948,8523422700980246069390),(949,3416435),(950,3449203),(953,202325776531504),(955,1026919683100868776),(957,116009685147786),(958,116010826260627),(959,6457135138404014801035),(963,8633918497494601515146),(965,6973711533054328791094),(966,133605830647955),(967,416),(968,1040450275608510671),(969,1089954680358535200),(970,109412029908202684592807978),(971,10201276446),(975,1414162721943052317),(976,123615100291544634567647238),(981,824242854582894678),(984,810742502202146832),(990,564549020739889268130908872841),(991,83572682735640),(992,14315123789751940145186),(997,1876001),(999,55616380669045303061651592),(1000,14094090329),(1002,1058470171944280203),(1006,11437373169657520111647),(1020,133605831123122),(1021,972895727415115923),(1033,122407096840658888262115334),(1034,118211795427475),(1036,100065357152310),(1038,102264380407866),(1039,3367548648892260790728930442054176270729756678),(1041,113259496685646),(1042,824256598410469415),(1043,14315123807345938333762),(1045,119856566452314),(1048,1414162721406165018),(1050,70730683825120790760251596),(1052,8634058125577939419334),(1054,8670996655768945770638),(1056,1441184319908610073),(1057,96768768655375),(1058,1058459725644292241),(1059,102816485294234),(1060,819754099772031033),(1061,1040432681274704047),(1062,120409073991837),(1076,117660227149882),(1100,1094498968694874259),(1117,1094495120471548102),(1118,1639370194860736556),(1119,11678122033),(1120,114363101986887),(1121,1504246261309063238),(1122,183623744045126),(1123,70730240963633838814290058),(1124,196819561537571),(1125,125359158403281),(1126,11806898094157930905656),(1127,113813011112078),(1128,68916852369334729495330955),(1129,3246987262537337356310),(1130,1103514961828012178),(1131,1360112928807968785),(1132,1058459725644046478),(1133,193519952330769),(1134,3383583),(1135,10551803340134145040406),(1136,463919143889264672),(1137,1288114707726852110),(1138,69520097640890996886749299),(1139,4026925088),(1140,10551947470165694996502),(1141,95668988412047),(1142,103366643605651),(1143,932357836364963985),(1144,94904624852840169098043423),(1145,194067560792096),(1146,157783677075488),(1147,12765628834200219279389),(1148,1094498968963571890),(1149,7785349176),(1150,1058466873409683663),(1151,202326045761640),(1152,3383599),(1153,1026940026482163865),(1154,1094503917571219669),(1155,428),(1156,193519952723999),(1157,8634067138824709456011),(1158,5906235424),(1159,193528609767455),(1160,157786093256736),(1161,175925887361056),(1162,409860003831472142),(1163,1094475876802961555),(1164,827042477460455760500823244872),(1165,17594266632214),(1166,1058449279075868826),(1167,930965367765838141739759968290),(1168,17594266599438),(1169,252227420206399502),(1170,73450766883216111613165715),(1171,1504253408134668358),(1172,932356186829086859),(1173,3837386686476415598630),(1174,7785472088),(1175,1040450275608486026),(1176,9664339998),(1177,16309330098),(1178,539769061058762446553242501160),(1179,63779392733266),(1180,262471398731836522570574807046),(1181,111526358554691710335696904),(1182,1094503367748239538),(1183,8966153550553756844182),(1184,8412692695292820635790),(1185,1026940026280878283),(1186,202317388120111),(1187,8929264587446643253417),(1188,269902968788123804504984715298),(1189,184175177629744),(1190,6912868400),(1191,1058448728514674830),(1192,15704342561),(1193,11142297321521979711530),(1194,117570471175457090184601610),(1195,1035927981598785678),(1196,1094478076094898346),(1197,1040440377856114857),(1198,73450582456316567458594962),(1199,11142315338119512449038),(1200,91282533294896190184472590),(1201,972895730301067417),(1202,48933636538400),(1203,24181431311148993462222862),(1204,133603213598858),(1205,170427993702438),(1206,8634058129426230091926),(1207,262466865186225991416331493382),(1208,30239925518358),(1209,14508844018487257410519054),(1210,2170465435547780508135207559380998),(1211,2629947),(1212,8782530966338077492384473463119886),(1213,1044962122311065775),(1214,102816283861146),(1215,8929210537655454359691),(1216,3514721),(1217,2892097),(1218,3481935),(1219,2744623),(1220,96768768655499),(1221,86322065391674),(1222,409845160357371918),(1223,127008760807562),(1224,3416379),(1225,8929066404873044705419),(1226,1040449725382910154),(1227,120410416455834),(1228,3481903),(1229,601708682971479263127449272524),(1230,3383607),(1232,3209985700644386029599),(1233,3449175),(1234,1292580927314640918),(1235,26599578080260235488083990),(1236,13355924648406880313355),(1237,233653469315120),(1238,2547999),(1239,126456253759655),(1240,117659959255191),(1241,463901001410535438),(1242,3547439),(1243,12064621012759039246370),(1244,792729752825872427),(1245,1040432131183337622),(1246,125359158419656),(1247,117659958714422),(1248,2892119),(1249,103366643826827),(1250,1589797059895279630),(1251,8486344547104015368331),(1252,481918149437308975),(1253,100059584921630),(1254,26391433527334),(1255,8670811988390934077609),(1256,1062978718233223343),(1257,1094504467595583658),(1258,3383631),(1259,184174372323360),(1260,124807925784691),(1261,3416411),(1262,968388282987126926),(1263,23879015370789649801011222),(1264,936862535235518608),(1265,8633923006042299809964),(1266,123616539322239865447612450),(1267,990912328639307915),(1268,1040432130981970062),(1269,963141229284199191599240175638),(1270,4026990624),(1271,8486322008206566809616),(1272,1089973374874959933),(1273,196819494158374),(1274,8966144560948835467414),(1275,3288653839),(1276,120960977551507),(1277,282280554095039643588122443799),(1278,1026941125658214554),(1279,1053905541636317214),(1280,1040432681274695830),(1281,175933739204640),(1282,96217066487946),(1283,7933036814229268979851),(1284,12482723873),(1285,270241818246037521),(1286,14630469665),(1287,1044962122311000233),(1288,3481969),(1289,71032730812578761746538634),(1290,129206173802669),(1291,14295900304),(1292,8634058125027579117706),(1293,6494024117452704669832),(1294,8634062630277010899082),(1295,8486484158686758821927),(1296,3039543),(1297,347),(1298,113812742193233),(1299,102816753819802),(1300,981870486713802783),(1301,2028404386284037923462673126735878),(1303,1094478076094660755),(1304,206724629602360),(1305,1693416687716180024),(1306,129207784136843),(1307,11142315338119445266446),(1308,846779546565034122),(1310,8670987639222433071242),(1311,1040450824424702118),(1312,8117409653533988520083),(1313,1058466322848465038),(1314,8670996659618042208395),(1315,175925551824928),(1316,202317052108817),(1317,1040455773166624934),(1318,1058448728715903022),(1319,8523413693780991590574),(1320,1666447868322136114),(1321,842269899086864539),(1322,13651108582383788974135),(1323,1026941125658230984),(1324,1058442681200550027),(1325,120960976576539),(1326,2089335797133173826439968242941962),(1327,990912328639144083),(1328,1094493471136489619),(1329,247614002861602096447494873094),(1330,63779392602162),(1331,103915594293390),(1332,96218677321870),(1333,11585073225236054728730),(1334,109411771653779054783848495),(1335,355801964828868625),(1336,282280555275775397087943393298),(1337,1058466323049865370),(1338,824256049930616982),(1339,1035946125889749142),(1340,972895730905194646),(1341,1094495120404332698),(1342,3449191),(1343,1040449725315760270),(1344,114363102093451),(1345,8412710711340798935190),(1346,8412710711340798976150),(1347,118211594494102),(1348,120410617782426),(1349,99517681959056),(1351,4026916896),(1352,486447589735653418),(1353,1035928531555958934),(1354,1094477526070509718),(1355,1094477526070542490),(1357,119311374598343),(1358,517946946456313882),(1359,932353984919879819),(1360,1094495120471548054),(1361,1044962121573015718),(1362,1058466322915647686),(1363,6715398548333900587023),(1364,6174736416),(1365,86446239720617418101612566),(1366,1094498968359362743),(1367,8117414157133615882380),(1368,828762948898070675),(1369,409871001766641678),(1370,708167595791243854139286085654),(1371,421967084667289578646179748031015021772834),(1372,6980042808),(1373,1099011915513651410),(1374,463901001343385614),(1375,1094504467595583690),(1376,708163969013839053447290413078),(1377,1094492921246490777),(1379,188030850195478),(1380,11437499272096421175334),(1381,125908511481958),(1382,564565645462391544464620978314),(1383,1040449725517127830),(1384,1094490172064940138),(1385,7637771781922016583734),(1386,5906227232),(1387,1058460275534053515),(1388,129207784661197),(1389,129207784562893),(1390,409860003831472150),(1391,73450582456301174027010102),(1392,1040428282691272873),(1394,103366643761299),(1395,175925887434799),(1396,7674777879852000403510),(1397,6174670880),(1398,10551893420373096783894),(1399,102815746965565),(1400,26296202859679909463449626),(1401,193519952322577),(1402,202317388120143),(1403,69823878784447326914224270),(1404,8966176068551893532811),(1405,65889888668765151050661916),(1406,96768432914478),(1407,13825089566),(1409,8412692696942356586638),(1410,7933054830278254051511),(1411,71032767692543465094471831),(1412,48384350666774),(1413,175934544412704),(1414,1044962121573064870),(1415,128107534688406),(1416,1040449725315375251),(1417,1040450275608436886),(1418,129208119345182),(1419,8966104026352293486731),(1420,1058466873409683661),(1421,8633859946850014077069),(1422,202317387915311),(1423,127008761110703),(1424,8670996659617572446408),(1425,120410080518298),(1426,119860592590929),(1427,1842027226665984034),(1428,1094478076094898333),(1430,96768164479022),(1431,183623744012302),(1432,927844338112880718),(1433,1058466323049701515),(1434,2068998919981883390543564107759622),(1435,120402764980251),(1436,1089992620221554834),(1437,73752592536779443454320793),(1438,8707921672962785788108),(1439,8043618171432110120982),(1440,1099011909875818634),(1441,71032730812568866141888668),(1442,1058466873409495179),(1443,66496823744058005491163275),(1444,247613398287984797593985490978),(1445,6174736463),(1446,125359158263965),(1447,8929287102147990094003),(1448,534855084556336815274632355976),(1449,1666456664415027250),(1450,3506207),(1451,21475328025),(1452,8929206035155875692742),(1453,1040432681274703918),(1454,126458401571015),(1455,1441278886632980512),(1456,127008761258150),(1457,599232802376341099175820443793),(1458,936862535235281035),(1459,986391685037965469),(1460,226504563097632),(1461,8929066404872709161106),(1462,1585317101915709472),(1463,10551803340134145040398),(1464,1058449279075721355),(1465,86441553801713007995387935),(1466,63475173277808086433841299),(1467,102816485187731),(1468,8929264583050610270409),(1469,111833608276130740463616023),(1470,411078048925822023393198867443441444667426),(1471,1094477526137757862),(1472,1026942225773822109),(1473,13651113095329265180691),(1474,846779546028163223),(1475,8929061901822569136274),(1476,8523382168583599734931),(1477,981870490338172944),(1478,1094495670428213395),(1479,8929070911221921120426),(1480,110016271317445334008168491),(1481,13577844094016214917191),(1482,842273746773524627),(1483,65288746528717261354746001),(1484,8966176069101918019757),(1485,71946493676244855658828510660783128590),(1486,353),(1487,129207784546474),(1488,1094478076094898330),(1489,1044962122311327951),(1490,1058466323519676623),(1491,1179681),(1492,100065222467638),(1493,12322906976431257542726),(1494,262473514573395310948597170186),(1495,1058459725174284427),(1496,16241279009),(1497,193520221151264),(1498,37887237359087562859652910133361606792),(1499,194071050715184),(1500,8412701696994047139994),(1501,37887480728195765903539943364824760456),(1502,927843788289327131),(1503,287),(1504,73146838206245638688153714),(1505,17044175241230),(1506,411078048925814595148352666896638757109794),(1507,8412526042313250930856),(1508,792729753094414482),(1509,1062970472500002995),(1510,846779546095444138),(1511,846816881224395287228716867654),(1512,1094493471136735379),(1513,1094495119531794579),(1514,1094477525197996179),(1515,1666430276136091730),(1516,846779546095444141),(1517,129206643695786),(1518,98967590600734),(1519,1089990971155439762),(1520,62871780292669494613074056),(1521,986399381686542483),(1522,1040455773099507878),(1523,1094503917638443174),(1524,8375664084311025746090),(1525,101716571013289),(1526,8929066404873380405418),(1527,995415378779332754),(1528,129207784300717),(1529,842269349196808334),(1530,91812442529806),(1531,85772108242972),(1532,119856968712281),(1533,981886983817895994),(1534,8670956117324985655441),(1535,133053121708089),(1536,8966153565948462940307),(1537,8486321992267675230262),(1538,127006881923171),(1539,102816485359786),(1540,1058470170803527855),(1541,102816082649234),(1542,842269899086774417),(1543,788210208870621214),(1544,1058466873409249419),(1545,129758144512139),(1546,13208386729564038815782),(1547,202317388111920),(1548,202317388111919),(1549,65289410557456870878118033),(1550,914332989407846546),(1551,1896078671618916402),(1552,6979977264),(1553,544759813611985542716354347147),(1554,990912328639144093),(1555,13355929156955920621615),(1556,1094503917571219657),(1557,113261912137782),(1558,927841582420713487),(1559,123616354679158742280585245),(1560,792729752825061391),(1561,96768767614991),(1562,96768768565387),(1563,36558171682014199202284711022618157201),(1565,579425459663930110100766834826),(1566,4219253764885110406635521900691482),(1567,481917599077490714),(1568,127008760987814),(1569,932341339932188702),(1570,133056342933609),(1571,8412526041763293757582),(1572,8671005660219421343883),(1573,13355924648408021327914),(1574,1058449279075877039),(1575,981870491076845706),(1576,100065961246871),(1577,62871780364736984255660168),(1578,113260100714639),(1579,968375087236792473),(1580,13651113095330339184727),(1581,124806650757288),(1582,8412557571359201657000),(1583,1026919682631073959),(1584,8043694750228364476572),(1585,206715971493944),(1586,1099011914909573335),(1587,990912328102273181),(1588,247613398103517356856889974818),(1589,3691380768),(1591,73753441141035734158958730),(1592,134155183431741),(1593,968374535332282392),(1594,79168125919262),(1595,12683968544),(1596,120410617364555),(1597,968375087236792467),(1598,1040432681274720431),(1599,69823878640316744065187990),(1600,8080516174183870578843),(1601,127001244287006),(1602,11437499272096421175318),(1603,114363102445583),(1604,1094495670428459155),(1605,102816485359770),(1606,1094495120404078731),(1607,846779546028318867),(1608,1026919682631098536),(1610,8486430115490425069607),(1611,828762948898177171),(1612,981870484633411611),(1613,8486484121854260568154),(1614,963870386016215063),(1615,8633913996085943459883),(1616,1058466323519627465),(1617,85768014356507),(1618,932343540901625999),(1619,6862837345655286128655),(1620,1035926881885814886),(1621,4766930814040091064588401508540555),(1622,1288061931101593622),(1623,968367938397724810),(1624,842274297670189194),(1625,62870562861605474578579596),(1626,126454038577185),(1628,118761685672083),(1629,6936696433977169379421),(1630,1040455772025577647),(1631,238047958810662),(1632,16616688732437931716369072554770653190),(1633,1058460275534078091),(1634,102816619585674),(1635,67133518563449852033142546417290903586),(1636,15827824379233628250182),(1637,35365286531785604236451874),(1638,122406174417886809864421391),(1639,12765664862997775466522),(1640,8080610766818475344011),(1641,1094498968963342483),(1642,93469629595694),(1643,747805852612901954708832616486),(1644,10551749296938616569873),(1645,1396146124410445865),(1646,6863017558368784269427),(1647,78617229123606),(1648,269902968788123807254300688418),(1649,85214298890262),(1650,3758489632),(1651,1094503917570941109),(1652,13873626945170107203636),(1653,767611684168065468537604784168),(1654,8707921672962785812686),(1655,936862535235256395),(1656,103916131229862),(1657,8929061902373466005673),(1658,65289705903524282327285908),(1659,100066027577372),(1660,12684034080),(1661,247606446115877198397983440924),(1662,932341341543014539),(1663,371),(1664,1115127104275570395223909618900013957127421958),(1665,193528878202912),(1666,5756032695184325312527),(1667,13825605713),(1668,64639512227612888347525847018241212431),(1669,127558851780647),(1670,842269349196734606),(1671,12215058489),(1672,11806974655894640771104),(1673,824254950418817166),(1674,68916815309192502525001883),(1675,15369650290),(1676,100065222270992),(1678,1040455771018879144),(1679,68916815340722098231640220),(1680,1441182670641168413),(1681,343),(1682,25233760344),(1683,63228495937586),(1684,517946396499173398),(1685,47834259308566),(1686,8043744286519219970071),(1687,391843406298734618),(1688,3758481440),(1689,846779545893945483),(1690,335),(1691,8117346603139205382289),(1692,8412557571358463312011),(1693,986401580642426958),(1694,6863008500583537827867),(1695,66498483964537087903039633),(1696,579412764798945852448534831245),(1697,986401578629161038),(1698,66496823744058005826723980),(1699,517946396431958042),(1700,16949685320931284633034605010952142854),(1701,62870046285209169762017416),(1702,10470162465),(1703,1089987120515678387),(1704,824242854582894622),(1705,851283145185796126),(1706,113261912113209),(1707,810742502202245148),(1708,193520220766225),(1709,109411734719758510718410799),(1710,193519952715808),(1711,7674566190327541407759),(1712,14026473504),(1714,17594266632206),(1715,487301631484064890391735115939970007236679),(1716,856725236208822013031818412063),(1717,108203104088588605979025455),(1718,13872987473606244515896),(1719,927843781712404495),(1720,12765628834200420999194),(1721,1245217),(1722,113259898937422),(1723,127558852329543),(1724,102264782659642),(1725,856727655831627959765636988954),(1726,71032730817082911062605962),(1727,7018293144695921571928420030791706),(1728,10552357294983006568462),(1729,66800715464475091397607563),(1730,8523418197380820164758),(1731,32438814507037),(1732,1040450275608486038),(1733,15089887045796214743074),(1734,1022435325195247754),(1735,1058470170803527819),(1736,574473094970082798742581854344),(1737,1040455771018895529),(1738,1058470170803191946),(1739,963869287847886937),(1740,85771571306524),(1741,196823789396038),(1742,1058470171138973835),(1743,1058466322848489614),(1745,12987345580990401036320),(1746,1058448728514699406),(1747,166029410254886),(1748,56826413324833400558870668),(1749,12322780866295170981919),(1750,11141234737),(1751,842270998262923325),(1752,15369732284),(1753,26297162157928485549760526),(1754,8929174493463661822102),(1755,990894732291956769),(1756,792711609139134497),(1757,73148535450834849361936523),(1758,68916852360328629752225946),(1759,73450656099160081296490635),(1760,1062978719843836079),(1761,238048025894944),(1762,97318390079534),(1763,68915671633577930871070874),(1764,113813212414094),(1765,8117288054694178029595),(1766,936862535235526801),(1767,1540347076943732806),(1768,8966158069548157690003),(1769,936862534497353867)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561523 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a42be8a7f01f5 0x18546788329036e 0x16a41da41e796fe 0xc9407a8c5b0b7e) (w 0x113446781e783ce 0x944119803d008a 0x81e30a8cf116fe 0x177c2ed836303cd)) (q (w 0x233c67882890bf2 0x18546e187670086 0xd3401d827d0116 0x3bc5bf830d057e) (w 0x4ec021803b089a 0x374c2278207069a 0xa2404541e7857e 0x81e1bb827f186a))) (q (q (w 0x14cc2b542d78dc6 0x201c10386e91302 0xb5c46e816d03c2 0x113c30a834f01de) (w 0x374c0a1813b023e 0x2ab20f0c0d3057e 0x1134330857d09aa 0xac42c98c5e840f)) (q (w 0x81c0ed85a50c2e 0x94401e8045089a 0x79c0f08a9715f2 0x1a9a0f0c615057e) (w 0x2a5c1288dc718b6 0x79e17281fb057e 0x81e15f86430c2d 0x169462d8753135d)))) (q (q (q (w 0x10c01d844d040e 0xc140fd82e503ce 0xafc30a81e10616 0x6a43218c6e83c3) (w 0xac62c681e104a3 0xc3402c80ef1245 0x22c49f85a51432 0x2ca46478b990282)) (q (w 0xba462d82b11742 0x7842c681a918de 0xc2c18281fb0382 0x1e340d142b1857e) (w 0xc2c15882071742 0x692158c1e1057e 0x94216bc95911da 0xac416b82070b1a))) (q (q (w 0x2e8208cc11903c2 0xafc182830b03ce 0x79e1a08c8083c3 0x17ac103c1b917d9) (w 0x231c38d425184aa 0xba627485688563 0xc0a175c4e90ad9 0x1c46343299846)) (q (w 0xe3424389fc89df 0x12446c2857c871b 0x2d944f045eb91f2 0x198633580ee8c53) (w 0x2d02353c36516cd 0xc8c55846e9800e 0xb5e30a82d68f0b 0xe323c4c9e71215))))) (q (q (q (q (w 0x67410f438d8726 0x2ae1bf80aa843f 0x2f3a1c9c195186d 0xdfc23e48578986) (w 0x90e1218b9088fb 0x5ba442c22f04f1 0x1c404548939a12 0xd8c1af8c5a918f)) (q (w 0x248e18987fc9217 0x1122421c27f1085 0x32ea49fc8cf0e8e 0x267e28b8511023e) (w 0x59a201c41d0805 0x5260a68149006a 0x5a220ec3210f89 0x81457049af86ca))) (q (q (w 0x343404549e7941e 0x221c0988866945b 0x4c46b84a3b9006 0x1254161861a951b) (w 0x29d60fc8a74952f 0x102a54cc03b0299 0x1c0404aad807e 0x60c22c8aea8103)) (q (w 0xbdc16582ae9563 0x58c07742af85f2 0xa444b24ac582ea 0x2be6189885095c7) (w 0x18a580cc631019 0x200c40387ff1ab6 0x2cae148879c80c7 0x1b425a0c0f30f9d)))) (q (q (q (w 0x8045bf4b679206 0x3420ebc1d7139e 0x3cc06040d1832e 0x5260a481608183) (w 0x14aa5bfcca504f9 0x2dfa59cc5271672 0x774078856f0462 0x20325c8ca0118fa)) (q (w 0x2c5a5ccc85f01d2 0x6a430d4b178802 0x136c292856f016a 0x2f3e33384910802) (w 0x1dfa5f6c293174d 0xc843dd42318462 0x308e1868c570eff 0x2f720aac3bd02a9))) (q (q (w 0x61a1dec293052a 0x1ec394418786ca 0x201c04d880508f2 0x150c2a388cb1206) (w 0x290408a88110a5a 0x202c06288ed135e 0x3bc6068365189a 0x5d46b98021077a)) (q (w 0x3146d44547836a 0x1b145bb87048e53 0x323c382480b9aa6 0x354c362880b17ba) (w 0x3222a3c54701de 0x374449e40c99a46 0x1562405c2c1092a 0x21822acc5b11296)))))) (q (q (q (q (q (w 0xf8421b493d948e 0x291e2b9854c9297 0xb9e08d82e70229 0x51e1a58147068d) (w 0x30360928ca30fc5 0x1f9a3a4cc990e91 0x85c36b4c3786aa 0x2ec058815e9873)) (q (w 0x34f442c42c98592 0x31b6626808a98af 0x17e2637cda50115 0xfc4974c818512) (w 0x166a649c9950896 0x14cc3774c999ace 0x1ee619087b88ddf 0x1784651c3bb0ded))) (q (q (w 0x15cc2fa84ab0a9a 0x74c12485b118c6 0x64593865b0d52 0x1a645648c8506a2) (w 0x54c53e874d0ca2 0xa3c146846d0eba 0x7d40f5859c8957 0xf0c49d85fa994b)) (q (w 0x2d44dd43c38782 0x15ec3c6493b8582 0x122427d84da996f 0x21cc2b988709977) (w 0x300e60188609a13 0x254a686c4e91219 0x32841ca4d1b842e 0x47c6b24ba5974a)))) (q (q (q (w 0x194434d8b6e9a7b 0x354e4b4841896df 0x24a25bfcb7f0115 0x24bc1d78d5b87fe) (w 0x241461483949ac7 0x30a60988516920b 0xfa26b3c29b1a4d 0x1624209824b059e)) (q (w 0xa1c02f8978859f 0x368625881149b0b 0x2252577caef151d 0x161444f88b118b2) (w 0x13a426348958b16 0x201c378880e98b3 0xc842b04da9901a 0xa244a683009b87))) (q (q (w 0x37561258c809ba7 0x36826c2cd850ca1 0xa2433b4da1896e 0x6a40a080da8cef) (w 0x2d453940db8bba 0x1f44e34dd78172 0x13436d8046938f 0x13603c8a8107e6)) (q (w 0x22a6ecc3970e39 0xa2457e4ddb9a62 0xa446724ddd84fe 0xbdc0728a2a9bbf) (w 0x1f8c3ec81c112d6 0x22c3cd86e51312 0xa24148828f051a 0x1bac34c837304fe))))) (q (q (q (q (w 0x1fb43f08cf70ca2 0x2a2a1b9c0270fca 0x3bc4734a8b836a 0x7744c48de184fe) (w 0xd2a1b9c373006e 0x274c25686470086 0x22c0778a8e9bc7 0x2594486437386e6)) (q (w 0x3bc6f3c2891bcb 0x3bc6354de988ae 0x14c43f54deb8fc2 0x14b437b829d0cce) (w 0x1fd427884e909ea 0x12ac4868aeb164e 0x1f8c3f9804506a2 0x1dc3728a591bba))) (q (q (w 0x9fc148836f0f36 0x1f8467b84571bd6 0xdcc3f287db0fda 0x37921b9cde90fbe) (w 0xdc0ee898904fe 0x37a43ef80ef08ae 0x36646f3437386e6 0x1f403c808b1a9a)) (q (w 0x36b2255c3730fce 0x11ec672874b1b36 0x1fc401b8cf701de 0xdcc3f3844d072e) (w 0x13a4077890c9b37 0x113c6cd8a7f0fd2 0x12ac1b987e70892 0x366e6ee85fa8957)))) (q (q (q (w 0x22c0e580370fc1 0xe5c4f981c104fa 0x1d2c6cd844f0896 0x16c4236847b0eba) (w 0x39c3ec4d9b8fe2 0x117c27484cb0142 0x9c3ed87ed08ba 0xe5c0a989a30fd6)) (q (w 0x113c41a87e90896 0xfc1ff8d9b07fa 0x1f9c25583f3008a 0x3bc340437386e6) (w 0x11423683731bba 0x2aa21b9c4ab007e 0x1646d944ab89d2 0x1df467b44cb872e))) (q (q (w 0x82462047e9861a 0x82c2df48358b52 0x3bc2b043d787ae 0x36ce27482489b37) (w 0x1ee467b89170e61 0xa7248bc373061a 0x138c2748bf714c2 0x245c1b987311b36)) (q (w 0x125449284e0922f 0x29860798730924b 0x30341a8840f18d1 0x33941a783490fc6) (w 0x1fb43f487d913da 0x1fac05e87e50fb6 0xdcc3988cb90926 0x13d414e8a610fa2))))))) (q (q (q (q (q (q (w 0xdcc2748bf709e2 0x35723f4c0ef09c6 0x15824c1c6fd1306 0x13fc39847e98fd2) (w 0x280401b4a6186e6 0x33dc39880f117ef 0xdcc3f4830d0f72 0xa2406a86508fd3)) (q (w 0x355c11e81ab199a 0x1e1407880370e4a 0x1f6c3f68731013e 0xc343ec83730fca) (w 0x33dc18f831b0f72 0x1ee21b9c7df122e 0xc343f4837314c2 0x1fa43ef8d3119ee))) (q (q (w 0x1c960ee803686e7 0xd2a1b9c0ef06e5 0x14943838c650c9a 0x37241ca464d8922) (w 0x1e1606c88e88e63 0x1cc61d78acb0e61 0x20ca3dcc7910912 0x1f7e0ce81a11896)) (q (w 0x377a3f4c36512b1 0x6842e549178302 0x210466041a1833a 0xa2c4e28d589083) (w 0x19ce32b8672938b 0x213a530ca451af9 0x1f5c19081911a62 0x30362a18c668323)))) (q (q (q (w 0x243429784530ded 0x26045b684f31552 0xc746724c4b920e 0x119c4de42838506) (w 0x35040b14c679166 0x472634c195027e 0x8c271809502b6 0x14f45c08aa90d6e)) (q (w 0x65441e8c690a5a 0x484329415b827e 0x486188865b1126 0x138c5a8897f0561) (w 0x14ec554845b0046 0x56c2968c67137a 0x644698830d069e 0x213c5d88a8f1166))) (q (q (w 0x116c27783288563 0x13be2278de68653 0x48443182b10652 0x22cc0ad87f506b2) (w 0xc34483866d0322 0x34c454782d1069e 0x2244035806500b2 0x220c328897900e2)) (q (w 0x22c441b8bb10512 0x2ec42774121909e 0x9cc61f415b909e 0x7ac32d86051236) (w 0x56c22d88b90946 0xb44090887506a6 0x19402c8d31151e 0x25e4038889100d6))))) (q (q (q (q (w 0x2ec414488830ca2 0x48642788b1106e 0x23c40f582f113f5 0x213c45888b90946) (w 0x56e5d8887515ba 0x209c45e845f1901 0x29c66686530eae 0xf6c0f685170a5e)) (q (w 0x4c40ad85c10892 0x1cb443a835315ba 0x264423d8a11120e 0xb442368b690f1e) (w 0x19402c8d31151e 0x25e4038889100d6 0x2ec414488830ca2 0x56e42788b1106e))) (q (q (w 0x1ad40d581eb19ad 0x246c053851684e7 0x9cc409865f0563 0x1cb42e0844907b6) (w 0x9ce23d8999120e 0x218c44e8769006d 0x246c06980df01c2 0x229c5d888b30256)) (q (w 0x17dc2e285148653 0x7d4299812504ce 0x22e40d5835b03d6 0x2844483872d04e6) (w 0x2a3c168847b1332 0x1ac03280591a62 0x19444bc80711122 0x20dc5d882891106)))) (q (q (q (w 0xcac36f884f1162 0x31414b415b82b6 0x8c271811d0136 0x128429783951552) (w 0x32cc37b80530096 0x1fd4640819508be 0x220c11e83590496 0x2a3c0c888b31162)) (q (w 0x11b45b4847b1422 0x213c698830d0512 0x198c453815b1762 0xca4666806b00ca) (w 0x16403888910242 0xa24441865112f2 0x20dc42788b11762 0x12841e0882682b7))) (q (q (w 0x113c35b8c21121a 0x484194865302b6 0x1c4032806b1122 0x19445b4897900b2) (w 0x220c41b828908da 0x2ec442788b31162 0x1cb409582b08243 0xc3467c415b920e)) (q (w 0x10da0c8c11702c2 0x14941ed852d13ae 0x340c29042678a56 0x1c5c46e83db0e6a) (w 0x99e133811f02de 0x22c444188371b09 0x213c09087b71762 0x2b8c48641219022)))))) (q (q (q (q (q (w 0x13e42b0427388c6 0xac613987b6852f 0x2272194c4f91b85 0x48427184e91ac6) (w 0xf065d8890c86b7 0x1edc03d8dd90895 0xd6c1e0844f08c6 0x13a456a435b8242)) (q (w 0x2ec41ad88910783 0x128e5d883c086b7 0x22445c8830d0ac1 0xd6c43184e90946) (w 0xd6e09088111762 0x358c48188450561 0xd6c44e8bb11166 0x1fec0c842b18242))) (q (q (w 0x1c6c0ca80c501e6 0x9fc6268a5913e2 0x1edc27189650a5a 0x115c1398ad515d6) (w 0xd6c44e82b11122 0x6460908bb1069e 0x6443eb8bb10651 0xc4c48f8c6a8323)) (q (w 0x1de445888370b62 0xdac48f42b188da 0x2522194c8b1106e 0x17ec18f835b882e) (w 0xd4419483790bee 0x128e458883706a6 0x21d462688ff1b81 0x170409085b10946)))) (q (q (q (w 0x1b8c3ae8779069e 0x15fc45b8bb108da 0x2b5444844a38322 0x16413f86b289df) (w 0xd3c6558da5139e 0x22cc48e841916d6 0x484116800701a6 0x20440698bb119c6)) (q (w 0x17165d88ce28a7b 0x281c5d1844f0ee5 0x9fc2bc80fd138e 0x8b41d8846d0eba) (w 0x14f629e80070242 0xbfc36fcb0b0689 0x9f423686e30a7a 0x2ec41d8807d04fe))) (q (q (w 0x20442e28121045a 0x115c4b243b181a6 0x13bc3db86e504fe 0x2ec41d8889114de) (w 0xec6090881101a6 0x9e413f856f0dbd 0x2484371811f00b2 0x34c090846d1236)) (q (w 0x2bac2f885cc89df 0x297c295852d07b6 0x239c3fa8125114e 0x1d445c2834f06ca) (w 0x2d405c847b1236 0x22e406981210e36 0x20441d884ef041a 0x15bc28444ef9762))))) (q (q (q (q (w 0x4841d884ef0e36 0x34c0b888108763 0x196c0f98ce889df 0x27b43a6824506a2) (w 0x22c441b815318d6 0x31142fd45098ede 0xab418f8ce48a7b 0x29462282b10652)) (q (w 0x1d34336881102da 0x234483835306a2 0x22dc45886d702a6 0x17161928bc08563) (w 0x198a16ec2dd1375 0x252c033806d02b6 0x328c23d898507c2 0x1b7e23d89851756))) (q (q (w 0x1c5e22680451431 0x22741d789f3116d 0x1b7c448815314fa 0x243457584a90a62) (w 0x20dc44188b11762 0x70438b84e9072e 0x1b7c448850704f6 0x12a429888111172)) (q (w 0x22c45d8890d15d6 0x9e409088371106 0x22e436f889100f6 0x4844588883106e) (w 0x2bac40885310952 0xac236fcbb1121a 0x21d409886d70322 0x1ec13c8885041a)))) (q (q (q (w 0x1b5a158c1211762 0x8bc43a81310946 0x154a251c121041a 0x9e402c816f0a1a) (w 0x1b7c15888910946 0x11ec4c281211022 0x2ec457589070cda 0x1edc5d882728563)) (q (w 0x165c57a42738562 0xac62f089270d62 0x137a251c9eb1021 0x166c1cb843309de) (w 0x21d2277cbb10b86 0x137c06983b10946 0x209c27788c5072e 0x22dc62282b115ea))) (q (q (w 0x29f44588883106e 0x2614236875d02a6 0x241c336847b0ea2 0x13d457584a909c6) (w 0x2ec448684e9113a 0x27dc284865c8563 0x20dc48c85530d4a 0x13a423d89851162)) (q (w 0x2ec4340890d09ea 0x1c6a251c31308da 0xf6c4fc8527186a 0x165458f88630946) (w 0x2bac29681210562 0x9cc45388b90af2 0xc6c69042b19762 0x178437a872f0356)))))))) (q (q (q (q (q (q (q (w 0x31142fa828d051e 0xac444881ff0a7a 0x20dc27484f5113a 0x1d7437188b11106) (w 0x243457584a908da 0x22e42bc82731762 0x27b45af8bfe84e7 0x220c1f688b70322)) (q (w 0x1d743718bb11162 0x12a427a85c108da 0x9cc5d8890d15d6 0xc3407a8bf68323) (w 0x4846358ce510c6 0x13a444e819104fe 0x2ec448684f90fae 0x31ac65888628323))) (q (q (w 0x239c1a781210d8a 0xec45d88ce5061a 0x1dd416a88b684e7 0x6ac3328a010dea) (w 0x20dc635831f10c6 0x1d3409088b11106 0xc3447382d102a6 0x14d41ac8bb119ca)) (q (w 0x239c1d882730fea 0x6445d88aa9082a 0x14e425284c884e7 0x34c07a8add113a) (w 0x1bfc40880371402 0xc7c43187d70356 0xd541a98c6b0642 0x2aa420a827310ea)))) (q (q (q (w 0x268c09088b1106e 0x239c168819102a6 0x9ce5d88ce5061a 0x1e4c27480f51139) (w 0xac60c8855f1762 0xc340908bf704e6 0x218a139cbb119ca 0x9ce5d8827318d6)) (q (w 0x2f6216ac84b006d 0xa5c3eb43b186c6 0xb5418683b10b8a 0x9cc13f8bb10242) (w 0x128e27485608763 0x1582277c4e30ac1 0xdc0ee8db50fa2 0x142415885608a13))) (q (q (w 0xb52158cbb10242 0x4841d882b1061a 0xca2090c27304fe 0xdd42f9850b0be6) (w 0x2ec409088630626 0x11b437181530e9a 0x16aa090c2730322 0x2eaa0c8c20503f2)) (q (w 0x95c5f441f99a6a 0x27b4197867084e7 0x18bc4f642b19236 0x31f4139834685ab) (w 0x5ca139c1dd04ea 0x9d404543298262 0x14263b2808a8763 0x1452285c3af1925))))) (q (q (q (q (w 0x209a29cc8c30ac6 0x48229ec52f0a62 0x296c532456391f2 0x15a22cbc2a71a8e) (w 0x329a2e1c8db1716 0x341448d89210246 0x186c09045c59242 0xca603883288c37)) (q (w 0x48232ecbd50241 0x190c51746c59802 0x1b7e161878d0c2e 0x339237fc7d10ad1) (w 0x1d5e491871b9656 0xf5c2df82090239 0x17ec1b88ab8823b 0x11b43ae85b908aa))) (q (q (w 0x1c46b2437189da 0x212c15a83bc87af 0x1dc04543bd98fa 0x6060c087b288ab) (w 0x25c2276c54d10e1 0x16fe6a382a704ca 0x4823b7c9d30241 0xad409044918922)) (q (w 0xae615c8120856b 0x48215dc2bb0241 0x186409046178c2e 0x15ee2bd81208c33) (w 0x15e23b9c9690241 0x183c09045798bfa 0x184e30981208c1f 0xb1a306c60d0241)))) (q (q (q (w 0x17f424e42c78bfa 0x189e3138120893b 0x48202ac0550241 0x123409044898912) (w 0x126e2fe849a891b 0x48224fc5fd093d 0x12540904497892e 0x18463088120892b)) (q (w 0x48215fc2bf0241 0xb0409042c38586 0x1e4e53d81208583 0x4822bfc5fd0afd) (w 0x2b4409047b7952a 0x1fd62fe8b588faf 0x4823afc75f0241 0x1fe409048119586))) (q (q (w 0x204e55f81208ff3 0x48241bc5fd16f1 0x2f4409048459176 0x218e5e98120909f) (w 0x48231ec63d0241 0x25740904875971a 0x22162fe8b869107 0x482448c5fd1325)) (q (w 0x17f428d489395be 0x227651781208a37 0x482453cc650241 0x1c1c09048b192b2) (w 0x22ce64681208e0f 0x48245bcaa10241 0xf4c09043c98792 0x22e64fa812087a7)))))) (q (q (q (q (q (w 0x48245dccd30241 0x339c09046e98dd2 0x52e0a58120917b 0x4823b0c7610241) (w 0x322409044ad895a 0x23fe2fe8b8e91f3 0x12d20ffc5fd03fd 0x2aec09044b58bfa)) (q (w 0x25262fe8cf2923f 0x48244cc8990241 0x17f46da459f8b3e 0x1a1e2fe868692b3) (w 0x251a4aecdbf0241 0x17f44bf49478bfa 0x1e363c6812092d3 0x482093c1270241))) (q (q (w 0x199c090416982d2 0x185630a81208ccf 0x4824bfcb290241 0x17f411b49939336) (w 0x266e2fe8b62846f 0x23524e7c5fd169d 0x2f9c09048d58bfa 0x27ae5d0812093a7)) (q (w 0x9424f8c5fd1af5 0x46409042518bfa 0x7860f081208233 0x2daa16bc2d70241) (w 0x17f45ef49f58bfa 0x17ae2f5812093ef 0x482517c5fd1b75 0x374409049339266)))) (q (q (q (w 0x81e2fe820694b3 0x48252dc5fd1671 0x26bc090406380c6 0x29965e78120935f) (w 0xb22537cb170241 0x202c09042c98bfa 0x29ee54b81209017 0x4820ebc1d70241)) (q (w 0x1fa40904a959bc6 0x2a5e65b81208fd3 0x482492c9250241 0x17f444a4905920a) (w 0x1ee63dc8120912b 0x482550cd530241 0x24ec0904abb9976 0x17f62fe8d4e9277))) (q (q (w 0x482326c64d0241 0x1cec09046df8dbe 0x4861de81208e77 0x21ac45282171b4d) (w 0x242c3218616877b 0x2274605834a957f 0x2b0e2488a1c913b 0xa4e14a82930011)) (q (w 0x223c23d857305f5 0x326c2e542fb911a 0x2a4623d87511522 0x34b2568c1c11399) (w 0x56256fc0d31376 0x14cc27482e91382 0x21cc24788709383 0x2c5e49885f89617))))) (q (q (q (q (w 0x536557814d02c5 0x22a594c5b11829 0xef60e081dd077a 0x21cc4388d6b10a1) (w 0x2ce622f8b489657 0x219a5a4c52d1551 0xa9c61f4b4f95aa 0xebc569844a96a3)) (q (w 0x2b5423188550f46 0xe2c2824b59889e 0x19941ac88e68a0b 0x158418f831b1672) (w 0x216c2b6845f0a6e 0x14d42718853102e 0x1f840c68b9d0fc2 0x1f840c68aa896c7))) (q (q (w 0xd225b1cb6309c6 0x58405980cf05c2 0xd942588b63027e 0x5fc5a48b63184a) (w 0x58a067c4e30f86 0x15045dc842306ca 0x4fc42e890309fa 0x29022a0c0cf16c6)) (q (w 0x3094258849b018a 0x2d8c2718aa90a5a 0x150406781850963 0x15060178cce819f) (w 0x14f4329812f02de 0x39c4868aa90772 0x1cb433680c901c2 0x215c0c28a41920e)))) (q (q (q (w 0x216c14e89070d9e 0x1ff42718853102e 0x44404a4b4990b2 0x2abc0b38ad30223) (w 0x2bcc42a87a300a6 0x113c296878b1aba 0x26040c2890d1552 0x21745a48903120e)) (q (w 0x21643fe8b6309c6 0x138c6878560955f 0x33c55787c302fe 0x7fc14e40cf8ffa) (w 0x129449b83a50ae2 0x1a7433286fb0dee 0x217c42a837706a6 0x216c4968d5d0be6))) (q (q (w 0x1b8c4288853102e 0x241c367846d0e6a 0xefc2718aa9082a 0x24b6317831f0636) (w 0x2ce437b84bd06ed 0x24b431a861f08be 0x216c2b0831b063e 0x1b8c4288853102e)) (q (w 0x2aa420a846d0ef2 0x27946724aaf89c6 0xb5431786f706a6 0x242216ac61f0c42) (w 0x11b439a8185155e 0x33e06787fd09c6 0x3082172c2e5064d 0x17c4d949098b5e))))))) (q (q (q (q (q (q (w 0x1f7456487fe93cb 0x216448a87fc8fbb 0xd9c5624aaf90a2 0x60c0064b4981de) (w 0x72c5b0880c96d7 0xf1c51f4b798382 0x1e3405b88b8947f 0x224a441c8830ac6)) (q (w 0x224e42e88830286 0xb0c40c88b30c99 0x224c42e88830ac6 0x30b43b2883a8587) (w 0x21542f585a300b2 0x12ec1ca83ef07ea 0x22dc30c8397078e 0x2d405d87fd09c2))) (q (q (w 0x47c021881911f2 0x55c333852507b6 0x26f41e3c49110ba 0x55c15443ef90ba) (w 0xf1c1f784fd0a5a 0x22e40698d808553 0x15a439f869b0a3a 0x14b4271815710ba)) (q (w 0x1ff21f7c059078e 0xfbc3c9811f02de 0x1a6c465810500b2 0x55c42e85690e7e) (w 0xaa41e3852d09c6 0x113c2a887fc8553 0x15f4539811f15d2 0xb0c24881570f22)))) (q (q (q (w 0x22dc06983c70a5a 0x1cd45d943ef8552 0x1ff43f088df11ba 0x20645998a6f10a2) (w 0xf1c2968157016a 0xfbc42a88b701a6 0x13ca28ec4910552 0x114403680670cc6)) (q (w 0x1cd4461843b0ad2 0x10ee34b88dd130a 0x214446f85430fc1 0x10ec576883b1542) (w 0x55c429881710b6 0x34c1cb83c70a5a 0xf6c1f7884510aa 0x1ff407987c3013e))) (q (q (w 0x1e4c20082c30352 0xfbe15488b70a3a 0xb0c2be83ad1379 0xf1c42e82a9108a) (w 0x55c6b042a987de 0x12bc49b42c389c6 0xefc1cd43c788ea 0x217c60183c70e5e)) (q (w 0x2d8c0a7885310b6 0x55c4868aa9082a 0xe6e0a98a7d09c6 0x18d21f7c4790749) (w 0x1cbc25884af125a 0x53c429885b10b2 0x117c20a81530e9a 0x1e8c28081950ac2))))) (q (q (q (q (w 0x2aa45b1890d08c6 0xfba21dc4e302ae 0x10ec29e84b18d4a 0x2aa4429885b053a) (w 0x243422f81531346 0x14f221dc4e302ae 0x216406b812f0ca6 0x1ff45d2892102de)) (q (w 0x1f0c2bc809f00b2 0x240c0ff8b590896 0x19b422f843b075e 0x2aa4483890d0586) (w 0x205c42d859509c6 0x215442e815710a6 0xb0e520885681af 0x9141df82d50855))) (q (q (w 0x2d5c55c88fb03e6 0x240c3e18d0f0da6 0x1b8c3fe82c3053a 0x11b448685311346) (w 0x138c42c8aa902a6 0x55c429881710b6 0xb0e5b1814f10ba 0x28cc55c83bf0e5d)) (q (w 0x53c429885b1a1e 0x10540a9874d16c6 0x55c2718aa9121a 0xb0c283885d1206) (w 0x35c5d2839a85ab 0x6543d1845910aa 0xb5414e8501019e 0xb0c2838b6310ba)))) (q (q (q (w 0x35e2718157121a 0x92c0fa82d10db9 0x2c7437e89130cee 0x284439f86eb08ae) (w 0x33a0facd5d0e72 0x35c2828b63032a 0x55c271890d1752 0xb8405882c6819f)) (q (w 0x215206bc34902c2 0x352161c15715aa 0xc4c1ba40d581a6 0xb86296864e85ab) (w 0x35da1cdcdc10115 0xb1468b43bf8382 0x239a162c1bd1266 0x2b442d4442b8f96))) (q (q (w 0x10ee144858f0b1a 0x150c0d581331141 0x1fbc0e281cd0c9e 0x27341a7835106a6) (w 0x32a44e48247187e 0x8d445782170876 0x16442c185930b1a 0xa6c437887d105a)) (q (w 0x6dc04582891266 0xda099c1bb037a 0x7362c6858f12f6 0x128a099c133058a) (w 0x2ce457542c58626 0x193c2968c6b0877 0x27b4278834f06a2 0x16442c185930ac2)))))) (q (q (q (q (q (w 0x6f4424887d105a 0x11660dd82ed036e 0x1f2c22c81cd10b9 0xcbc25c41cd90de) (w 0x150c65488a10de2 0x70432785a90a5a 0x27343f7834f0eda 0x1634123842b02a6)) (q (w 0xa242c8858f0b26 0x85c0dd81bd036e 0xdc42e44598116 0xa242ca89cd0396) (w 0x2eaa251c08b042e 0xe5c22b8da7130e 0x16a42d3888b0382 0x228425188ab1596))) (q (q (w 0x22c10b858f0b1a 0x193a22cc459112e 0x10ac3f7834f0a86 0xa244578459048e) (w 0x16340e6808b046a 0x21bc0dd85910b26 0x36b463541338266 0x1ec00081e310ba)) (q (w 0x356444587b11746 0x2d544c0858f1766 0x6ec0de81b717ba 0x20e6c7cb0b1a) (w 0x27b4424842b92f6 0x7342968db1069e 0x6f40db87cb0b1e 0x21220e6c58d0376)))) (q (q (q (w 0x2ecc4458ba30002 0x6dc698858f0b1a 0x1cd43e581bb037a 0xb840e6808b08da) (w 0x7340458a8f069e 0x7362c885930f96 0x2a3c42e842b0115 0xd943f7818d058a)) (q (w 0x164c2c6864f069e 0x1b0c09985910b1e 0x6dc0de81bb039a 0x6f46cb41338a5a) (w 0x2aa40e681bb036e 0x2792099c7cb0266 0x1e40f741b78516 0x25a424f41bb974e))) (q (q (w 0x13220dec4310232 0x34c40284e91a46 0x1dfc14b41cd88e2 0x73407a8d7318e6) (w 0x4cc35b8b64839b 0x1e435b8444852f 0x34c6b98cde8857 0x1c4a22cc1cd01ea)) (q (w 0xc0c13a830d04fe 0x13ce02f89208947 0x1caa22cc4590899 0x1e9455a85018262) (w 0xc641bc451d8f5a 0x1ac371897504c2 0x11b4141815b0b9e 0x1ed408c85731242))))) (q (q (q (q (w 0xff41ff87ad0a3a 0x1e9c3cc800d0f66 0x13cc1ed84310f5e 0xf8c3dc426188e2) (w 0x1a42141c595145e 0xd3428e4319850e 0xa0c0e082ff0632 0x24bc1fe80450086)) (q (w 0x63c1ed847104c2 0x134407a84590896 0x98606980b9039a 0x1e9418cc50111d1) (w 0x1eb4473834f068a 0x1d240cc899e87c7 0x66651184710a2e 0x5b418e805d1081))) (q (q (w 0x1bac34d837902e2 0x1f3443583530ca2 0x66443d8829113e 0x1760c7834f068a) (w 0xe402e818f11cd 0x9fc13e82ff07c6 0xff4022804304f2 0x98404580b9140a)) (q (w 0x11641ed80f5031e 0x1760698471039a 0x1dec0d284a300fd 0x63c02e8059007e) (w 0x3d40e680b901a6 0x28146ed405d88b2 0x5f466f80b9061a 0x73405c80d30f7e)))) (q (q (q (w 0x35cc698417d81ea 0xc3407a827d0116 0x5f402e807905fa 0x5f622c817d008a) (w 0x12242bc81ff006d 0x17403c844b0d6e 0x176099845907fe 0xc0a0cccc871241)) (q (w 0x17605c817d00ba 0x54c4d1864b0991 0x17423880d3053a 0x268c6cb84c882fb) (w 0x6bc0d6847102a6 0x34c0be87ab0362 0x34c20bec05d0172 0x119c34f4261861a))) (q (q (w 0x4f40dd8ba7088a 0xbf609983fd01de 0x2e9c0258a9f02bd 0xc7607781750376) (w 0xd1601c804302bd 0x2fbc24c84b70639 0x15f43b042fd85fa 0x127c4f4827d05fe)) (q (w 0x1141ff80b900ba 0x20c217fc17d007e 0x229443587eb042e 0x1a4c4c889db0a2e) (w 0x147218ecaab0e92 0x5940ca834f1416 0xbfc045831d068a 0xf6c1ff80390086))))))))) (q (q (q (q (q (q (q (q (w 0x3ec17e847101a6 0x126425b8bef039a 0x2e402e817d037a 0x22c5df8ab485ff) (w 0x338c0af431d9252 0xc7618e81950096 0x2cfa1f1ccdf0899 0x12dc0de82ff063a)) (q (w 0xbf40698bef0932 0x73402e817d01f6 0x4cc21541bd8172 0xbf406983e285ff) (w 0xff402e80b9039a 0x34aa02ec17d037a 0xa741cb817d88e2 0x17602e84d501a6))) (q (q (w 0x3f20dec195168d 0xf620e6c05d0172 0x6b41ca80230b7a 0x142c5b281cf01f2) (w 0x134402e80b90d6e 0x4cc0e6848909aa 0x16f421f8d9085fb 0x6b40d485dd173e)) (q (w 0x1a5a18ec133034a 0x1640dd81711356 0x72c2d8846087b3 0x1641ec87fd101a) (w 0x22c22785df0512 0x1f401e84430bb6 0xc76244831d07fe 0x77e6b1857b03bd)))) (q (q (q (w 0xffc1e887470bb5 0x4cc03f89e111d6 0x176431f861687a3 0x1f40d281a90ade) (w 0xf4418e43d98172 0x122405c80d307b2 0x134426a81df05fa 0x185a0efc05d039a)) (q (w 0xffc0d4856f00aa 0x135405c81df089a 0x310a0efc1cd0b82 0x112c4f080591242) (w 0x2e40698ba7142e 0x134426a81df0fea 0x28942fa41df839a 0x177c2d8875d00b2))) (q (q (w 0x6a42ec846d1242 0x6bc0d8892f1952 0x34c6578705035a 0x73426884d50172) (w 0xc766878d3085fb 0x2e402e82fd01f1 0x77c5d780b903de 0x2c5a0efc1cd09aa)) (q (w 0x1a6c508817118ea 0x35342b5873f0e72 0x176c29685df0a86 0xec01e808b0a4e) (w 0x290c02c83fb1ab6 0x177217ecaa5089e 0x1adc17e81a50352 0x77c24383fb154a))))) (q (q (q (q (w 0x73426a80b901a6 0x7bc0b841df8266 0x2e406980590e0a 0x1c240db800c85fb) (w 0x1132006c7051032 0x1354483866d05fa 0x292440643d1839a 0x2ca43da43d98f3a)) (q (w 0x72c0a98a7d036e 0x1ecc0c184f2836f 0x55c55389208307 0x1d741ec8183036e) (w 0x24a40458a4f08da 0x17406983d105fe 0x12442bc848709aa 0x22a0c1c1df039a))) (q (q (w 0x9da006c0b9001a 0x6940d681af0532 0x241c33682fd001a 0xff43bd8a4b0172) (w 0x1740ef85790306 0x112a006c1cd0922 0x1adc483866d05fa 0xff424384d5001a)) (q (w 0x3609981cd0306 0x2c020c1c0b90e09 0x6be23687791246 0x6de14d892305e9) (w 0x185a0d7c05d035d 0x18743fe80d3036e 0x194434c857d035e 0x2ca20d7c1df00ba)))) (q (q (q (w 0x271c04581b78396 0x27fc30582a70ffe 0x203c2388183035e 0x20340a9876d14fa) (w 0x60e0ef805d0ffa 0x1b020d7c4d1125d 0x2a429e82cb0666 0x145c28882f705f2)) (q (w 0x19442e7872d0d32 0xf3c5d18571120e 0x1cc40e083db076e 0x2024238828314fe) (w 0x12242ca88071002 0x9de5fa808a8153 0x31d413b89090b55 0x2a402c8c430116))) (q (q (w 0x34c24486b7035e 0x1743fe800d0172 0x324c22781df101e 0x7340c184d509a2) (w 0x15e40ff40a98266 0x77c0e681830152 0x216418c88508153 0x6be18982b08307)) (q (w 0x6bc57c854b0ca1 0x293c0f241838306 0x3bc59f41e59122 0x113402181bd03ca) (w 0x3e441c8a1700f2 0x2a402e80d30316 0xe440ef85790172 0x13543fa84b3096e)))))) (q (q (q (q (q (w 0x62e00681cd09a2 0x7960ba834501dd 0x9de03e871704f9 0xa0e55a81bd1555) (w 0x57c1a280330899 0x144c2df8bfa8067 0xcc3a48a2902e6 0xce141817502ae)) (q (w 0xcc141c03b153d 0x22c483866d0e5a 0x11c406980f904ee 0x12cc25b80b90152) (w 0x3426884d50fea 0x1740ef81cd0316 0x54c1538c1e8067 0x1ccc384881d0ae6))) (q (q (w 0x2e423880331032 0x15e40e6818b1496 0x27d2019c05d03be 0x34c0d2891b023e) (w 0xcc02e80a90172 0x27d20c5c0b903de 0x113448d811f008a 0x62c6db892100b2)) (q (w 0x1fd425b84b30066 0x134402e80b901a6 0x2a40e6800d09aa 0x1e9c4f782ae8067) (w 0x22c553805f00d6 0x1a641958027138e 0x17e328891b1242 0xf3c5d186130699)))) (q (q (q (w 0x165422687b9008a 0x184c6d7418b9926 0xf452788bf0d66 0xa0c0c5805900fa) (w 0x1344069829700be 0x135401984890152 0x66202fc05d039a 0xf6c0c1418b81a6)) (q (w 0x2ad404589290e2e 0x241c490866d00b2 0x4cc24486b708e2 0x34069805f0316) (w 0x135401980a903be 0xe5202fc05d039a 0xbfc1f9803905be 0xe609986b700f2))) (q (q (w 0x3e402f8175174e 0x122426a805d0172 0x286202ec1cd0066 0x2dac02fc92100b2) (w 0x3426a80b901a6 0x73402e80a903be 0x1354069805e81f3 0x17405481df001a)) (q (w 0x1354225400d839a 0xcc24480f90d6e 0x2e40dd8133039a 0x248c698400d801a) (w 0x1761438d868067 0x4cc26984fb1281 0x2a624e812680bf 0x13e0278d8302c5))))) (q (q (q (q (w 0x250a05cc1330729 0x4cc48140f98266 0x62e0998a848307 0x2b320ccc1331379) (w 0x4cc00541cd8266 0x2609980088017 0x2e020efc1331195 0x4cc5a642778266)) (q (w 0xa1e09988d08507 0x1ae214bc1330ed1 0x4cc3bb42998266 0xb2e0998a56855f) (w 0x2c0a16fc13313f9 0x4cc5e342fd8266 0xcce0998c5c8633 0x31fa1a2c1331505))) (q (q (w 0x4cc45c43958266 0xf3e0998d1e876f 0x32421e8c1331a29 0x4cc5dc43d98266) (w 0xfce0998d3887c7 0x264a215c1331b79 0x4cc5dd443f8266 0x11660998c46888b)) (q (w 0x412230c1331769 0x4cc12741058266 0x126609986b6849f 0x2c8224fc1331489) (w 0x4cc62f44a38266 0x134e0998dc689a3 0x2bda26ac133127d 0x4cc41e44f38266)))) (q (q (q (w 0x142e09989048a03 0x2e92289c13314c1 0x4cc4ae451d8266 0xa4e09982928a97) (w 0x2d9a2c1c1330f79 0x4cc441458d8266 0x163e065815c8267 0x1222c8c4cf16b9)) (q (w 0x19b4043816f02a2 0x19e448380498d06 0x16242f185e10dee 0xa2c1e184a90bf2) (w 0x28c339801082a3 0x5bc044819b0032 0x1a140bd826b02e2 0x5443b389b50d36))) (q (q (w 0x2e7414588db0ad6 0x1af4341808682a3 0x8644b988d70052 0x19d400f40298516) (w 0x9340fb81030092 0x236c2b585f90bf6 0x1d74043808902e2 0x2404341866d1302)) (q (w 0x12200fc28b0d7a 0x15ac08180110cea 0x19b44c0817111b6 0x84448386830112) (w 0xe0c00f826b11ae 0xa2c0a883850006 0x3392001c0590052 0x34f4577401185e2))))))) (q (q (q (q (q (q (w 0x9a4106895f10ca 0x3a4563401f8d76 0x346c4402990f2 0x36ac40040498f22) (w 0xdf41bd89070e2a 0xdfc1c08a54810f 0x40e69a8daa8113 0x5461bf837d1851)) (q (w 0x40a044ccff0111 0x40e43b837d06f6 0x5ee1bf837b1a55 0x7de0c580d30aa1) (w 0x8664008a2302a1 0x21920a8c1511001 0x61440040898112 0x150c077424d8e6e))) (q (q (w 0x936126883e85e3 0x3162014c0291001 0x18f21c1c37f06f6 0x12441fd82cb1942) (w 0x54c53e854c870b 0xf0e43f838106f6 0x231422b818d13ad 0xdec29685430fca)) (q (w 0x1874374455186fa 0x138c14386390dc2 0x21dc02483af159e 0xc4c1be837b118a) (w 0x1d3401484910786 0x241c0a987150d9e 0x145c0a1887a850f 0xdf420c811f0dc2)))) (q (q (q (w 0x301c004441986fe 0x8343708cfd040e 0xdf420c88810b9e 0x241c39682ed0702) (w 0xdfc1c08d67049a 0x1b3c01440898112 0x5fc3c24029920e 0x1f1c43d88651002)) (q (w 0xa5c02f8a4309ca 0x1c483866d049a 0xa458883af0092 0x2bcc3d3417f8786) (w 0x9340bf807b1002 0x12427189071302 0x43a0bfc3c30052 0x1241d7817f0af2))) (q (q (w 0xa61e180890052 0xdec01488c510ed 0xa6483871506fa 0x1f944d7815110c9) (w 0xa1c43d85110a66 0xdf4483872d0052 0x147a014c24d06fe 0x21943f2821706aa)) (q (w 0x47c0a1813d01de 0x13a421a40899102 0xdfc1be837b08ae 0x268c1c1415190f2) (w 0x213a0bfc87902a6 0x1e243708801121e 0x275439a84570aa2 0x214c1bd837d118a))))) (q (q (q (q (w 0x9360bf84910052 0x1b8445984010959 0x21fc126857b0b3e 0x23143888a7d0a9a) (w 0x214c1c0837d06f6 0x7da126c17f0052 0x15a20fbc52d089e 0x213c46e84e30e6a)) (q (w 0x2a0402c86e102de 0x20040c281f708b6 0x23f4539852d023e 0x5fc248802910a6) (w 0x222143c24d10ee 0x7dc668883f0512 0xd409e880101de 0xff43c48793023e))) (q (q (w 0x21dc143880b0dc2 0x214c0bf8491049a 0x86443240898052 0x152c4ef883e83ef) (w 0x1b844008365030e 0xdec07a80f705ae 0x34c014885306fa 0x9366958878830f)) (q (w 0x34c1bf837b030e 0xa408c8852830f 0x24940d44187830e 0xc140fd890b0c2a) (w 0x1852143c7b7057e 0x52c37084d106c6 0xc140fd828714f6 0x214c0c387b7057e)))) (q (q (q (w 0x1c8c2a6414b8052 0xdf41bd814b10fe 0x214c08c81510702 0x22443d81f70052) (w 0xdfc1c08d268113 0x54614d814b8112 0x290c4ec8261060d 0x20040c2808900b2)) (q (w 0x2d7a0c3c02910a6 0x1bac0c3816f065e 0x52c328866d0536 0x214c400818516aa) (w 0x86443d83c30052 0x346718a728297 0x20040c2814b01a6 0x21ec289821910f6))) (q (q (w 0x52e432825f0432 0x61e1fa81cd0a49 0x52e400814b0205 0x73602481df1329) (w 0x2e543be8a1509a5 0x25a452d8a3901b6 0x2245398527039a 0x7de1fd802910a6)) (q (w 0x7dc0a181410dc1 0x52c1e1808710ee 0x1f941b484d0810f 0x14cc51c81db144e) (w 0x2e5415e8c7b1622 0x138c4fb8189000e 0xdfc1be8049159e 0xf0c40081850112)))))) (q (q (q (q (q (w 0x62643d802910a6 0xdf41bd80711565 0x7de043887b1002 0x47c10ccb711471) (w 0x13a43f2872106ca 0xdfc1be837b1382 0x214c43d8801030a 0x21dc0c488790052)) (q (w 0x2240a5808703ee 0x18a403c846e810f 0xebc1ff86ed089a 0x62611983c30092) (w 0x6141be837b13bd 0x62437041f79002 0x934014885301ee 0x52c12f837f06f6))) (q (q (w 0x21c06981f710ee 0x16bc2278676810f 0x2e8c37084e30c52 0x21e407b8049075e) (w 0x20040c280d302f6 0xf0c014885304be 0x52e04480870af2 0x20040c28289003d)) (q (w 0xf0c440829700b2 0x40c043814b02fe 0x210c0b8401f9002 0x21e375869b06f2) (w 0x34d41be837b1189 0x20fc0a889ba8207 0xa442983c3003e 0x292c5178d8c8297)))) (q (q (q (w 0x5ec0b8887900b2 0x40c43b814b01a6 0x20fc0ee86510d36 0x20040c28089003e) (w 0x7e1e1802910a6 0x1f5409a81410345 0x2261f880b88053 0x4bc0b741038756)) (q (w 0x9fc3aa413580ce 0x12ec2a2864e8297 0x166c26e860a82a3 0x5ee47a816e82e3) (w 0x5120bfc4510ad5 0xd120a2c52713f2 0x281446341898a32 0x7de02c88230e0a))) (q (q (w 0x36945f9884708b1 0x1d7c05c424d845e 0xa1e24a81a484c3 0x132216bc48b0eb5) (w 0x23cc6ac40ab8156 0xdbc21d41938326 0x1b742998307803e 0x2e221b7c28d051e)) (q (w 0x28c430b437b81ee 0x22dc56c850a86fb 0x142c589437f8af6 0xa1c26d43818172) (w 0x8d40ec83d8850f 0x14cc59242358e4e 0x1c9a1c1caa9121a 0x14cc37f43c38716))))) (q (q (q (q (w 0x13043c08b251302 0x190c0b283730c6a 0x82c104811302ea 0x274c2d783c307b2) (w 0xaec058861d046a 0x29ec44c861b123e 0x1414271878d092a 0xfe420f8287034a)) (q (w 0x179c40983f10846 0xdfc1c0838b173e 0x34c2104c57b0ebe 0x216c4bc420b9aaa) (w 0x1c4135819b0022 0x11ec4cc86510aba 0x34c41448923003e 0x1a432940118416))) (q (q (w 0xa5a11ac01f00de 0x5c59a428781a6 0x34ac273802b0256 0x11e406489211236) (w 0xeec31a42bb803e 0x185a1bfc5b50b36 0x15b21c0c29b0c3a 0x255429e43c389d6)) (q (w 0x2aa43368453026a 0x106600f8907121a 0x157c29e83bb03f1 0x325c66e4435803e) (w 0x16408f824c8877 0x5b2229c55b0e7a 0x2a8a0b6c2f5135a 0x1264661446f961e)))) (q (q (q (w 0x12ee1d7810e8917 0x147447e842508b5 0x158c45b86c50afa 0x130605e80bb016a) (w 0x9d20b4c1690115 0x11043b242758baa 0x2a92220ccbd03ba 0x2732265c5010996)) (q (w 0x11ec4cc8a370502 0x3cc1a24281803e 0x1c09b867a868b 0x139607984da89bb) (w 0x12060c4950181 0x7c32f4005803e 0x13ae00f866289cf 0x1cba1f6c01f07d9))) (q (q (w 0x7c37a4505803e 0x146600f88268a23 0xe2228ec01f0ded 0x7c3294389803e) (w 0x152e00f86568a67 0x8722a8c01f0f41 0x7c281421d803e 0x15ae00f8a5c8a07)) (q (w 0x33322b6c01f103d 0x7c4aa4593803e 0x168e00f8a2a8b3f 0x17922dac01f0c09) (w 0x7c29b45bd803e 0x11fe00f847e8a6f 0x25e22dfc01f0c55 0x7c5cd45d5803e)))))))) (q (q (q (q (q (q (w 0x84e00f82128bcb 0x3a2f5c01f1a01 0x7c187400f803e 0xce600f8338861f) (w 0x1962302c01f0ddd 0x7c59c4615803e 0x55600f81548c57 0x312a31ac01f1b09)) (q (w 0x7c29e463f803e 0x7e00f8a408a7b 0x192e045827f04f5 0x2fba07bc0f71249) (w 0x8cc54a40a98152 0x5e60bc86048c9b 0xff4226839718b1 0x268c01d829d08e2))) (q (q (w 0x18d2302c49102a6 0x194e3cd87ed0fb6 0x1e94436881b0c69 0x1f62329c65316de) (w 0x194c3ce87ff00ba 0xdda02ec08b01de 0x26d40b783318662 0x241c328866d0dd6)) (q (w 0x194e1fe829886ef 0x17232bc3fd1645 0x10c408c805900fa 0x17632b865300f2) (w 0x17401d83fd119d 0xff402e86050596 0x181609186d680bb 0x14ac32bc00d11c9)))) (q (q (q (w 0x196602e83fd000e 0x50c29381cd006d 0x197e02e83fd12d2 0x296c29381cd0cb1) (w 0x197c02e83fd000e 0x112c1e684d68cb3 0x146e28d81990752 0x29fc28d86570a41)) (q (w 0x197c02e83fd000e 0x131a28dc6590076 0x1b3c6988c210c66 0x113c07789071bba) (w 0xa7409e80410116 0x1484226839708e2 0x196401d83fd0a36 0x66228dc6591502))) (q (q (w 0x196401d851b119e 0x361c1b9451b87fa 0x15fc0e0849f1616 0x3bc4f4827d04fe) (w 0xe5c020813d186a 0x146c03e89290532 0x1761fe805d0cbe 0x255a0f1c1b303c5)) (q (w 0x1f41fe8a7f0082 0xa4468c451b80ba 0x1bac32bc8e706ea 0x146c14c46598ca2) (w 0x269a28dc07d07fa 0x1d5c0688c9d09d2 0x35340128a8b064e 0x11241cb88cf0932))))) (q (q (q (q (w 0x3f409e811f053a 0x30d4534805d000e 0x1f428d89290082 0x13a4584402587fa) (w 0xa741658da101ba 0x9450b8091011e 0x3f42248397119e 0x24a461a805d000e)) (q (w 0x961fe807d0a36 0x23e07489a50e79 0xff403e80250531 0x2466ac87a2804b) (w 0x6ea068c9bf098d 0x2baa14cc653000e 0x149c2968443089e 0x121c215829907fa))) (q (q (w 0xa243c3fd0a56 0xe3d1886108c6 0x1e7440681cb1389 0x164266451b8ffa) (w 0xa6432980790006 0x22c02e8487053a 0x24c45754003804a 0xa6432980790006)) (q (w 0xe1fe85270a5a 0x2442266c51b0115 0x132e265855b089e 0x244231828b176d) (w 0xa7404584cb0f46 0x176c25684cd0bbe 0x149c2968003007a 0x1c52d852b08e2)))) (q (q (q (w 0x16403c8299090e 0xff402e80250ca6 0x135429d86668007 0x127c2ed8c490afe) (w 0xc01d804107fa 0x1ed45a887a480f3 0x19b40b78cd9154e 0x5ba048c08b120e)) (q (w 0x171433680e9154e 0x244099829d120e 0x50c09e811f00ba 0x22c03c857d0006) (w 0x9fc6c34091804a 0x3a404b87e110a2 0xbfc48d83b50796 0xa74383848d0932))) (q (q (w 0x47c1fe80070266 0x24401a803b027a 0xc0a180790afa 0x17841f4403580ba) (w 0x13ac61385cf0e16 0x300c4308c9f10a2 0x1d3c07480e1102e 0x20c442840918f1e)) (q (w 0x4f408f8c9f0fc2 0xc0a186510cde 0x94045807900ba 0x16cc380848e8517) (w 0x206c59581cb09d6 0x2a7214ccb5110e2 0xa6443987f306aa 0x4c048828b01be)))))) (q (q (q (q (q (w 0x246c3368a7d02de 0x10c401a890702a6 0x4f408f80270a0e 0x50c03c80250116) (w 0x121201ac05d0006 0x168c38c83a10026 0x1b3c142829d0cb6 0x4cc16682a5048a)) (q (w 0x30e44838abd139a 0x85c0e58b51011a 0x1fdc407880d0ffe 0x15f428387fd1012) (w 0xa1609e80ee8123 0x50c03c8091006a 0x940458003023e 0xa01ac05d004e))) (q (q (w 0x29441654079850a 0x203c3b6849f0ae2 0x22c5a882a702a6 0x1ff4467811f004a) (w 0x1ffc01d83fd00ba 0x30e2048c0030286 0x1ffc0488c8306aa 0x47c012808b0fb2)) (q (w 0xc01a8143027a 0x241c36780d0804b 0x47c1658471011e 0x1e42268397119e) (w 0xd453f829d004a 0xc02e803b07fa 0xc23b8d948007 0x964fc80030352)))) (q (q (q (w 0x4ca01ac4910a49 0x2f40af405d94f6 0x9242e389f280f3 0x2462ea8650811f) (w 0xc4c31c860105e9 0xa161f289a881a3 0x188c06182a105b5 0xe2434e83510636)) (q (w 0x30e0e886ab0a96 0xc619a8031066d 0x40608082ef1235 0x920e8c5330cb5) (w 0xdb419a428b87f6 0x1944334866f190a 0x99a14cc2a702a6 0x78c3b242a188ae))) (q (q (w 0x3f408d41e38476 0x8ee07a877e81fb 0xa9618b80d902d9 0xa9216dc2dd1401) (w 0x25dc16a42a5854e 0x167c29e42dd94d6 0x239c347815485df 0x2d545548aeb0dce)) (q (w 0x2baa092c12502ab 0x1c5422884370822 0x14cc29e42ff920e 0x230c21b80170776) (w 0x4ae09a812b0a1a 0x146218bc54b0d11 0x4d42cf841909e2 0x22a19ac9070cda))))) (q (q (q (q (w 0xd3c54e433787ae 0xed606680b88743 0x57c01080cb07b1 0x5d461a8db904f2) (w 0x3bc5d3804b00ee 0xeee2c981aa84f3 0x72c04780d305ed 0x3cc0cc8106811f)) (q (w 0x124442288b7075a 0xa5c02f804887cb 0x9f4100824e80bf 0x4e433043e984f6) (w 0x2c8a1fec0ef0926 0x3bc1fe81ef027a 0xa9c5bc89708823 0x3d44b3815700e2))) (q (q (w 0x22c08d821701a6 0x113c13f82930402 0x2401180950126 0x25442bc81830172) (w 0x32c06684471a6e 0x100401f83f7006a 0x12c0f28003027a 0x5d41fe81ef0a86)) (q (w 0x28245d380ef1ae6 0x112209ec41107b6 0x138c02441e58932 0xff654380b887ef) (w 0x45c08a802105c9 0x2a741b68d28822b 0x10a46a2849c822f 0x11a2172c391084a)))) (q (q (w 0x160a1b6c49d0722 0x8221c8c6d1017a 0xd9c004436d86da 0x276c4cf836986d2) (w 0x25445d583e10e1e 0xe440f7804b06da 0x5d423884cf172e 0x28345d380ef089e)) (w 0xecc1cb8447027a 0xdb66b980f5078a 0x4f4506844f03f1 0x208c397088e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15436537888),(1,14698537099),(2,1805962143481282566),(4,98967590600843),(5,98967590600851),(6,14161666199),(7,3568508561317665567574710873074544053856681994),(8,113261911859232),(15,2332724719934108589850902854369311),(18,1058466873409659082),(20,71032730817071915745009831),(24,1414163272303001611),(25,100058712506398),(26,990912328974418034),(27,1884343),(28,64080706283422559432220811),(36,127008090284239),(38,936862535705043083),(39,507612241893141447603477659787),(42,134704066871402),(46,8338914727844826472562),(47,1040449725315358862),(49,7342804270714112604443776148430878),(60,66498705325465972014997644),(64,113259563843727),(67,130872677081337733121826838),(68,1058462474557808840),(69,1425454),(70,32438948806682),(71,108210298805165559550238767),(72,30224916589484681816432654),(80,465522895143708307142464802077541291606022),(84,8154442781860782784658),(85,3813563557349565451057300626683036591835922438),(86,916177787583101432530488442964),(92,14228750536),(96,64986330538815023928729714),(97,38091501563654387629563847918265568835384834605062),(99,527418073891008798754985894024),(100,517963990832963606),(103,119309226369078),(104,113650464543063183574097942),(106,130872971697813208642543630),(107,544750443698991235197847158899),(109,71032472486093690145947786),(110,117659959230487),(119,1277985),(123,1040449723704696946),(124,119311240405195),(125,117657945956491),(126,534854781291855223645763944584),(128,18136064266755552825303066),(129,8671010162719537586375),(130,995414828620832910),(131,8117553796211801292946),(135,127008761389254),(136,537328847096122236276697055372),(138,534847225431596572878289666193),(139,4243016879569996300310),(140,102816619053134),(142,8597155625830064529556),(144,69822255308818908762226718),(146,247615816508504847537469120541),(147,995415378846400626),(149,3724613747799608054975243769990684050920300571),(153,8338914727845095194738),(154,10551947481160811274251),(158,120410953170977),(162,8117553791813754781834),(163,8043627195683057139855),(164,544759510679549847462585991314),(165,11878760504),(166,544759510679549847462585925770),(168,1062968823366779037),(169,420),(170,247615815364689620277586534426),(171,12214255649),(172,12618090910408166268998),(173,409868250168680467),(180,846779544819875886),(182,16926990841650492131721238),(183,1288047087694594062),(184,61484056442545548688442607980019204146),(185,1288046537603203086),(188,3689758674745876013085),(189,2066251526631850197006),(190,116004315774998),(191,1585317651671523360),(192,1035907085977788447),(193,119311441690777),(195,4766911016672049768654339180806282),(196,8154447287109207810198),(197,995413729243439254),(199,10201727009),(200,127006882013353),(201,50581293367313),(204,14832853192),(208,199018853261347),(209,11208376458),(210,11476811914),(211,12013682826),(212,15234908298),(213,14905419600110310195234),(214,11342594186),(215,265742616732360726),(216,12147900554),(219,13208386729563971313711),(221,113809252540449),(222,66496713050082214595928203),(223,194621209362531),(230,1040453024387555530),(231,1058460275534569670),(232,247603725516224686323537100806),(233,10847144907794660253702),(234,10847144912192706764806),(235,8670811988390866919538),(239,14832836817),(240,842273745968218226),(241,579425458483194356601214582922),(242,954876934013198478),(243,8080525187430506422427),(246,12765561280205473407007),(247,9799024673),(248,1441184320109928477),(250,247614607139954375086970241052),(251,113259496685583),(252,481935193277063238),(255,1040455773166624883),(259,842273197487636595),(260,1058472920454709362),(261,927841584031326240),(265,145657469609199642671983077534381105168402),(268,8670816494190054318234),(270,17531121683048928624328710),(271,262473513392659557448776220682),(272,10994736881380184383498),(274,1058442131310518414),(277,39216688545572550453213186462837874828),(280,8670757939147554734219),(282,14351922699557398528015),(283,70730241085226080816947315),(284,1053937981860438154),(285,968374535332503582),(289,13429720619805338624043),(291,3959816221),(292,6912933944),(294,1058448728514576526),(295,98967926169768),(296,8744810645413869043827),(298,130307833036971),(304,1017931726977564786),(307,66196436616743308373516302),(310,166029410197518),(313,69823841746828046554751146),(314,8670992143371145175206),(315,121510733349021),(316,66497414120943053429628961),(320,17780452830676257372643791779796344850),(321,14832697501),(322,13355924648407215857675),(323,1040449725315268631),(325,129207382008015),(329,810745251450986635),(331,1040449725315334286),(332,4243016879570600337430),(334,1753174),(336,8080619703639388446734),(337,16926990787607296603275286),(338,34758794277436860271902745),(340,986406528108871734),(342,282280554095039643588122443794),(343,98968060395688),(344,2176968032515577339926),(346,100617462112370),(348,102816485367922),(349,2332729671694228797331117286088726),(351,102816619585650),(352,100617327632498),(353,113261912195126),(354,5838921760),(355,819754100241612915),(356,544749838977813500052443857011),(357,120410617757896),(359,2211005499581924213504224828604426),(361,64987511112381206024683534),(362,175925887426592),(363,64987621918987124745617555),(365,1040432131384664214),(366,4243021385370123370522),(367,120410617741466),(368,134156257820765),(369,1040455772025569327),(370,4422087767466580543493365883412595),(371,7969808679346279465096),(372,193520221216800),(373,193519885615136),(375,2028471244718193098221957549318154),(376,14832853025),(381,70730646877534465519370282),(382,977399330801049742),(383,43435876941838),(384,15435874337),(385,101167351873674),(387,30226540069611199218982946),(391,247611886318976968973818789919),(395,212942008510136900825406062598),(396,810744701695393960),(398,100065759060000),(404,86441553765684210439544854),(408,792372901218956279758641651726),(409,842273747646120104),(410,16617195842202879167547792129278599191),(411,783669768019501082),(412,1837523629521952844),(415,55616786528941771532173456),(418,8154429269961918849171),(429,269902968788146322503121567778),(436,103915124400267),(438,532377995441365063643310776353),(439,247615514018800043643350949922),(440,47834058006561),(441,1277980),(443,2176931999320511864846),(445,8523382168583600005267),(446,13873001006399520391224),(447,13873563895874768879689),(448,124252666609715),(449,981897974370271261),(450,1058466323385409650),(452,1769969634775760968),(454,120410953392282),(455,12550627361),(456,534855084519335226442303824017),(457,4462667441652123926058495919726737),(458,8523238036351483216022),(461,1062978719843835950),(464,851243555451494426),(465,12027664488512367419398),(466,846849518089030855946956030024),(467,12027736550504451858438),(472,96768433111086),(474,918844285683703957),(475,986406526230118514),(477,2028369720335754596056372753874959),(478,747786514412194790885234630746),(479,127558851551271),(480,5839118368),(481,1585314902959194137),(483,517967839459205205),(484,1049459124130234482),(487,8043622688235273388188),(488,8043591158639566749851),(489,986406529921523826),(490,282280555275775397087943393303),(491,355810211233259546),(492,98967590625448),(494,2028466290842674116885172300431366),(497,986399382491603098),(498,571994494808431403978173128818),(500,833264898855452814),(501,12175328513094859710474),(502,911155909248739360278718316616),(503,6937391256114866212516770131591240),(505,842273746907775115),(507,127008023109721),(510,968390482211733654),(513,1053962173599563979),(514,119860794843279),(516,8634058125027780444298),(519,50032946708506),(520,64987474471160065861443617),(524,2028466292051599846406918072688663),(526,102264782405689),(533,8080642294766793973914),(538,117269752556261899925921871),(540,1504246261309030414),(541,6863017558367844589683),(542,121508585685146),(543,69823546729544850863652978),(544,4746655843864587399496715541536906),(546,4482848325663525781442146834940040),(547,13825064993),(553,708172733763010338040922243103),(554,79724190720046),(556,810744151738220686),(557,1058466322915647630),(560,4239479217460481894408915371786376),(565,14027440272),(566,413),(567,1040449724912812182),(569,2028466291749516060052333485178886),(571,1058466873409659027),(573,424),(574,2332724718724998253256490438705158),(575,34760307072588737579048989),(576,14942268070955837972498),(577,34458149440711615975153682),(580,118211795902578),(581,1058462474557333643),(583,517972787932479526),(584,120410953375858),(586,118211661160562),(587,120410684416114),(588,116562259992721),(589,963886882650996851),(590,981901281160478835),(593,1058470171474780360),(597,6174728224),(598,1058472919582457970),(600,7890704121567751854611087714009160),(602,1103500118286581875),(604,517964540790104090),(605,1040455773300908239),(606,123616354679162591376637986),(607,3394556719773790756886),(608,69521315270104604231188594),(610,3394610784961363705887),(611,1540279456911474758),(612,1540279456911474710),(616,98967590600871),(617,6899915544067912818842),(622,102816619405459),(626,972895731106128019),(627,1823976541990764550),(629,1841990940500246534),(630,13208904686951492796474),(631,14563082272),(633,8523382166934332252302),(635,264946674421302480245042307086),(639,842274297670213779),(640,1058466322848104590),(641,113643233369846693596069960),(642,30226576990133590396829724),(644,8633913987295756763182),(645,1058472920589369458),(647,111829881506892948152139803),(648,1824012830304206920),(649,8670987648569691291822),(650,1558296054712582170),(651,1558295504352788506),(652,1747451636638908488),(654,1837523629186318408),(655,2213875027614258954266),(660,6174662688),(665,1751918947952836614),(667,1837523629790265373),(668,856755455849084218238610710554),(670,1747451637243011144),(672,104576326557677773400432651),(675,842269347316768798),(676,11806758476523107713056),(677,1769933346462318598),(678,196819494387782),(679,1053962164874338334),(680,15089702383366206349318),(681,183623744045070),(682,409871548636438542),(683,12765628834200420605963),(684,3800421136337515970574),(685,10551929453568162258958),(686,355810211233259542),(688,5906038816),(689,1017933926738837618),(691,6174728272),(692,193520221224992),(693,255045873156951779398740230154),(694,411077715827796721407849408258558233034758),(695,12013723786),(698,194620672491619),(699,194621209395299),(700,15705333875),(701,129208120270962),(702,15705358563),(703,15436898419),(704,16443400371),(705,48362825755862776908226697),(710,64987289796530653948436616),(711,56826191963904516446953612),(712,126458401546439),(713,14942074387581001416719),(715,66499000275189672045895722),(719,14351814606019314769930),(730,14351832620417824284678),(731,1612345298024587305),(734,4021867640762111950892),(735,513466989080674336),(737,12987489698381862469664),(743,58830449360938),(745,130305953980587),(746,1072086298937728802744458010638),(754,8782530964222715566986650928168974),(757,136122750940485778154724214206602305159174),(766,950359589014364275),(767,1040455773166624918),(770,270248416054075421),(774,134705409843314),(775,134705409581170),(776,134704335839346),(777,124808731189362),(778,193132550029904561722414415878),(779,134155586650226),(780,134154512908402),(781,124258908258418),(786,1675403390463148084),(787,16443416690),(788,936862535235518603),(789,3689727161644320432162),(794,3689560502618242146321),(797,206715166056503),(798,8080646800015688802418),(799,15052993574142812094489),(805,91268994965550),(806,1058472918575571058),(808,432),(810,3837319114888812216342),(811,1441251945980854304),(812,100065222295584),(813,14315123789751604543522),(814,842266599142613106),(818,15089887040847405711394),(819,990912328974811250),(820,3449143),(821,120410617389210),(822,3514655),(823,3547451),(824,30790016974870),(831,8080367507011749019670),(832,226504764424224),(835,69521278376644494559953011),(838,3514649),(844,3547447),(845,3547423),(846,14499591230488700059682),(848,14794739135668052885538),(849,3187043),(850,3187015),(851,120409074057373),(852,3186983),(855,1040455770481934478),(856,1630361895557636173),(857,2213825479221526577166),(863,2069053383298060412922936460328966),(866,8486470661086043594866),(867,3219787),(868,2892087),(870,1504245711217238030),(871,3514711),(874,3383611),(876,203417369329699),(877,114363102224523),(878,247606446115881701997610811420),(879,124257364500594),(882,842269899086766219),(883,4026990623),(884,134150553231474),(885,3547457),(889,3318091),(892,3318099),(894,175925618925600),(897,3187019),(898,9799024670),(899,8338874179505261527154),(902,116560246309013),(905,2066251526631850164238),(906,3514703),(907,8634058125027579355278),(909,79168595558430),(910,396364600662482975),(911,193519348686880),(914,12282355879),(916,56826413324833400894414988),(918,3514715),(923,3691372576),(925,824258247879999602),(926,10551929453568162258970),(928,963872580207853600),(932,981886983817388059),(933,3481959),(934,3449209),(935,3416427),(936,3481963),(937,842270998598623371),(938,4026990640),(939,100065222066206),(943,124259244089458),(945,4026794001),(946,8633913992245169733770),(949,3416435),(950,3449203),(951,1062978720179241074),(953,102816350814322),(959,10201014302),(963,8633918497494601515146),(964,1053963273782313099),(965,6973711533054328791094),(966,124255217016946),(967,416),(969,986406529451376754),(970,109412029908202684592807978),(971,10201276446),(975,1414162721943052317),(987,842273746773524594),(992,14315123789751940145186),(999,55616380669045303061651592),(1000,14094090329),(1003,945869733147590762),(1006,93698613726890970654892070),(1007,1630431714076123171),(1012,842273747042017394),(1018,8043753311868605218931),(1020,124259109585010),(1021,972895727415115923),(1029,8634044614227690414194),(1032,968391028410359922),(1033,1062978720179503218),(1034,118211795427475),(1036,100065357152310),(1038,102264380407866),(1041,113259496685646),(1042,824256598410469415),(1045,119856566452314),(1050,127008761127078),(1051,8523377665534265466995),(1058,986407080079966322),(1059,102816485294234),(1061,1040432681274704047),(1062,120409073991837),(1063,972895729294139506),(1067,103371201177185291808202822),(1073,986399381619105906),(1076,117660227149882),(1082,990912325082046578),(1090,6863013045421294633075),(1096,6899902034917157068915),(1098,1666451723256750181),(1102,846779546028163186),(1107,1099002568590942322),(1112,846779546565165170),(1113,986406527370879090),(1115,986407080079573106),(1117,1017933924859535474),(1118,1058472918307479666),(1120,114363101986887),(1121,1504246261309063238),(1122,183623744045126),(1124,196819561537571),(1126,11806898094157930905656),(1129,3246987262537337356310),(1130,1103481976277581939),(1131,1360112928807968785),(1132,1058459725644046478),(1133,193519952330769),(1136,463919143889264672),(1137,1288114707726852110),(1139,4026925088),(1142,103366643605651),(1143,932357836364963985),(1144,94904624852840169098043423),(1147,12765628834200219279389),(1148,990912327095312498),(1149,7785349176),(1151,6936818044912748806259),(1155,428),(1157,124807254859944),(1158,5906235424),(1161,175925887361056),(1162,409860003831472142),(1163,3758350353),(1164,827042477460455760500823244872),(1165,17594266632214),(1166,1058449279075868826),(1168,17594266599438),(1169,12214280222),(1171,1504253408134668358),(1173,3837386686476415598630),(1176,9664339998),(1178,539769061058762446553242501160),(1180,262471398731836522570574807046),(1181,8523220017003292156018),(1182,11806970149549589790752),(1186,202317388120111),(1187,8523413677836462268531),(1188,6863017558368448749683),(1189,12322906976431257542670),(1190,6912868400),(1191,1058448728514674830),(1192,15704342561),(1193,11142297321521979711530),(1195,1035927981598785678),(1196,7785363769252576936051),(1197,1040440377856114857),(1199,11142315338119512449038),(1200,91282533294896190184472590),(1201,972895730301067417),(1202,48933636538400),(1205,170427993702438),(1206,8634058129426230091926),(1207,262466865186225991416331493382),(1214,102816283861146),(1215,846779546565058674),(1216,3514721),(1217,396360201676382240),(1218,3481935),(1220,96768768655499),(1221,86322065391674),(1222,409845160357371918),(1223,127008760807562),(1224,3416379),(1226,1040449725382910154),(1227,120410416455834),(1228,3481903),(1229,571992983282041853086264336499),(1230,3383607),(1231,856711332602670283501880361034),(1232,3209985700644386029599),(1233,3449175),(1239,102816082534514),(1240,117659959255191),(1241,463901001410535438),(1242,3547439),(1243,12064621012759039246370),(1244,792729752825872427),(1245,1040432131183337622),(1247,117659958714422),(1249,103366643826827),(1251,8486434621845811880075),(1252,481918149437308975),(1253,100059584921630),(1254,26391433527334),(1255,8707854111269780349043),(1256,1062978718233223343),(1257,1058473471284396146),(1260,124807925784691),(1262,968388282987126926),(1265,8633923006042299809964),(1267,1040455770481967273),(1268,1040432130981970062),(1269,846779546565034098),(1270,4026990624),(1271,8486322008206566809616),(1272,856725237389638826925274415130),(1274,6899902032168378056819),(1277,282280554095039643588122443799),(1279,1053905541636317214),(1280,1040432681274695830),(1281,175933739204640),(1283,7933036814229268979851),(1284,12482723873),(1286,14630469665),(1287,1044962122311000233),(1288,3481969),(1289,71032730812578761746538634),(1291,14295900304),(1292,8634058125027579117706),(1293,6494024117452704669832),(1294,8634062630277010899082),(1295,8486484158686758821927),(1296,3039543),(1299,102816753819802),(1302,842268247806033966),(1305,1693416687716180024),(1306,129207784136843),(1307,11142315338119445266446),(1308,846779546565034122),(1309,981897980947316763),(1310,8670987639222433071242),(1311,127008157278374),(1315,1612351895698726982),(1317,1040455773166624934),(1318,1058448728715903022),(1320,1666447868322136114),(1321,842269899086864539),(1324,8523364149785433104498),(1327,990912328639144083),(1329,247614002861602096447494873094),(1330,8670960626972531286130),(1331,103915594293390),(1332,96218677321870),(1333,11585073225236054728730),(1334,109411771653779054783848495),(1336,282280555275775397087943393298),(1337,1058466323049865370),(1338,100617193595030),(1339,1035946125889749142),(1340,972895730905194646),(1341,1017931725836279922),(1342,3449191),(1343,1040449725315760270),(1344,114363102093451),(1347,118211594494102),(1348,120410617782426),(1349,12148154512),(1350,104576031409769848825667615),(1351,4026916896),(1352,69521277926230652866912298),(1353,1035928531555958934),(1355,1058472916428152946),(1356,981886983751221391),(1357,119311374598343),(1358,517946946456313882),(1362,1058466322915647686),(1364,6174736416),(1366,1053962173398212751),(1367,8043618185727237685262),(1368,50582836731921),(1371,421967084667289578646179748031015021772834),(1372,6980042808),(1373,968391028141899890),(1374,463901001343385614),(1375,851283145856974962),(1376,708163969013839053447290413078),(1377,70730241089747271422132338),(1378,990895282450432033),(1380,11437499272096421175334),(1383,1040449725517127830),(1385,7637771781922016583734),(1386,5906227232),(1387,1058460275534053515),(1388,129207784661197),(1389,129207784562893),(1390,409860003831472150),(1391,571994192503022884788084400151),(1392,1040428282691272873),(1393,48933636407313),(1394,103366643761299),(1395,175925887434799),(1397,6174670880),(1398,10551893420373096783894),(1400,26296202859679909463449626),(1401,193519952322577),(1402,202317388120143),(1404,102266795671609),(1405,65889888668765151050661916),(1406,96768432914478),(1407,13825089566),(1410,7933054830278254051511),(1411,71032767692543465094471831),(1412,48384350666774),(1414,1044962121573064870),(1416,1040449725315375251),(1418,129208119345182),(1420,1058466873409683661),(1421,8633859946850014077069),(1422,202317387915311),(1423,127008761110703),(1426,119860592590929),(1427,1842027226665984034),(1428,1612351895698726950),(1430,96768164479022),(1431,183623744012302),(1432,927844338112880718),(1433,1058466323049701515),(1435,120402764980251),(1437,73752592536779443454320793),(1438,8707921672962785788108),(1440,64986551913254707258335368),(1441,71032730812568866141888668),(1442,1058466873409495179),(1444,990891434159734817),(1445,6174736463),(1447,927843783725760544),(1448,4243233054552609906714),(1449,1666456664415027250),(1450,3506207),(1453,1040432681274703918),(1455,1441278886632980512),(1456,127008761258150),(1460,226504563097632),(1462,1585317101915709472),(1465,86441553801713007995387935),(1466,63475173277808086433841299),(1467,102816485187731),(1469,111833608276130740463616023),(1470,411078048925822023393198867443441444667426),(1471,7637758284318683316270),(1473,13651113095329265180691),(1474,846779546028163223),(1480,71032915230467808044638361),(1481,13577844094016214917191),(1482,842273746773524627),(1483,65288746528717261354746001),(1484,1035927976699158551),(1487,129207784546474),(1491,1179681),(1493,12322906976431257542726),(1494,262473514573395310948597170186),(1497,193520221151264),(1502,927843788289327131),(1503,287),(1505,17044175241230),(1506,411078048925814595148352666896638757109794),(1508,792729753094414482),(1509,1062970472500002995),(1510,846779546095444138),(1515,1666430276136091730),(1517,129206643695786),(1520,62871780292669494613074056),(1521,986399381686542483),(1522,1040455773099507878),(1525,101716571013289),(1526,97318524526625),(1528,129207784300717),(1529,842269349196808334),(1531,101167352111254),(1532,119856968712281),(1534,8670956117324985655441),(1537,8634112154473641828406),(1538,127006881923171),(1540,1058470170803527855),(1541,102816082649234),(1542,120410080764061),(1543,788210208870621214),(1544,1058466873409249419),(1545,129758144512139),(1547,202317388111920),(1548,202317388111919),(1549,65289410557456870878118033),(1550,914332989407846546),(1552,6979977264),(1553,968374537144442910),(1555,13355929156955920621615),(1557,113261912137782),(1558,927841582420713487),(1559,123616354679158742280585245),(1560,792729752825061391),(1561,96768767614991),(1563,927827290380279867),(1564,481918149437284378),(1565,579425459663930110100766834826),(1566,4219253764885110406635521900691482),(1567,481917599077490714),(1568,127008760987814),(1575,981870491076845706),(1576,100065961246871),(1577,62871780364736984255660168),(1578,113260100714639),(1579,8043618185727237677083),(1581,124806650757288),(1584,8043694750228364476572),(1585,206715971493944),(1589,3691380768),(1590,1058449279075876910),(1591,1058448728111824942),(1592,134155183431741),(1593,968374535332282392),(1595,12683968544),(1596,120410617364555),(1598,1040432681274720431),(1600,202317387923503),(1601,127001244287006),(1602,11437499272096421175318),(1605,102816485359770),(1607,846779546028318867),(1610,8486430115490425069607),(1612,59485062437019639940397353020015870024),(1615,8633913996085943459883),(1616,1058466323519627465),(1618,1612345298024603689),(1622,1288061931101593622),(1623,968367938397724810),(1625,62870562861605474578579596),(1626,126454038577185),(1628,118761685672083),(1630,1040455772025577647),(1631,238047958810662),(1633,1058460275534078091),(1634,102816619585674),(1635,67133518563449852033142546417290903586),(1636,15827824379233628250182),(1637,35365286531785604236451874),(1639,12765664862997775466522),(1642,93469629595694),(1645,1396146124410445865),(1646,6863017558368784269427),(1648,269902968788123807254300688418),(1650,3758489632),(1652,13873626945170107203636),(1653,767611684168065468537604784168),(1654,8707921672962785812686),(1655,936862535235256395),(1656,103916131229862),(1658,65289705903524282327285908),(1659,100066027577372),(1661,247606446115877198397983440924),(1662,932341341543014539),(1667,13825605713),(1668,8634112156672665083962),(1669,127558851780647),(1670,5839126560),(1671,12215058489),(1672,11806974655894640771104),(1673,824254950418817166),(1676,100065222270992),(1677,91277847448039477437923375),(1678,1040455771018879144),(1682,25233760344),(1684,517946396499173398),(1686,8043744286519219970071),(1687,391843406298734618),(1688,3758481440),(1689,846779545893945483),(1691,8117346603139205382289),(1693,986401580642426958),(1695,66498483964537087903039633),(1697,986401578629161038),(1699,517946396431958042),(1700,16949685320931284633034605010952142854),(1701,62870046285209169762017416),(1702,10470162465),(1704,824242854582894622),(1706,113261912113209),(1710,193519952715808),(1711,7674566190327541407759),(1716,856725236208822013031818412063),(1718,13872987473606244515896),(1719,927843781712404495),(1720,12765628834200420999194),(1721,1245217),(1722,113259898937422),(1724,102264782659642),(1727,7018293144695921571928420030791706),(1733,15089887045796214743074),(1734,1022435325195247754),(1735,1058470170803527819),(1737,1040455771018895529),(1740,85771571306524),(1742,1058470171138973835),(1743,1058466322848489614),(1745,12987345580990401036320),(1747,166029410254886),(1748,916146359718112981084990226462),(1749,12322780866295170981919),(1750,11141234737),(1753,6912925752),(1756,792711609139134497),(1762,97318390079534),(1765,8117288054694178029595),(1766,936862535235526801),(1767,1540347076943732806),(1769,126449206288417),(1770,1657368647431479341),(1771,1058466322848080019),(1774,11409670193),(1776,11879546940),(1779,5369094176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561523 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c44282b30591 0x25441048ced0b4a 0x60c21484270822 0x3d41b684db0316) (w 0x4f40778d7302ea 0x6f20c5c3c50766 0x2f424e41bd819a 0xb9426d42b385ca)) (q (w 0x34a46a380d3023e 0x15ec2348bdb041a 0x2544504817519da 0x113c1cb815703f2) (w 0xf141d98a0d088e 0xb2609e8d7301de 0xb22172c42708d1 0x62c0ab82e50626))) (q (q (w 0x143c46142c9878a 0x54c6a387150eda 0x60c5ed820d120e 0x15c42bd82a70592) (w 0x7e44a882e519da 0xf141d9818b02ae 0x28246b9844f072e 0x62e223813d141a)) (q (w 0xb6c0ee82931311 0x176c4a589508593 0x9fc0498a1b00b2 0xd3c1b487550042) (w 0x241c30e87150c9e 0x35cc0ba831311f6 0x193a172cba701de 0x184c306895b06d2)))) (q (q (q (w 0xb940ab8037021e 0x1384159849503de 0x2834077844f02ea 0x13ec0ef80f909c6) (w 0x35cc0c184270852 0x1d5413f8db881f3 0x57c189834f1532 0x3cc08581570292)) (q (w 0x5d407c810d01ea 0x62c22380ef027a 0x35cc0c1842903be 0x42e24484d681f3) (w 0x34c2598dcb022d 0x42c0ba84df09ae 0x191c409410b819a 0x22c56289511ba6))) (q (q (w 0x101403b803b1296 0x12c506844f00b2 0x18a086cba701de 0x28246e98329180a) (w 0x2d22031c447141a 0x262413e82930082 0x70408680630116 0x111c227831305ee)) (q (w 0x2e9c077804b02ae 0x241c38a866d01a6 0x11ec3a886510d32 0x137c0f78d7312c6) (w 0x3e426b80a90fea 0x12c085813d0316 0x28245d380ef03de 0x62c07c896302ae))))) (q (q (q (q (w 0x3cc26f40639ae6 0x35cc0c580f900c6 0x2cec006811480c7 0x177c30e82830c9e) (w 0x1d743bc85f518c6 0xdc49185b108da 0x35cc0668ba702ea 0x2a6180818501de)) (q (w 0x119c24c81830092 0x113c6b98ba708ca 0x3426b406380c6 0x42e03d808a81f3) (w 0x2a4224808903c5 0x1594503807b12ae 0x248c04782490116 0x29f40c2803702ae))) (q (q (w 0x2e9c32881530d32 0x7ba044c30100c6 0xe2c0118be10b1a 0x2e9c0ba80ef0112) (w 0x291c405408980c6 0x23e0a98a7d12a2 0xfc451e85710a99 0x7bc5828397011e)) (q (w 0x2e40318ba7009a 0x54c53e84fd09f6 0x2e7a047c0890602 0x2af42d0820d0ae2) (w 0x23640e78059072e 0x2a60e5815314fa 0x254468d8d5f146d 0x23c0ab81cb0152)))) (q (q (q (w 0x5d40458651136a 0x2e402983011412 0x18c5d384fd09f6 0x2a047c08901de) (w 0x845f6814d06ce 0x1ec04a8099020a 0x5d402681ef011e 0x13ec05c8053027a)) (q (w 0x3bc0318ba709fa 0xa0c0af408f8112 0xe40f780c5017a 0x2e4029808f0b22) (w 0x22427d84fd01de 0x2266b98ba702ea 0x187c047c6650a39 0xa9c2db86070c42))) (q (q (w 0xe5c1cc896302ae 0x15cc2f085e30a9a 0x54c53e85b11192 0xe4426c40a98b12) (w 0xe2c0f78caf0766 0x175c59e85d907f2 0x4165d380ef02ea 0x15cc1f080a90b91)) (q (w 0x4142ef8af48153 0x15fc2d880a912a2 0x1d3c236875d141a 0x111c180878f0ed6) (w 0x4f40448d731412 0x102c14980988153 0x8ac2178367155a 0x172410b85df0116)))))) (q (q (q (q (q (w 0x25442b983e10f2a 0x111c5068a0902ea 0x4160778ba700a6 0x32bc062807914ed) (w 0x179c60985d903de 0x60c1418053020a 0x1e3c3a780a909fa 0x15fc0778ba70602)) (q (w 0x224031813d02ea 0x3cc36240799ae6 0xfe42f3842e8153 0xe4c491814a820b) (w 0x145c1a7811f006e 0x25441f08a8d133e 0x1cb40ba8183020a 0x4165d3804b120e))) (q (q (w 0x80454c8d370011 0x46c04e809505ce 0x41426f83b30796 0x18c0ba8a7708e2) (w 0x4f45068a09024e 0x2a40f7804b088e 0x1e407780891ae6 0x26cc0454105974e)) (q (w 0x25413f829300b2 0x12c0658109013a 0x2540108368821b 0x57c0b38a99021f) (w 0x3d40ab810d022b 0xc040f7804b020a 0x3bc0318175174e 0x1e4054813d024e)))) (q (q (q (w 0x34fa03cc0891ae6 0x205426d80b9017a 0x306a044c0f3018a 0x1294241410589fa) (w 0x1d3c28a85170b92 0x177c483878f0e5a 0x254420583e1085e 0x27c0038595152e)) (q (w 0x4362238a0d023e 0x55c4dd80831965 0xd3c0ba825d153a 0x1c5439685388107) (w 0x20c21783db120e 0x13842238397021a 0x2ec5888a09141a 0x57c0b3811f017a))) (q (q (w 0x41405c828300a6 0x18c09e81750986 0x1e440a80f3000e 0x20e0778ba7018a) (w 0x12409388370505 0x2ee0778079027a 0x127406683690291 0x5d407a8b9709b6)) (q (w 0x7bc5d380ef027a 0xe82082c0bb0106 0x4360af8149023e 0x2a64217864702c5) (w 0x136c0848095007e 0x5d4066849d0172 0x20c0f7804b00c6 0x20dc05d8ba701de))))) (q (q (q (q (w 0x55c0868079027a 0x282409e8175020a 0x3bc04181ef0096 0x452082c0bb174e) (w 0x12c09e806302ea 0x2e9c077808303de 0x115c27b410d8176 0xf404584ad12a2)) (q (w 0x9fc1498059007e 0x5d4084809d012a 0x4f45068a0900c6 0x12c03c8049088e) (w 0x4145d3808303de 0x1e6077810d0196 0x8404e82010235 0x18c0ba807906d2))) (q (q (w 0x2e9c04181ef0096 0x96c115407981de 0x8401180090172 0x2b1454c80950132) (w 0x43406580cd00f2 0x2e9c0f7804b0176 0x18c09e817501de 0x2a6408840798106)) (q (w 0x3bc0ba8ac502ce 0x13f40318283174e 0x20c0f7804b027a 0x26603c8ba701de) (w 0x254204ec28301dd 0x10bc2ef85e714da 0x28243c7874f013a 0x22c5d380ef0096)))) (q (q (q (w 0x6ec01f8077088e 0x2e409e8a0d00c6 0x20c0f784fb09fa 0x2640878079174e) (w 0x3bc5d381ef0096 0x35cc03181750106 0xf4c01f8d4a80c7 0xd1413b81ef0046)) (q (w 0x124401a87931512 0x3bc6b98175027e 0x58a011c063174e 0x4ec245804b024e) (w 0x30203cc06302ea 0x7bc3b98137018a 0x20e0778d7300c6 0x2e9c011836500f1))) (q (q (w 0x204403180ef0106 0x2b1203cc0ef1ae6 0x276093809986ca 0x8c00380470376) (w 0x2e9c041804b0276 0x572023c0ef00c6 0x27205dc0cb06ba 0x80423080cd0932)) (q (w 0x240108a1b012a 0x2ec0118227007a 0x20c09d8ba70096 0x5d40318d7301de) (w 0x12640668460813b 0x25404984030402 0xea405c40938042 0x13c09380cd0072))))))) (q (q (q (q (q (q (w 0x241b0816302ba 0x274023803f0126 0x4ec02580790176 0x18c0ba80230106) (w 0x8e5d380ef1ae6 0x1ca40f7813b1a65 0x18c0ba805106c2 0xe65d380ef1ae6)) (q (w 0x18a023c34b00c5 0x2e5a027c0ef06ca 0x13c023405181ea 0x11e03180ef0276) (w 0x72c1808c0d106d 0xf340288157139a 0x3bc6b9806302ea 0x262011c023174e))) (q (q (w 0x33401180b9084a 0x25413f820108c2 0x11401e8a1b0116 0x84023820d045a) (w 0x5d409d80bb0012 0x2e9c0778d7300c6 0x80422240098072 0x57c00580211682)) (q (w 0x4dc07980c50176 0x18c0ba800903de 0xe45d380ef1ae6 0x2c15b82d68013) (w 0x31460d80210172 0x60c2c6813701e6 0x24025805303de 0x35cc0778ba70072)))) (q (q (q (w 0x242004c06302ea 0xbf427040238512 0x2db419a403989be 0xf6236873515ba) (w 0x14c409583351235 0x13d4575866d0e2a 0x223c56a8457120e 0x1164a888ad1066)) (q (w 0x16f2023c06d0aa1 0x16f42fa404f841e 0x13d4236875d0c5a 0x15d2028c55f09e2) (w 0x1b740568ac90b32 0x14443a285370a62 0x14e0d586650df2 0x14c14f8b7b05e9))) (q (q (w 0x20cc028863703e6 0x1dac2368779115a 0x138c32886990f1e 0x13a444d84f109ea) (w 0x17cc31b4051848a 0x18c310830680c7 0x24f44f6805115d6 0xbb4456883309e2)) (q (w 0x14623687790dc6 0x18e00a8017091d 0xfca03cc2230115 0x2fcc04540838286) (w 0x24e1a98b7c8123 0x22a04ac4530115 0x93404540998a92 0x268c06884c8813b))))) (q (q (q (q (w 0x3322056c74d0cd2 0x2aa00fcb55003e 0xee400b802b082a 0x246c4908aa90d9e) (w 0x227c48689071612 0x14f200bc0c91052 0x5641dc83ef0d4a 0x241c554890d0d9e)) (q (w 0x306604808a8157 0x103c667896f02dd 0x32e483872d0cda 0x152c033812d1785) (w 0xbe418a81d30d56 0x194434c82a7190a 0x3464a38d1c819b 0x1582082c0e915b9))) (q (q (w 0x39c27541099246 0xaec207833901c2 0x117c486410d8156 0x4342a08914821f) (w 0x241c396885118ae 0x11e43c7876b0db2 0x44407482ba8223 0x1e3c3b588950db2)) (q (w 0xb0a088c29d08f2 0x1cf46bf4115937e 0x46e1f48a00822f 0x16fa096c4e90b7d) (w 0x343209ec85f10b6 0x4e45ba414b9262 0x53624b82c101e2 0x46e0ee82db0235)))) (q (q (q (w 0x21443f0817910b1 0x46a0afc85b102e 0x246c0b780d300b2 0xcd20b3c9070cda) (w 0x2db443688510e3e 0x14ca0bcc9071302 0x14641f0818b82b6 0x19b409a885b10c2)) (q (w 0x2044424135920e 0x77e4ac87d0839f 0x82414e41e381ea 0xa1a0f9c0d301d2) (w 0x1b6449c420180b2 0x11e425c80e1199e 0x1940358297053a 0x1cb43b580d300b2))) (q (q (w 0x241c3c78add122a 0x86c2f5420f8262 0x2b24072835303d2 0x245416e8c6b1a8e) (w 0x223c42a8d5515ba 0x222441088671476 0xa72111c6510d32 0x80448a422787ee)) (q (w 0x78c6ba420195ba 0x93661e844a83c7 0x27a212ec1a31495 0x69a03ec07d0e2e) (w 0x9fc4dd89890582 0x1bac043837901a6 0x1f40d4408783ba 0x1f61d78a59197a)))))) (q (q (q (q (q (w 0x1c54045812b02cd 0x241c6f38aeb0cda 0x219c095c45715aa 0x9f6435886d1036) (w 0xcdc143c13102cd 0x34c4dd42b38262 0x46c58389e88583 0x36344ac82d285af)) (q (w 0x2c7c16b805900ee 0xfac0ad407783ba 0xc5c38182d3842e 0x26d4086865b16fa) (w 0xc8418d831f06a6 0x1944207806500d6 0x8c6988a8f15ba 0x2084143808b0512))) (q (q (w 0xbb42ca82b31112 0xc6c04942878262 0xf5c0b3808a8127 0x3d40ee81de85cb) (w 0x34345fc808b053a 0x221c22b8ad51bce 0xdba0efc27d050e 0x5e44f68671053e)) (q (w 0x214457c84f118d6 0x21b440d8b4f10ce 0xf427a841884fb 0x127425b8148807b) (w 0x65426d88370112 0x18b45c183dc8113 0x1b642de8af50b0e 0xe5c23881f9118a)))) (q (q (q (w 0xa7414684df09b6 0x1d743b5806d01a6 0x13d427889650e2a 0x2b745758d0d09c6) (w 0x241c236878f122a 0xbba0a4c45715aa 0xa440bd819300b6 0x20dc14180890f52)) (q (w 0xa7427184f501a6 0x5b43e4834f186e 0xa9416e82c50ac2 0x208442a8d55054e) (w 0x9f409881491112 0xd3c044405b83be 0xa743d6852d01a6 0x2fe433889ed119a))) (q (q (w 0x1bac1488aeb09c6 0x2b541538313058a 0x21643288c6b08ae 0x77c02d888710d6) (w 0xa44231868080b7 0x10746bc800e8293 0x16414e805f0f8a 0x10c42ca89210576)) (q (w 0x19b4346881b10da 0x3e32886eb120e 0x8c045807b0235 0x4bc00780d302d6) (w 0x5243d2881b10da 0x43414e400f88da 0x34c02c8065052e 0x59c48d816f0116))))) (q (q (q (q (w 0x1654483866d001e 0x3e40d886d0862 0x5b6271804910d1 0x7744258a8b19b9) (w 0x18d448b808b061a 0x5ee40d886d0f4a 0x3e02d800f10d5 0x30fc10b819f16f9)) (q (w 0x83c18d8353112a 0x1bf448982970512 0x1dac02c80d30116 0x2b740b386eb136a) (w 0x1654328878f122a 0x64e09882ed0862 0x138c27480490539 0x16a0efc561033f))) (q (q (w 0x5a0c9c00f0326 0x34c14e8ce50c62 0x46c16b8dad0c0e 0x1ec2b88579065e) (w 0x5e0ee80d102ce 0x2294081c4a10205 0x85c2258449126a 0x2df45b4844f08be)) (q (w 0xa246f38059063e 0x5c04580231a62 0x2d7c3d6835306a2 0x1bac4da81490ed6) (w 0x1654328846d0f1e 0x20a400782ed00b6 0x1582007c193113e 0x138c100801795f2)))) (q (q (q (w 0x10c42ca81110092 0x5a088c00f00b6 0x89c2b0419382da 0x44442c82c50626) (w 0x3e0c2800f00b6 0x16e48a805900bd 0x147201ec03d15b9 0x15ec58f41119b16)) (q (w 0x21b440d812a83f3 0xb4c2c9412b8566 0xd4c0d58bc50de6 0xa24032831b063e) (w 0x22c4da8d31151e 0x24540b38651081e 0x222441088671476 0x4ae17685950256))) (q (q (w 0x3d43d682c91055 0x2b8c14e808b109e 0x34346f384e317f2 0x4ac592888715aa) (w 0x13c4166836e8257 0x5e463589ed0ce2 0x214440d886d15aa 0x2a34022420195f2)) (q (w 0x136c3ef8471026a 0x1c7c686829d0412 0x103c5d984e30952 0x1b4098845715aa) (w 0x1cd456e80d3122a 0x1d3c483872d08da 0x3c09582010f1e 0x223c2ab8614808b)))))))) (q (q (q (q (q (q (q (w 0x7cc06f8a710e5a 0x103c48389170026 0x2084444891515ba 0x158427a84f110ce) (w 0x21541058d55058a 0x3c09580451476 0x2bec1cb8926808b 0xa74069835509be)) (q (w 0x1c5427184f509e2 0xb1457582b113da 0xc4c435890715aa 0x221c42c8b25026b) (w 0x116007812b008a 0x62a095c4bb0091 0x117c297853d175a 0x2aa4035806508ba))) (q (q (w 0x7e404580231bce 0x10c4436881b02da 0x67419d418b8b82 0x349412682ad08e6) (w 0xbac274844f08be 0x1cd4328866f081e 0xc7c100c46d0ef2 0x34c104829d01c2)) (q (w 0xd4c02c806b00ca 0x2a3c48a8add05a2 0x4c40fc808b1a62 0x172a0c5c2ed0316) (w 0x19942f681bf0482 0x14742818b5f0d46 0x1bac3bc874f0a32 0xc7c22e845f0a5e)))) (q (q (q (w 0x1944236878f0636 0x21cc2b0890d1552 0x1654436881b02da 0x806070820082db) (w 0x1640698297053a 0x2b7418d831f06a6 0xa241bb806b00ca 0x59c0458d31151e)) (q (w 0x3c0c5816d0262 0x17da0b6c04505da 0x24d20c5c5870b12 0x117c22584490206) (w 0xd4c02c844f08ba 0xddc6f3831b063e 0x22c6988a8f0512 0xad463e410383f2))) (q (q (w 0x9ec3b2830d0526 0x2df2043c07b010e 0x22c6988289042e 0x1eb41a98351010e) (w 0x26d40a48b5f077a 0x2294328846d0dd6 0xbb400785950206 0x21ac44f8829008a)) (q (w 0x64c022408782da 0x6542c14103810e 0x5240698d190f9e 0xc342368add02be) (w 0x206454b8d0f0626 0x367408180870626 0x57e007857b008a 0xdf20b6c9bf0ac1))))) (q (q (q (q (w 0x1a5414d89d30e9a 0xa8c5b98af10382 0x4c42bd816d03e6 0x16410041f3853a) (w 0x1ac0328add06a6 0x22c547828906ee 0xc4c18d831f02be 0x4c4095829d03e6)) (q (w 0x114007857b0206 0x16c687400f810e 0x16e02484e30ac2 0x38428e84bd0425) (w 0x2b74207852f08be 0x205c43084c51a1a 0xc4c18d831f10b6 0x4140b6412b8262))) (q (q (w 0x11402d829d0256 0x3e081800f010e 0xa5a02dc2c50539 0x34c69687ad00f6) (w 0x1cdc15889170116 0x3c43588590626 0x163a007c045010e 0x10402580fb19e2)) (q (w 0x1d944f4811b0526 0x3a022c1dd04f6 0xed408e400f830a 0x142c2bd89d316c2) (w 0x8342f4876e810f 0x7040ed8da709a2 0x112043c087117a 0x2cdc36640fb80f6)))) (q (q (q (w 0x1e9417280611562 0x186483871510ce 0x40e0ee81cf0235 0x33aa082c4e70d69) (w 0x46e3568cc71442 0x476608818707c5 0x21a403bc0770115 0x115c56a80611bce)) (q (w 0x29c240406190ce 0xb3430482f50236 0x16f457a862d00a6 0x1a643b5828d051e) (w 0x27b427a84f10eba 0x1e3c5758d0d18d6 0x1cdc00b846d0ca2 0x214422b881b10da))) (q (q (w 0x141c2ca806115f2 0x14e43385c1001e 0x3440ee82750a4d 0x22c296811f04fe) (w 0x379c57582e512ca 0x186007845715aa 0x1bec2cb88170d39 0x19c03683a7043e)) (q (w 0xd4428282ff124e 0x18cc31689ed03e2 0xa3c2de8af50b0e 0x1b8c3ae8715051a) (w 0x13d427889650a5a 0x2bac23689071a1a 0x18422b8ad51bce 0x3c2e085070b2a)))))) (q (q (q (q (q (w 0x10ec181406180a6 0xa720afc30d0237 0x8c20c3c4e903c6 0x57c66e89490372) (w 0x7740c38561061a 0x29c30f8b8282bf 0x16d4299851d1236 0xd4c3b5865b0cca)) (q (w 0x117422f806b00ca 0x2a3c3c7831b063e 0x29e6988de70046 0x11bc2a18d430239) (w 0x1e7c0e080d30fce 0x267436a8ac9190a 0x350c292411d854e 0x1b2c3b5860b08e2))) (q (q (w 0x1a8c354857519d6 0xd4461b865b0a86 0xde416a828d051e 0xb1414e811d0dc6) (w 0x57c42a8d55054e 0x222441080a70116 0x3c2e0859500c2 0x115c6f3405380a6)) (q (w 0x476068808a80c3 0xd4c1a8828f156d 0x61e3af843e82bf 0x142c0c383c10539) (w 0x14c007857b15b2 0x19c03685ea830f 0xc3c490828d051e 0x1f240ca808680cf)))) (q (q (q (w 0xc8461b89b515b2 0x341c67288e70ca2 0x22c144857b1bce 0x61c433800f03f2) (w 0x4cc02d408780a6 0x15ec0c3808710aa 0x2b2029c00f00a6 0x12ac14e405b81d2)) (q (w 0xa2c1fd852d039a 0x6ba029c00f00a6 0x1b4066408781d2 0x614029406d8252) (w 0xeac233844280a7 0x33613b8024815b 0x552094c52910cd 0x20843f38bbd186e))) (q (q (w 0x11b439a8bb31112 0x1f820aac52d0252 0x2b0436c87e700da 0x11c4656891b1242) (w 0x19b426f84d701a6 0x1b60a9876d120e 0xbc4007854302a9 0x1844334155801e)) (q (w 0x1c41448376830f 0x222441080a6835f 0x22c0c380a7835e 0x61e029857901a2) (w 0x6be29b8357164d 0x58c293804b080d 0x14140ca898b081a 0x1e941a781af0fc6))))) (q (q (q (q (w 0x52463582d50952 0x2d3c094871f1b46 0x21b440d886710a2 0x11b439a86e30a0e) (w 0x149c0208ddc8097 0x10e41ed8059028a 0x16540368397118a 0x138c22b89070e2a)) (q (w 0x2e4c493404195aa 0x162457a406d8836 0x53c28241458b0e 0x2ecc25485070082) (w 0x1d740a28ad50e6a 0x1a0414e806d08da 0x2ecc56a845709d2 0x1cd42bc800f0e3e))) (q (q (w 0x241c38a846d0eba 0xa9c0af404180a6 0x215410586e706f2 0x10444488211aaa) (w 0x54c334846d0dc6 0x57c16a40418b2a 0x61c020804a80db 0x6140aa8053001e)) (q (w 0x17541ac83ba8083 0x1ab40ea404b91ce 0x55603585930ada 0xc525837b0345) (w 0xddc0aa88e682bf 0x47c6e7852282ab 0x32f40b38441072e 0x58e48386cf0006)))) (q (q (q (w 0xc6c0aa8d490501 0x14120c3c217063e 0x16402584f30942 0x8c5b4845f013e) (w 0x5ec3a082e9103a 0xa74283886d1036 0xc7c168846d0e6a 0x34c43288289151e)) (q (w 0x1040ff800f0006 0x14c2bc80d10116 0xe5c23a84c682f7 0x117c692844b0a0a) (w 0xba42748b69089e 0x11b43bc87351a1a 0x1640e6c9070d9e 0x2a3c0bd837706aa))) (q (q (w 0x141c068808b0512 0x1040ff829d001e 0x732068c0530af2 0x13cc250862b048e) (w 0x1de42748d250a0e 0x22a0bdcd0d08da 0x5ec02c807b0046 0x5b40a4831b0f46)) (q (w 0x13a4692805b102e 0x64c236877902a6 0x3c0ff829d01a2 0x10602080530af2) (w 0x10202dc1dd0235 0x36345674041830a 0x346001849102be 0x48c1aa810103e1))))))) (q (q (q (q (q (q (w 0x1d92080c46d0dc6 0x22c0ee89e91166 0x124413380591ade 0x219c22b874110ce) (w 0x46e007804100a6 0x66429d8a3f087d 0x3dc0d487890a7e 0x184c16040f78922)) (q (w 0x14b408f85250cfe 0x13a40afcaa902ce 0x77458f80f7053a 0x59e03882a081ef) (w 0x30dc10b82890a3d 0x59e0b3888f177a 0x1e240d381a90ac5 0x5ee248854310ea))) (q (q (w 0x34c20b3c49102ce 0x85c1448a8f0126 0x2224410888f136a 0x59c14e83c10ca2) (w 0x3c2ca80f70116 0x46c02082ed00a6 0x5ec1f240f7830a 0x1d0400b84e31af2)) (q (w 0x14c007886708ae 0x22da08dc0f70082 0xc4c15880d309de 0x21c08a41678552) (w 0x3c08d8167053a 0x21e0c280f70082 0x3de48d811f0cfd 0x207402588750fc5)))) (q (q (q (w 0xc6c1b58a010116 0x15845af830d063e 0x1b8c32880031036 0x34c554852d08da) (w 0xa7427480f701c2 0x57c0b1404b81a2 0x55208dcaa90a5a 0x1584144831f0636)) (q (w 0x55632889b51066 0x19444da81870ac1 0x58e0cd8da682bf 0x22c0aa821702be) (w 0x39c692804b0236 0x3dc3bc89b501c2 0xa74274846d0ca2 0x3c029859501a2))) (q (q (w 0x12e020808705da 0x35cc077814d03dd 0x21c00180410096 0x2c440d4404b801e) (w 0x15a436482f68237 0xd4586852d0382 0x2b3c069811b0792 0xaa424884e30626)) (q (w 0x46e00181330092 0x1f84250862b048d 0x206403d887509e6 0x39c3d181870116) (w 0xc6c4da852d01c2 0x243455480f70292 0x2184236816d0ca2 0x1654428885b102e))))) (q (q (q (q (w 0xa74274800300a6 0x104043804b0236 0x13a407b414d801e 0xa740a680f781d2) (w 0x10402580870236 0x246a007c185001e 0x1f02020c921008e 0x5bc198826d0b6a)) (q (w 0x21ac6b48866808f 0x21e54882fa8097 0xf208dc3550c09 0x30dc0ce87eb0fda) (w 0x12c5358d470202 0x19bc483872d0e92 0x8fc67d404b8ca2 0xb543ca85b70ce2))) (q (q (w 0x21c4684817918d6 0x206c433887315f2 0x1b8c176886b10da 0x1d3c0a98a7d08da) (w 0x12c0a7800f0f1e 0x53611188868097 0x1994288853702fd 0x22a0aac3570356)) (q (w 0xaac18b415f9372 0x13c4310836e82cf 0x5c63582d51ada 0x40b6c85115f2) (w 0x21ac23686e30ef2 0x6007886d1036 0x1c7c278845707d9 0x215442d82c31766)))) (q (q (q (w 0x1d7439a803710be 0x196a0bcc00f08da 0x5fe51d85b5028a 0x5fc0b78c311a8d) (w 0x7040cd801903d2 0x9fc158835106a6 0x31ac18982d512d6 0xbb415380110116)) (q (w 0x11b43ae86e302f2 0x54c33489070cda 0x32e07080ca82f3 0x180c300837f1931) (w 0x7b428b808d0a5e 0x11b43bc802f005a 0x54c53e89070e5a 0x19f436383ea81c3))) (q (q (w 0x5fe30a807502b6 0x30641a8835319c1 0x3840bf8a8f1a62 0x103c0a480130196) (w 0x315c2d8891515ba 0x217c42d881710b2 0x32e007846d0eba 0x4c42da889f0cb5)) (q (w 0x164131815e81c3 0x7a4070816f1a8e 0xd4c0e0819b0032 0x25ac13f82b106a2) (w 0xa9c635831305aa 0x11b437180370196 0x54c33489070cda 0x17040bc8431001e)))))) (q (q (q (q (q (w 0x13d41f640018002 0x2b5400cc75d09e2 0x115c436846d0252 0x3c43885c110ce) (w 0x1e942278bfc8197 0x11b43ae81490bea 0x144c1fd85d70bbe 0x15fc43885b10196)) (q (w 0x1afa065c00f0002 0xa3414780e506a2 0x31ac03382d512d6 0x22a4417885f054e) (w 0x19a423686e3111a 0x13c41f6406782a6 0x115c56a8bb30e3e 0x18ac1f6415f828a))) (q (q (w 0xd4427884f5060e 0x355463582d50ac2 0x23240af888910aa 0x29c01b80670b62) (w 0x1d7439a86e30b82 0x32c0a98a7d08da 0x47c28040a7801e 0x217c3d98d4700f6)) (q (w 0x1ec2a18d9882ff 0x17d4227845b0516 0x52401b817f0b62 0x17742ef820d0236) (w 0x29c28983fb0bae 0x15fc065846d0eba 0xda000c00f0002 0x12c428407b801e)))) (q (q (q (w 0x167c020404b8002 0xe7c28c851d0186 0xa3c142859b0d62 0x16c42b9819b051a) (w 0x19c594896509e2 0x51422b8ad51766 0x53438f804b02f2 0x1d7439a807b0022)) (q (w 0x1d3c0a98a7d08da 0x10600780010f1e 0x21b440d816d10d5 0x12e23687790dc6) (w 0x9c1ed815b0c29 0x10c412f8a19089a 0xc840b340a780b2 0x34c447880650256))) (q (q (w 0x18c1cb80a70116 0x300c5578add0a9a 0x218442f881710b2 0x1944337815314fa) (w 0x10403d804b0292 0x32e007800108da 0x351c0b7821b0c29 0x39406f805101c2)) (q (w 0xa3c2b083510336 0xb544b582f5051a 0xa9c63583130e6e 0x1ec02581490196) (w 0x11b437180410862 0x54c33489070cda 0x1412020c00f0002 0x16dc278828d02aa))))) (q (q (q (q (w 0x1c7c3588c6b05aa 0x219c0948851169e 0x206c43988711a12 0x11b439a86e310da) (w 0x30a025c15314fa 0x1ac4146828f003a 0x2ecc610854d050a 0x300c594871f08ae)) (q (w 0x1cd4430885510b6 0x16c4464874f08da 0x5c2061c15314fa 0x34c27180510ae6) (w 0xbd4028c561053a 0x30c1538313058a 0x4402580670b62 0x1db453e866900f6))) (q (q (w 0x43c7874f02a6 0x460208507001e 0xb64025c9b70745 0x35b427a801d051a) (w 0x16dc63582d5058a 0x2be400b84ed1652 0x21cc4388d0910a2 0x1de4371886d1036)) (q (w 0x5e0a98a7d08da 0x31ac189873700d9 0x22a4417885f054e 0x54c334846d0dc6) (w 0x13d43588a6280cf 0x24346868aeb0942 0x1b6218844f0932 0x173c1a88065059d)))) (q (q (q (w 0x2a3c0118c19038a 0x1b46e6808b193e 0x2ca42a68397003a 0x218442d87a31806) (w 0x10c43c7874f0eba 0x16c4464846d0292 0x3c0a98a7d00ce 0xb1402882b0803b)) (q (w 0x16c400e82a70626 0x10c403d801700ce 0x54c3b68a7d0022 0x104283800f0002) (w 0x462b582808003 0x305c2fd824b06b5 0x16c418d831f06d6 0x35b416c836e802f))) (q (q (w 0x214457c8c6b05aa 0x21b42df84f1006e 0x1b8c43588711036 0x3c000846d0ef2) (w 0x3840e3896a803b 0x9141a8832f01ca 0x31ac18982d50562 0x11b437181311052)) (q (w 0x315a020c1530cd2 0x4c44518041006e 0x219a00ec00f003a 0xe34296842b1766) (w 0x138c4348035108a 0x11b439a886d0b7e 0x106000800f10e2 0x2ecc271863d0fcd))))))))) (q (q (q (q (q (q (q (q (w 0x19ac16f852d1552 0x11b439a8491006a 0x22c5fb813c80a3 0x23ec186831b008e) (w 0x131c1dc8505095e 0x3a4073852508e2 0x14b420a80d302d6 0x34341748d250cfe)) (q (w 0x141c028829d09d2 0x1de439a86e30246 0x241c367866d08da 0x47c0208651136a) (w 0x760078001003a 0x35b2020cc2b05d5 0x31ac4f682491996 0x1de401b885115f2))) (q (q (w 0x206c436800108da 0x2e2023c00f10e2 0x33a2028c49913ba 0x42033c6650eea) (w 0x1941a88353014a 0x5bc10b8c39187e 0x223444788891042 0x241c48d83d70cda)) (q (w 0x21846b888548023 0x208400b406d90b2 0x244c37e888d1112 0x11b43ae86e307ae) (w 0x2fdc39283e88187 0x32c15a830a8197 0x30c065c08b0e4a 0x16448d80d30b82)))) (q (q (q (w 0x30e483866d02de 0x16406180110195 0x246c33680d302de 0x11c000800f120e) (w 0xf44514011803a 0x57c0a2882f10be 0xf6236875d0e6a 0x339427884f50221)) (q (w 0x20842df840f13da 0x22344438d551112 0x115c09a403d807a 0x30e483872d151a) (w 0x208414785570bd5 0x91406188871112 0x11c40368c6b05aa 0x11b437186c50e0e))) (q (q (w 0x5bc00980d30e5a 0x15f448d89070cda 0x1cf408a40c38b82 0x19b401e80c3053a) (w 0x40078011120e 0x27ea008c01d008e 0x2aec028403d863e 0x1ecc06c88d90fa6)) (q (w 0x982061c0d310be 0x30c2a6857115b6 0xe41cb83a90292 0x1640a98a7d08da) (w 0x34c483866d02de 0x65411540c39236 0xd3c2108423083e 0x12640f287f10fa6))))) (q (q (q (q (w 0x1ecc08080d905aa 0x32e23686e310be 0x1d401385571055 0x12543a1867d0aee) (w 0x136c288838908e2 0x16fc27184f109ea 0x1034065854d0b0a 0x25b401c80b9072e)) (q (w 0x241c396843104be 0x4c02c815314fa 0x9e236814901a6 0xd441a9803d0119) (w 0x2a3c64f8d3110b6 0x1d7c013808b0e6e 0x11c00080c30afa 0x19b40b7891b0022))) (q (q (w 0x74007807b120e 0x9e274813c8023 0x4401cc29d0e7a 0x241c336801d0002) (w 0x69a008c00f00f6 0xff201ec61b0f12 0x41c1fa85d102a2 0x15f40cc82cb069e)) (q (w 0x22dc54384c105aa 0x12441548133076e 0x2e6442d812c808f 0x44023829d0e7a) (w 0x34c23686e30002 0x241c336816f00b2 0x74007807b1236 0x138c2968a648003)))) (q (q (q (w 0xa2a008cd5d1766 0xa7200ec2e90a5a 0x29e405c40479a5e 0x6457540758306) (w 0xfb200cc46d15aa 0x203dc387082a 0xdc414e4001830a 0x9b42ea408d8012)) (q (w 0xa3c1bc40c3936a 0xe7c6d540cb8622 0x894689845881b3 0x14b42be803c81c3) (w 0x462488bb30022 0x3cc01ec1a904b9 0x39e4af895081cb 0x2a940c780b319e9))) (q (q (w 0xeac65080ad14e6 0xfec0ba82770272 0x1ec57540b39bae 0x26fc09e407b88ba) (w 0x40627a810e81e7 0x19a44908c3305f1 0x1d7403d410782a6 0x3e403a407b88da)) (q (w 0x1d605c83a90306 0x3e6039854b0cf9 0x1392087caff1a19 0x2d4c51a41118926) (w 0x1004290852708e2 0x246208dc1110e0a 0x201c2a784350d4a 0x48e40489070e2a)))))) (q (q (q (q (q (w 0x320c40688090031 0x44460e40198b82 0xa7401a866702f6 0x343427187970a5a) (w 0xa72088cad515d6 0x2b54271810f0236 0x14b40a9876d1006 0x173a08dcaff15d6)) (q (w 0x1db4305847118f2 0x34c0b8412982a6 0x1a644ff82a7190a 0x54c3b68a7d0ca2) (w 0x4c60d4898e8257 0x1fa099c22f0115 0x97c11c407f84be 0x4e6116808a826b))) (q (q (w 0x22a0a6c1dd0115 0x9bc045415184e2 0x56e0ec808a82ab 0x22a0b3c2950115) (w 0x23bc045416b94ce 0x5c6534808a82db 0x2a4a0bcc9d10115 0x2244045417b84be)) (q (w 0x61e12f878682ff 0x22a0c9cae10115 0x2f240454195979a 0x71e5f5808a838b) (w 0x22a0e7ca130115 0xc6404541d5929e 0x7765c2808a83b3 0x22a0f1cc530115)))) (q (q (q (w 0x323c04541ed8ea6 0x7ce372808a83e3 0x22a0fcccfd0115 0x97c4b042019a3a) (w 0x83e529808a8413 0x8da109c25f1635 0x1164045421b84be 0x88e5a1808a843f)) (q (w 0x22a112c91d0115 0x97c4f142279336 0x8b64dd808a8457 0x22a117cbf10115) (w 0x79c0454237941e 0x8e612f862883cf 0x22a11fc5470115 0x303c04542459722))) (q (q (w 0x8c6118808a848f 0x22a126c9e70115 0x271c04541d783ae 0x97e49d808a84bb) (w 0x22a130c2730115 0x4840454263935e 0x99e605808a8243 0x22a136cadf0115)) (q (w 0x2274045426f8d5e 0xa6014808a84e3 0x22a139c2db0115 0x40c045427584f2) (w 0x41e083808a8207 0x22a070c0e10115 0x16c04540a7814e 0x1f603e808a80b7))))) (q (q (q (q (w 0x22a07dc0fb0115 0x2414e4045808a 0xa3416c81aa8117 0x18dc16a807b0a22) (w 0x13c427a83790196 0x92437187790116 0x20243fb846d1b66 0x203417689230b62)) (q (w 0xa7203dc5c10002 0xd44033401d803a 0x27b43bc828f051a 0x19e189846d18d6) (w 0x1bec31284a70749 0xd44350869d0ee2 0x70466a40cb86a6 0x9de1c082f28493))) (q (q (w 0x9e62c585850c0d 0x90411080a50209 0xbdc0168013033a 0x26cc4a98ac905e6) (w 0x2961448ae70396 0xbe2066c3fb0199 0x13a408441058396 0x422120c29d0443)) (q (w 0x2aa13dc04909c6 0x14c120427d89d2 0x9ec120c2ed00f6 0x9ee03d805305da) (w 0x222140c0530ffd 0x34c3ec852d0236 0xd5457584e30f2e 0x42438d8671069e)))) (q (q (q (w 0xbb449189cb15fe 0xa04153807b00a6 0x226120807b04f6 0xd440f4819b156d) (w 0x27b46728ac906a6 0x1db413c86510d32 0xc208dc2a702a6 0x1aac2a5869d06a6)) (q (w 0x16ec31087dd03a6 0x264434c80eb01c6 0x19443388ab911f6 0x11da018c2a70f1e) (w 0x13a401840b38166 0x22404585950063 0x1fdc3ff82ed1246 0x22603d80531012))) (q (q (w 0x994273802b1a8d 0x2b2466d85e50356 0x3ac071835306a2 0x19c404587550d32) (w 0x34c414482a70ca2 0x248c3ff87f71012 0x22403d805305da 0x3ac0e482f88113)) (q (w 0x23ec34c82768337 0x7ec26841ab8ca2 0x14c0448b148393 0x43ff405380f6) (w 0x138c2d8812a80f7 0x248c1108109053a 0xbb4000880d0ffe 0x248c6d9408980a6))))))) (q (q (q (q (q (q (w 0x22c18080010257 0x22d2044c2ed0112 0x1d7439a888f02be 0x3c3ff41d388da) (w 0x3c49141e98112 0x7a42ca811b05da 0x1fdc018411b8112 0x1654176800f1246)) (q (w 0xa9c13c808b0112 0x54c3b6811b1412 0xc400780328063 0x58a007c2ed0112) (w 0x31424d4089833a 0x150c3358161096e 0x38c0e181d0818b 0xa646d3835106a6))) (q (q (w 0x85c5a889c90056 0x9e44da895101ce 0xa9c0cd81530eda 0x22c02986510d32) (w 0x26d404481e90512 0x3e00780310ca2 0x178c6d38d0b0b95 0x19a015c6dd0422)) (q (w 0x20343fb88090b62 0xc6000800f00f6 0x19e045812b1019 0xc6018800105da) (w 0x2bfc18381110245 0x13c41a88ce51006 0x1fdc4048101033e 0x203c08489cb1246)))) (q (q (q (w 0x403d80530442 0x3c17680310b2a 0x172c2b881aa81cf 0x37746d6820d0382) (w 0x4463c7874f0bde 0x42c08880cb0ea9 0x241c36785950862 0x32e47d85bb0b72)) (q (w 0x91c2a988750a9d 0x31c42fc411b80b2 0x14b408d81110eaa 0x32c2238aff1696) (w 0x18ec27488fb0c3a 0x2e9c49187f71012 0x1d7404582ed01de 0x241c38a846d0ef2))) (q (q (w 0x3c018807b12a2 0x32e000805301ce 0x309c25785ed0acd 0x1a8c3b881bf0c4a) (w 0xd441a9865b0d42 0x13a457385bb11f6 0x248c3fb88090c76 0x1de4371808b05da)) (q (w 0x32c3c7874f08da 0xc42ca800100f6 0x14c0738951001e 0xc62718af2801f) (w 0x1ff2029c3ab0171 0x1ee000800f006e 0x77c18682450efd 0x1ec000800f0ffa))))) (q (q (q (q (w 0x15e408e87fc8197 0x1ec000800f0196 0xa74085814a8197 0x53400180d10a12) (w 0x482068c00f0ffa 0x34340ef8931061a 0x1ff4068807d053a 0x403d80cb162a)) (q (w 0xdc0ab407d801e 0x912065c07d001e 0x35cc08580e10646 0x3ec07740d1974e) (w 0x3440048175174e 0x1f4065800f02ae 0x32e61d8a1880fb 0x5a068c5790239))) (q (q (w 0x2a3c698846d0eba 0x3c3fe401790be 0x20946d340e18002 0x105c12140e79a62) (w 0x181c31789451842 0xcb43a287590aea 0x26d43b68bc50cca 0xd441a9831f0eba)) (q (w 0x34c4236865102a6 0x170458a8289151e 0x1ffc03d859500fa 0x400788090fee) (w 0x34c44da809281f7 0x24e1448651151e 0x379c22782390079 0x1654049403d875e)))) (q (q (q (w 0x203c10b88090fee 0x3c03d807d01f6 0x1462049c0010ffe 0x106c2dc88070962) (w 0x159c61080cd0942 0x113c23384991902 0x1b3c14488090862 0x336236875d120e)) (q (w 0x1a2c13482150009 0x6c22580ed00b2 0x201c0648159072e 0x330c382809f0166) (w 0x2e9c07f819f019a 0x1ffc2ca8d7301de 0x1ec58a808b0fee 0x26d448386cf0512))) (q (q (w 0x3c049807d0ca2 0x113c61040058002 0x364c01085af0136 0xe2200dcc410b52) (w 0x128433e8c210b72 0x11240f28073089e 0x309c1ed802f0826 0x21400d85710b9e)) (q (w 0x20242188d73174e 0xa243c7874f02ea 0x369c00a80590382 0x82432889b5042e) (w 0x26d43ff807b0512 0x1f4002880f0ca2 0x400787fd0126 0x367c056807e800b)))))) (q (q (q (q (q (w 0xc1fd80250332 0x6a40d38616802b 0x112c02680528037 0x1dc3ce40258932) (w 0x115c14e8ae3006e 0x1ff4401810f15aa 0x136002800f0002 0x440184570031)) (q (w 0xaba00cc04d000a 0x40c1168273044e 0x10e2026c14d000a 0x200a029c26b077e) (w 0x64000807380c2 0x47401b4019800a 0x379c00c857901c2 0x14000880308ae))) (q (q (w 0xe5c5d5880680ef 0x1e5c6398963116e 0x2b5438a84e309f2 0xa7403ec457120e) (w 0x203c03b80e11a1a 0x1440184570032 0xc9402640198002 0x55c0048d5100b6)) (q (w 0x59c118404d801e 0x534113804d04ea 0x3c0ab8009000a 0x13658a80191ae6) (w 0x15c44e683c7009d 0xe5c2d585a70382 0x1a4037847d098e 0x308420d85af00a6)))) (q (q (q (w 0x14b40268289163a 0x1d744cc89850d9e 0x11ec483808d0ace 0x1ffc2e08b1508da) (w 0x2bfc40188090fee 0x6404584e9000a 0x114068811a809b 0x3c0ab880302ea)) (q (w 0x14b4004847b130a 0x140008aff0ace 0x1d52022c0190116 0x16ec5e2831b06a2) (w 0x2c7410b8c210bc6 0x28444cc80450512 0x2bfc026895108f6 0x1ffc00c800f01de))) (q (q (w 0x440188090fee 0x2e9c03d8595000a 0x113c64040018032 0x15c45eb40058bbe) (w 0x661958000801f 0x44fa88e30e09 0x2bd43198ad4808b 0x1b8c3ae8d111aaa)) (q (w 0xfec077800108da 0xe6c2ee85df109a 0x13600081330afe 0x355200ec3850039) (w 0x3bc688801d02be 0x1b8c09985c1109a 0x4236875d0e6a 0x79c09f8de0803b))))) (q (q (q (q (w 0x4cc1a3834d069e 0xc4c688404f8002 0x213400e80ef10be 0x11b4371804d0266) (w 0x59c683401d8002 0x13c3ae83330bf2 0xfec000827f08da 0x177411785df0762)) (q (w 0x4cc2bf839b0052 0x2afa014c001003a 0xa445881d7057e 0x760008133003a) (w 0x265c2c082510c9d 0xd9435385430cd6 0x137a014c001027e 0x2aa427184d7001a))) (q (q (w 0xd3c1a489cf0a5a 0x10ac03a8d0f13da 0x1360008997071a 0x99c063849903c5) (w 0xc346878021001a 0x19641ec852504fe 0xcf432488e713da 0x403c834f06be)) (q (w 0x13e29682e8801b 0x16e00080bf14be 0x16c46a804f0c9d 0x340008349053a) (w 0x265c1288057009a 0x4e403c846d0e6a 0x692006c0010052 0x4e4006804d8282)))) (q (q (q (w 0x2eca006c001003a 0x31ac16a871f035e 0x174c5e5404f911a 0x303435385430cd6) (w 0x15e000813f06ca 0xf6c14d843d0a4d 0x16e00085cf0252 0x16146018573009d)) (q (w 0x287423886d900b6 0x1db423687350dc6 0xdcc106804d02a6 0x340e9800100ae) (w 0x360008139003a 0x34077802900ad 0x42c124400d803a 0x217c43087a31652))) (q (q (w 0x1b8c04c83130292 0x3bc23d874b08da 0x205c59340298002 0xc4c18d86810a6e) (w 0x51422b846d0202 0x264026cd551766 0x2134077802906e6 0x1d7439a86e3001a)) (q (w 0x36000801d08da 0x2027c2b70001 0xd7c00040578572 0x1a6114800080b7) (w 0x2037c2330001 0x1dcc00040778266 0x1fe0a1800080f7 0x2049c1410001)))))))) (q (q (q (q (q (w 0xd0c000409b827e 0x2ce09d8000815b 0x2066c1370001 0xd2c00040d1868e) (w 0x3b61a4800081c3 0x207dc3650001 0xafc00040ff869a 0x1e603c80008207)) (q (w 0x2087c1390001 0xcf40004111857a 0x4761b180008237 0x2090c3610001) (w 0x13fc00041238682 0x4ae4e180008253 0x2099c7b70001 0x218c0004137968a))) (q (q (w 0x4ee0bc80008273 0x209fc78b0001 0x1974000414194be 0x52e57280008287) (w 0x20b0c17f0001 0x6410e4163830e 0x5fe5ca800082f3 0x20c3c1950001)) (q (w 0x7540004195839e 0x24604880008333 0x20cdc84d0001 0x774000419d944e) (w 0x6ae1998000833f 0x20dfcb330001 0x318400041c391da 0x7465f18000839f)))) (q (q (q (w 0x20eac1ed0001 0x322c00041d7872a 0x77e0f8800083bb 0x20f1cb770001) (w 0x23e400041e79176 0x7b60f9800083d3 0x20f8c0190db9 0x28b400041f39a76)) (q (w 0x8261c7800083f7 0x210aca390001 0x5a400042179662 0x83e107800082d3) (w 0x210ec97f0001 0x363c00040998132 0x8a61e78000844f 0x2116c8ff0001))) (q (q (w 0x89400042238446 0x8be5268000844b 0x2115c22b0001 0x31b400042318736) (w 0x8e64f580008467 0x2120cc6f0001 0x94400042439a22 0x46608c8000848b)) (q (w 0x2123c6a70001 0x134c00042499216 0x7860f0800084a3 0x2134c9f50001) (w 0x81c00040c18182 0x8fe11f8000840f 0x20a3c1470001 0x1934000427394f6))))) (q (q (q (w 0x97612e800084eb 0x206dc0db0001 0x98400042778dbe 0x9ee423800084c3) (w 0x2131c2630001 0x35c000426784ce 0x7d600c81f481af 0x2138c2710001)) (q (w 0x1fa40004281998a 0x27604e8000850b 0x210cc2190001 0x13740004095812a) (w 0xa2e4be8000850f 0x205dc0bb0001 0x6401540018106 0xae0b8821e8033))) (q (q (w 0xaa041c7630f45 0x164048c27b0122 0x5c639e855b023e 0x193a0bcc02d02f1) (w 0x265c33582550c22 0x26c07d82470a86 0x229c3208034843f 0xa7407b80f2806b)) (q (w 0x158c01c4035806a 0x15f401a811f015a 0xc1a01ac6510d36 0x31ac2788357035e) (w 0x4244e587d90202 0xd43fe87f71012 0xd600e800d043e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120408805539979),(1,14698537099),(2,202326046023727),(4,1761313),(5,98967590600851),(6,1035948323033210926),(7,1666456668710264914),(8,871579308972177813183197208608),(10,1058472920723611695),(11,569507428107227525360176611360),(12,4036845980585580661612226417252202143935643676),(13,134150217613426),(14,129208053096494),(15,284756435538831614969550995487),(17,3689560502618242146318),(18,8523350638984000815243),(19,8486321991716576870432),(20,579425459257957604947229827118),(21,810742502336348206),(24,193528609366033),(25,100058712506398),(26,69521315234090652229025824),(27,1884343),(30,8523364149782949257248),(32,12987435669476159701024),(34,708156714868580569350611927054),(35,963800558974787610),(36,127008090284239),(37,16617094427677771867898303765843034118),(38,111234162840215358219223069),(39,12148170899),(40,7933054828629254611086),(41,6775072593529606585026371066912782),(42,134704066871402),(43,12148170866),(45,1548469),(46,8338914727844826472562),(47,1040449725315358862),(48,5301985312),(49,517972787932028935),(51,126456051277854),(52,15772000427),(54,856725237389638863758578597914),(55,15771984011),(57,113252852039710),(58,968390482010407065),(59,15771983918),(60,11611234350),(61,12013617266),(62,64986514826086482530533406),(63,14698111115),(64,113259563843727),(65,819734301045604384),(67,579425459663894030720105799722),(68,20267261987),(69,704545),(70,5302198305),(71,247613398103517349159771635746),(72,93468824289326),(73,14698111123),(74,86446866464004036719018015),(76,1441245343005392928),(77,14698127515),(78,129202952192046),(80,465522895143708307142464802077541291606022),(82,6491138687271034080913202864381999),(83,2609483948849828499255031394074995549567836166),(84,8486470661086244921458),(85,284757040333796326963105349664),(86,12013887643),(89,10537361547),(92,14228750536),(93,6678442016945235763340),(96,129207784521774),(97,130869909538296972857040910),(98,542282421675042377043832676467),(99,527418073891008798754985894024),(100,517963990832963606),(101,70730646931632093517693066),(102,10537361555),(103,119309226369078),(104,12617924778),(106,130872971697813208642543630),(107,66497856874319423049252979),(108,100949106322925775902466055),(109,8670956114024840118410),(110,117659959230487),(112,12617859226),(114,8523364149783419871370),(115,91280651690958680584699936),(118,12617924762),(119,1277985),(123,986336150841196575),(124,193128923104871765245213884422),(125,1548445),(126,534854781291855223645763944584),(127,11946770586),(128,598048),(129,12282388594),(130,11437445226701466755094),(131,53194765430097064021450774),(133,113809185431598),(134,156546838469044242619863246397053558013962),(135,11476754478),(136,12282388627),(138,117661570089014),(139,470998320466051795553780915749505871372314),(140,12281856078),(141,12685041835),(142,1548461),(144,12684992669),(145,12684976283),(146,247615816508504847537469120541),(147,995415378846400626),(148,101167351931027),(149,12617924747),(150,513466989080666144),(152,15503343754),(153,100616455241842),(154,1053936882281431087),(155,129207382007947),(156,120410080436338),(157,129758144315438),(158,8486321991716643979296),(159,851280391373021238),(160,120960977617043),(161,93468824330354),(162,24696889423),(163,981888084269564047),(164,27649114129),(165,12617859219),(166,127005875298350),(168,94019452526638),(169,420),(170,97318255845422),(171,12214255649),(172,12618090910408166268998),(173,127004935774254),(175,13578388963600093536288),(176,819739803905843246),(177,1053940179675463727),(179,97318121644078),(180,103364630036526),(181,103915459821614),(182,932357836364718126),(183,1288047087694594062),(184,86444468387274454477307935),(185,1288046537603203086),(188,1697298636805591130118),(189,1035928531555762223),(190,116004315774998),(191,100616455241875),(192,1035907085977788447),(193,119311441690777),(195,103365905563694),(196,8154447287109207810198),(197,24696889392),(199,10201727009),(200,127006882013353),(201,1040428282355720238),(202,8670987648019867975726),(204,129203757498414),(205,14698234013),(206,12416622746),(207,103364429013038),(208,199018853261347),(209,11208376458),(210,11476811914),(211,12013682826),(212,15234908298),(213,100617327837352),(214,11342594186),(216,12147900554),(219,13208386729563971313711),(221,113809252540449),(222,66498779098929819039178891),(223,129207314825355),(225,12617703571),(226,792727003308638254),(227,101716235460654),(228,101716906573991),(230,512550097373900261895577010204),(231,981896331814846620),(232,120410080772243),(233,1053968770467184672),(234,97868145844270),(235,1040432681274671254),(236,810744701494034478),(238,12148162714),(239,103365704048686),(240,100615649935474),(241,12147990675),(242,954876934013198478),(243,124259511984242),(244,120960977100914),(246,96766755168302),(247,9799024673),(248,30225396227354094496661532),(249,120410348937294),(250,30226392473132913616224284),(251,113259496685583),(252,932338592696590382),(253,95117487751214),(255,1040455773166624883),(256,1040455771018821678),(259,100067169353843),(260,1269793),(261,927841584031326240),(263,96767560605742),(265,8633846428353745231919),(266,103366375194762),(267,113260235022414),(268,1058449278807285914),(269,70730241085224981237751855),(270,103366375219314),(271,8634062628625394671730),(272,100061396860958),(273,8670987648018660163630),(274,129205233991726),(275,129207784521867),(276,981883686357368988),(277,1053945678844493871),(278,846776797584769139),(279,129204562903086),(280,129758144512046),(281,129205234171950),(282,14351922699557398528015),(283,1044962122310950958),(284,103366375194738),(285,968374535332503582),(287,79717680291870),(288,129203958825006),(289,1441281077133295648),(290,1067481768238956659),(291,14698299549),(292,15235260584),(294,1040455770146414638),(295,98967926169768),(296,833260500540514458),(302,1035941725963640878),(303,8523220006007638736942),(304,8523418179786486661166),(305,10537025582),(307,11476811822),(308,819748601005752435),(310,571994192503022838055887429655),(311,1040455769877757998),(312,103364428709934),(313,124259243548786),(314,129208119550066),(315,15167807602),(316,203417369485362),(317,12148097178),(318,34760380900121621876555808),(320,12282388618),(321,14832697501),(322,100616723734642),(323,12282208403),(325,11946664090),(334,1753174),(340,986406528108871734),(343,98968060395688),(353,113261912195126),(354,5838921760),(355,819754100241612915),(362,175925887426592),(367,120410617741466),(368,134156257820765),(369,1040455772025569327),(372,193520221216800),(373,193519885615136),(376,14832853025),(384,15435874337),(385,101167351873674),(395,212942008510136900825406062598),(398,100065759060000),(415,55616786528941771532173456),(441,1277980),(449,981897974370271261),(452,1769969634775760968),(472,96768433111086),(481,1585314902959194137),(488,8043591158639566749851),(490,282280555275775397087943393303),(492,98967590625448),(503,6937391256114866212516770131591240),(510,968390482211733654),(516,8634058125027780444298),(519,50032946708506),(547,13825064993),(554,79724190720046),(565,14027440272),(566,413),(573,424),(575,34760307072588737579048989),(584,120410953375858),(586,118211661160562),(588,116562259992721),(593,1058470171474780360),(597,6174728224),(602,1103500118286581875),(607,3394556719773790756886),(616,98967590600871),(629,1841990940500246534),(652,1747451636638908488),(667,1837523629790265373),(670,1747451637243011144),(678,196819494387782),(682,409871548636438542),(684,3800421136337515970574),(685,10551929453568162258958),(686,355810211233259542),(688,5906038816),(689,1017933926738837618),(691,6174728272),(695,12013723786),(700,15705333875),(701,129208120270962),(702,15705358563),(703,15436898419),(704,16443400371),(719,14351814606019314769930),(735,513466989080674336),(737,12987489698381862469664),(743,58830449360938),(766,950359589014364275),(767,1040455773166624918),(775,134705409581170),(778,193132550029904561722414415878),(780,134154512908402),(787,16443416690),(797,206715166056503),(799,15052993574142812094489),(805,91268994965550),(808,432),(810,3837319114888812216342),(811,1441251945980854304),(820,3449143),(822,3514655),(824,30790016974870),(832,226504764424224),(835,69521278376644494559953011),(845,3547423),(857,2213825479221526577166),(871,3514711),(877,114363102224523),(884,134150553231474),(885,3547457),(898,9799024670),(902,116560246309013),(905,2066251526631850164238),(906,3514703),(907,8634058125027579355278),(910,396364600662482975),(918,3514715),(923,3691372576),(925,824258247879999602),(933,3481959),(935,3416427),(936,3481963),(939,100065222066206),(943,124259244089458),(949,3416435),(950,3449203),(966,124255217016946),(967,416),(970,109412029908202684592807978),(971,10201276446),(1003,945869733147590762),(1020,124259109585010),(1021,972895727415115923),(1036,100065357152310),(1041,113259496685646),(1050,127008761127078),(1067,103371201177185291808202822),(1098,1666451723256750181),(1107,1099002568590942322),(1115,986407080079573106),(1120,114363101986887),(1129,3246987262537337356310),(1131,1360112928807968785),(1133,193519952330769),(1136,463919143889264672),(1139,4026925088),(1147,12765628834200219279389),(1149,7785349176),(1155,428),(1165,17594266632214),(1168,17594266599438),(1169,12214280222),(1173,3837386686476415598630),(1178,539769061058762446553242501160),(1182,11806970149549589790752),(1190,6912868400),(1192,15704342561),(1193,11142297321521979711530),(1202,48933636538400),(1216,3514721),(1217,396360201676382240),(1218,3481935),(1222,409845160357371918),(1226,1040449725382910154),(1228,3481903),(1232,3209985700644386029599),(1233,3449175),(1240,117659959255191),(1242,3547439),(1247,117659958714422),(1253,100059584921630),(1254,26391433527334),(1260,124807925784691),(1271,8486322008206566809616),(1272,856725237389638826925274415130),(1279,1053905541636317214),(1281,175933739204640),(1286,14630469665),(1291,14295900304),(1294,8634062630277010899082),(1295,8486484158686758821927),(1305,1693416687716180024),(1306,129207784136843),(1320,1666447868322136114),(1330,8670960626972531286130),(1338,100617193595030),(1339,1035946125889749142),(1342,3449191),(1343,1040449725315760270),(1344,114363102093451),(1348,120410617782426),(1349,12148154512),(1351,4026916896),(1357,119311374598343),(1364,6174736416),(1372,6980042808),(1377,70730241089747271422132338),(1383,1040449725517127830),(1385,7637771781922016583734),(1387,1058460275534053515),(1395,175925887434799),(1397,6174670880),(1398,10551893420373096783894),(1401,193519952322577),(1406,96768432914478),(1407,13825089566),(1414,1044962121573064870),(1416,1040449725315375251),(1418,129208119345182),(1420,1058466873409683661),(1426,119860592590929),(1428,1612351895698726950),(1430,96768164479022),(1431,183623744012302),(1453,1040432681274703918),(1456,127008761258150),(1460,226504563097632),(1470,411078048925822023393198867443441444667426),(1471,7637758284318683316270),(1487,129207784546474),(1491,1179681),(1503,287),(1522,1040455773099507878),(1537,8634112154473641828406),(1548,202317388111919),(1552,6979977264),(1553,968374537144442910),(1557,113261912137782),(1558,927841582420713487),(1559,123616354679158742280585245),(1575,981870491076845706),(1576,100065961246871),(1578,113260100714639),(1581,124806650757288),(1585,206715971493944),(1589,3691380768),(1595,12683968544),(1610,8486430115490425069607),(1618,1612345298024603689),(1623,968367938397724810),(1626,126454038577185),(1628,118761685672083),(1631,238047958810662),(1639,12765664862997775466522),(1642,93469629595694),(1655,936862535235256395),(1659,100066027577372),(1667,13825605713),(1670,5839126560),(1671,12215058489),(1676,100065222270992),(1687,391843406298734618),(1688,3758481440),(1691,8117346603139205382289),(1702,10470162465),(1706,113261912113209),(1721,1245217),(1737,1040455771018895529),(1747,166029410254886),(1748,916146359718112981084990226462),(1762,97318390079534),(1770,1657368647431479341),(1771,1058466322848080019),(1779,5369094176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2561523 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe62b180ad1585 0xa7408a80f70441 0x43c01a803901e7 0xd600e857d001a) (w 0xe6001807b0ac5 0x1a6c1108171004d 0x15f401c829d0ca2 0x9e01a800d003a)) (q (w 0x444468d5518c5 0x187423687350ef2 0x3cc2be805d114e 0x46013800d003a) (w 0x44077821f0335 0x5f2006c01d001a 0x8fc1ce8a1d01d2 0x2e9c18084470136))) (q (q (w 0x55c045810f01de 0x360068011003a 0x3a414d83130ce1 0x2e9c04d823f01fe) (w 0x55c045800d01de 0x3ba006c0370022 0x14b42554011848e 0x7614e80bf0282)) (q (w 0x8c2013c0e9020d 0xd62bf82250c8e 0x14424c8423012d 0x32bc01080c703ca) (w 0x195c1868d0f0216 0x7741a7822906ea 0x1bac0b080ed0516 0x170a010c0790ca2)))) (q (q (q (w 0x1084216816d02ca 0x2aa4296864f048a 0x12d4271846d0e6a 0x13c2b780b11972) (w 0xd40b080210236 0x1e8a010c267001a 0x42c2ad89bf11b6 0xa74065822100b2)) (q (w 0x11b439a81610042 0x3401a86510d36 0x2e9c08580ca8043 0xd40b080210012) (w 0xc468c4021801a 0x13c12781671972 0x11b439a82670196 0x248c1a780ed02aa))) (q (q (w 0x1944375837911ce 0x3401a802104fe 0xa0c06b403182c2 0xc40ba80ef01f6) (w 0x58401081550812 0xa2010c00d006a 0xd401080e101f6 0xdd40268cf68043)) (q (w 0x1944375834f01f6 0xa6236875d0e6a 0xa7408a80270441 0x99c0cf80bf14ee) (w 0x8401480ed0536 0x355422b8680804f 0x1bac013827f06f2 0x9e010865108da))))) (q (q (q (q (w 0x111c18087951419 0x1d44106802712a2 0x15fc010819508f6 0xa2013c00d02c2) (w 0x9c07080fb01de 0xd3c07040218042 0x1f8409f8124804f 0x272c40b885b10b2)) (q (w 0x1bac1a780fb05aa 0xc613880298ca2 0xc201ac26301dd 0x860108035001a) (w 0x1fea018c1451111 0x138c1078267189e 0xc4c635856104fe 0xe5c053403984ba))) (q (q (w 0x5bc48d854d0026 0x1ff442f88591806 0x1d2c328869b102e 0xe414e404d88f6) (w 0x47c0a4804d058a 0x84006807708da 0x13613982668073 0xa7427480e90279)) (q (w 0x1dc2be891b009a 0x884026829c80a3 0x842be811f00a2 0x1c5a01cc03900ee) (w 0x1c740b9839700b2 0x19c274807701d2 0x1a6c01c808b02ae 0x8408f800d0ca2)))) (q (q (q (w 0x52c0d8822c8073 0xe4006825d0052 0x14603d80d0809b 0x134006825d0052) (w 0xe601082090072 0x217c42c879510a9 0x2bac30e82e0809b 0x1de42f785f10c6e)) (q (w 0x31ac18985df08da 0x74c043804d00bb 0x8410680770246 0xe4006847b0ea2) (w 0x21e51a8194809b 0x246c14e80d30d0d 0x1cb4328869b022e 0x31ac3fe4097920e))) (q (q (w 0x61c13f8097014f 0x13408f80290296 0x8401c857f010e 0x57c42f404d801a) (w 0x17041218d550626 0x1d7439a86510dd6 0x146204bc03908da 0x13c42cf861507be)) (q (w 0x6842e68561005e 0x1d4402e831301be 0x11b40a4810108f6 0xa340bc402f8026) (w 0x4c63580df005e 0x13c420783d4805f 0xb0c42c806d025a 0x246c0b7802f10be)))))) (q (q (q (q (q (w 0x241c39686510d36 0x404236875d0062 0x1742d885f4805f 0xbc3fe880d15fe) (w 0x11b43ae81d30052 0x47c04b804d0072 0x8fa006c00d0042 0x2e9c274839d0e3a)) (q (w 0x55c0458301088e 0x20a006c039001a 0x32010c92101d2 0x13a400f400d806e) (w 0xa608581fa803f 0x2e005811d03bd 0x1dc13384931439 0x860108756805f))) (q (q (w 0x82018c2d510b1 0xec2010c0590216 0x239a01cc20303fa 0xec422a827f1a9a) (w 0x37140d5404d8122 0x4c48d405d82ce 0x4e483866d02de 0x56c036ca031659)) (q (w 0x25c0ee83d8812f 0x1e432886eb0042 0x15e400681ff053a 0x44076834f045e) (w 0xa7427488568023 0x16b204bc9070d9e 0x25c1cb871702a2 0x44117857903fe)))) (q (q (q (w 0x1bac0364011801a 0x125414e86510042 0x924321815b0c32 0xd413b80ed069e) (w 0x460088267001a 0x156c47380590c95 0x454483866d0442 0x26340184035853a)) (q (w 0xbc1b9826f00b2 0xa2c1ec815b006a 0x43c03c800d03ba 0x272c32886eb0af2) (w 0x3b41178011069e 0xc614580ee805f 0x1254133402f805e 0x190c30c834f006a))) (q (q (w 0x7741ec815b01da 0x3403c802f0022 0x25a008c0ff0062 0x16b45b0839705be) (w 0x2fc03b857903fe 0x99c02783d902b6 0xbe00680790022 0x138c55c8b2f1aa9)) (q (w 0x32e42d78059072e 0x2f9411b826f0b5a 0x99c02783d902b6 0x1c542bc8079001a) (w 0x440178077120e 0xc6089818e805f 0xd66838d0d0539 0x44087802f00f5))))) (q (q (q (q (w 0x44c06e86b2805f 0x13e14e8221032e 0x9fc0b38081159e 0x2c0c981c70072) (w 0x27402c800d01f6 0x9ec2fe8225069e 0xbc13480b70162 0xd3c010406d8022)) (q (w 0x7fc14e80e10122 0x1b42bc802f001a 0x81c13d82ae8043 0x202036c02f0022) (w 0x64c1638cd502ce 0x8403681b502b6 0x860178011001a 0x59c05880b70061))) (q (q (w 0x64c0e38039058e 0x840ba806d036a 0x860178011001a 0xa6c3288cbf0105) (w 0x7b40e0834f0022 0x95c0a183b10346 0xc6010802f01c2 0x3841a782630099)) (q (w 0x50c307801b02b6 0x15c01882af049a 0xbc00680210022 0x63c54d80fc8063) (w 0xe45bf81670322 0xabc0ad8193038e 0x5d400480ef0242 0x50c02b80e10062)))) (q (q (q (w 0x34008802f0042 0x21644df80aa8023 0x8614e8d2f10b6 0x15e40ff84310b2a) (w 0x7fc14e811f0442 0x1dc2bc82670126 0x882017c00d0022 0x8614e85950042)) (q (w 0xc6008809304cd 0xdcc26d84e30705 0x2d4066804d817a 0xc4017801104ce) (w 0xa7408b89f080db 0x19b4396803100da 0x4408f802f120e 0x334077402f80ee))) (q (q (w 0xbe008802f04ce 0x205c4df8af30c29 0x3a413683e702de 0x246c2e7866d1302) (w 0x1f5c11089070026 0x2f42b8829d0862 0x27c0498b110f1a 0x2b4106811f04ce)) (q (w 0x4e006802f0022 0x99c0b480b50099 0xbc00980110246 0x34bc11040318062) (w 0x47c018829d022a 0x3ba009c0130022 0x4c008812302d2 0x6a40604013805e))))))) (q (q (q (q (q (q (w 0xbe1fd809300fe 0x2cc0d880fb0459 0x2bc0274031819a 0x71c01c81ad04fe) (w 0x16401d810b0326 0xd3c02d802b0452 0x26c41038031005e 0xe6009800d0022)) (q (w 0x73c5bf89d90899 0x88c068814b028e 0x8145868038809b 0x16c114815b0326) (w 0xbc018804d040e 0xbe0098011001a 0x1fc04981310019 0x902026c0110073))) (q (q (w 0x13e0c9816718aa 0x34c3b58a5109c1 0x452036c91b0f1e 0x29c036829d012a) (w 0x6644ec89070cda 0x3440a3827f0536 0x15c408f82490466 0x13c018804d010e)) (q (w 0x340088013005e 0x20640238704805f 0x112018c57903fe 0xc4483866d03ee) (w 0x47c006809300fe 0xc601780130022 0x15e40ff84310041 0x4408f802f0062)))) (q (q (q (w 0x2c944b24021801a 0x1cb46aa88f70706 0x2cc1b98099120e 0x24f4068814b034e) (w 0x934268827f00b6 0x5bc02c8cd515fa 0x241c3368579023e 0x81c00686510dd6)) (q (w 0x1144918098808b 0x1bac01880130022 0x8601780210ca2 0x3406680b30261) (w 0x61c02d81d8805f 0x11601780ee8063 0x342010c0210022 0x42c015805700b6))) (q (q (w 0x6e400540298052 0x340c981c50062 0x13a406e88d28017 0x26c40ea870d067e) (w 0xc9c2278a17053a 0x7e45408a7f0056 0x1d5c08f80430076 0x190c30c402b832e)) (q (w 0x1ec0988051017a 0xbc0058a8b0056 0x3401080130052 0x4c00540298022) (w 0x31dc068400b8022 0x59c6e283d100ae 0x4c005827f005e 0xae01080110072))))) (q (q (q (q (w 0x31441d684fd09ad 0x160431383fd0172 0x11ac093842f0c9e 0x34412d8259006a) (w 0x56c268816b039e 0x31540058a8b19aa 0xe401780290056 0x4c0108011001a)) (q (w 0x2d6a005c011008a 0x53410088351b26 0xfc323813a8023 0x95c62d8a750ade) (w 0xec402e8a8b01c2 0x15e40cc807704c2 0x34005814d0022 0x1740888b7f18aa))) (q (q (w 0x1dc0cc83b104c2 0x2c008814d0af2 0x190c3744013801a 0x5340998239034a) (w 0x97c0d24021821e 0x40c130810f0042 0x3400580110026 0x3ec0778a8f0017)) (q (w 0xc4c00b400d869e 0xa240448d310316 0x11ec4cc846d0eba 0x412008c00b0b82) (w 0x19c180829b01d2 0x340a9866901da 0x440ab808b0016 0x5e1a78a8e8027)))) (q (q (q (w 0x50454481890039 0xb1c2fe80b703a2 0x3ba00bc01701da 0x24178821b1a6e) (w 0x7c200bc01702ea 0x7ac50f82d108fe 0x2a3c6d380891a62 0x7623d89990066)) (q (w 0x740ba815d01dd 0x1c09a823d04a6 0xa6c16380b104f2 0x1dac00b800d01da) (w 0x83400580130f1e 0x235c5d38032800f 0x11ec4e6899913de 0x834003800b0512))) (q (q (w 0x2c0138a8e800f 0x248c0524007800e 0x26643348185101a 0x11b423d81530dc6) (w 0x2032006c1570016 0x1d2c0068185036e 0x2c003815708f6 0x4e07d80c4800f)) (q (w 0x2a00bc20d04f5 0x33bc2e7401d8e6e 0x25341328397089e 0x11ec3a58b290a9a) (w 0x8c1448c2d00b2 0x217c3fe8c0310c2 0x4439b881710b6 0x72c4e640218016)))))) (q (q (q (q (q (w 0x17040064017802e 0x84c134400d8042 0x32d41b981e30176 0x34406818102ee) (w 0x2c003802102ea 0x8400b8156801b 0xa24006800b000e 0x205c01140078016)) (q (w 0x1ff4006c00b10b6 0x7346178536802f 0x379c174845f003e 0xa2442d8817063e) (w 0x2c6988a8f05a2 0xbaa00fc46d0e6a 0x1bc2ed402795fe 0x157400540298802))) (q (q (w 0x2c616800c8057 0x5a006c01d0ffa 0x16400f4017803a 0x34024829d002e) (w 0x8400e80cf0ffa 0x4dc3228028802f 0x1840f98214803f 0x7c0058a8f069e)) (q (w 0x85c10c401f802e 0x2a3c23f834f0fce 0x1844448821110e 0x7e00f80170016) (w 0x1c432880d50ab9 0x76c03484d08043 0xc1418580ff033a 0x8614480208053)))) (q (q (q (w 0x7e005801f00e5 0x4bc275863f062d 0x30c39f402f8146 0x7c423f88868063) (w 0x22240d9823d0002 0x3d45f240019042 0x8ac0d581d703b6 0x1f2409488230002)) (q (w 0xc8418d830d069e 0x846988a8f063e 0x2c00b80370af2 0x60058073003e) (w 0x2b3c2b8829b14a1 0x2a00fc5ff0052 0x2240114015802a 0x5444a8651136a))) (q (q (w 0x34c0b7811f003e 0x54c490866d0eda 0x400b800b120e 0xd6429a8934802b) (w 0xc7c0808b6905d2 0x241c4c0846d039a 0x70c182401f85a2 0x176a010c1310502)) (q (w 0xffc0378ad7000a 0x2a3c186834f0042 0x11b43ae800b1a62 0x400b801500b2) (w 0xc1408162800b 0x225401140158016 0x19b40b7811f002a 0x2240a9876d120e))))) (q (q (q (q (w 0xa60058651136a 0xc00a80930261 0x2df42278dd4806b 0xb44144820d0db6) (w 0x38408f810c8073 0xd3c00f80210072 0x34c45478289061a 0x1d7421882ed053a)) (q (w 0x19444da808908da 0x1db444a806500b2 0xa4005803502a6 0x142ca857903fe) (w 0x89a002c0170002 0x70c073401f87fe 0xd3c068820d034a 0x86140800b151e))) (q (q (w 0x15fc00f8651136a 0xd600180208053 0xa0418181c302f5 0x1401b40398016) (w 0x9441824005802e 0x6940498dd702fe 0xc14080db00d2 0x444611403b87f6)) (q (w 0x1242718561007a 0x2c00280170002 0x11e4007801e807b 0xd3c40380210256) (w 0x2a3c01d89b50eda 0xf4402865102a6 0x5c00080050016 0x3e00b80010052)))) (q (q (q (w 0x26d401a827d100d 0x10c401e88050ca2 0x42ca80051012 0x24c3824021802e) (w 0x12a00ac003002a 0x9ac2d9821100c6 0xa242ce85a11b4e 0x70411d83088053)) (q (w 0x20243fb84c30052 0xe2014cca5061a 0x546d4829b0256 0xb441a78029100a) (w 0x10c46988a8f061a 0x29f432889b513fe 0x8440681530eda 0x2c002800f101e))) (q (q (w 0x4a000c0170002 0x5d40778d730136 0x2002c0010012 0x15140de4009830a) (w 0x6ec0f780250166 0x35cc0778ba7050e 0x10cc0518cce801f 0x14f40ac8053046a)) (q (w 0x1b3c39689b50b5e 0x308404685670e2a 0x201c48386510192 0x404584e9000a) (w 0x2c14488090fee 0x4e0048aff1006 0x1bec2fc845d0711 0x28340f883ef0496)))))))) (q (q (q (q (q (w 0x16ec2dc82d9000a 0x18ec57386391466 0x20243fb81571246 0x241c3678289031a) (w 0x1de43ae86510dd6 0x13a4218800b08da 0x3c00480010116 0x1600085950026)) (q (w 0x140008209000d 0xb8a000c005006e 0x4005857b075a 0x9d413b8130800b) (w 0x260a003c0010af6 0x47c0f040098f2e 0x2c576816f01a6 0x2c03880010232))) (q (q (w 0x2efc007c0010232 0x2c015820a8027 0x3200ac001162a 0x308c004400d9ae6) (w 0x3c00081190206 0x35cc00589070cda 0x2bfc1e14009801a 0x1eec4c08009100a)) (q (w 0x35cc483866d001e 0xeac1714009801a 0x2c2bd87f90946 0x3600084310232) (w 0x15ec006801f00f5 0xc74005400d8002 0x400484310232 0x12fc41140099ae6)))) (q (q (q (w 0x3e069852d0e0a 0x268438980711929 0x22dc0078a64802f 0x424881bf0016) (w 0xa241898016801f 0x5e14e800b01d2 0x248c40684e911c1 0x9d40f38130803f)) (q (w 0x2c62010c0010af6 0x2a400781830a7e 0x3e00480010922 0x30b41448c2b0ab1) (w 0x7a012c85510be 0x3c14e8025002e 0x6a007c00b0042 0xfec001813900aa))) (q (q (w 0x3e2e08001001e 0x3c003c007006d 0x2e40378b9e801f 0x9cc3af80050262) (w 0x52002c0010af6 0x340008b1501d2 0x7d200ac005053a 0x30b44df8c2b0aaa)) (q (w 0x205c42d885510b2 0x2c54007800b002a 0x44002800d0002 0x1e0c28005800e) (w 0x9ac4a9802d01f1 0x3ac071839d136a 0x18ec32a892b0f06 0xa2427481cb0b62))))) (q (q (q (q (w 0x1fdc58a880d1246 0x214000800b000e 0x140458157174e 0x2407881a4800f) (w 0xc1439d81c8801b 0x1bc034800d0266 0x240008103050a 0x1600280ef000e)) (q (w 0x216c61680310081 0x7a440c40078512 0x1c0018aa90a5a 0x4154829d137e) (w 0x2b3a001c01d0016 0xfc56980e5092a 0x24000899500be 0x19446080a0800f))) (q (q (w 0x8c4d1805900d6 0x1c14e89bf02a6 0x118c22f845d0f46 0x21646f3844f1856) (w 0x7440b885b0006 0x26fc2df40078016 0xf8406c802e801b 0x30b442a816f1242)) (q (w 0x11ec4c2885b102e 0x13c42f1808e801f 0xc6c080813d1832 0x1d4698840d063e) (w 0x4261875f001e 0x216c40b857d0012 0x1d7442f885910c2 0x19b4006800b08da)))) (q (q (q (w 0x7442d885f120e 0xc00380050002 0x4c001c00b0066 0x403e8118800f) (w 0x2401388048013 0x464218846d0e6a 0xc003880f0002 0x1e0c28003800a)) (q (w 0x2b9c2dd82d90031 0x1fdc077814f12a2 0x1b8c3c7874f1012 0x23ec23d899908da) (w 0x2c4918ab90b5e 0x22c00384e9000a 0xc00380670006 0x1407d821c800b))) (w 0x800301de 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h60 h61 h67 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561523 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3967 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1007 82),Z1898,Z2922⟩,⟨⟨(R (R Z348 u67 67) u79 79),Z4093,(R (R Z348 u67 67) u79 79),(R (R Z348 u67 67) u79 79)⟩,(R u32 Z1184 32),Z2086,Z3390⟩,⟨Z571,(R Z1388 u95 95),(R (R Z2272 u112 112) u124 124),Z3651⟩,⟨(R u32 Z785 32),(R u34 (R u1 Z1669 1) 34),(R Z2539 u97 97),Z3863⟩⟩,⟨⟨⟨Z184,Z3993,Z184,Z184⟩,Z1048,(R u98 Z1937 98),(R u60 Z2969 60)⟩,⟨⟨(R u1 Z411 1),Z4126,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1241,Z2117,Z3491⟩,⟨Z619,(R u60 (R u32 Z1413 32) 60),(R (R Z2323 u111 111) u125 125),Z3718⟩,⟨(R u18 (R u1 Z840 1) 18),Z1766,(R (R Z2620 u55 55) u59 59),Z3900⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4022,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1081 18),Z1997,(R u128 (R u126 Z3215 126) 128)⟩,⟨Z455,Z1277,Z2166,Z3553⟩,⟨Z663,Z1481,Z2364,Z3765⟩,⟨Z917,(R u34 Z1813 34),Z2700,Z3922⟩⟩,⟨⟨⟨Z309,Z4045,Z309,Z309⟩,Z1132,(R u48 Z2029 48),Z3326⟩,⟨Z525,(R u82 Z1322 82),(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨Z720,Z1534,(R u48 Z2448 48),Z3829⟩,⟨(R Z966 u67 67),Z1866,(R u56 Z2756 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3973 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),(R Z1903 u97 97),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z378,Z4106,Z378,Z378⟩,(R u56 (R u32 Z1191 32) 56),Z2093,Z3424⟩,⟨Z593,(R (R Z1392 u95 95) u123 123),Z2281,Z3668⟩,⟨(R u48 Z790 48),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),Z3875⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3997,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1058,(R u98 Z1944 98),(R u126 Z2998 126)⟩,⟨⟨(R u1 Z423 1),Z4141,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1251,(R u34 Z2128 34),Z3498⟩,⟨Z630,(R (R Z1446 u96 96) u124 124),(R Z2327 u125 125),Z3733⟩,⟨(R u82 (R u65 Z866 65) 82),Z1777,(R (R Z2642 u119 119) u123 123),Z3906⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4027,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1089 18),(R (R Z2008 u111 111) u119 119),(R u128 (R u126 Z3219 126) 128)⟩,⟨Z492,Z1286,(R Z2193 u59 59),Z3572⟩,⟨(R Z667 u79 79),(R (R Z1496 u95 95) u125 125),(R Z2377 u112 112),Z3787⟩,⟨Z934,(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3928⟩⟩,⟨⟨⟨Z316,Z4054,Z316,Z316⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2058 u112 112) u120 120),Z3333⟩,⟨Z531,(R u82 Z1329 82),(R u60 (R u48 Z2229 48) 60),Z3618⟩,⟨Z725,(R u126 Z1546 126),(R (R u48 Z2458 48) u64 64),Z3833⟩,⟨(R u18 Z971 18),Z1874,(R u126 Z2788 126),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3978 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1027,(R u34 Z1910 34),Z2948⟩,⟨⟨Z399,Z4111,Z399,Z399⟩,(R u56 (R u32 Z1202 32) 56),Z2102,Z3460⟩,⟨Z606,(R u32 Z1399 32),(R Z2297 u61 61),Z3683⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1739 98),(R u98 (R u82 Z2586 82) 98),Z3883⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4006,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1065,Z1958,(R u60 Z3087 60)⟩,⟨⟨(R u65 Z440 65),Z4147,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1262,(R u98 Z2145 98),Z3519⟩,⟨Z634,Z1455,(R u48 Z2331 48),Z3747⟩,⟨(R u82 Z903 82),(R (R Z1794 u67 67) u97 97),(R u60 (R u56 Z2652 56) 60),Z3911⟩⟩,⟨⟨⟨Z287,Z4034,Z287,Z287⟩,(R u82 Z1107 82),(R u48 Z2013 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),Z2200,Z3578⟩,⟨Z680,(R u32 Z1501 32),(R u63 (R u48 Z2392 48) 63),Z3806⟩,⟨Z938,(R u98 Z1838 98),Z2732,Z3933⟩⟩,⟨⟨⟨Z320,Z4059,Z320,Z320⟩,Z1167,Z2064,Z3341⟩,⟨Z541,Z1349,(R u60 (R u48 Z2235 48) 60),Z3633⟩,⟨(R Z749 u31 31),(R u32 Z1623 32),Z2488,Z3847⟩,⟨(R u18 Z982 18),Z1881,(R u56 Z2875 56),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,(R u34 Z1918 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z403,Z4118,Z403,Z403⟩,(R (R Z1234 u96 96) u120 120),(R Z2112 u97 97),Z3465⟩,⟨Z615,(R u32 Z1406 32),Z2307,Z3697⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1752,Z2598,Z3895⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4012,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1072,(R Z1983 u55 55),(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1268,(R u98 Z2154 98),Z3538⟩,⟨Z651,(R (R Z1471 u31 31) u61 61),(R Z2354 u62 62),Z3761⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),(R u60 (R u56 Z2664 56) 60),Z3918⟩⟩,⟨⟨⟨Z300,Z4040,Z300,Z300⟩,(R u82 Z1114 82),(R u48 Z2020 48),Z3321⟩,⟨Z518,(R u18 Z1306 18),(R Z2218 u111 111),Z3595⟩,⟨Z703,(R u32 Z1514 32),(R u63 Z2399 63),Z3817⟩,⟨Z950,Z1850,(R (R Z2748 u119 119) u125 125),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z330,Z4081,Z330,Z330⟩,(R (R Z1179 u95 95) u119 119),Z2076,Z3380⟩,⟨(R (R Z559 u67 67) u79 79),(R (R Z1367 u31 31) u59 59),(R u60 (R u48 Z2242 48) 60),Z3642⟩,⟨(R u48 Z781 48),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2513,Z3858⟩,⟨(R u82 Z997 82),Z1888,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3962 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3969 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1008 82),(R Z1899 u97 97),Z2932⟩,⟨⟨(R (R Z352 u67 67) u79 79),Z4097,(R (R Z352 u67 67) u79 79),(R (R Z352 u67 67) u79 79)⟩,(R u32 Z1187 32),Z2088,Z3397⟩,⟨Z574,(R (R Z1389 u95 95) u123 123),(R (R Z2274 u112 112) u124 124),Z3661⟩,⟨(R u48 Z786 48),(R u34 Z1714 34),Z2541,Z3864⟩⟩,⟨⟨⟨Z185,Z3994,Z185,Z185⟩,Z1051,(R u98 Z1938 98),(R u60 Z2981 60)⟩,⟨⟨(R u1 Z417 1),Z4127,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1242,(R u34 Z2119 34),Z3493⟩,⟨Z621,Z1423,(R Z2324 u111 111),Z3719⟩,⟨(R u82 (R u65 Z859 65) 82),Z1768,Z2623,Z3901⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4023,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),(R u128 (R u126 Z3216 126) 128)⟩,⟨Z469,Z1280,Z2170,Z3559⟩,⟨Z664,Z1490,(R u126 Z2365 126),Z3773⟩,⟨Z922,(R u34 Z1814 34),Z2706,Z3923⟩⟩,⟨⟨⟨Z310,Z4047,Z310,Z310⟩,Z1135,(R u56 (R u48 Z2031 48) 56),Z3327⟩,⟨Z528,(R u82 Z1323 82),Z2223,Z3614⟩,⟨Z721,(R u126 Z1535 126),(R u48 Z2450 48),Z3830⟩,⟨(R Z967 u67 67),Z1867,(R u56 Z2757 56),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3974 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1012 82),(R Z1904 u97 97),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z386,Z4107,Z386,Z386⟩,(R u56 Z1192 56),Z2094,Z3427⟩,⟨Z595,(R (R Z1393 u95 95) u123 123),Z2283,Z3670⟩,⟨(R u48 Z792 48),(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3880⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3998,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1059,(R u98 Z1948 98),(R Z3015 u124 124)⟩,⟨⟨(R u1 Z424 1),Z4142,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1254,(R u34 Z2131 34),Z3500⟩,⟨Z631,Z1447,(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨(R u18 (R Z900 u2 2) 18),Z1778,(R (R Z2645 u119 119) u123 123),Z3907⟩⟩,⟨⟨⟨Z275,Z4028,Z275,Z275⟩,(R u18 Z1094 18),(R (R Z2009 u111 111) u119 119),(R u126 Z3220 126)⟩,⟨Z497,(R u18 Z1290 18),(R Z2195 u59 59),Z3574⟩,⟨(R Z668 u79 79),(R (R Z1497 u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3789⟩,⟨Z935,(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3929⟩⟩,⟨⟨⟨Z317,Z4055,Z317,Z317⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2061 u112 112) u120 120),Z3335⟩,⟨Z532,(R u82 Z1332 82),(R u48 Z2230 48),Z3619⟩,⟨Z735,(R u32 Z1617 32),(R (R u48 Z2459 48) u64 64),Z3835⟩,⟨(R u18 Z972 18),Z1875,(R Z2802 u120 120),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3981,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1032,(R u34 Z1911 34),Z2958⟩,⟨⟨Z400,Z4114,Z400,Z400⟩,Z1211,Z2103,Z3462⟩,⟨Z612,(R u60 (R u32 Z1401 32) 60),(R Z2299 u61 61),Z3684⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98),Z3884⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4007,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,Z1971,(R u60 Z3091 60)⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1264,(R u98 Z2148 98),Z3521⟩,⟨Z637,Z1464,(R u48 Z2333 48),Z3756⟩,⟨(R u82 Z906 82),(R (R Z1795 u67 67) u97 97),(R u56 Z2653 56),Z3912⟩⟩,⟨⟨⟨Z288,Z4036,Z288,Z288⟩,(R u82 Z1108 82),(R u48 Z2016 48),Z3317⟩,⟨Z512,(R u18 Z1302 18),Z2205,Z3579⟩,⟨Z681,(R u32 Z1502 32),(R u63 Z2394 63),Z3810⟩,⟨Z940,(R u98 Z1839 98),Z2736,Z3934⟩⟩,⟨⟨⟨Z322,Z4060,Z322,Z322⟩,(R Z1176 u95 95),Z2065,Z3352⟩,⟨Z542,(R (R Z1363 u31 31) u59 59),(R u48 Z2236 48),Z3635⟩,⟨(R Z750 u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2499,Z3848⟩,⟨(R u18 Z983 18),Z1882,(R u56 Z2878 56),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3985,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1043,(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z404,Z4119,Z404,Z404⟩,Z1235,(R Z2114 u97 97),Z3467⟩,⟨Z616,(R u60 (R u32 Z1407 32) 60),Z2309,Z3704⟩,⟨(R u18 (R u1 Z833 1) 18),Z1754,(R (R Z2615 u55 55) u59 59),Z3896⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4017,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1074,(R Z1984 u55 55),(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨(R u65 Z449 65),Z1271,(R u98 Z2157 98),Z3540⟩,⟨Z652,(R (R Z1473 u31 31) u61 61),(R u126 Z2361 126),Z3762⟩,⟨(R u82 Z912 82),(R u34 Z1801 34),(R u60 (R u56 Z2665 56) 60),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z302,Z4042,Z302,Z302⟩,(R u82 Z1115 82),(R u56 Z2021 56),Z3323⟩,⟨Z519,Z1311,(R (R Z2219 u111 111) u123 123),Z3596⟩,⟨Z715,(R Z1525 u62 62),(R u63 Z2401 63),Z3823⟩,⟨Z952,Z1852,(R (R Z2750 u119 119) u125 125),Z3941⟩⟩,⟨⟨⟨Z336,Z4083,Z336,Z336⟩,(R (R Z1180 u95 95) u119 119),Z2077,Z3382⟩,⟨(R (R Z560 u67 67) u79 79),Z1369,Z2253,Z3644⟩,⟨Z782,(R u34 (R u1 Z1663 1) 34),Z2525,Z3860⟩,⟨(R u82 Z998 82),Z1892,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3963 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3970 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R Z1900 u97 97),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z353,Z4103,Z353,Z353⟩,(R u56 Z1189 56),Z2089,Z3399⟩,⟨Z588,(R (R Z1390 u95 95) u123 123),(R (R Z2275 u112 112) u124 124),Z3663⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1715 34),(R u34 (R u18 Z2551 18) 34),Z3866⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3995,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1053,(R u98 Z1942 98),(R Z2990 u62 62)⟩,⟨⟨(R u1 Z420 1),Z4128,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1247,(R u34 Z2122 34),Z3495⟩,⟨Z622,Z1428,(R (R Z2325 u111 111) u125 125),Z3721⟩,⟨(R u82 (R u65 Z862 65) 82),Z1769,Z2636,Z3902⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4024,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),(R Z2006 u111 111),(R u128 (R u126 Z3217 126) 128)⟩,⟨Z486,Z1282,Z2174,Z3560⟩,⟨(R Z665 u79 79),(R Z1494 u95 95),(R u126 Z2374 126),Z3774⟩,⟨Z924,(R u98 Z1826 98),Z2710,Z3924⟩⟩,⟨⟨⟨Z314,Z4051,Z314,Z314⟩,Z1141,Z2041,Z3328⟩,⟨Z529,(R u82 Z1325 82),(R u48 Z2224 48),Z3616⟩,⟨Z722,(R u126 Z1536 126),(R u48 Z2453 48),Z3831⟩,⟨(R Z969 u67 67),Z1868,(R Z2778 u62 62),Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R Z3975 u79 79),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,Z1023,Z1905,Z2946⟩,⟨⟨Z388,Z4108,Z388,Z388⟩,(R u56 (R u32 Z1197 32) 56),Z2096,Z3437⟩,⟨Z600,Z1394,Z2285,Z3680⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1736 98),(R u98 (R u82 Z2577 82) 98),Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4002,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1063,(R u98 Z1950 98),(R u60 Z3085 60)⟩,⟨⟨(R u1 Z426 1),Z4143,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1259,(R u34 Z2132 34),Z3505⟩,⟨Z632,Z1452,Z2329,Z3739⟩,⟨(R u82 Z901 82),Z1780,(R (R Z2646 u119 119) u123 123),Z3908⟩⟩,⟨⟨⟨Z277,Z4029,Z277,Z277⟩,(R u18 Z1095 18),(R (R Z2010 u111 111) u119 119),(R u126 Z3222 126)⟩,⟨Z498,(R u18 Z1293 18),(R Z2196 u59 59),Z3575⟩,⟨(R Z670 u79 79),(R (R Z1499 u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3792⟩,⟨Z936,(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3930⟩⟩,⟨⟨⟨Z318,Z4057,Z318,Z318⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2062 u112 112) u120 120),Z3337⟩,⟨Z533,Z1341,(R u60 Z2231 60),Z3620⟩,⟨(R Z747 u31 31),(R u32 Z1618 32),(R (R u48 Z2460 48) u64 64),Z3837⟩,⟨(R u18 Z973 18),Z1877,(R u56 Z2871 56),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3982,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1037,(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z401,Z4116,Z401,Z401⟩,Z1214,Z2106,Z3463⟩,⟨Z613,(R u60 Z1403 60),(R Z2300 u61 61),Z3686⟩,⟨Z814,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2594,Z3885⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4008,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,(R Z1979 u55 55),(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1265,(R u98 Z2151 98),Z3524⟩,⟨Z638,(R (R Z1469 u31 31) u61 61),(R u48 Z2342 48),Z3758⟩,⟨(R u82 Z907 82),(R (R Z1796 u67 67) u97 97),(R u60 Z2655 60),Z3913⟩⟩,⟨⟨⟨Z289,Z4038,Z289,Z289⟩,(R u82 Z1109 82),(R u56 Z2017 56),Z3318⟩,⟨Z513,(R u18 Z1303 18),Z2211,Z3589⟩,⟨Z694,(R u32 Z1503 32),(R u63 Z2396 63),Z3813⟩,⟨Z941,(R u98 Z1840 98),Z2745,Z3935⟩⟩,⟨⟨⟨Z323,Z4062,Z323,Z323⟩,(R (R Z1177 u95 95) u119 119),Z2067,Z3353⟩,⟨Z548,(R (R Z1364 u31 31) u59 59),(R u60 (R u48 Z2240 48) 60),Z3639⟩,⟨Z777,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2511,Z3849⟩,⟨(R u18 Z985 18),Z1886,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3986,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1044,(R u98 Z1932 98),Z2965⟩,⟨⟨Z405,Z4121,Z405,Z405⟩,Z1236,(R Z2115 u97 97),Z3488⟩,⟨Z617,(R u32 Z1411 32),Z2311,Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,(R (R Z2616 u55 55) u59 59),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4018,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1076,Z1985,(R (R u60 Z3097 60) u64 64)⟩,⟨(R u65 Z450 65),Z1273,(R u98 Z2158 98),Z3542⟩,⟨Z653,Z1478,Z2362,Z3763⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),(R (R Z2695 u120 120) u124 124),Z3920⟩⟩,⟨⟨⟨Z305,Z4043,Z305,Z305⟩,(R u82 Z1120 82),(R u56 (R u48 Z2025 48) 56),Z3324⟩,⟨Z522,(R u82 Z1316 82),(R Z2220 u123 123),Z3602⟩,⟨Z718,Z1532,(R u63 Z2402 63),Z3826⟩,⟨Z961,Z1854,(R (R Z2752 u119 119) u125 125),Z3942⟩⟩,⟨⟨⟨Z342,Z4088,Z342,Z342⟩,(R (R Z1181 u95 95) u119 119),Z2080,Z3384⟩,⟨(R (R Z564 u67 67) u79 79),Z1375,Z2258,Z3647⟩,⟨(R u32 Z783 32),(R u34 (R u1 Z1666 1) 34),(R Z2537 u97 97),Z3861⟩,⟨(R u82 Z999 82),Z1893,Z2912,(R Z3964 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z3971 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1010 82),(R Z1901 u97 97),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z377,Z4104,Z377,Z377⟩,(R u32 Z1190 32),Z2091,Z3422⟩,⟨Z590,(R Z1391 u123 123),Z2276,Z3665⟩,⟨(R u32 Z789 32),(R u34 Z1719 34),(R u34 (R u18 Z2557 18) 34),Z3868⟩⟩,⟨⟨⟨Z194,Z3996,Z194,Z194⟩,Z1057,(R u98 Z1943 98),(R u126 Z2997 126)⟩,⟨⟨(R u1 Z421 1),Z4130,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1248,(R u34 Z2125 34),Z3496⟩,⟨Z628,(R (R Z1442 u96 96) u124 124),(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨(R u82 (R u65 Z864 65) 82),Z1770,(R (R Z2641 u119 119) u123 123),Z3904⟩⟩,⟨⟨⟨Z244,Z4026,Z244,Z244⟩,(R u18 Z1088 18),(R Z2007 u119 119),(R u128 (R u126 Z3218 126) 128)⟩,⟨Z489,Z1285,(R Z2191 u59 59),Z3564⟩,⟨(R Z666 u79 79),(R (R Z1495 u95 95) u125 125),(R u126 Z2375 126),Z3784⟩,⟨Z926,(R u98 Z1827 98),Z2719,Z3926⟩⟩,⟨⟨⟨Z315,Z4053,Z315,Z315⟩,(R (R Z1151 u31 31) u55 55),Z2044,Z3331⟩,⟨Z530,(R u82 Z1328 82),(R u48 Z2228 48),Z3617⟩,⟨Z723,(R u126 Z1545 126),(R (R u48 Z2456 48) u64 64),Z3832⟩,⟨Z970,Z1872,(R u126 Z2787 126),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3976 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1025,(R u34 Z1906 34),Z2947⟩,⟨⟨Z398,Z4109,Z398,Z398⟩,(R u56 (R u32 Z1200 32) 56),Z2100,Z3456⟩,⟨Z604,(R u32 Z1395 32),Z2294,Z3682⟩,⟨(R u48 Z795 48),(R u98 Z1737 98),(R u98 (R u82 Z2583 82) 98),Z3882⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4005,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1064,Z1955,(R u60 Z3086 60)⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1260,(R u34 Z2134 34),Z3506⟩,⟨Z633,Z1453,(R u48 Z2330 48),Z3745⟩,⟨(R u82 Z902 82),Z1789,Z2647,Z3910⟩⟩,⟨⟨⟨Z282,Z4031,Z282,Z282⟩,(R u82 Z1103 82),Z2011,(R u126 (R Z3228 u125 125) 126)⟩,⟨(R Z509 u66 66),(R u18 Z1297 18),Z2198,Z3577⟩,⟨Z671,Z1500,(R u63 (R u48 Z2390 48) 63),Z3803⟩,⟨Z937,(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3932⟩⟩,⟨⟨⟨Z319,Z4058,Z319,Z319⟩,Z1158,(R (R Z2063 u112 112) u120 120),Z3339⟩,⟨Z536,Z1344,(R u60 Z2233 60),Z3632⟩,⟨(R Z748 u31 31),(R u32 Z1620 32),(R (R u48 Z2461 48) u64 64),Z3842⟩,⟨(R u18 Z981 18),Z1880,(R u56 Z2872 56),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3983,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1038,(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z402,Z4117,Z402,Z402⟩,(R (R Z1230 u96 96) u120 120),Z2109,Z3464⟩,⟨Z614,(R u60 Z1404 60),(R Z2302 u61 61),Z3688⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1746,Z2597,Z3886⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4011,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1071,(R Z1982 u55 55),(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4155,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1267,(R u98 Z2152 98),Z3536⟩,⟨Z650,(R (R Z1470 u31 31) u61 61),(R u48 Z2344 48),Z3760⟩,⟨(R u82 Z909 82),Z1799,(R u60 Z2656 60),Z3915⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4039,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1113 82),(R u56 (R u48 Z2019 48) 56),Z3319⟩,⟨Z517,(R u18 Z1305 18),(R (R Z2217 u111 111) u123 123),Z3591⟩,⟨Z695,(R u32 Z1512 32),(R u63 Z2398 63),Z3816⟩,⟨Z948,(R u98 Z1841 98),(R (R Z2747 u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨Z329,Z4079,Z329,Z329⟩,(R Z1178 u119 119),Z2070,Z3375⟩,⟨Z554,(R (R Z1366 u31 31) u59 59),(R u48 Z2241 48),Z3641⟩,⟨(R u32 Z780 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2512,Z3854⟩,⟨(R u18 Z986 18),Z1887,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z3991,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1046,(R u98 Z1936 98),(R u60 Z2968 60)⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,Z1239,(R Z2116 u97 97),Z3489⟩,⟨Z618,(R u60 (R u32 Z1412 32) 60),Z2320,Z3716⟩,⟨(R u18 (R u1 Z838 1) 18),Z1765,(R (R Z2619 u55 55) u59 59),Z3899⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4020,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1077 18),Z1988,(R u128 (R u126 Z3214 126) 128)⟩,⟨(R u65 Z452 65),Z1274,(R u98 Z2160 98),Z3543⟩,⟨Z654,Z1479,(R u126 Z2363 126),Z3764⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),(R (R Z2699 u120 120) u124 124),Z3921⟩⟩,⟨⟨⟨Z308,Z4044,Z308,Z308⟩,Z1129,(R u56 (R u48 Z2028 48) 56),Z3325⟩,⟨Z524,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3603⟩,⟨Z719,(R u126 Z1533 126),(R u48 Z2446 48),Z3828⟩,⟨(R Z964 u67 67),Z1855,Z2753,Z3943⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u79 79),Z4091,(R (R Z347 u67 67) u79 79),(R (R Z347 u67 67) u79 79)⟩,Z1182,Z2083,Z3385⟩,⟨Z565,Z1381,(R (R Z2270 u112 112) u124 124),Z3649⟩,⟨(R u48 Z784 48),(R u34 (R u1 Z1668 1) 34),(R Z2538 u97 97),Z3862⟩,⟨(R u82 Z1000 82),Z1894,Z2921,(R Z3965 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
