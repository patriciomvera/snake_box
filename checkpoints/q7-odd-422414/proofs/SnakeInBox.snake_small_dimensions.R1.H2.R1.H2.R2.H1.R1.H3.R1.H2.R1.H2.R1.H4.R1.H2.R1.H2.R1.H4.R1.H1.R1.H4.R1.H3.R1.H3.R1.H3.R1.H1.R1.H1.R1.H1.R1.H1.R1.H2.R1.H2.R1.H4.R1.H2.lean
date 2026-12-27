import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2500257 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 102264245534736) (lf 548871) (lf 548871)) (lf 127005875364007) (lf 15906611405) (lf 1974507)) (node (node (lf 43433863553039) (lf 16107462768) (lf 43433863553039) (lf 43433863553039)) (lf 3288719401) (lf 6241820755) (lf 14020102025498287898684)) (node (node (lf 5838659603) (lf 128657222615126) (lf 5838659603) (lf 5838659603)) (lf 12282306713) (lf 123709622395033) (lf 3211569)) (node (lf 2214813711) (lf 1876181) (lf 958565) (lf 3318163))) (node (node (node (lf 2617434119) (lf 100065759117336) (lf 2617434119) (lf 2617434119)) (lf 58827026571307) (lf 53331750412365) (lf 13577380161132188991568)) (node (node (lf 1187857) (lf 136351119769646) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 48934106587207) (lf 1056889)) (node (node (lf 963870385950048390) (lf 16108003440) (lf 963870385950048390) (lf 963870385950048390)) (lf 1414162721943142426) (lf 1810525) (lf 3522875)) (node (lf 794657) (lf 127008023109831) (lf 1044962122311188646) (lf 3309929))) (node (node (node (lf 110511187435657) (lf 100066027552796) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 114912858316945) (lf 2007157)) (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (lf 102816485367955) (lf 118211594469526) (lf 3547567)) (node (lf 1946378251) (lf 68723570860061) (lf 123709890928797) (lf 3342661)) (node (lf 811043) (lf 14564335817) (lf 136905372803241) (lf 3359091))) (node (node (node (lf 11476787339) (lf 12215148598) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 8855446076609772716176) (lf 13872528070710125199448)) (node (node (lf 46732801122323) (lf 16107044931) (lf 46732801122323) (lf 46732801122323)) (lf 2007221) (lf 66526426767385) (lf 3260709)) (node (lf 102265051635850) (lf 8657543201) (lf 123709890961617) (lf 3408215)) (node (lf 1876149) (lf 129206375243915) (lf 62129722712109) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 123154966773776) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 1695823) (lf 1925351)) (node (node (lf 3154239495) (lf 16912769148) (lf 3154239495) (lf 3154239495)) (lf 62125695688721) (lf 7852499029) (lf 139104597409980)) (node (node (lf 5838921751) (lf 15033213024) (lf 5838921751) (lf 5838921751)) (lf 16711491737) (lf 9150593986187843240088) (lf 3309875)) (node (lf 157232310468622) (lf 56630151028807) (lf 2007269) (lf 3490145))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 58827026554891) (lf 62128917192783) (lf 16175177937)) (node (node (lf 114908697059469) (lf 113261912113206) (lf 114908697059469) (lf 114908697059469)) (lf 1466419) (lf 1540279456911474758) (lf 3162371)) (node (node (lf 10330573015638421454856) (lf 16913309820) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 102816351084699) (lf 6510321693) (lf 3375425)) (node (lf 6509830173) (lf 1035945575462789254) (lf 62129454243881) (lf 3506539))) (node (node (node (lf 1138699) (lf 117658213859356) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 123709085573265) (lf 8389566549)) (node (node (lf 3422773267) (lf 126456320278586) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 48934106603545) (lf 3162391)) (node (lf 3959660571) (lf 8389107741) (lf 139103053717661) (lf 3162443)) (node (lf 1859747) (lf 15638012041) (lf 9150634525732254580904) (lf 3506547))) (node (node (node (lf 13624500363) (lf 13825761358) (lf 13624500363) (lf 13624500363)) (lf 26941189349391) (lf 696403) (lf 136905641238745)) (node (node (lf 99516339658901) (lf 123159127523406) (lf 99516339658901) (lf 99516339658901)) (lf 30239992635415) (lf 136903762043093) (lf 3211559)) (node (lf 103914386186389) (lf 1441222253529661472) (lf 123709823844512) (lf 3539287)) (node (lf 56628003282983) (lf 1679437) (lf 68727060930605) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 128652524994576) (lf 1335435) (lf 1335435)) (lf 1384615) (lf 43435743043599) (lf 1892527)) (node (node (lf 81605370723237347941498886) (lf 113261375242286) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7583703081) (lf 14295916693) (lf 1139544861982818492)) (node (node (lf 118207768879251) (lf 131956428636256) (lf 118207768879251) (lf 118207768879251)) (lf 1531963) (lf 6241804363) (lf 3408183)) (node (lf 2214830105) (lf 56630151012359) (lf 56631493189671) (lf 3309923))) (node (node (node (lf 11208417415) (lf 126454038577176) (lf 11208417415) (lf 11208417415)) (lf 90068884532266470469812234) (lf 53331750395921) (lf 1085497268139327664)) (node (node (lf 114910844690577) (lf 15369420854) (lf 114910844690577) (lf 114910844690577)) (lf 3959857203) (lf 119311441748119) (lf 3260675)) (node (node (lf 10268893321) (lf 138553901154406) (lf 10268893321) (lf 10268893321)) (lf 103366643761306) (lf 8389369885) (lf 3506497)) (node (lf 123705863938201) (lf 7047028807) (lf 66528037642281) (lf 3309933))) (node (node (node (lf 2885902347) (lf 126454307012636) (lf 2885902347) (lf 2885902347)) (lf 12684992683) (lf 132505178579089) (lf 112434676557187076642734132)) (node (node (lf 14161191059) (lf 138550948364346) (lf 14161191059) (lf 14161191059)) (lf 7852236853) (lf 66526426882121) (lf 3408159)) (node (lf 221195) (lf 103916399599773) (lf 53332555800657) (lf 3440975)) (node (lf 1384611) (lf 58829174317131) (lf 1630362445917470794) (lf 3252619))) (node (node (node (lf 918820095555379338) (lf 15033720928) (lf 918820095555379338) (lf 918820095555379338)) (lf 1360113478899417102) (lf 5839151123) (lf 136905574121688)) (node (node (lf 1237015) (lf 128656685744206) (lf 1237015) (lf 1237015)) (lf 170427993604118) (lf 123709622509721) (lf 3244331)) (node (lf 121508719730829) (lf 680003) (lf 7181492323) (lf 3391835)) (node (lf 56628003266567) (lf 6241787981) (lf 139104396091627) (lf 3506559)))) (node (node (node (node (lf 1006706695) (lf 85772107743256) (lf 1006706695) (lf 1006706695)) (lf 1908905) (lf 1504245711217672206) (lf 62129722695761)) (node (node (lf 113809185431687) (lf 15369355310) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849709) (lf 16443482325) (lf 8658067553)) (node (node (lf 118209782145171) (lf 15436914790) (lf 118209782145171) (lf 118209782145171)) (lf 32439015923739) (lf 190221686292554) (lf 3522871)) (node (lf 270361) (lf 98531217821732469624815622) (lf 1612345298024710182) (lf 3506535))) (node (node (node (lf 84122371432583) (lf 138548666662936) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 101553310987325458780586000) (lf 203417436569682)) (node (node (lf 7674638256168252850316) (lf 136351656640566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691405331) (lf 972895731106496662) (lf 3416479)) (node (node (lf 14563877001) (lf 136355548954736) (lf 14563877001) (lf 14563877001)) (lf 4094124085) (lf 53332555702301) (lf 3195205)) (node (lf 123156108116120) (lf 14027399367) (lf 136905372803303) (lf 3408241))) (node (node (node (lf 10403029131) (lf 138548935098396) (lf 10403029131) (lf 10403029131)) (lf 11879686285) (lf 132506252353681) (lf 1117027413064843444)) (node (node (lf 12013756563) (lf 827459) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 66526426865689) (lf 3522847)) (node (lf 102814874558611) (lf 139100905906333) (lf 12987084341976316444752) (lf 3211601)) (node (lf 1482921) (lf 58829174300683) (lf 1062978719843958954) (lf 3539321))) (node (node (node (lf 1140973579) (lf 15436374118) (lf 1140973579) (lf 1140973579)) (lf 11745452175) (lf 14228807826) (lf 68727329235005)) (node (node (lf 3691192343) (lf 123159664394326) (lf 3691192343) (lf 3691192343)) (lf 12282290327) (lf 136904298930389) (lf 3440943)) (node (lf 8117414157133615939724) (lf 1745097) (lf 1876069) (lf 3539291)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 139104396091565) (lf 9663963152))))) (node (node (node (node (node (lf 548875) (lf 9664225296) (lf 548875) (lf 548875)) (lf 6715398561535624495238) (lf 14832738445) (lf 1974503)) (node (node (lf 3154239499) (lf 16643981347) (lf 3154239499) (lf 3154239499)) (lf 62125695688745) (lf 7852433491) (lf 139104664527069)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 16711606441) (lf 136904298930329) (lf 3244337)) (node (lf 2214780943) (lf 125358554317000) (lf 1876195) (lf 3375457))) (node (node (node (lf 4764917767) (lf 102264782405656) (lf 4764917767) (lf 4764917767)) (lf 58827831877675) (lf 62127843434573) (lf 13577380161132188991536)) (node (node (lf 44533509398543) (lf 138550143057966) (lf 44533509398543) (lf 44533509398543)) (lf 1080961229026328744) (lf 48934106587159) (lf 8657969249)) (node (node (lf 1253401) (lf 16643981413) (lf 1253401) (lf 1253401)) (lf 103916399648939) (lf 6510321749) (lf 3277117)) (node (lf 2214830105) (lf 118211393151111) (lf 1908841) (lf 3342697))) (node (node (node (lf 110512261177481) (lf 102265050841116) (lf 110512261177481) (lf 110512261177481)) (lf 3288703019) (lf 123709085573321) (lf 8389599349)) (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (lf 102816619585683) (lf 1777753) (lf 3383707)) (node (lf 3959660571) (lf 4094074909) (lf 139103322218701) (lf 3162439)) (node (lf 1368227) (lf 15638077641) (lf 132506789159081) (lf 3391859))) (node (node (node (lf 13624270987) (lf 12482723875) (lf 13624270987) (lf 13624270987)) (lf 8707709976289488486540) (lf 1728595) (lf 1693423836756607080)) (node (node (lf 86321931657363) (lf 16643981379) (lf 86321931657363) (lf 86321931657363)) (lf 16443220149) (lf 103971162662587912732344344) (lf 3309861)) (node (lf 102264984453258) (lf 175925887369248) (lf 123709890961569) (lf 3424599)) (node (lf 1026919682631073954) (lf 113263389532298) (lf 68726792478797) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 9664503824) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 44535523139655) (lf 1925327)) (node (node (lf 5301723143) (lf 100067235512366) (lf 5301723143) (lf 5301723143)) (lf 3288702993) (lf 14564368595) (lf 139104597278908)) (node (node (lf 47832446984199) (lf 15369764960) (lf 47832446984199) (lf 47832446984199)) (lf 100067639099544) (lf 9150562459341049888920) (lf 3326259)) (node (lf 157232310435854) (lf 56630687899719) (lf 1892455) (lf 3514795))) (node (node (node (lf 10134610055) (lf 123155503644696) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 53331750412305) (lf 16175177905)) (node (node (lf 114910844559503) (lf 117659958689846) (lf 114910844559503) (lf 114910844559503)) (lf 32439284441139) (lf 1540279456911474710) (lf 3187075)) (node (node (lf 10268893333) (lf 128658296356966) (lf 10268893333) (lf 10268893333)) (lf 846779546229620890) (lf 8389369941) (lf 3408193)) (node (lf 2214797329) (lf 1646665) (lf 66527500755017) (lf 3539307))) (node (node (node (lf 1812062219) (lf 123155772080156) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 132505178595473) (lf 8389566517)) (node (node (lf 5570256915) (lf 128655343566906) (lf 5570256915) (lf 5570256915)) (lf 4094074931) (lf 53332287348809) (lf 3211543)) (node (lf 3959644179) (lf 95509714816837451367415836) (lf 139103053652125) (lf 3342667)) (node (lf 434211) (lf 8560262142083443769480) (lf 1925227) (lf 3539315))) (node (node (node (lf 86321394720907) (lf 14362001443) (lf 86321394720907) (lf 86321394720907)) (lf 26941189316623) (lf 5704933395) (lf 16712114409)) (node (node (lf 117108525703317) (lf 13825253454) (lf 117108525703317) (lf 117108525703317)) (lf 1396146124410372118) (lf 119311441764505) (lf 3260711)) (node (lf 121506572230805) (lf 175930450772000) (lf 123709823778976) (lf 3211609)) (node (lf 56628540153895) (lf 5436448843) (lf 110016382146554406048989228) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 131951059927056) (lf 1335443) (lf 1335443)) (lf 1450153) (lf 1504246261309063238) (lf 1695919)) (node (node (lf 96216999387275) (lf 117659421818926) (lf 96216999387275) (lf 96216999387275)) (lf 7583703057) (lf 14832836821) (lf 3129472)) (node (node (lf 100615582834823) (lf 136354475212896) (lf 100615582834823) (lf 100615582834823)) (lf 33539064487979) (lf 6241804315) (lf 3424567)) (node (lf 270365) (lf 56630687883271) (lf 1612345848116297798) (lf 3342691))) (node (node (node (lf 13355901063) (lf 128653061865496) (lf 13355901063) (lf 13355901063)) (lf 102816082665643) (lf 62128917192777) (lf 7852548179)) (node (node (lf 6493974569610265067656) (lf 126456051843126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3557187603) (lf 119311441649815) (lf 3293443)) (node (node (lf 119307280507017) (lf 131957099724906) (lf 119307280507017) (lf 119307280507017)) (lf 846779546229620890) (lf 68725987057749) (lf 3522881)) (node (lf 123705863938193) (lf 5973352521) (lf 108807456308923179341512744) (lf 3342701))) (node (node (node (lf 5033385995) (lf 128653330300956) (lf 5033385995) (lf 5033385995)) (lf 11611234445) (lf 132506252353737) (lf 139104933028053)) (node (node (lf 10403111059) (lf 13825065027) (lf 10403111059) (lf 10403111059)) (lf 11363716799950764785684) (lf 66526426882073) (lf 3440927)) (node (lf 483355) (lf 139100906021037) (lf 53332555800609) (lf 3457359)) (node (lf 1417379) (lf 7181279307) (lf 1630362445917470762) (lf 3375481))) (node (node (node (lf 918828891648401546) (lf 1876003) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899384334) (lf 679955) (lf 2072701)) (node (node (lf 1677910035) (lf 131955220676686) (lf 1677910035) (lf 1677910035)) (lf 1396146124410372118) (lf 136903762043081) (lf 3309867)) (node (lf 6936696433977169445004) (lf 811075) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 56628540137479) (lf 7315529805) (lf 139104127639757) (lf 3539327)))) (node (node (node (node (lf 1543626759) (lf 10200834072) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 14027448523) (lf 62129722695729)) (node (node (lf 113811198713999) (lf 126455514972206) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 14832803989) (lf 1056893)) (node (node (lf 118209782145159) (lf 15704342629) (lf 118209782145159) (lf 118209782145159)) (lf 1414163272303001642) (lf 190221686292506) (lf 3359035)) (node (lf 6509830169) (lf 118211393167559) (lf 128108608643271) (lf 3178857))) (node (node (node (lf 92919001325703) (lf 10469269532) (lf 92919001325703) (lf 92919001325703)) (lf 129205167055019) (lf 101553901283135817486237712) (lf 203417436569650)) (node (node (lf 7674638256168252850312) (lf 138550679928886) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959840787) (lf 118761685926038) (lf 3449251)) (node (node (lf 7969714099905612644488) (lf 138554572243056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124077) (lf 68725987057693) (lf 3227973)) (node (lf 319523) (lf 14564270279) (lf 136904835915977) (lf 3457393))) (node (node (node (lf 11476770955) (lf 11677319203) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 8855446076609906966728) (lf 1135041811574325428)) (node (node (lf 14161240211) (lf 1876035) (lf 14161240211) (lf 14161240211)) (lf 16443154611) (lf 66526963769417) (lf 3178789)) (node (lf 102814874558603) (lf 851282596235411612) (lf 12987084341976316444704) (lf 3244369)) (node (lf 1876137) (lf 7181262859) (lf 1941613) (lf 3187075))) (node (node (node (lf 1140973575) (lf 15704342563) (lf 1140973575) (lf 1140973575)) (lf 792729753094504590) (lf 14363025554) (lf 14020102025498824900700)) (node (node (lf 5838675991) (lf 14362124374) (lf 5838675991) (lf 5838675991)) (lf 100617260679318) (lf 123709622493337) (lf 3457327)) (node (lf 8117414155484147122316) (lf 1876169) (lf 827491) (lf 3178845)) (node (lf 100617059377319) (lf 14832771277) (lf 139104127393965) (lf 10939924496))))) (node (node (node (node (node (lf 548883) (lf 113259361976336) (lf 548883) (lf 548883)) (lf 8486285992611741450374) (lf 15906480269) (lf 1974479)) (node (node (lf 5301723147) (lf 16644333688) (lf 5301723147) (lf 5301723147)) (lf 3288719377) (lf 6241853525) (lf 139104664395965)) (node (node (lf 3691175943) (lf 136353804124246) (lf 3691175943) (lf 3691175943)) (lf 16711606425) (lf 136903761928345) (lf 3162419)) (node (lf 1812127759) (lf 1630279) (lf 1908965) (lf 3408225))) (node (node (node (lf 4765048839) (lf 10201096216) (lf 4765048839) (lf 4765048839)) (lf 32438747488267) (lf 53331750412361) (lf 13577380161132188794928)) (node (node (lf 79724190736521) (lf 102266795671606) (lf 79724190736521) (lf 79724190736521)) (lf 1080961229026328720) (lf 48934106488855) (lf 1056881)) (node (node (lf 48930482233367) (lf 16644874360) (lf 48930482233367) (lf 48930482233367)) (lf 103916399648923) (lf 6510321741) (lf 3326269)) (node (lf 53328528777241) (lf 127008023044231) (lf 66528037642343) (lf 3391851))) (node (node (node (lf 900812294115631238) (lf 10469531676) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 114912858284177) (lf 8121131093)) (node (node (lf 3422740499) (lf 12483076154) (lf 3422740499) (lf 3422740499)) (lf 819754100241744018) (lf 53332287348821) (lf 3162383)) (node (lf 237595) (lf 8389107765) (lf 123709890863261) (lf 3211591)) (node (lf 1400995) (lf 14027399305) (lf 136904835670185) (lf 3424627))) (node (node (node (lf 11476885643) (lf 12483584058) (lf 11476885643) (lf 11476885643)) (lf 1433647) (lf 5839167571) (lf 1693423836756607064)) (node (node (lf 117108257235091) (lf 16912449603) (lf 117108257235091) (lf 117108257235091)) (lf 16443154581) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 1286173) (lf 175930450870320) (lf 123709890896033) (lf 3473751)) (node (lf 1368103) (lf 128656552321162) (lf 68726792478765) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 15369109520) (lf 1335431) (lf 1335431)) (lf 3288670217) (lf 44535523139599) (lf 1925295)) (node (node (lf 43433863536647) (lf 102266258800686) (lf 43433863536647) (lf 43433863536647)) (lf 7583703085) (lf 14832804051) (lf 139104060407996)) (node (node (lf 84023517546404981246148614) (lf 126458870415456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 136351657132200) (lf 9150593986187843141784) (lf 3391797)) (node (lf 157231907782670) (lf 56630687948871) (lf 57731273482311) (lf 3539297))) (node (node (node (lf 11208351879) (lf 10201374744) (lf 11208351879) (lf 11208351879)) (lf 90067113590792198824411146) (lf 62127843434513) (lf 16175145169)) (node (node (lf 114908697043081) (lf 123157516910646) (lf 114908697043081) (lf 114908697043081)) (lf 3691421747) (lf 1540279456911376406) (lf 3195139)) (node (node (lf 119307280507029) (lf 131956831289446) (lf 119307280507029) (lf 119307280507029)) (lf 103366643826858) (lf 6241820701) (lf 3440961)) (node (lf 6509830169) (lf 5436416071) (lf 66527500754985) (lf 3178861))) (node (node (node (lf 2885804043) (lf 10469810204) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 132506252353741) (lf 68727597867093)) (node (node (lf 5570453523) (lf 131953878499386) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 66526963769431) (lf 3490073)) (node (lf 221203) (lf 103916399665309) (lf 1135028616360984732) (lf 3359055)) (node (lf 827445) (lf 1663051) (lf 59930565173323) (lf 3309941))) (node (node (node (lf 95118293082253) (lf 14362632278) (lf 95118293082253) (lf 95118293082253)) (lf 25841409253391) (lf 712787) (lf 16712114393)) (node (node (lf 954862087250813074) (lf 15369617486) (lf 954862087250813074) (lf 954862087250813074)) (lf 170427993702438) (lf 123709622509769) (lf 3309863)) (node (lf 121506572230797) (lf 581699) (lf 123709555343520) (lf 3342681)) (node (lf 30239724199943) (lf 6241755211) (lf 110016824868412175078228012) (lf 3441023)))) (node (node (node (node (lf 89070240874630) (lf 136349106503696) (lf 89070240874630) (lf 89070240874630)) (lf 11879653513) (lf 1504246261309063182) (lf 1080992568866095278)) (node (node (lf 113809185431691) (lf 123156980039726) (lf 113809185431691) (lf 113809185431691)) (lf 91882494582086001678942224) (lf 16443449557) (lf 8658067577)) (node (node (lf 118207768879239) (lf 138553498501216) (lf 118207768879239) (lf 118207768879239)) (lf 33539064487963) (lf 6241738779) (lf 3473719)) (node (lf 6509830173) (lf 98530627489893313900199942) (lf 1612345848116297766) (lf 3424615))) (node (node (node (lf 13356032135) (lf 131951596797976) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 53331750363153) (lf 7852417075)) (node (node (lf 7674566190327676371080) (lf 128655075131446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284424723) (lf 118211661586583) (lf 3326211)) (node (node (lf 119307280490633) (lf 136355146301546) (lf 119307280490633) (lf 119307280490633)) (lf 102816283967642) (lf 53332555767837) (lf 3547567)) (node (lf 123705863905425) (lf 7047094345) (lf 108807751456828358694338600) (lf 3285391))) (node (node (node (lf 5033517067) (lf 131951865233436) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 123709085524113) (lf 139104933028021)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (lf 1482931) (lf 66526963769429) (lf 3473695)) (node (lf 3959644179) (lf 139100906021021) (lf 53332555735073) (lf 3490127)) (node (lf 1482915) (lf 7181295691) (lf 1630362445917274154) (lf 3424633))) (node (node (node (lf 918828892453707914) (lf 1876131) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360112928808026126) (lf 118211795902611) (lf 68727329366109)) (node (node (lf 47830433718291) (lf 136353267253326) (lf 47830433718291) (lf 47830433718291)) (lf 12282388647) (lf 119311441666201) (lf 3326251)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 126459139874978) (lf 3473755)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 139104127639725) (lf 83572547584016)))) (node (node (node (node (lf 2617368583) (lf 10939990040) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 936862535504150670) (lf 62129722499121)) (node (node (lf 783705509597364358) (lf 128654538260526) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030849681) (lf 16443416725) (lf 8658034801)) (node (node (lf 819738705199775878) (lf 15705350250) (lf 819738705199775878) (lf 819738705199775878)) (lf 1414163272303001626) (lf 190221686226970) (lf 3391803)) (node (lf 270353) (lf 127008023060679) (lf 15638257863) (lf 3211625))) (node (node (node (lf 110511187370119) (lf 10940022812) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 101553901350691461164236816) (lf 203417436438578)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92484965266054652776169490) (lf 972895731106496662) (lf 3482023)) (node (node (lf 1269787) (lf 138555109113976) (lf 1269787) (lf 1269787)) (lf 4094124061) (lf 105181121531399715324264476) (lf 3260741)) (node (lf 352291) (lf 15638012103) (lf 136904835915945) (lf 3482023))) (node (node (node (lf 13624254603) (lf 11678277678) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 8265082710607389065360) (lf 2039929)) (node (node (lf 14161436819) (lf 15435874371) (lf 14161436819) (lf 14161436819)) (lf 1548469) (lf 53332287234073) (lf 3195173)) (node (lf 85772310036618) (lf 1135011022429913260) (lf 12987084341976316379168) (lf 3260753)) (node (lf 1482925) (lf 99740291179273090748661770) (lf 68727060930667) (lf 3219847))) (node (node (node (lf 3154255887) (lf 15704809578) (lf 3154255887) (lf 3154255887)) (lf 1450033) (lf 1744981) (lf 14020102025498824900668)) (node (node (lf 47832447000599) (lf 15369683030) (lf 47832447000599) (lf 47832447000599)) (lf 12282405017) (lf 136903762026649) (lf 3506479)) (node (lf 8117414157133615890572) (lf 1745101) (lf 860261) (lf 3244381)) (node (lf 96218610196615) (lf 15906513101) (lf 8855504637150434525356) (lf 95667175669776))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117657408552976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 8707854109071898132620) (lf 1974447)) (node (node (lf 43433863536651) (lf 16912449571) (lf 43433863536651) (lf 43433863536651)) (lf 7583703087) (lf 7852466261) (lf 139104597410012)) (node (node (lf 5838659591) (lf 138552827412566) (lf 5838659591) (lf 5838659591)) (lf 16711590041) (lf 9150593986187843240136) (lf 3277107)) (node (lf 157232310468630) (lf 47834058006599) (lf 1941733) (lf 3440993))) (node (node (node (lf 10134560903) (lf 113259898847256) (lf 10134560903) (lf 10134560903)) (lf 58827831894059) (lf 62127843434569) (lf 13577380161131920359472)) (node (node (lf 97316511015053) (lf 12214362166) (lf 97316511015053) (lf 97316511015053)) (lf 1080961229026295952) (lf 47834326425623) (lf 1056865)) (node (node (lf 10330573015638421454868) (lf 16912449637) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103916399583387) (lf 8389402717) (lf 3350935)) (node (lf 2214830097) (lf 1035941177416278150) (lf 62129454243913) (lf 3457387))) (node (node (node (lf 900812294652502150) (lf 113260167282716) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 132506252353743) (lf 8121131061)) (node (node (lf 5570224147) (lf 15369453626) (lf 5570224147) (lf 5570224147)) (lf 837768498751226002) (lf 66526426882133) (lf 3244303)) (node (lf 1946378259) (lf 8389107757) (lf 139103322218653) (lf 3342663)) (node (lf 1466531) (lf 15638143177) (lf 8855486620552901755048) (lf 3473779))) (node (node (node (lf 13624369291) (lf 13825064995) (lf 13624369291) (lf 13624369291)) (lf 26941189349415) (lf 5839167571) (lf 1693423836756508760)) (node (node (lf 99516339626131) (lf 117661569302606) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 123709622509781) (lf 3162407)) (node (lf 86322065875085) (lf 175930450870304) (lf 123709823844560) (lf 3490135)) (node (lf 30239724216359) (lf 128656686538890) (lf 68727060930637) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 126453501706256) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 44535523106831) (lf 1892559)) (node (node (lf 5301985295) (lf 11677491246) (lf 5301985295) (lf 5301985295)) (lf 3288670225) (lf 16443416787) (lf 1139544861982818492)) (node (node (lf 100615582834835) (lf 128657893703776) (lf 100615582834835) (lf 100615582834835)) (lf 136351522816152) (lf 9150593986187708924056) (lf 3359031)) (node (lf 1318945) (lf 47834057990151) (lf 57731273482279) (lf 3162467))) (node (node (node (lf 13355835527) (lf 15369175064) (lf 13355835527) (lf 13355835527)) (lf 90068884478223274941366282) (lf 62128917192781) (lf 132507057856721)) (node (node (lf 114910844559501) (lf 12214640694) (lf 114910844559501) (lf 114910844559501)) (lf 32439150206995) (lf 1540278906820018198) (lf 3227907)) (node (node (lf 10805780631) (lf 136354877866086) (lf 10805780631) (lf 10805780631)) (lf 103366643826842) (lf 8389369933) (lf 3473729)) (node (lf 88521223381137) (lf 5973286983) (lf 66528037642313) (lf 3244397))) (node (node (node (lf 5033287691) (lf 15369207836) (lf 5033287691) (lf 5033287691)) (lf 11879686315) (lf 123709085556881) (lf 66528305913909)) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 4094074901) (lf 53332287348761) (lf 3359007)) (node (lf 3959644171) (lf 139100906021045) (lf 1843297) (lf 3408207)) (node (lf 10773348927599370633250) (lf 5302231115) (lf 58830516477995) (lf 3342709))) (node (node (node (lf 112710479126669) (lf 15033172003) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417126) (lf 5839151123) (lf 16712016089)) (node (node (lf 954862087519248530) (lf 126457662455886) (lf 954862087519248530) (lf 954862087519248530)) (lf 170427993702422) (lf 136904298930391) (lf 3162411)) (node (lf 121506572181645) (lf 614467) (lf 1013430876934635680) (lf 3359067)) (node (lf 56628540203047) (lf 7315497035) (lf 110016824881924623227781164) (lf 3473791)))) (node (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (lf 1384585) (lf 1504246261309030414) (lf 1974385)) (node (node (lf 96216999387271) (lf 11677769774) (lf 96216999387271) (lf 96216999387271)) (lf 97318524526737) (lf 14564368533) (lf 8658067569)) (node (node (lf 118209782161559) (lf 15435874405) (lf 118209782161559) (lf 118209782161559)) (lf 33539064422427) (lf 5570650139) (lf 3506487)) (node (lf 2214797329) (lf 98531217785703672605851654) (lf 1612345848116068390) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 136349643374616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 62128917192721) (lf 6644457523)) (node (node (lf 7674638247921714299016) (lf 131953610063926) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959873587) (lf 118761685926086) (lf 3350935)) (node (node (lf 14563877013) (lf 138554169589866) (lf 14563877013) (lf 14563877013)) (lf 1548349) (lf 68725987057741) (lf 3178821)) (node (lf 88521156264080) (lf 7047159881) (lf 108807751488355205353373736) (lf 3375473))) (node (node (node (lf 9597722763) (lf 136349911810076) (lf 9597722763) (lf 9597722763)) (lf 12685025453) (lf 132505178546321) (lf 1135043461982748852)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 12685058227) (lf 53332287332377) (lf 3490079)) (node (lf 3959644171) (lf 139100905971869) (lf 53332287299617) (lf 3539279)) (node (lf 1417385) (lf 5302214667) (lf 1630361895557480490) (lf 3449251))) (node (node (node (lf 1171471) (lf 15435874339) (lf 1171471) (lf 1171471)) (lf 11879702699) (lf 14363033811) (lf 68727329366077)) (node (node (lf 1677910023) (lf 138552290541646) (lf 1677910023) (lf 1677910023)) (lf 12282388631) (lf 136903762043033) (lf 3359023)) (node (lf 8117414157133615939732) (lf 1679561) (lf 128658163130530) (lf 3490139)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 139104396091597) (lf 85771570872336)))) (node (node (node (node (lf 4764852231) (lf 95667712540696) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 1712209) (lf 62129454063665)) (node (node (lf 927837190347636870) (lf 131953073193006) (lf 927837190347636870) (lf 927837190347636870)) (lf 132503030833297) (lf 1761367) (lf 8658034785)) (node (node (lf 963853893275631750) (lf 16107044965) (lf 963853893275631750) (lf 963853893275631750)) (lf 1414163272302936090) (lf 190221015138330) (lf 3506491)) (node (lf 6509830161) (lf 118210990497927) (lf 15503777959) (lf 3228009))) (node (node (node (lf 92919001391241) (lf 95667980976156) (lf 92919001391241) (lf 92919001391241)) (lf 8633859947400709554314) (lf 123709085573325) (lf 203416228479026)) (node (node (lf 1204243) (lf 113262180548666) (lf 1204243) (lf 1204243)) (lf 102816619602099) (lf 118761685827734) (lf 3514795)) (node (lf 1946378259) (lf 8389107771) (lf 139103322218709) (lf 3293509)) (node (lf 417827) (lf 13490512009) (lf 136905372803273) (lf 3539313))) (node (node (node (lf 10403045515) (lf 12214255651) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 8855378520966094717072) (lf 66528306077785)) (node (node (lf 7748434236364146507923) (lf 15704342595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482901) (lf 66526963769369) (lf 3227941)) (node (lf 102265051635858) (lf 4094042145) (lf 12987084341976047943712) (lf 3359063)) (node (lf 1876141) (lf 129206509478091) (lf 62129722712141) (lf 3375485))) (node (node (node (lf 5301739535) (lf 16107044899) (lf 5301739535) (lf 5301739535)) (lf 3288719405) (lf 5973385299) (lf 14020102025498824769596)) (node (node (lf 3691175955) (lf 126458199326806) (lf 3691175955) (lf 3691175955)) (lf 16711606453) (lf 136904298930377) (lf 3522863)) (node (lf 2214813719) (lf 1876173) (lf 893029) (lf 3277149)) (node (lf 100617059360903) (lf 14027432077) (lf 9298226494919463764140) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fe14982870ff9 0x23d44a0c4290825 0x164a4a1c9391226 0x16524a2c36d06e6) (w 0xe0a4a3c1bb0382 0xa4c40a49498782 0x253649f86269297 0x1b3a4a7c07d04e1)) (q (w 0x254639486cf8fd2 0x1f5c37c4953830e 0x24342d289128df3 0x255e26f883092ab) (w 0xda24acc7e90e51 0x137c41a495b92a2 0x61a4aec9391222 0x233c0d0895f82a6))) (q (q (w 0x1cce360873292c3 0x255c486496386d6 0x1afc3984957925e 0xcba4b2c6d706d6) (w 0x1f5c3ea4967827a 0xdaa396c72d12d3 0x54c461496b8526 0x25be27a838292db)) (q (w 0x1e1a4b8c7e90ded 0x157a3eac7d50fae 0x169433049738342 0x25de0a988c892eb) (w 0x1a4a4bcc6cf0f05 0x1e0a4bdc6c30fce 0x1fa43f3497d8fd2 0x1a4c4c0c78312ff)))) (q (q (q (w 0x1c6a4c2c55f1307 0x1af43cb471b8fd2 0x1f4a4c4c599130f 0x262e349897f92fe) (w 0x1eda37bc9590ded 0x263e3f3898d8fd2 0xe0a4c8c6930c4e 0x1b624c9c441088a)) (q (w 0x1f443d749958d82 0x17b61ba85ed0e76 0x1eda4cbc1ef04dd 0xa1c1b5499992e2) (w 0x267629488549337 0x1fca4cfc7f10d25 0x1b644d0c6930d82 0x1bec3de86d48db3))) (q (q (w 0x2696084895e9347 0xbea4d3c33d10a9 0x6224d4c59903ca 0x26b60d089ab82a6) (w 0x9c24a6c5a51299 0x67440449af844e 0x1ca41b549b18342 0x1c163ed87049367)) (q (w 0x188a4dac33f06c9 0x12fa4dbc2830b62 0x6224dcc3b90782 0xcdc4b349bb9346) (w 0x94412a868892cf 0x26fe38d8728937b 0x19c24e0c7d10e75 0x11b425749c38b7e))))) (q (q (q (q (w 0x271e1aa832e938b 0x1f7a4e4c86d0029 0x1e2c3c449cb8d86 0x1d4a4e6c7310f13) (w 0x27463f789cf8f7a 0x20aa4e9c4530ad9 0x1e2c3aa49d58d4e 0x1c4a37ec6fd0eab)) (q (w 0x25e42ae49d78d76 0x1f843f1872a93b3 0x276e3f4876e8e57 0x1afc38f49dd8f06) (w 0x1c763f1871c93bf 0x24524efc9df0eed 0x230a4f0c8c306aa 0x1a6c48a49e38d4e))) (q (q (w 0x279e4ed87de93cb 0x524f4c8890029 0x219400a487190e2 0xdd435b874090cb) (w 0x110c1c149eb8dca 0x15a42b685430a7e 0x1fb63f6869293db 0xe0c2a1843f0ad5)) (q (w 0x27b64f6850109f6 0xe0a4d0c9a10e31 0x25ba4f7c5430a7e 0x1af437d496f89d6) (w 0x584007815e93e3 0x58621f838282bf 0x21d61c188750029 0x1992387c7e90e1d)))) (q (q (q (w 0x162434349f38e5a 0x1f5c3b149f58b0e 0x12b44fbc6d30ec7 0x27ee3f4875e93f3) (w 0x524fec9d70da5 0x1ef43f7486190c2 0x1bee34986fb13ff 0x1b0437f4a0184e6)) (q (w 0x280e3b187508dff 0x22e2502c20105f5 0x281e45688ab099a 0x1b5a504c7e30fc1) (w 0x25643af46bf8d7e 0x22a44f688ba8ebf 0x21b40f14a0b9162 0x1cdc1ba486d91fa))) (q (q (w 0x161c2c48688941b 0x24a444481e2941f 0x73c35b86e49113 0x1ae43e1863c8d6f) (w 0x70c0e382fa8dcb 0x284e38e87109423 0x1d3250ac2b70639 0x1fa43a649cb9396)) (q (w 0x27ba50cc783142f 0x1f8c3b84a1b88a6 0x146a50fc761143b 0x1a844824a2188da) (w 0x28964e786d49447 0x1a8c4894a27882e 0x1a844894a298d3a 0x1be43894a2b8d4e)))))) (q (q (q (q (q (w 0x27e64fc818a8df3 0x2162516c7d70ea1 0x1f9a517c33f067a 0x28c6349836912b2) (w 0xcf44284a338692 0xd244514a359192 0xd2449b4a37907e 0x16942cb4a3990a6)) (q (w 0x25964b2818a9477 0x5251ec85d0029 0x5ac0774a119422 0x5251fc0cf0936) (w 0x15c4487486990d2 0x290e0a2884a9483 0x291627584750975 0x2142102c1c30409))) (q (q (w 0x1e2c3f84a478286 0x62a36bc6d70fe3 0x1a7c49c4a498db2 0x1eea514ca291222) (w 0x13344504a4b8d7a 0x14c448a4a4d9126 0xdf42304a4f9096 0xa141b5446186f2)) (q (w 0x1f163eb87c494a3 0x294e02d80610165 0xc323e0c7e90f81 0x190c33f4a5583ba) (w 0x19fc395836694af 0x296610c83ca8e57 0x17fa52dc7d30ccd 0xb7419745ff8b0e)))) (q (q (q (w 0x1ca41b34a5d85aa 0x29864df831c94bf 0x1f6c3544a6386ce 0x73c00386db14cb) (w 0x29a6110822914cf 0x1f0a535c6450cc9 0x1bdc1b447c38fc6 0x1aa400346f784e2)) (q (w 0x28243dc46a98d56 0x1ee6321863c8d57 0xbba536c5710bad 0xcdc1b34a6f856e) (w 0x29ce4df831e94e3 0x1c8253ac2b70641 0x7bc2cc46c18d82 0x7242c185748e43))) (q (q (w 0x163e2c782ec8aeb 0x1cba3a6c98d0e99 0xdac35ec7bb0d7a 0x263619b868a8f77) (w 0x284c1764a778c82 0x29ee2f8868694f3 0x196253ec2b70c7d 0x284c18d4a7f892a)) (q (w 0x2a063de87a69427 0x1a3434382e30cb1 0x2a1611385d49507 0x1c44543c7e30f49) (w 0x2a2e2ed868c9513 0x9c2546c6c10635 0x1c4c17649999332 0x1e9453646bb8d76))))) (q (q (q (q (w 0x126434646b98d72 0x1e962d185928e27 0x23da3a4c7db0e91 0x111c2b34a6d8c86) (w 0x227c1428812951f 0x2a4e13282871523 0x1a02548c93f1521 0xeec1d34a958bba)) (q (w 0x11e254bc4c10976 0x17743124a998016 0x1f5e3eb87949537 0x2a7601880350981) (w 0x107254fc4930705 0xe0a550c02d006a 0x19c1f24aa3892a 0x139c2768382954b))) (q (q (w 0x2aa61d184c0954f 0xe0a37cc6f904dd 0xaa417d4aab89fe 0x2abe0eb830e955b) (w 0x2ac62ec86090ae9 0x2ace33882e10cb5 0xa9255ac4d30cc9 0x11e2152c2a703ae)) (q (w 0x8642e342a7891a 0x110c0b04ab78ce2 0x2ae64f8827082c3 0xbec102c2110409) (w 0x207640e80149577 0x1b0e36187df0d01 0xdd40038a650e6d 0xaac15a8a668e6f)))) (q (q (q (w 0x12ec24685688557 0x7460e88014856b 0xe0a532c0db08f1 0x16245594abd88a6) (w 0x122c23c4abf8ce2 0x2b0e26084bf1583 0xfec2b44ac5805e 0x27ac0e74ac78ada)) (q (w 0x15ac1e0856893d7 0x2b2e19b868c9593 0xe0c566c4950d0d 0x2242567c44d0c52) (w 0x2a443028805050a 0x2b4e2e2867095a3 0x10e0ed80430705 0x19c256ac4370abd))) (q (q (w 0x1f43ff4ad78432 0x1a2c4514ad99116 0x2b7607d818695b7 0x199256fc7e30da1) (w 0x190c4bfc69312fe 0x2b8e4c1855a95c3 0x1464572ca1d0fd5 0x1a642938ae78d26)) (q (w 0xf3c1eb873695d3 0x2bb627784ba95d7 0x2bbe17789fd0315 0x2bc634d834906cd) (w 0x27ce35089f306cd 0x159c2b481b308bd 0x18fa579c37d06f2 0x1dba57ac5d70632))))))) (q (q (q (q (q (q (w 0x1742361c5190d86 0x2b7c3b84af78bba 0x54c28e895f0ee3 0xdd44e0875a95bf) (w 0x119439b49c18872 0xe0a57cc46f08cb 0x2aaa57dc50109f6 0x113455e4aab89f2)) (q (w 0x2bf60a2851c957b 0x1ef43ba4aff87aa 0x1e9e2eb85190f4e 0x25e42af4b0187aa) (w 0x50c0c349798312 0x2c161d084c09607 0x156a583c5270a39 0x6224eec51b13ba))) (q (q (w 0x23c36bc6930dae 0x18e43c587c89613 0x1c9c3a54b0b8eee 0x1d2e00383dd0d6a) (w 0x2c362d384330c41 0xcc2587c32f1119 0x27f41774b11866e 0x62a589c18713fb)) (q (w 0x188258ac4ab13ee 0x10942af4b178852 0x2c6e0cd881e9633 0x1fc634987f10ecd) (w 0x1fac3494b1d895a 0x2c861aa883e963f 0x2c8e29385291146 0x2b8a56dc52715b6)))) (q (q (q (w 0x148456d4b258a4e 0x1f843f187ea95b7 0x19ec3f5c6930fc3 0x1d063a08374964f) (w 0x1e5e34989ff0f2d 0x27fe44f85a50b26 0x1562594c62f0ce1 0x1d9a4bec7e712fa)) (q (w 0x1f8434047678f16 0x107c2094b2b8d26 0x2cbe36087f2965b 0x1c62598c6930642) (w 0xbbc3f987198e6a 0xcc25d47358d26 0x6b45714b33896e 0x1a4c3f0867c966b))) (q (q (w 0x2cde38c82f28fc3 0x2ce659983a7096d 0x159a59dc4ef156d 0x262c4ba4b3d89de) (w 0x2d060848186967f 0xe0c555848f156d 0x2d1659485669687 0x207a4c7c98f0d25)) (q (w 0x16942c94b47836a 0x1cee39d83749693 0x1aae31086ab0cf5 0x19c25a5c5b90ce1) (w 0x44458d4b4d891e 0xc8242ec85d002a 0x6842ae4b4f82a6 0x1fa45a9c78316a3))))) (q (q (q (q (w 0x1f9e29386930fce 0x14725aac1b30ff9 0x2d542b74b5782a6 0xdd25aac41f085a) (w 0x68c1b3473f8e7e 0x2d6e12585ec96b3 0x164c2cc820b0b6d 0x2d7e2778b3896bb)) (q (w 0x22324bec97d0d25 0x2c860a981451642 0x1a4a3bbc78b0eed 0x25643b74b2f965e) (w 0x2d8608482ee92b3 0x226a5b1cb3f113d 0x2d8c44d49ff93fe 0x2cbe597831c96c7))) (q (q (w 0x228a3caca2d0f29 0x14842938a2d8d0e 0x1a4c4c0855c96cb 0x146a5b3c5271303) (w 0x104a572c69315ca 0xe344a04b69871a 0x2db61d084b696d7 0x19fa4e8c9d10d25)) (q (w 0x1dbc3f487df146e 0x228c41f81450a36 0x1fa603f81888edf 0x12fc3a98385082d) (w 0x29243f780f10f7a 0x6223a9c07f0d26 0x1ff23dec07f144e 0x107c22c841700fe)))) (q (q (q (w 0xb1e0e382c696df 0x19620e1c1c30405 0x162432d42038b12 0x7260e485768cb3) (w 0x8fa162c1c70589 0x162432b423f838a 0x17f62c385fc8aef 0x17222e3c5850b8d)) (q (w 0x162453f45c98b0a 0x8be0de822e8caf 0x16ca32dc69d12e9 0x1a9c4b945b38afa) (w 0xe661b6839892eb 0x8c21eec36f07b9 0x15f42da4231837a 0x16de2be85b68b6b))) (q (q (w 0xaf2328c5810ca1 0x6ec0fa42bd837e 0x17be2bf85ee83eb 0x8b22f5c57f0bd5) (w 0x6ec0fc422d837a 0x7de0dd81f683f3 0xe521cbc36d072d 0x7042b9439586da)) (q (w 0x29160888a448ae7 0x2b524dbc69d136d 0x15045794a7f8d46 0x1d2e1b7874a95ab) (w 0x2baa534c1bd14d1 0x15845674aeb86de 0x2b3e1b88af88ac3 0x26ca519c69b1465)))))) (q (q (q (q (q (w 0x1acc00349b38d42 0x1ad635a80068d67 0x1a356c6ad000d 0x1ac400346af8d5e) (w 0x1ac636d81ce800f 0x73a36dc6dd039d 0x1b840e746dd8dbe 0x73e37181ce8dbf)) (q (w 0xdd2169c70d05a5 0x1cf41ba46e18e72 0x1b8e3f9869286eb 0xb4a349c7ef0d25) (w 0x1e2c36642d38fc6 0x1c363ed878e8d9b 0x1b1239cc7db0e85 0x1f6c36446c58fb6))) (q (q (w 0x1b9e3ed86e68d93 0x1ab2377c7db0ddd 0x1f7436d46ad8fba 0x1b863ee86e08db7) (w 0x1aba39ec7d10f3d 0x1f4436e46af8fa2 0x1cee3e8873a8dbb 0x1d72375c7b50dd5)) (q (w 0x1ed400347438f6a 0x1b7e3da86de800f 0x1aca1bac7b506e9 0x1e0439f46b38f02) (w 0x1bd639386f48e7f 0x1c92385c7270e15 0x1c9c35a47258e4e 0x7560ea80148d6b)))) (q (q (q (w 0x520e2c1c50029 0x74c00a41c7838e 0x1c9e43c801483a7 0x523aec8810029) (w 0x221400a4781907a 0x1e3e43e80148f17 0x78a00ac7fb0029 0x440f1400d801a)) (q (w 0x4e00981e28023 0x78e2bd83730ae5 0x26d20e4c5830391 0x1a744a645738d36) (w 0x158622985608f3f 0x2d9a3dac6991649 0x131c39f47d18d32 0xfdc2b347db89a2))) (q (q (w 0x1f8e26186668fbb 0x147c25781850831 0x1a4c50e8763139e 0x2da23f7cb1f0fda) (w 0x1c7418e47f387aa 0x111c3f988908ff7 0x1f4c331483d883e 0xb417d487992f6)) (q (w 0x4400681c6805b 0x220619e836690fb 0x22162d585ad13d5 0x2aea032c065047d) (w 0x8fa4a6c00b01ae 0x26d619a832f04a2 0x1ca2579c00f01b6 0x259c28d4af992f6))))) (q (q (q (q (w 0x263c31249678cfe 0x2c963b88188931f 0x2d023fdc7fb0da1 0x28940c44b67828a) (w 0x2bfa5b8c41916d3 0x1a4a5b9c99f0eee 0x227444f8af71502 0x2dde149862496eb)) (q (w 0x97c2fe4b798f6e 0x18925bec68b16f7 0x2dfe20f8449127e 0x62c08381010d69) (w 0x2e0e1a386b69703 0x2e1649f8a3706d1 0x52434089e70a39 0x1cda5c3c3410a62))) (q (q (w 0x2c7a5c4c38f070e 0x14c457f4b8b943a 0x2e3e57c836a971b 0x15aa5c8cb55107d) (w 0x15142278b938366 0x2e5e10786b6972b 0x199a5ccc72906d1 0x28f2396c36b0e5a)) (q (w 0x28f60088013001a 0x1fc5b4cb690829 0x2b725cecb211737 0x17745954b9f828a) (w 0x227a5d0c89d113e 0x17744c74ba38bba 0x2e965488a30931f 0x21e25d3c6d915b9)))) (q (q (q (w 0x190c44d889f0b4a 0x267c35f81869753 0x14fc5d488a29757 0x1d425d4c8990706) (w 0x20f43a8c6390f8a 0x11b4300889d0ae2 0x111c44d8b391126 0x2ebe2398aea975b)) (q (w 0x2eb25d8c3850825 0x228c321848d0926 0xe0c4508ba90a7e 0x20f444e4ba99132) (w 0x226c59c88930c02 0x279c28d483d888e 0x190c51b872a975b 0x15045d9c56d031e))) (q (q (w 0x2284290853f1146 0x2ea444c83830926 0x19ec4f385189753 0x227444885dd07aa) (w 0x104a4f3c6090c1e 0x17741ea867b1396 0x272c304889c9397 0x2db425b8891070a)) (q (w 0x14844f3846d1126 0x2b924e5c41f1146 0x272c44f49e7828a 0x228445186431752) (w 0xe0c249853f091a 0x2ecc45149cb9132 0x124c4e588a10a42 0x22641c1853f0a82)))))))) (q (q (q (q (q (q (q (w 0x279e23689e69397 0x180c4e54bb39126 0x124c55b49cb9752 0x272c44c83830932) (w 0x17741ea86c29753 0x1824307889d1122 0x167425b46c3946e 0x2e9a5dac8930b3b)) (q (w 0x1b0a5d3c81f028a 0x19c45da88a308da 0x14fc24985211752 0xe0c2a08499091a) (w 0x1b0e44f89cb1132 0x164c28c87770f31 0x2d7a3ccc3d5071a 0x14844f388930c0a))) (q (q (w 0x2d2c2a0883f091a 0xe0c24c84930d86 0xd9a361c9cb1132 0x1dc428d49cb95f2) (w 0x5245d6867e9753 0x17745934bad8682 0x18e42e6867a976b 0x2e325dbca090a32)) (q (w 0x273c20c4bb9943a 0x2ee65dc8b1e9777 0xdaa5dec6350cfd 0x134c07d84ab0ebe) (w 0x6cc0d8893f103e 0x6d45d3475f831e 0x2b925d3c18f08be 0x13442544bbf88da)))) (q (q (q (w 0x404083841115d6 0x1d9c35f8bab0312 0x2c7c50e851f133e 0x2f0e41f81451783) (w 0xcdc51b848f0d15 0x1ca407883670976 0x20fc0a2897b1756 0x63c44c838315aa)) (q (w 0x2c4a5e2c6c30ad2 0x3c45d54b13856e 0x1a2a5e4c4bb178f 0x1ccc5784bcb86aa) (w 0x14c41a4867f0fca 0x15a25e6c18f0c86 0x2b2c4514bcf8d86 0x2dfc5e68ba50bb6))) (q (q (w 0x1d7c41f8ba70892 0x63c44f86c308da 0x12fa565c97b0f6e 0x183c44d4b7f81e2) (w 0x224c5e284490f3e 0x1b0c2b3841f1596 0x2f3c4bd87b7113e 0x51441f479f9142)) (q (w 0x1054025851e9597 0x2f163b384aa974b 0x130c5e8c0fb133e 0x11b427d8bd3903e) (w 0xe0c5eac4e71126 0x12aa3cfc79f1132 0xcdc4e54bd781f6 0x2baa5edc68b17b3))))) (q (q (q (q (w 0x1e825eec38f070e 0x65c58a4bdf8e7e 0x1e8a5f0c4d301f6 0x1f0c31c4be38d6a) (w 0x2f6e5ed88a297cb 0x22641c18bd5179d 0x2f560808aea979f 0x207c5e1c1b11785)) (q (w 0x63c42d889709a6 0x216c44b8bc297cf 0x29dc3324bc3831e 0x27ec39987d306ce) (w 0x2b844518bd70ed2 0x11b45f38bc3103e 0x27ee5478891031e 0x1ec236bc1450dad))) (q (q (w 0x93612685eb0e7e 0x2a3c2f5c6031671 0x27ec44984630d86 0x22641c186c308fa) (w 0x18e42c68b6e8f63 0x22724fdc6430cc6 0x19042f886390ae2 0x27ec451868b0d1a)) (q (w 0x1f0c3aa8367066e 0x2c7c4cf87290fa6 0x226a4fdc18f12f6 0x1ec44fd8b6f8c06) (w 0x1b0c54788910ace 0x174454087648f63 0xf541c685710952 0x2b845ed49fb88da)))) (q (q (q (w 0x63c3d884c3092a 0x22641c1879f179e 0x2f823cfc8a10d86 0x1b643f447b180fe) (w 0x2f5e19e89ca9787 0x27aa5d6c5311759 0x18ea5edc5e90bce 0x17743104be18552)) (q (w 0x159c300845e97cf 0x1d3c2368be497d3 0x123c5af883d1126 0x226c33885710c82) (w 0x159c22f86030c5a 0x20f644c838309f2 0x224a5a6c62d1699 0x2d0c41f8b5f174e))) (q (q (w 0x2fa430086090366 0x13e43618567179e 0x2d0e3cf88990706 0x6cc3bb8b8d107d) (w 0x1e7c361883d133e 0x2dea41ec891179e 0x194c343868b1652 0x1b0c2b3883d1146)) (q (w 0x22641c1879f09f2 0xe5a41ecb43113a 0x61a5a1c6b50e8e 0x25ec5bc4b7b827a) (w 0x11243fe841f16f3 0x182c44e85dd0ace 0x1b0c41e8a8f113e 0x22641c1879f09f2)))))) (q (q (q (q (q (w 0x2df65be8686974f 0x2e9c4518bcf8ca6 0x1b0c41e8a8f0c16 0x22641c1879f09f2) (w 0x20f623184ba8d87 0x28c25d3c33f06cd 0x1af43134be9867e 0x14c428d46bd86d6)) (q (w 0x190c5164beb828a 0x2b1c3614a2d8c82 0x253606e894c97db 0x27bc41f8bcd1145) (w 0x2f3636188990a8a 0x2fbe0c7893f06d5 0x2fba5f8c2e30d19 0x113444f86e30e66))) (q (q (w 0x207a5f9c6c3089e 0x6cc0d887fd0f62 0x190c298876e8f63 0x146a3b7c83f0ce6) (w 0x2c7c5e08a1d0a5a 0xb8c101452d828a 0x1ec4296883e85c7 0x159a5e0c89308da)) (q (w 0x2fb44508bcd17e6 0x2fb60d98bee979b 0x2fbe09e82a9065d 0x14625f9c7c50ee5) (w 0x33c0764b0b9616 0x13025fac17d02f2 0x130c5704bf788f2 0x2b9a5fdc8a117f3)))) (q (q (q (w 0xb8c3464ae787aa 0xff42b542e38d0e 0x226454186c30a86 0x228c361854306fa) (w 0x17ba5fdcbcd17f6 0x175c5fec5d1048e 0x28f644c8a3c97ff 0x2c8e2908b230d19)) (q (w 0x1ad2516ca2d12fd 0x147c0288c018186 0x1ad2601c3d50baa 0x18fc0628aeb174a) (w 0x28b42ed8c0303c6 0x148c39f87410f22 0xe1c1c785210a4a 0x12a42558559071a))) (q (q (w 0x287454387550f12 0x2c7c4cf87630f8a 0x225c44f84290fda 0x11b4448885b111e) (w 0x1d02602c893174b 0xe1c1c785251806 0x2a1c25484ab0a32 0x1fb458f8763143a)) (q (w 0xe0c44e847d07aa 0x22642ed85f70be2 0x300e42d888f112e 0x11b460185211459) (w 0x300e44a88911142 0x12a428c840b0ab1 0x267c3b18a1d0f12 0x301460187ed163e))))) (q (q (q (q (w 0x224444a889308da 0x7c1cc4c039142 0x10a420a8941180b 0xcdc121831e980f) (w 0x2b6c34581cf111a 0x216c44b86410c8e 0x144431c4adb8a42 0x14540f18adb1813)) (q (w 0x1d143c88c0707aa 0x16c42d786e10e7e 0x225c31086250b4a 0x10a42918525111e) (w 0x1fb43e286e30d82 0x25ec3db899f0eaa 0x2b6c2ed8a2c95b7 0x302e290849f1142))) (q (q (w 0x176c2e8857116dd 0x28b44504c0d87aa 0x303444e4a2d8a42 0x2a1c5168c0f8be2) (w 0x2254605889f163e 0x25f2516cc031122 0x18cc4bf4c038852 0x11a439d87af17fe)) (q (w 0x2c7c54383d515ce 0x2ffc300889c97ff 0x1e242ac84250842 0x302e4478897133e) (w 0x28b44508c03113e 0x28b64518891112a 0xf54608c5710ba1 0x176c2f8889d1827)))) (q (q (q (w 0x1484538868c982b 0x104c2b88c04982f 0x22741ea85d1082a 0x176c56d889f0be2) (w 0x1ccc5438755182e 0x22843718b1f133e 0x154c2a886e10e8a 0x136c44788970a4a)) (q (w 0x306645084d5099a 0x12c00f86b50e8d 0x250420a8c0708e6 0x306e21485190a3a) (w 0x15262a4854b0705 0x267c3c4842916a1 0x22742318ae696a3 0x227c30186011672))) (q (q (w 0x224460c889116a2 0x6042ae4c1d949a 0x1d543c4851d082a 0xf5458f899f143a) (w 0x25042c68620983f 0x1d543db85d1180e 0x2c7c4cf897b150e 0x225460e8a2c9843)) (q (w 0x1adc3d94a2d9146 0x10a4261897c983b 0x2b6a4bec895113e 0x228444a84c3174a) (w 0xb8a56dc891113e 0x2b6c2ed8b65092a 0x22444be8521112a 0x2a1c606497d9146))))))) (q (q (q (q (q (q (w 0x2b6e2f8889d163e 0x2b325b2c6171815 0x5245874acd8926 0x2d9444a4ba5827a) (w 0x25f444884c31142 0x2b341714b65945a 0x2d942908adb1817 0x228c4488a2d12fa)) (q (w 0x28b657a851e92fb 0x105420987451809 0x2b6e26d85510dc2 0x11b45b2c1530a3d) (w 0x10942108bfe981b 0x6b41b34bff8ab2 0x30963218b269847 0x78a613c5b10cc5))) (q (q (w 0xb2c31d86630b4a 0x1cfc3c88c27039e 0x19ec33f85e90bce 0x25a450484db09aa) (w 0x1fb458f8c030f8a 0x177433d4c278c86 0x149c3218c271853 0x2b6a613cb1f1412)) (q (w 0x18e44bf846d0a22 0x1e440e781e30c8e 0x16c42d7828d0e7e 0x10a431086250b4a) (w 0x1fb43e2899f0eaa 0x148c29286931496 0x153c204897c9857 0x223c42d88a1184e)))) (q (q (q (w 0x118c25b497d912e 0x228a617c385185b 0x223c42d8c271832 0x30665a888a1112e) (w 0xde417185db1855 0x228c5a8852112fa 0x223c42d88a1184e 0x8240e74c27912e)) (q (w 0x196c2ca86270c8e 0x301c2f085a50ae2 0x25a43eb84291842 0x301e3498a4b0fda) (w 0x12ac28f804b1801 0x105400f8c0708da 0x306461383d51282 0x1b8439f87410e8a))) (q (q (w 0xeac5a885250a46 0x1d543b3877712fa 0x223c44b8429133e 0x11e24bec8a110b6) (w 0x2d4625f84b701ae 0x2274600c601113d 0x106404586b4980f 0x223c25b838502a2)) (q (w 0xf5428e875510b6 0x11cc231899f0eee 0x307c210874115ce 0x293426d84d5180e) (w 0x25f444788970986 0x2b845ff4c079142 0x1e246038601113a 0x22844478897133e))))) (q (q (q (q (w 0x2b6a5ffc97d113e 0x17c460a889d07aa 0x148c292888f112e 0x2b6e26685271146) (w 0x154c2938c171145 0x1d543998a8715b6 0x22844cf86e3163e 0x2b6e4be889f17fe)) (q (w 0x2ce2603cc0f1145 0x1a1c1bc8acd091e 0x226460386031506 0x2dba603c8a30812) (w 0x224c23684a9071a 0x2c7c3b38a87180e 0x2ffc2938521133e 0x25f656d897d113e))) (q (q (w 0x2b6e20a8c050825 0x104a5b7c117097d 0x1ad25ffc3f107da 0x105c209804f0036) (w 0x301e1ab8a3c980b 0x217642e81151635 0x2d6a58dc0f1030d 0x2d6e310862707ea)) (q (w 0xe1425f4c0f8b4a 0xfd41f685d0982b 0x1cf639e87ae982f 0x8fa60cc6431851) (w 0x12fa60fc33506a6 0xb5c1624c21874a 0x30a619a8331184f 0xcc2615c9d9030d)))) (q (q (q (w 0x30ce11e8c3182b6 0x180444f875f17f5 0x11b4450897d112a 0x2af42b5475f9126) (w 0x1ec4564875e986b 0x25f444a889308da 0x190c5d6883f1142 0x2284449846d1146)) (q (w 0x146c18a867e8ebf 0x1f1450e8a090c7a 0x1d7c29087ed163e 0x228c321889308da) (w 0xf545b2475f9142 0x287461bc46d175b 0x224c3af889d163e 0x176c318475f911a))) (q (q (w 0x22843d8876e9873 0x224c236897d112a 0x1ec61c684a88edf 0x25f444a876f17f5) (w 0x3745794c3b9146 0x2b24290896695e7 0x11b431e82a90ede 0x224c4be88951876)) (q (w 0x28743f687c50ebe 0x228c3218b1f1412 0x24fc519475f9142 0x63c0d881b5107e) (w 0x20fc51b8b588edf 0x20fc0d38b8492cf 0x259c5a34b598ffa 0xa340e7496796b2)))))) (q (q (q (q (q (w 0x259e5f68966968f 0x2d6621185e70c41 0x2e1661a84e70ad1 0x159c229844d0d85) (w 0x227c4b3856897db 0x1b8c3998bf917da 0x2284451897d112a 0xde41dc8b5097db)) (q (w 0x2fec27689d29877 0xde41ce8b50987b 0x30e62d18c38987f 0xdac331867b04fa) (w 0x2c7c39989691412 0x63c2b286e30fda 0x25f444a875f187a 0x148445088a30c86))) (q (q (w 0x310661d856c987b 0x19fc51b85450f3e 0x2fe43998a0912ce 0x30f444f86e3163e) (w 0x22843218bed0a42 0x25f444a875f1146 0x1e7e078883c8ebf 0x259e15484630c79)) (q (w 0x310251bcac917f5 0x20fc4f3889309da 0x28dc29089ef0a8e 0x25f444a875f1132) (w 0x1cfc3238b4693cf 0x16bc535897f06d6 0x223c44b8a5b0b62 0x25a44bd818f10b6)))) (q (q (q (w 0x28de37187330fda 0x1f8e3f689690fc5 0x1d7c44c85f71505 0x130c51b4a6b86fa) (w 0xfa45e68a6b113e 0x22844be88950d86 0x225c5e04a3793ce 0x22844be889510b6)) (q (w 0x159a535c9e7031e 0x28dc53584ed1876 0x2dca51bc97d112a 0x28dc2a3883f0a42) (w 0x29ae3af897d112a 0x216c44b846d0a59 0x2baa296c8a1031e 0x61c234847301ee))) (q (q (w 0x207c0a2851b0a3a 0x63c42d8897036a 0x10b41498626968f 0x226c2d28b470ffa) (w 0x292c2968893187e 0x267c34986bf0eee 0x29ac44e8601113e 0x151c2b183ab107e)) (q (w 0x279c51b852113de 0x25f444a875f1132 0x29dc1b3452d9142 0x1bc4117475f92fe) (w 0xe7c25f497d8dba 0x28de5ef85b493cf 0xb1a535c5f70d0d 0x12ba163c2fb05aa))))) (q (q (q (q (w 0xe0a238c4710202 0x308253bc4f309d2 0x13f41c14b738236 0x130c57144fd8a0a) (w 0x2f0624c8ab28a0b 0x252624983fb1291 0x2f361bc85bf1565 0x19c432a83091479)) (q (w 0x132c40f8b5b0b46 0x15742af8485099e 0x2d6e339888f112e 0x70a51bc20f146d) (w 0x1684018821105f2 0x130c4b94031897e 0x1acc37641c38852 0xe7401846ed83ea))) (q (q (w 0x17d41a9868c873b 0x19541a7868a92e7 0xcc406c82c497db 0x1bbc1164bf9865a) (w 0x1f1431c4bfb8d62 0x30f62b88c218fda 0x180444f84290fcd 0x25023f3c8951146)) (q (w 0x118c28b84b7070a 0x310e16182fa9883 0x118c25e4c458232 0x17d41ac868c988f) (w 0x1a2c56b8c069893 0xbfc1818a3c980f 0x163c31d4c4b8bea 0xa341b381cf0596)))) (q (q (q (w 0x1cfc184881f035a 0x2c3431286211116 0x223c44b85db1896 0x180444f820710b6) (w 0xcdc0d083668b1f 0x227c214858f0d1a 0x190432a8a3d0c02 0x14a441f8c49180e)) (q (w 0x225429085250a46 0x1edc39487e70a5a 0x1fb43e289d712f6 0x30022c7c6091136) (w 0xef45a847e78852 0x227c2148b529803 0x22544bd858f0c02 0xde41be86c28b1f))) (q (q (w 0x12bc0628c0496a7 0x1e443c9873f070e 0xba41eb86ec980f 0x104c06282090042) (w 0x78c1c684af0b2e 0x19d431c863d180e 0x20fc5aa86270c42 0x225c290852b0a62)) (q (w 0x2d64236885b111e 0x1dbc264881e8ddb 0x107c213856d0e82 0x105a3b7c88f112e) (w 0x8435a876f030a 0x12a425785970186 0x14c304889b071a 0x2d64376851b0a32))))))))) (q (q (q (q (q (q (q (q (w 0x1d9c3bb87d70f8a 0x267c3f687b70eaa 0x2acc44f85a312f6 0x216c44788990c02) (w 0x163c5a9852d0b96 0xe9a2cbc46d1146 0x2d4c2dc8b5f1532 0x76432c46ed877a)) (q (w 0x182459d876f8b8e 0x2acc5a883bd0dda 0x102444c85971126 0x165e2c78b530a5a) (w 0x1bb640f80fd1115 0x28f25acc30705fe 0x17cc2fa86c30b8a 0x26f41e685d88b8b))) (q (q (w 0x2b5c2908a3d0a32 0x2d642e2866b0d0e 0xc2437645c588da 0xf3428f46ed8606) (w 0x20fc44685d90292 0x1a34624897304a2 0x2e9441f4c078bea 0x14842a386850a36)) (q (w 0xaa43768a3d180e 0x2d6433886410c7a 0x1f1425785c508da 0x267c3f687670eee) (w 0x182444d8575071a 0x165c296858f08da 0x1a340c78a708aeb 0x1b0c4f785f3158e)))) (q (q (q (w 0x10b43a945c59132 0x63c41f8b470ffa 0x2cf42b685210a8e 0x1ddc2e283ab1876) (w 0x25ec4cf87290d7e 0x227c29685751126 0x15d62c785970c02 0x10a42ee86330d55)) (q (w 0x2b9c1ea889f16ea 0x1cda2c7c89d0a4e 0xe441c480510bc6 0x15c42c985d70ba2) (w 0x2c1c2c785b91136 0x11cc3bb87d7150e 0x267c3f68b1f08d2 0x216c447889715ce))) (q (q (w 0x149c44e83d50a5a 0x17ac44f458f8b46 0xde4320867b0bba 0x1f7c4498ab30ce2) (w 0x2b9c4bd846308da 0x227429684091132 0x2254451858f0a4e 0xd6451e458f8aea)) (q (w 0x14a441f868d06ae 0xebc60d45978a42 0x165c5738c0308da 0x10a44a086210bb6) (w 0x162c2dc85bd113e 0xf54296885b111e 0x1edc2d1858f112a 0x267c3bb875512f6))))) (q (q (q (q (w 0x1ad22e2c575113a 0x2234516822b08e6 0x14942918b230e82 0x175c42d888f112e) (w 0x8b22f5c5d10bb6 0x14435986f302a6 0x17ac573851d08e6 0x17441c88389048e)) (q (w 0x226c2b885930bae 0x1f5c3e28a870b8a 0x267c3f68b1f0eee 0x22741ea885b111e) (w 0x168c2c788950aea 0x147462085188b8b 0x18841d88a368d57 0x227c21489410c4a))) (q (q (w 0x223c44b85db0c06 0x2ec2376c58b0cba 0x8442d04753883e 0x227c4a083850b2e) (w 0x148c29286ed0c06 0xc14611881e8b2f 0x18ec18982b71116 0x2c8c44686710c82)) (q (w 0x15c42e885d70bb6 0x1f1454385971136 0x2c7c39487b70eaa 0x7244bd899f0fda) (w 0x22542ba889d07aa 0x163e2e2852d0b1e 0x224c3558603113d 0x2b9c3aa877708da)))) (q (q (q (w 0x15d444e83d5133e 0x22322cbc58f112a 0x18ec1548319066a 0x4f410e86710c82) (w 0x1f14543851d0bae 0x267c3f68b1f0eee 0x163c2cb889b0ae2 0x22741ea852d0b8a)) (q (w 0x14c45c843198aea 0x18cc33d458f8a42 0x1f7c310858f15ce 0xf544bd8b750f6e) (w 0x227444f85dd0632 0x2acc2d185b90aea 0xc645a9852d1132 0x2d44449458f9146))) (q (q (w 0x2afa2cbc385071a 0x1f5c2cb85930b46 0x163c44d85710fda 0x2d4c2968575113a) (w 0x2d54565458f8632 0x159c227893e8b8b 0x11b428f85c50c4e 0x1b0c2ba889d07aa)) (q (w 0xc6444c858f13de 0x2cf43a98b508b8b 0x1d543bb85c51126 0x14b44bd899f0f6e) (w 0x2d4c2ba889d07aa 0xc6444c858f13de 0x168c2dc85bb113e 0xc5458745c58a5a)))))) (q (q (q (q (q (w 0x15a40c78367066e 0x18f4290813d0552 0x19042368ae70a3e 0x1ddc4bd87290ce2) (w 0x17144cf87ed0f8a 0x15d444e83d50632 0x2cb459e46ab8a5a 0x30fc01889ef070a)) (q (w 0x267c3aa86ab1126 0x22741ea81c91132 0xc642e2858f0aea 0x1cf42f740318a5a) (w 0xfcc30c824716ba 0x164c2e885d7076a 0x1d543eb8a870826 0x165c4cf87ed163e))) (q (q (w 0x19cc018889b0ae2 0xf5418c8b530b1e 0x197444b8575113a 0x11a45d740318a5a) (w 0x14a4624883e8633 0x70c44f45758a42 0x25ec3c180310c06 0x6b42ad41c3912a)) (q (w 0x165e23687b08b1f 0x22543f381ad0abd 0x13dc40f897b0f06 0x267c3b385971126) (w 0x14b426181c31136 0x6b43da45c58062 0x224c27b881f112a 0x130c4cf87670b2e)))) (q (q (q (w 0x70c44d80310a5a 0x1e0c2c788948d57 0x163e27b881f12f6 0x267c3b385971126) (w 0xc426181c31136 0xe242f546ed8a5a 0x1cf62b883d50722 0x1664212801d0bd5)) (q (w 0x1bb439e84130832 0xf542b886ab1146 0x1f1454385c5113a 0x2c7c3aa87770fae) (w 0x70c44d899f0fda 0x140c5e941c3912a 0x70c277889308da 0x165a018c0310a5a))) (q (q (w 0x1f143f641c38fe2 0x207c2368bd08a5b 0x171627785031126 0x1a2a355c29f0c61) (w 0x3e40c346ed84be 0x1d4e2148be68e7b 0x1a223f3c06d0165 0x5fc28d47f18bf2)) (q (w 0x1d9c3bb888d8956 0x25061fc8686927f 0x2b8a2c7c4c30b1d 0x24fe236899f127e) (w 0x130c44a858f1126 0x27ae10489ea8b1f 0xfac12286490c96 0x19ec3118b0d0c42))))) (q (q (q (q (w 0x17745ba85950ba6 0x226c44f8ba10ae2 0x182c3078605113a 0x1edc3ef87d7150e) (w 0x225c4bd87ed163e 0xc4448885b111e 0x54c28d4a2d8b46 0xa5436d8700946f)) (q (w 0x28b651688a28e03 0x182c3028ba31139 0x22444bd87df0cf6 0x19c432088a30062) (w 0x194c55b4a2d945a 0x6845714acb86f2 0x187e30f836a961f 0x2c3c272819b0aba))) (q (q (w 0x18e423486e10ed6 0x2adc2d383e90c82 0xe141cd85930706 0x227c2b88acb16a2) (w 0x183c302889d1136 0x1e0c3eb87c50c16 0x22644bd87ed0e52 0xc4448888f112e)) (q (w 0x163c516849f0cba 0x1d241ee45a7912a 0xe4c2c943dd941a 0x32433886a90b46) (w 0x15c431c863f0c82 0x18fc16686508e93 0x1d245064a2d8c72 0x183c44e889b07a6)))) (q (q (q (w 0x146428d80530c16 0x13143bb87d70f8a 0x24fc4cf87ed0996 0x224442d888f112e) (w 0x5ca3a4c46d0062 0x224a587c1af00da 0x163c44a85a70e92 0x169e5e783828b1f)) (q (w 0x222c02482b90d69 0x45c42e87470c7e 0x12dc25f839508c6 0x16541c283af004a) (w 0x224c42d888f0b26 0x217606a832e8e93 0x12ac2548023072d 0x2cb60a9818c9647))) (q (q (w 0x24fe4498a4d127d 0x2d1e018860b1121 0xe0c5aac5f305c5 0x2e46321866296b3) (w 0x2e8e1bc839b16a1 0x2e96018860f1121 0x156a06fc0e501bd 0x1d141ca40e58faa)) (q (w 0x19142ca86e1004a 0x2d8c2d28433085e 0x223c44b889f13fe 0x1fb43eb889b0062) (w 0xc444885590c0a 0x226c4bd87830ae2 0x1a2a3eac49f1142 0x2c6c246848f1642))))))) (q (q (q (q (q (q (w 0x228c5a884bf096e 0x169460c83850e92 0x15c4018889f13fe 0x267c35f897b0fbe) (w 0x226c3f687c50fae 0x137c40f84c3093e 0x2c6e58d84ba8e93 0x22443ea86050e91)) (q (w 0x199a3a4c8a10062 0x1f4c44f87d58b4a 0x24fa590c89b12f6 0x1d123a4c89d0e92) (w 0x2e943a4493f8dc2 0x163e2c78895168e 0x1d2614682910d6d 0x7ae2d681eb0b29))) (q (q (w 0x1aa25b1c1090315 0x141a5d7c6b10192 0xaf25d8c37706fa 0xaa431f4bcf8e0e) (w 0x2f4e39f87cc97a3 0x175a5f3c3b50b25 0x149c4514c038456 0x2c12603c8950b1e)) (q (w 0x164a582c0db01a6 0x17ac30c8595004a 0x2c8451685110ba2 0x1ddc44d86730ae2) (w 0x2c7c3e18a87133e 0x1cfc3e687ed0fae 0x223c44b889f0866 0x163c44a85250a46)))) (q (q (q (w 0x17ac305889c8bd7 0x301c4bd87830abe 0x18140188891112a 0x17ae0188891174a) (w 0x18e423185131635 0x22842d186710c82 0x130c2c789ff0b26 0x1f0c4cf86bf0ae2)) (q (w 0x226c3f687d7163e 0x16946168a2c93ff 0x1f341ca80250b2a 0xebc506873f0e72) (w 0x225c44f89ff070a 0x14946038673111e 0x224c44a858f0a46 0x1f0c2b884c30062))) (q (q (w 0x226c3f687d7163e 0x2d1c44e860f0c0a 0x27fe01888910bd6 0xb8a58dc7670f91) (w 0x2d6a171c37d0bee 0x227c4bd87830f6e 0x22442e585750c0a 0x163c44a8c070062)) (q (w 0x2c7c3e18a2c8aeb 0x226c2ba889d0ae2 0x132c39f87cd174a 0x130c2a884cd149a) (w 0x27fc24f846d0bd6 0x223c44b85250a46 0x301c339858f112a 0x163e5e98a2c8aeb))))) (q (q (q (q (w 0x199a2f5c37d0bf9 0x25a4394855f0c3e 0x267c3f6897b0f12 0x1f3623684aa8c3f) (w 0x15d644a81a10ae9 0x27ca4ffc46d0951 0x11b458a49f38c86 0x277c18f4a2d81f6)) (q (w 0x192407a8736949b 0x18e425580230716 0x224c40f846d13fe 0x225c26184ef0a06) (w 0x27aa07ac85b111e 0xb441228649075a 0x18842c985950c46 0x14842d18ba10cf6))) (q (q (w 0x174c07a8567157e 0x282452583db07a6 0x1d9c3eb87c5150e 0x1fb458f869316ea) (w 0x223c44b8571133e 0x15d45a9816110b6 0x1774307889b1132 0x181444f860b113a)) (q (w 0x3d645180311122 0x190c60c8c0916e9 0x1f14302889f0ae2 0x228458f8a090fda) (w 0x2274307889b01ea 0x228c01888910c16 0x130c2e2857481eb 0x17164f78b5887a7)))) (q (q (q (w 0x1fb444d89690fa9 0x227c1e988a10c1e 0x181426180311122 0x1d021e9c0311122) (w 0xb343eac2bd0e16 0x14845d18bb290b7 0x159c2a3883f13de 0x22645a9816107a6)) (q (w 0x3d42ba80311122 0x3d633586888063 0xc21e9c6a71129 0x1a9401845758d36) (w 0x15ac27f89ee912b 0x1a0c33848978ada 0x14fc3178686962b 0x2c8644c8abd0ca6))) (q (q (w 0x19c23d4c7550f51 0x226455e86531642 0x5145928b8c9643 0x19045f28760968f) (w 0x227434385970ae2 0x180c30085f71136 0x224c23686a5113e 0x225c55584ef0ac6)) (q (w 0x15d445180311132 0x1a8445045638986 0xf4c2b1803116a7 0x6da2b1c8910062) (w 0xa7c44984bb025e 0x2c2c51e846308da 0x1a0c31885710426 0x19c41ea86410caa)))))) (q (q (q (q (q (w 0x18042df889b113a 0x15b444a889f0c06 0x151c44c89ef0a42 0x15d445185630ace) (w 0x158e448803107a6 0x1fc0a28b2515fd 0xc42b18b52912b 0x226e360831e8ac7)) (q (w 0x158451ec6a5113d 0x15d445180311132 0x2c9638c82f08ac3 0x15d44518b211479) (w 0xc41e985630ac2 0x15a40c78b9c947b 0x14fc3fe868d07aa 0x2af422c8629113a))) (q (q (w 0x228434e889f0c02 0x15d44518561147a 0x22441e98563083e 0x227a1e9c0311132) (w 0xf4c01886a50c0a 0xf4e21f8aaa8063 0x47a2b0c25b0d11 0x52428d411f81a6)) (q (w 0x15d61d184be8ac7 0x2102319c6330b25 0x149c29488bb06aa 0x226611c83308ffb) (w 0x12fa44ec21d04e1 0x16c45ed48a389e2 0x190c45c4a3d8b5e 0x52c0a786b49643)))) (q (q (q (w 0x2d661a2836696a7 0x2d6e13f82810d61 0x2dd60a681510d65 0x2e762a285410705) (w 0xd9a5d0c3f30bdd 0xa040e74ba58672 0xcf45cc4bb384fe 0x444304b9992f6)) (q (w 0x18e25e9c8b10026 0x345e94bdb8c86 0x2f961aa833097a7 0x27e2603c04f0e95) (w 0xde428649f981f6 0x22c45e945098a12 0x2f4e224856a8a1b 0x5da604c7670f99))) (q (q (w 0x1a9c4cf4c1b82b2 0x39e0738c1a985b 0x1cb614385a50e59 0x33e0bc80cf02f9) (w 0x306e04c809510c1 0x310619880d90659 0x19c2625c1450311 0x1dbc55b4bc19782)) (q (w 0x176c2e9476f9566 0x313616d82c49567 0x266654d82271331 0xda2627caf71229) (w 0x3540e34a7394e6 0x314e1228a6698a3 0xbb262ac2391851 0x122c25f4c57856e))))) (q (q (q (q (w 0x20221d1c3a31552 0xa1c14289110896 0x29e653c831c98b3 0x299a62dc205058d) (w 0x18f262ec1f103d2 0x24fc1ca4c5f856e 0x1bfc137493f86da 0x318e307891898c3)) (q (w 0x31961b9857b14cd 0x319e1e383bd097d 0x31a6394870f05d9 0x31ae17682670635) (w 0x3052636c1ef03c5 0x307c1974c158986 0x31be0f7890c983f 0x31c62b6854102c1))) (q (q (w 0x2ab22fdc5fb0d19 0x1e943384aad83ca 0xea61dd83a88f4b 0x2012639c5710c75) (w 0x105a63ac08f00fa 0x23c5244c77871a 0x31be63788ac98f3 0x211a63dc1090955)) (q (w 0x215263ec8bf0286 0x215263fc8cd0286 0x4245774c81828a 0x3216352893a9907) (w 0x1062643c4290829 0x3226479892d071a 0x1b8a58bc6a3162d 0x322e19f8a8d951a)))) (q (q (q (w 0x323611686b30de5 0x231c008800d10c9 0x324626689dc991f 0xcaa647c013191d) (w 0x8e40e2432b858a 0x1d363a684149927 0x1a3434484990405 0x3960728664992b)) (q (w 0x324264bc2dd0659 0xd4c5fc4c9188da 0x1c4e38982029933 0x72201ec03d0275) (w 0x11e264dc5a10c12 0x327625f83a706f2 0x15da16ac2d5192d 0x10dc47945778e26))) (q (q (w 0x14a442c47138856 0x2b0464e4c978a4e 0x327e0ff82c6993b 0x328646185291085) (w 0x104a651c611152d 0xf5420a4ca587aa 0xe145dd8774994f 0x7fc17d4bbb8a32)) (q (w 0x32ae23c84ba9953 0x191c44388851261 0x1532656c57d0c86 0x22a22a6c569158e) (w 0x15c44594caf871a 0x32ce12783309963 0x32d61eb83cf159d 0xcb265bc4010bf9)))))))) (q (q (q (q (q (q (q (w 0x325c5274cb9869e 0x1a2465b868a949f 0x32ee2618568996f 0x25c13d4cbd8a42) (w 0xd920fec29b03fa 0x11541c14c6998d2 0x10a42ae4cbf889e 0x330e2d286229983)) (q (w 0x10409d4cc5850e 0x17c45f88a7a998f 0x33262df863097e3 0x172631886030b91) (w 0x332e32a834f0d11 0x2cd2666c7c50c7d 0xd540db4b358d4e 0x159a667c68b0612))) (q (q (w 0x334e3298cd1957a 0xe0a66ac3d50a39 0x9f44b14cd788ae 0x1e563ca859299b3) (w 0x11e45a8800b074d 0x337611385d299b7 0x58a66fc5210d19 0x1a9c4f24ce180ce)) (q (w 0x15241ac869093cb 0x33963538b8e99c7 0x262434941ad835a 0x134c41149898ae2) (w 0x134c4154ce7919e 0x133c4894ce9899a 0x20a2674cce9106e 0x117a675c8f909be)))) (q (q (q (w 0x147a676c37906fa 0x33ac4824cef88da 0xf5449b4ce999d2 0x12dc1de8b3899d7) (w 0x33ce247847899e3 0xdf429f85fd0d21 0x33de1e2804499eb 0x1a3402c840500e5)) (q (w 0x274a67cc17702fa 0x31d267dc37715f6 0x18fa67ec44708b2 0x2c6e23687cd1636) (w 0x189239ec1910e79 0x1edc67fc5211516 0x22dc21488a89a03 0x3416553856c9a07))) (q (q (w 0x1ad2683c08f1151 0xa9a684c7410106 0x1a5c54d4d0b81b6 0x39e1a680e69537) (w 0x295a43ec01310f9 0x1a5c54a4a578d2a 0x32a608d8ca8952b 0x2f3261dc3c11875)) (q (w 0x6445cf4bcd86f6 0x343634a8b58973f 0x3302632c1c118c9 0x1a746624cc18d46) (w 0x308e3538c22998b 0x1d4a565c3811595 0xdbc1ee47538d46 0x32360de8c8c87bb))))) (q (q (q (q (w 0x2cfa671c1df19c5 0x1a545704b3f8d3a 0x1cae34d872a95c3 0x2d6251ec57d1479) (w 0x6ec62e4b598d36 0x22162be888498bb 0x21e2656c6451959 0x1a8c58648798d2a)) (q (w 0x343e2798ba2961b 0x3062651c6131945 0x3c62a4c198d3a 0x3446352899a98ab) (w 0x322a5f4c69b17d1 0x1a943964c8b8d36 0x266634b89988e5b 0x17f2607c69d181d))) (q (q (w 0x1b1c04845fd84aa 0x231c6474d138d5e 0x34561a4872a991f 0x7d268bc5710b29) (w 0x118c54b4d19804a 0x23dc1c689309a37 0x24c42d2893c9a3b 0x123422f85669a3f)) (q (w 0x7d2690c37906fa 0x10b44744d238dd2 0x3a40be4d259012 0x24ac2d289349a4f) (w 0x44009878a9a53 0x23e2695c925001a 0xf5428f4d2d8f9a 0x34c632189069a5f)))) (q (q (q (w 0x12ea699c3d50bad 0x2c0ae4d35891e 0xf261e480469a6f 0x18e269cc5f90d19) (w 0x15dc3f84d3b88da 0x151455345778bf2 0x249432189289a7b 0x1e2c32189e89a7f)) (q (w 0x34fc00680110026 0x350617a832c9a7f 0xafc43e4d4384f6 0x351e321893a9a8b) (w 0x57236fc6df0e45 0x1c8e620833100ce 0x2d226a4c0fb0f99 0x12643b74d4b8ae2))) (q (q (w 0x35362d286628edf 0x4fe0a0813f0d69 0x15720a0c0f70d69 0xd446a24d4f886e) (w 0x2ac26a8c3350662 0x1d243a04d53879a 0x355e101868a9aab 0x12ec26083bb153d)) (q (w 0x32542f58202953f 0x32dc17085eb996e 0x17ac12d8c949ab3 0x1e6623687989ab7) (w 0x295a6aec2bf0bd5 0xcba3f5c6950fd6 0x1d5420c4d5f869e 0x4c40e4d61933e)))))) (q (q (q (q (q (w 0x20bc006882f0022 0x44006878e9ac7 0x26aa6b2c91d0026 0x8cc6204d678db2) (w 0x4c00681c49ad3 0x4400688689ad7 0x22a26b6c8ed0026 0x26ba6b7c8ef03de)) (q (w 0xf544744d718dfe 0x35d64f785689ae7 0x7bc66e8a8905d9 0x2f7a544c2b70ae2) (w 0x83c2db83ef0906 0x175c31f863b0762 0x2a2413785950b32 0x261c4f88571044e))) (q (q (w 0x1c443e187151502 0x1c460f782b705da 0x20a238ac6070061 0x22d2544c10901f2) (w 0x26025efc8a5044e 0x14a44384d778d3e 0x344384d798f02 0x1ca6bdc0110026)) (q (w 0x1ce0be817700b2 0x315a6bec69f1309 0x1fc20b4d7f9342 0x360e0a288429b03) (w 0x3ec4604d8582a6 0x3ec4554d879046 0x22a26c4ca891042 0x26aa6c5c8b5194e)))) (q (q (q (w 0x524d1c2711346 0x242c6bd4d8d8022 0x4c00687269af7 0x315a6c7c9190022) (w 0x1bf420a4d9183de 0x318437146fd84e2 0x22e40f7892e98c3 0x365634b86929b27)) (q (w 0xe346cbc08f0831 0x366e08482f09b33 0x9cc137804d18a5 0x36760a1873c98a7) (w 0x1eee14387bb1989 0xd9a6cfc28706d1 0x19545154da18332 0x23c4744da393ca))) (q (q (w 0x2cb60478b2c9b4b 0x20aa6d3c3b70b65 0x20c3594da98332 0xa1403e89649b57) (w 0x317e2368c5e9b5b 0x36be2c485850ce1 0x10541c683d51255 0x7bc4954db1882e)) (q (w 0x36ce13989af116a 0xa8a6dac573126d 0x1a8449c4db78426 0x8541514db98d4a) (w 0x20c26ddc0b9016a 0xc246b64dbd8332 0x12542854dbf860e 0x2abe0ee8aae8a17))))) (q (q (q (q (w 0x2c4a526ca4d0a39 0x6226e0c8ab1b12 0x37160a98dc380fa 0x2e0a6e3c5330e7d) (w 0x14cc3a04b83868a 0x136c58c45338a6e 0x371e29b8dc69633 0xcba6e4c2871125)) (q (w 0x840fb4dcb8582 0x373e0ac89c89b9b 0x374633186770c45 0x16945a48d190b29) (w 0x1ac437381f69a33 0x17b61fa85ec83ef 0x1aa26e9ca810ba5 0x374c6ca4dd5829e))) (q (q (w 0x226c3714d958bba 0x375e0d089ca9137 0x21b26ecc3eb0e81 0x11242b64ddb80da) (w 0x377e0a98b2e9bbb 0x22ac15b833f0d36 0x15a42a08cbe9bc3 0x2e5457d8de38ada)) (q (w 0x379e40388491bcb 0x23e26f0cde11181 0x6840ce81931bce 0x66441488fd031e) (w 0x377e15b8dde9bcf 0x1dc6f4c1e504f5 0x37b629d89809bd7 0x2bea6f7c1050d51)))) (q (q (q (w 0x149c6154df1887e 0x337a6f9c69902a6 0x1e24312855d0bb6 0x337e39787311496) (w 0x2ea6aac42f1aa9 0x5842b34df58082 0x37e629485629bef 0x19426fdc6a71461)) (q (w 0x1b9c35846518906 0x37fe6ef88aa9bfb 0x1a94700c6071205 0x37fe4608dff1c07) (w 0x38162b8861111fd 0x3814703c60d1201 0x190458f87c30c76 0xcdc45582b70d16))) (q (q (w 0x23046f089071c06 0xadc4604dff9bfe 0x54c6e04e099156 0x1c5c35f895e9b83) (w 0xfac39b471794de 0x4140278e0b88fe 0x146c2ad855d01fe 0x1e244af89ab16ae)) (q (w 0xc7438f86bf0eee 0xeac47c81530d4e 0x23ec46a85490a8e 0x1c7e290886b11fa) (w 0xd9a530c14314c1 0x1c7c4248a611c06 0x134705471f9156 0x156c2ae80ff020a))))))) (q (q (q (q (q (q (w 0x6241908b570a36 0x1c6c4ed8789030e 0x54c39487310d9e 0xc844ef8b5694c3) (w 0x414354804d009e 0x54c0c3818901fe 0x6bc22b8df49c07 0xa3c14888071206)) (q (w 0x62470180770d62 0x54c43588fb11aa 0xf5421d4df584fa 0x1d243ac822f051e) (w 0x1d0437086f3039e 0x15423f83eb0e7e 0x2d5c28d855b0aba 0x1c7450e87830642))) (q (q (w 0xdac6fa86d10d9e 0x23e40a986a714c2 0x21242a485470756 0x1c7c19d833d0672) (w 0x21ac47e88fb11aa 0x1c7e29082651156 0x156c19d847f13d5 0xdac1f5851b05d6)) (q (w 0x275c3c18da1174a 0x1b3c5308c2b143a 0x2b7c35386d10da6 0xeac47c815312be) (w 0x23ec46a85490a8e 0xbae290886b11fa 0xcf40a187fb1b39 0x20a46c482eb1092)))) (q (q (q (w 0x23047048dff0e3e 0x379c6f089071156 0x30d427c856885d7 0x1d660ab8b308e3f) (w 0x1a2a3fdc49702f9 0x13ec65f49eb892a 0x2cba530c5690ad6 0x1a746a64adf856e)) (q (w 0x36864ca895e9b3b 0x272a6f0c1050315 0x379c6fac33f0d36 0x16da6ffc8c1120e) (w 0x380e2ca85990762 0xbb2509ca1305d9 0x89c4804e0b83ce 0x52e0a58dd49c1b))) (q (q (w 0x3fc6f74dd58d62 0x383e293867e9bdf 0x1b8a546c2271519 0x2aac2b64b37966e) (w 0x38462a0854502c2 0x15ac2b685451555 0x1b8c38c8d908a8b 0x230270ac6a71c27)) (q (w 0x23e435388ab1afe 0xc6c13383649aff 0x2c7c371871d0e66 0x22ac4608d7f056e) (w 0x23e435382eb1126 0x385e39483649aff 0x194631d86510c7d 0x1adc38687cf03c6))))) (q (q (q (q (w 0x8943ac4e198d62 0x1f0c31f80c70d66 0x52c5984759963e 0x1c343ac81e3044e) (w 0x382c0f681cf0d62 0x1b8c39a871918ae 0x23ec46a8e15056e 0xbac44988ab10d6)) (q (w 0xce419d88f90d4e 0xbb23acc8c11afe 0x7bc17646f98df2 0x78c323863a9aff) (w 0x36aa70ac791039e 0x53c3594dab8112 0x1b8c38c82ec829f 0xa1c30089029c37))) (q (q (w 0x31a45098e0d1c3b 0x31a63508e129427 0x89410f86b31c29 0xbbc18e831b0186) (w 0x1ca4387871b0f82 0x23544808e1d06ca 0x7b4634886b11f6 0x2a343508a1303ce)) (q (w 0x224c48286a11c12 0x1f0646088ab05d6 0x1c340f1852d0c75 0x23ec37c81e70d62) (w 0x14b632086a110d6 0xbbc37ccdef0d61 0x14b411289a11c16 0x23544808e1d0d16)))) (q (q (q (w 0x31a4350886b11f6 0x11645c9452d8a8e 0x26863508e1a8e1b 0x1cd459880c3029d) (w 0x79c0e7886b11aa 0x14b411389a103da 0xcf419c88491c12 0x1a843e083370676)) (q (w 0x22ac460886b11f6 0x1d646ff82eb1126 0x1b640c6414f920a 0x89c30089008a5b) (w 0x1be23e0c71d0642 0x2cc42968225043e 0x23c43588fb11aa 0x315c0a981e711ce))) (q (q (w 0x6c44f686e30e32 0x1cd237cc2b711fa 0x212437c89a19b12 0xadc6ef833d0672) (w 0x180c47f46f99156 0xadc0a98a7903de 0x6646e04a139206 0x33f42b74a799052)) (q (w 0x1b442a381b10312 0xcf41b087c11092 0x29e428181531426 0xadc37c86a51206) (w 0xbac44988c11156 0x53e0a787591bfe 0x1392175c6a71bad 0x335a1b0c6e10ed6)))))) (q (q (q (q (q (w 0xa7c43644e588a2 0x1a9c4e546f98542 0x1dae2b88d948eb3 0x241c19f875911f1) (w 0x1f0647c81a11182 0x284e17082dd0d11 0x2e3a53cc5710c7d 0x43c4e44b9384fa)) (q (w 0xce46fe8d18821f 0xd9c2b88291051a 0x1fb439487d706d6 0x21ac47d88ff12f6) (w 0x2414353814f05ce 0x25ec4d94c699182 0x1b8a67ec6a719af 0x2be44cd4d199b42))) (q (q (w 0x33f26d0c9031b2b 0x30742f74cfd850e 0x370614389b2983b 0x28c26ebc3ef0bdd) (w 0x1ecc2f74ddf850e 0x175c35b8dff87de 0x19ac6714e0999ba 0x38362d289909c17)) (q (w 0x384e58f8a870bad 0x34044c04e1b8ae2 0x34066fd833712f6 0x240c47382870852) (w 0x1834300860b1126 0x31a44814dfb8d4e 0x31a644986070c22 0x386c35b8dff19b9)))) (q (q (q (w 0x9fc54382b10ae2 0x2a345188b1f0502 0x21ac47d88ff19fa 0x230411389050d4e) (w 0x180c6ef89029bff 0x37fe3538c691bfe 0x230470fc08f135d 0x2924010814a9c43)) (q (w 0x1afc04782750312 0x2d6c34989f1133e 0x27c430288e71c42 0x235467e86931206) (w 0x23e4353886b11f6 0x23041138339120a 0x24043398dff18d2 0x3402634c8f91bf6))) (q (q (w 0x1d6267ec4290d4e 0x1d02680c8f9066e 0x1a343a485db161a 0x14842428339182e) (w 0x26143ac87b7150e 0x25ec7028b1f1302 0x1a9c43588fb11aa 0x33f468088ff1182)) (q (w 0x184c48188e70852 0x37ec48086070c22 0x380a67ec7c111f2 0x37fe35b8d018f46) (w 0xaec15887d718ba 0x386c54687ed07b2 0x240c30288e70ae2 0x28c4143828104fe))))) (q (q (q (q (w 0x21ac47d88d511fe 0x89c634865d0d4e 0x24044608cfd1126 0xcdc47c87c11bf6) (w 0x177c242873698d3 0x33042af80c9076e 0xc6c18f86270c4a 0x23438d8a4b0f12)) (q (w 0x1ca43978731010e 0xa1c21483690dee 0x180c307890311ce 0x23ec46a833718d2) (w 0x224c11386a710d6 0x37ec48088c119fa 0x386a18dc8f90f82 0x239c460822707aa))) (q (q (w 0x240447f8da10c0a 0x10a466f899a8e37 0x183c48188e7050e 0x224c18d871b0c06) (w 0x23e43538dfb19fa 0xc6e47c81a10f82 0x151238dc08f1355 0x201c47384490366)) (q (w 0x54c0c48dc5011e 0x387466b472f91fa 0x212436c872e8f83 0xf5454246d9867a) (w 0x2a1668889028e5f 0x31a64838df51181 0x388266bcaab0ad1 0x24043718cdf8dfe)))) (q (q (w 0x1814300889311ce 0x33f648286a10c0e 0x176c6d0c5470d19 0x37ee19b88491b8b) (w 0x28c43db8b990c46 0x184447f897b0b4a 0x1f02710c9050d42 0x37ea3e0c9050d42)) (q (w 0x23fc3dd8a311732 0x1eee48286a10c1e 0x176c3978cdf0f55 0xcf442485470d1a) (w 0x1eec4738ddf066e 0x388444987c11202 0x24143508cfd1206 0x1eee4608c690636)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(22,824256598411174023),(24,1425454),(30,65289410570967669760229511),(33,954875282531164297),(50,1053937981860438171),(57,544755279439118145865691332752),(103,8117414157133615882380),(111,64383048328715367900954771),(114,38690090862204860565749792),(115,8117409665079062012051),(122,1139547610761994428),(135,64684283546847403920375894),(143,963855542610223238),(159,15089733908563463725062),(160,123615100178949695544115210),(165,14351864159359312551942),(167,117660227911766),(175,12483526811),(176,1026944424327389391),(214,6509953049),(225,576517383058546767),(226,94018043199622),(227,98416089710726),(228,1917155),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,194620672491619),(245,13208413748962376736809),(250,10846928735012546469894),(251,2069053383298060412922936460328966),(252,10847144912192706764806),(254,788223404620783751),(257,136355885252788),(258,126455515504774),(278,10994520702001000833034),(279,10994736874783114616842),(280,10994736881380184383498),(287,1053937981860438154),(294,2271899778577775247328590166507581),(338,131953275027600),(339,14832787602),(341,16616688732438838669006218255830958086),(346,8302007728900605739158),(350,11289668611578937106450),(354,100067639189650),(355,837770147146154130),(361,15385107008019447037972),(362,12550840490),(369,1139547061341618381),(373,794684),(396,30226208005707572233650182),(397,123159665131606),(405,56826413423925238221193362),(432,2434136767347830231678982132613144),(442,14794739153262386675778),(458,12027664488512367419398),(459,12027736546106405347334),(460,12027736550504451858438),(462,70126220951342823417389230),(465,968391031765778567),(468,1035947225669755014),(484,1049431082355728518),(489,9187505493132019638479),(494,262473514573395310948597170186),(560,1080987070167130256),(562,16617114722467984875198678134427828230),(568,188022327394323),(626,1085492868750647441),(638,1121521666105114777),(642,977351494393888800),(644,1117015867454570648),(645,9150688561780017922200),(646,819754099772031030),(662,70370489188366),(665,123315045737123898500644930),(674,9187505493131415257245),(676,1139536064882999453),(678,9298172441827256565916),(688,1139544858761240749),(689,1558296054108479517),(697,175930249535536),(698,972895730904776839),(699,9335169526508390088877),(711,61479310120979048118855463603131711554),(715,1540287703315832911),(718,1049465721267609810),(723,626472924366164552817562976456),(729,13282160193960348811304),(730,13282196222757367775272),(731,13282196226605859799080),(738,76473708734157127096631496),(739,1080992019110232232),(740,74962293209714411527602344),(757,76473708756678421285077164),(758,2515288693821595332952751874785324),(759,13429788193594314162220),(765,1139531665762648237),(766,1080994218401956011),(767,1135037413930401964),(783,4722911480553474293792),(793,13208395735113958842438),(808,112443752373287389384572978),(811,136355885293748),(812,138554908508340),(813,13872496542763753201752),(841,3473536),(852,14351864145614343323654),(853,8892393620597372199057),(854,14499438098204019736582),(855,14647012050793696149510),(856,14315123789751604543522),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,1878059875398402090),(861,231450889044006),(862,4722875446807511826464),(863,3514655),(864,3547451),(865,8301953677456122576942),(866,3186959),(868,3186967),(870,3514649),(871,3383583),(875,70370891898894),(876,5050877129009198459895207686430752),(877,14499591230488700059682),(878,14647165183078376472610),(879,11695686131284848214050),(880,14499591248083033849922),(881,3539072),(882,229255959691314),(883,3186983),(885,3285287),(886,1139544862049927341),(887,3186987),(890,3350827),(891,38687840053155602192662542),(892,8892294512816187121750),(893,2482304),(894,24181431311148993462222862),(895,3547439),(896,2271877479334687806636249575604240),(898,3186995),(901,3350835),(902,1085491220019650705),(903,3383607),(904,2434166483349566530422012729810991),(905,1080977166776803345),(906,1974318),(907,32439284269078),(908,3547447),(909,1288072928097067040),(910,3416379),(911,9187564041576979857568),(912,13208332681418425950255),(913,914334090999971996),(914,3350845),(915,1035908187906162790),(917,563013731270230048),(918,4464621029226359152672),(919,13355929156954645553199),(921,3547457),(922,70372435574806),(923,2028448957264014187361744988487686),(924,3187015),(925,14647165200672710262850),(926,1288059731944095769),(927,14942313105852063088706),(928,15052993570294320398402),(929,3285329),(932,15089945614031377539106),(933,262466865186225991416331452422),(934,1661872248267030542),(936,184175983083602),(937,111225787599529900205940815),(938,3514703),(940,6510051360),(942,1080944184179867760),(943,96723400612533925896192032),(945,3449175),(947,3514711),(949,563012083009773610),(951,5111783788315346990716298077077704),(952,2842911),(955,3514715),(960,702641815480746012),(964,3514721),(965,1116972981198831736),(967,1053922586415644778),(970,1508763056686776390),(971,2941056),(972,32342603061383305873776719),(975,118761684885527),(978,108208048433055081740124230),(979,3948044635120364765226),(980,2974031),(984,12618036865563303231567),(986,68725987016736),(988,1666400589724663858),(989,9150548933140548026400),(990,2951834874649145196561),(993,3416435),(994,3449203),(998,188022394642454),(1000,68725986951200),(1002,16617053857906804222975521130776256530),(1003,3449191),(1005,122408203798455938494070850),(1006,1013428677374484683),(1008,576529479565672508),(1009,119305602539624),(1011,53199119357155448965939336),(1012,1288072926284955665),(1013,68727597662268),(1014,3440768),(1015,4722758341122505392198),(1016,1139544862318100653),(1017,12322906983028797079631),(1021,66498926925102680015872140),(1022,6973711533054597242934),(1038,684627416971264024),(1054,118761685434451),(1069,19441987887311658655405553198144315410),(1070,846779544618852499),(1072,819735405792378934),(1074,837749804301860922),(1076,927821796849270862),(1078,963869287847886934),(1080,1008886590141939808),(1082,7822338331537795268742),(1084,68727597858920),(1086,1026919683100868776),(1088,1441222253462421533),(1090,2454431560583041301546289728946210),(1092,1135006073687965820),(1094,104584701383991391014240289),(1098,3948017606372419149841),(1099,9335174022963675136160),(1100,846779546028163211),(1101,576493741612023834),(1102,1360181098931675150),(1105,1013428126947156118),(1183,247614002861602096447494873094),(1184,1139544860908953803),(1185,827018908498896205596313862214),(1186,196819561537603),(1187,196819561537571),(1188,125359158403281),(1189,1116971880479072305),(1190,1035943925054292115),(1191,1360113478899417105),(1192,2629919),(1193,176473763954710),(1194,9150621011627119288416),(1195,9150621011629736509529),(1196,2842945),(1197,1292603465826435104),(1198,9150666047626010296409),(1199,157234122457110),(1200,10552654605132086648854),(1201,238052857741344),(1202,576487142730153998),(1203,203423812575348),(1204,3449209),(1205,1441222257086300177),(1206,123157785346075),(1207,1026940026482163865),(1208,3383599),(1209,1139539913106481325),(1210,193520556769360),(1211,126456320278555),(1212,38689205292379183065022478),(1213,3383424),(1214,2150183021712667094620374800023562),(1215,70376865300568),(1216,576514084792041504),(1217,2891904),(1218,576514084523606048),(1219,3481959),(1220,576519583088295974),(1221,3088512),(1222,139104597278781),(1223,4722929494952654798896),(1224,576522881690370096),(1225,1026937277300465809),(1226,3547423),(1227,11142297321521979711530),(1228,309519165923712734181814820878),(1229,1441222257086423072),(1230,1080949679992873053),(1231,3506304),(1232,7896026202251343618098),(1233,2176931999321182961678),(1234,1288077326143643680),(1235,1080949679992578107),(1236,108205613165563492789141574),(1237,157234122457102),(1238,157236672815118),(1239,11142315338119512449038),(1240,15033565217),(1241,226507515887648),(1242,8633918497494601515146),(1243,13577348635934796931113),(1244,118211527385238),(1245,166578159304718),(1246,139104596893867),(1247,2629947),(1248,2028478670243140771177216585777168),(1249,1121530463808848073),(1250,188022327394326),(1251,1139513522008596634),(1252,963850593868234838),(1253,8590426144),(1254,2892097),(1255,3481935),(1256,2744448),(1257,1085491219751575712),(1258,123155503915032),(1259,3449143),(1260,10589007612394074669088),(1261,3383643),(1262,38689205310397982976507930),(1263,2842939),(1264,8264992611671437213754),(1265,123157785616442),(1266,16913268865),(1267,972895730502123655),(1268,1134987379708313724),(1269,1139531666568159420),(1270,9335079445721024561305),(1271,1139536065151606984),(1272,3481903),(1273,563016479780864032),(1274,16980418780),(1275,2810143),(1276,3247018808625516978190),(1277,3984978661712146915407),(1278,157783609982998),(1279,188022394642502),(1280,576487143736918030),(1281,2810191),(1282,1040432131183337622),(1283,9150593984536427307062),(1284,3416445),(1285,68008792688825782694953014),(1286,14315123807345938333762),(1287,16980418748),(1288,824241204979908742),(1289,16980476085),(1290,1414163272303042586),(1291,3383631),(1292,2892111),(1293,9335137994166656278737),(1294,3416411),(1295,2842967),(1296,190221686333466),(1297,136353804197974),(1298,2744607),(1299,1292577078822617102),(1300,136355549806721),(1301,16644833409),(1302,396364598112100366),(1303,138548934582331),(1304,70372771102752),(1305,68722698223645),(1306,1035930179346415677),(1307,190221686292539),(1308,1135035759427665981),(1309,13208413754460270542886),(1310,2535600816102142132265419658395682),(1311,121508115734677),(1312,1053965465020031072),(1313,123155772080155),(1314,118211795427475),(1315,1035913683047768091),(1316,70370891841550),(1317,3481969),(1318,3394534208924291514394),(1319,138553498763357),(1320,1441222252657115153),(1321,6494024117452704669832),(1322,136351657074856),(1323,1711436585998450748),(1324,7969930299079226892424),(1325,1855553423341846616),(1326,12550840474),(1327,226507985748000),(1328,8412728728484731625617),(1329,4722636731286236168218),(1330,14228807835),(1331,2028404384168011861222355525255174),(1332,2170465435547780508135207559380998),(1333,1139544862318362829),(1334,1135020363916157006),(1335,170428262178838),(1336,175934545068064),(1337,38687840102695747849551898),(1338,1414162722278686746),(1339,1121521666105204940),(1340,1666390692912054322),(1341,1139544862318485724),(1342,1666385743700254775),(1343,12987016787981636993041),(1344,3481963),(1345,9335169523762295701716),(1346,11806997188738197872672),(1347,3416427),(1348,117657945169943),(1349,139102986403949),(1350,4722848401019082522671),(1351,1085491220020134095),(1352,131953073455153),(1353,131951059410991),(1354,14020088508102268911676),(1355,8486470663288824971398),(1356,14228807815),(1357,13577366650333239574576),(1358,118211594215559),(1359,8412710711340798935190),(1360,936862535503896711),(1361,1103507267595632840),(1362,128656552321179),(1363,1026944424662982860),(1364,968389382498336903),(1365,1121521666642092236),(1366,100615380688935),(1367,16644415640),(1368,129758144315562),(1369,1630433364417462314),(1370,13872528070710125060121),(1371,75264635363109006095352008),(1372,1914056233065988110),(1373,8486326530506415587462),(1374,1085492869623087313),(1375,1135044010866049236),(1376,14564352146),(1377,118210788769938),(1378,968356393055805575),(1379,123709555318944),(1380,123709823721632),(1381,9335174029561080512725),(1382,139104060383445),(1383,247614305056154502556540813318),(1384,95667175931953),(1385,1121530462131003561),(1386,8855450584058294812829),(1387,136905573990569),(1388,819750799357165583),(1389,827042477460455760500823244872),(1390,1288077324331466777),(1391,576493741612130330),(1392,8389599320),(1393,576514084792107040),(1394,70374918864922),(1395,576519582350196815),(1396,68725986967626),(1397,247613398214211335395356065798),(1398,1121520016703504534),(1399,247725469443735566),(1400,175930249314333),(1401,1053958323832209555),(1402,916185040805901156987932467227),(1403,13356005721448725102666),(1404,2629760),(1405,1026944424662892697),(1406,190221686226973),(1407,1558304301116940317),(1408,3948044635120364806186),(1409,1288061931168702486),(1410,1040449725315375251),(1411,1558314197057093658),(1412,576504186167099418),(1413,522471439019425866),(1414,13577312604388663763017),(1415,56825896802486888877424785),(1416,102815746965565),(1417,265742616732319766),(1418,9335174027911947329752),(1419,13577312604388730871887),(1420,106390195037559123547332640),(1421,441401147832811542),(1422,576509136654090262),(1423,3408000),(1424,1116992771535577142),(1425,846849518089030855946956030024),(1426,238047958712342),(1427,576529479565672540),(1428,9187577559523492823249),(1429,576529479028670524),(1430,1288072928097067030),(1431,576493741612089370),(1432,576493191252230170),(1433,118761685926023),(1434,53332488683545),(1435,576490992228941846),(1436,8486475169637500305608),(1437,616567892894588977933727752392),(1438,1121520017039089872),(1439,544999334170386520),(1440,1288077325875019802),(1441,2068998919981883390543564107759622),(1442,75264635367616453812125912),(1443,4612167947020373565454),(1444,13208413754460270772294),(1445,1121530463808970968),(1446,9187564034979104710865),(1447,172627285393450),(1448,118761685942470),(1449,15089733922307694616582),(1450,9335169523212002951373),(1451,190221686227003),(1452,175930249486368),(1453,14315123789751940145186),(1454,7302553858654636807934968194465862),(1455,75264118786712700272099528),(1456,170430141227058),(1457,1288077325875019790),(1458,190221015138363),(1459,1288077325875019805),(1460,2951834876848168452110),(1461,100949475365906288218857546),(1462,1040450275608510671),(1463,972895730301067417),(1464,2914918868503589240846),(1465,1040450275608289415),(1466,1823994135250690054),(1467,13577380161132188794897),(1468,576522881958805521),(1469,157240564908054),(1470,9335151511563212128460),(1471,118761685827607),(1472,1012721393541574235948188811274),(1473,15089999657227509891106),(1474,8892357587952868188320),(1475,4722929492201660964893),(1476,16617114724944771795730637837180223498),(1477,2842752),(1478,1558314197728223261),(1479,8590327840),(1480,1693423837025083496),(1481,11879317536),(1482,123708816728209),(1483,123616539322239865447612450),(1484,576493191117930525),(1485,2951834876848168452113),(1486,1026944424931295389),(1487,157236001480729),(1488,13429788193594314203180),(1489,118761685901513),(1490,1441222253462593568),(1491,1441222257891827744),(1492,157786093273114),(1493,70370891874326),(1494,1558304300445851707),(1495,16616688715106468934918845048620662790),(1496,1117015867454570701),(1497,14905419600110645796898),(1498,4722929496602325114972),(1499,8458680984928624074351454672617554),(1500,576529478961455133),(1501,7342218517587398574094),(1502,114852675792873177769017395),(1503,70374918905882),(1504,9298280537015480721624),(1505,576504185160417297),(1506,1932092624492707862),(1507,83021718093850),(1508,7969961829219722067994),(1509,1139544860908806301),(1510,1135044011470029001),(1511,14757656497436332810258),(1512,203421664428114),(1513,1013430876330262673),(1514,2028456387322359833842973107478534),(1515,70372703862813),(1516,12684623904),(1517,1666400589724794962),(1518,247614305093061503154592694290),(1519,8633913996085943459883),(1520,203421664575586),(1521,13318846477486608433158),(1522,1139513521471725722),(1523,13208332681419164295238),(1524,68723436552224),(1525,190223900885021),(1526,1139547609687875765),(1527,103366642786331),(1528,1139543212648267957),(1529,3039579),(1530,544757697290793403921059741836),(1531,968390481405984914),(1532,846779546498138282),(1533,2028384577127457100133599765872650),(1534,7383693401798483610300883088785451),(1535,1504253408134668358),(1536,1049457474863268041),(1537,13355924648406880313355),(1538,8296332496021207130562548075782162),(1539,262466865186225991416331493382),(1540,235851150450710),(1541,1139547061006074073),(1542,190221350682683),(1543,4103505916690493054526937070523963172245274690),(1544,1630362445917511754),(1545,1630362445917511759),(1546,118207567044679),(1547,1630361895557636173),(1548,14020088512500718198876),(1549,7637771781922016583734),(1550,2515296122368525333366585419956258),(1551,76473192009122789901680778),(1552,70376529608786),(1553,175928370495513),(1554,576529479901216860),(1555,103916064104594),(1556,842273197286178962),(1557,38689205310393581574504470),(1558,3506273),(1559,118761684885575),(1560,846779545692643467),(1561,1058449279075721355),(1562,8892357587952868163744),(1563,1558304300781396027),(1564,1085481871217631337),(1565,14430118089),(1566,576524531159326802),(1567,127008090284233),(1568,103366643761299),(1569,842273746773524627),(1570,968376736504135827),(1571,972895730300797011),(1572,1139539913106366621),(1573,157232310493198),(1574,134702389682322),(1575,896344759033901351275193958474),(1576,98416425255046),(1577,3367548648892260790728930442054176270729756678),(1578,842273197621723275),(1579,170428262178854),(1580,8265082711149895884847),(1581,69520097640890996886749318),(1582,2089335797133173826439968242941962),(1583,1666395639640449079),(1584,576487143736950822),(1585,15369625702),(1586,29922832695026112912244742),(1587,128107534688406),(1588,1135024766324490272),(1589,777520038636113977860776402991),(1590,13060772240176380764199),(1591,8486511180284925698087),(1592,68917073748281311054004381),(1593,1666395640982986802),(1594,113259361722383),(1595,12322888959833724805134),(1596,576504186167099414),(1597,1540279456911474743),(1598,927843788289327131),(1599,1080966175620202523),(1600,131951865233435),(1601,391843407506702350),(1602,138554572284028),(1603,12322934001327489499150),(1604,827016490278240978391219650574),(1605,68723436568618),(1606,163425616307353245215308726278),(1607,837768498281513018),(1608,38690090776633718530637850),(1609,842269349062525062),(1610,1139547061005811892),(1611,138548934877277),(1612,9334894774494990540970),(1613,127558852591782),(1614,69521167678165653793161350),(1615,6863013050369096958087),(1616,1008908581582118970),(1617,968389380350853254),(1618,1504261104783188038),(1619,1504261104783187982),(1620,968374537145409671),(1621,972895731240321170),(1622,623991297499098544450279325740),(1623,7600878270131204579382),(1624,1035927977034801206),(1625,846779546162536602),(1626,247614305056168015007240699910),(1627,9335151511563211866284),(1628,1139513522210095274),(1629,123709823385689),(1630,123705796304985),(1631,1026944424327389329),(1632,12987016787981905813536),(1633,111225898316026438285582384),(1634,13577348635934797389871),(1635,65289410570967669760229521),(1636,9187564045973885362352),(1637,1139547610761617589),(1638,231453774987314),(1639,626472924513675432469044928656),(1640,8892357587952868196564),(1641,626472924550663518752385761496),(1642,1558304301116940314),(1643,9187505493132220924064),(1644,238056146731040),(1645,69521204589671502350762184),(1646,13355929156955920621615),(1648,111612913737874),(1649,9335151509361906786461),(1650,6509953056),(1651,9150422813659485626426),(1652,1117015867252736089),(1653,1135035757279961163),(1654,1080981022584717456),(1655,190221350682650),(1656,8597218685024632193230),(1657,16443400338),(1658,626471413208890032881357258924),(1659,941344690761965702),(1660,626464157735231702525732356240),(1661,8892357587951592669337),(1663,911200340408682802216799174704),(1664,1010267275345448851108805279782),(1665,8855364996965891448886),(1666,8412728725739174199456),(1667,927841582420713487),(1668,16617053857906804222925970537476907014),(1669,14832787611),(1670,1441220608355901472),(1671,136903627759817),(1672,175929444130848),(1673,1582191371073917348503010435743750),(1674,563013731270000669),(1675,1612347497450889254),(1676,70372703862806),(1677,8486470661086043488339),(1678,9298194954321929101383),(1679,9298276032309361516649),(1680,72543851184605551442641040),(1681,14462490573459618586630),(1682,8265069165717538734161),(1683,66497856869815823421874316),(1684,9150639029324163661929),(1685,1116991675178483832),(1686,12618581870388051640342),(1687,1558304300445851674),(1688,1135024761962668118),(1689,1630361895557521450),(1690,1103500670391722134),(1691,85772309971079),(1692,1139543211641372845),(1693,203417436569687),(1694,8412728729038313152669),(1695,9298276004824792498293),(1696,846779546565165223),(1697,56826413428426639160983694),(1698,8412557571359201657000),(1699,1135039055613829232),(1700,188022394642457),(1701,13208413754460539248710),(1702,13872528070710125273191),(1703,106390195001530327400448017),(1704,68915671624569631903293594),(1705,129758144053323),(1706,18777373921608059924081185396179214370),(1707,9335169514965128675508),(1708,9335169525961721348268),(1709,76473708756678421285077169),(1710,5132063720527541265758797658742956),(1711,1139513522210095258),(1712,576504187979350030),(1713,810742502202212376),(1714,1053941280395296874),(1715,70372703862798),(1716,846779546028318867),(1717,8412526040113959207050),(1718,927840490828922958),(1719,8486430115490425069607),(1720,15975362285431414972430),(1721,1008919573410086987),(1722,9335079445721628868768),(1723,544988887400448032),(1724,8264843986837359870045),(1725,1008905284121591904),(1726,544988887132012576),(1727,1396172513025081391),(1728,1504246261309030417),(1729,102265050841115),(1730,12483526683),(1731,963872585039691799),(1732,117659959230487),(1733,100953939941889616323723278),(1734,564555065922452710034360025104),(1735,1035926881885814886),(1736,1396172513293557807),(1737,9150620988537844391975),(1738,70376327864352),(1739,1504245711217672239),(1740,12322888959833657655343),(1741,170430141227046),(1742,1693419988130340967),(1743,11806492730052850343968),(1744,1139540463197847709),(1745,134705208270977),(1746,1008919572671488015),(1747,13282160193960348950568),(1748,123155503644705),(1749,14942159963120948363279),(1750,576486592974340113),(1751,16711983320),(1752,100953940049923780578500622),(1753,747786514375139103323181146126),(1754,11807051242930184871984),(1755,131953275027628),(1756,16644964481),(1757,594274089419844137426158207116),(1758,126454038577185),(1759,1121509568456892494),(1760,1855549574513811488),(1761,1288055334098911249),(1762,1139534413400612973),(1763,122408351372412926619615298),(1764,963865985352908849),(1765,846779546430816403),(1766,10847144907794660253719),(1767,64684431138816591129526358),(1768,7627097173532180577970737516093488),(1769,1914089222441812010),(1770,2028404386283927211470834052063238),(1771,13429788193594314154028),(1772,123314123327853821684154434),(1773,64684172933940255078326358),(1774,1013428677307007121),(1775,576522878737309728),(1776,1288059732145324039),(1777,8412728726285708402833),(1778,8412728695499181465745),(1779,14362001441),(1780,792729753094307879),(1781,792729753093464079),(1782,4722929486154749444125),(1783,14351864157160289263626),(1784,8412728726838752960665),(1785,4612122911575667638294),(1786,8389091360),(1787,8412728728488490205391),(1788,1558298802887548957),(1790,10884029392041627942946),(1791,487304290122605574901487157182466651111458),(1792,117659489140822),(1793,891425031574052344718489354278),(1794,963866534706176086),(1795,117659489091670),(1796,33067857343278268256500813882572209388418291269666),(1797,76473745632151621244133533),(1798,4722911480553876881456),(1799,14020102025498824810556),(1800,75264044999739703767072925),(1801,576519582752784426),(1802,67133518578305132504567109716080394274),(1803,226507985748016),(1804,503638508511075218679651362702857299361826),(1805,576519583088328746),(1806,1058463565948002351),(1807,11142315349115366932527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500257,get4 s2500257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcdc4248dc50ba1 0x2c7c5188b99150e 0x240435283d51c0a 0x184c306890311ce) (w 0x1bfc70f47c18c0e 0x89c2b885d70f56 0x239c47f890107aa 0x230430286030c02)) (q (w 0x1b643528a308f57 0x23c4d146d98d4a 0x1eac36c89029733 0x23043dd87c11126) (w 0x165218dcc690636 0x187430d84151bd6 0x2a1c3eb821d0ba2 0x2c7c3f68e1b0eaa))) (q (q (w 0x1a941ea8e05133e 0x240c47f88e71202 0x181c30886130c1a 0x1ae436846d984fa) (w 0x239c47f83d50e36 0x24043028603044e 0x224c1438e1d1206 0xc6e460831b0db2)) (q (w 0x151235cc1b514c1 0x2f236cc541157a 0x379c18d47ab8272 0x1eee23687b88637) (w 0x156a3e0c5271279 0x11b431e4a618a4e 0x337e3c48a6098d3 0x3542618c2391861)))) (q (q (q (w 0x2fbc1774cfd82b6 0x37ae3598bb29b8b 0x260e4c18a4f0ab5 0xdaa6fdc3f30cf5) (w 0x2e0c1b34e05851e 0x4244fe8b409c3b 0x1b7e36f834a93fb 0x1b7a70fc4c30f99)) (q (w 0xe343904e218596 0x389603f8a489c47 0x204a713c4cd15c5 0x38a638988050852) (w 0x2942715c4a5082d 0xe0a716c97b0e52 0xc0c43e4e2f80de 0x38c6047818a90fb))) (q (q (w 0x446b54e3381f6 0x2c7c3e18c689ad7 0x38d63b187cc98d3 0x128c28d4e378da6) (w 0x1f44094e398eee 0xe0c2fb868c9c77 0x7bc5004e3d8a92 0xfac0448d089403)) (q (w 0x1474625847308fe 0x28741d989950a36 0x2c7c4c086e315c6 0x2124684c1450a52) (w 0x39063998a509c7f 0x246c46f887b1a11 0x38e45d54e4390a6 0x12aa71ccae3133e))))) (q (q (q (q (w 0x2b8c5d587670a26 0x10bc39b4e45933e 0x392621489849c8f 0x1bde14280810ded) (w 0xb12725c3531a71 0x149c40b4e4d83ba 0x39464ca81889c9f 0x266a729c05f02b9)) (q (w 0x1eb24cdccc1139a 0x14d43a049cd8d52 0x31040ae45358a72 0xd0c35b45398662) (w 0x297e3678a5e9cab 0x312a72bc6a711f1 0x54c71c4e59932a 0x31e463e8baa9cb7))) (q (q (w 0x39761138b3098fb 0x26aa69cc3591a71 0x2fa444d86bf04d2 0x397e0a9833f133e) (w 0x39862c0857d0cc1 0x204218bc31704e1 0x107c20a4e6387aa 0x399e0a687369ccb)) (q (w 0x19ec33f83f30499 0x26040a68e46849b 0x391e26284cb1c72 0x39a626584331309) (w 0x260450e83eb0a39 0x38fa735c525163e 0x38fe46a88fb10d6 0x2d26e7c15b1b9d)))) (q (q (q (w 0x1b40bc4e6d883e 0x34de0048d369cdf 0x357e0088d451abd 0x3632738cb830a65) (w 0x22ea6c6c00d0026 0x54c4524e738f6a 0x39de03781749ceb 0x3382737c3591cdd)) (q (w 0x22ea670c407019e 0x39e60d086a71cbe 0x339273dc5271cb5 0x190c1264ce58342) (w 0x247c4708dea849b 0x1b2c0864deb850e 0x1bee37d82748d97 0x39f60de81bb04e9))) (q (q (w 0x39fe1b6836f16e1 0x21c2740c6a11b29 0xd92741c15b02b2 0x1a6c72f4e85850e) (w 0x3a1e03580b49cbf 0x10f26efc6a51bbd 0x33840bc443d8eb6 0x147418c851a99c3)) (q (w 0x3a261c685988633 0x3a2e47885dd11e5 0x21b2746c94902e9 0x4c3c04e8f869a) (w 0x323a3c0c011001a 0x17ba647c35906ae 0x10944c24e918f5e 0x4c3ae4e938996)))))) (q (q (q (q (q (w 0x18fa74ac011001a 0x24da74bc2b708da 0xadc6354e998a4e 0x3a6e12d80b298d7) (w 0x366a74ec6431841 0x391c5714e9f83de 0x10940f884649c8f 0x262425483d907a2)) (q (w 0x13346cc8c7708e2 0x1d8c34989cf071a 0x39ac3a043d18fda 0x2240c181850d6a) (w 0x89c5a744658106 0x2d3e0ca8d0888e3 0x311a750c52915fd 0x11b44464c478986))) (q (q (w 0x5441ed851e911b 0x232c75088429d47 0x3a9e0f78d169d4b 0x3aa647885971255) (w 0x2102755c5711a65 0x22a445a88bb171a 0x3ab60a18188971b 0x3a840ca8e590ef1)) (q (w 0x24cc6a689349cb3 0x35344674eaf9256 0x312a758c8c9119a 0x24ca4ecc52913b2) (w 0x22fa759c8cd044e 0x312c4214eb5811e 0x1ed275cc9ab1d6f 0x3ec7224ebb832a)))) (q (q (q (w 0x65440c4e45899e 0x248474a4ebd8336 0x3afe1c6892c9d2b 0x3b0641384df11e9) (w 0x233a761c71b1199 0x137c4674ec582a6 0x36364068d8c9d8f 0x3b2641c84df1279)) (q (w 0x260a75bceb51d6d 0x3b1c41149838a9e 0x3b2e03e818a9d8f 0x23da6e1cdc3100d) (w 0x3a2c3404ecd9d16 0x34c433f4ecf91ee 0x3352768c907120a 0x1982769c1890ee2))) (q (q (w 0x1fb44b48b270c32 0x39160cd8e449dab 0x3b5e3e689f712bd 0x200276cc15311a1) (w 0x62c0c3807d02a6 0x3b761be850e9db7 0x233276fc605152d 0x2b8449d4ee19356)) (q (w 0x234411389369dc7 0x10cc26b87409dcb 0x1440c44ee7885e 0xd462d4ee984ea) (w 0x5da01ac94d058e 0x3b8c49c4eeb866e 0xe861d084be9ddb 0x2f1a52dc97b14b5))))) (q (q (q (q (w 0x54c75a4eef82a6 0x32da75ac18b030e 0xeec28745618ac2 0x296a287c4bb0982) (w 0x34d41014ef18b4a 0x3b542ac4d358cae 0x31ca2acc99f0f12 0x2a6a76ac9331a8e)) (q (w 0xd043f54ef3886e 0x206c4168d089deb 0x3bde40c8ebd104a 0x215277ccc5d18c1) (w 0x238443f891f1a12 0x26ee4dd82709a13 0x240a3c0c84f0f01 0x23d2267c835099e))) (q (q (w 0x2a9277dc8150102 0x86c1e44aa587ee 0xf261aa8c8e8437 0x15da647c69d1985) (w 0x122c690457783ba 0x2fee0de8bfa9987 0x37922f6c57f0bd9 0x6746d64d21835e)) (q (w 0x30762bf8c1c9b5b 0x266a155c1bf0555 0xdec67d499b8d4e 0x2c6634f8b1899f7) (w 0x29426f2c6991c1d 0x1a845c74e0f8d42 0x263e34b898e9dfb 0x24b20cac19513b1)))) (q (q (q (w 0x23524ecc9391daa 0x2ad276ac36d13fe 0x20d449c89031a8e 0x3bfe127823e956b) (w 0x2eda780c5dd121d 0x2b825dbca1d0f86 0x182c1f14cbd997a 0x339c4604f039562)) (q (w 0x296c5708d1e99cf 0x15043fd85689e0b 0x3c1e0c888548ff7 0x30d62b484fb1869) (w 0x23d4784c42d18ed 0x3bee40a892f1df6 0xc24ccc42d1331 0xb0c0e34f0b8c22))) (q (q (w 0x3b8e7828ee2838f 0x230646084cd1185 0x20c25e7c007179d 0x27e2782c8ff09a6) (w 0x20e447b8d1d00fe 0x241a4fcc907102e 0x20d2786c915099a 0x9449f4f079e0e)) (q (w 0x6444254f0f8b2a 0x330e66184788323 0x3c464968289101d 0x23d25bfc38516fd) (w 0x18340184f138c26 0x3c5e30588f69e2b 0x2e462d287d31721 0x266278cc13d0fd1))))))) (q (q (q (q (q (q (w 0x50c18e49998512 0x32fc55382b49e37 0x130c41e42b5889e 0x3c7630288f6907b) (w 0x11c278fc60511e9 0x13344884f218552 0x233a791c9391206 0x191c44248c19182)) (q (w 0xe140f28a3a9e4b 0x18fc55685989e4f 0x12ec25f8463070a 0x3ca630988ee955b) (w 0x2ab20cfc19f14fd 0x2e444ae4f2b8ae2 0x3b8c4bd89571d92 0x46455d4b918a9e))) (q (q (w 0x8146214f2d8586 0x12ec4b38aba840b 0x37040184967822e 0x45c5084c4392f6) (w 0x23745c187409b83 0x16c42f387eb10ee 0x18942be85a51a3e 0x154c2ab82870c4e)) (q (w 0xc426d84d51886 0x3c8a2abc97b0f6e 0x1f0c2ab8d4712ce 0x130c5c8854f163e) (w 0x169443c45579dc6 0x3062797c8ff12cf 0xdac75787490a66 0x18e40e083730af6)))) (q (q (q (w 0x3cbc08b84bb08c6 0x13342618d0d0c86 0x1f7c3e9872909b6 0x3abe58f87c312f6) (w 0x24dc797c1171e55 0x183475789311e1a 0x2c7c3e184c30a9e 0x3abe0d087ed0fae)) (q (w 0x12ec49984631879 0x351c791860d022e 0x130c2ab8eaf125a 0x155e5c8854f1dc6) (w 0x2e4617d80dd058d 0x30f619883531abd 0x30f661e82351abd 0x21426afcd950061))) (q (q (w 0x21dc46e8917169e 0x8f411a8d5c969f 0x7126aec331065e 0x3abe198832f0586) (w 0x357a087c117021d 0xd546ae4d5f8342 0x23c1e84d5d9a12 0x155c6ae803087a3)) (q (w 0xd546844d5d9abe 0x155c0188d5d1d5e 0x56c6844d5d9abe 0x5646844f318062) (w 0xc46ae8f310eba 0x2322684c1a11abe 0x6846214d5d9a32 0x18842e68c0e9887))))) (q (q (q (q (w 0x169428f851b0aa2 0xc6a2e6c4db09aa 0x357e26184cd0976 0x2072798c7291a21) (w 0x3be2799c0d3021e 0xb2c062833b1bd6 0x24cc7598471063e 0x1b0448f88e110fe)) (q (w 0x37ae46681530dc6 0x26b447980890c16 0x23340188ec31a32 0x34244cf86bf0092) (w 0x357a77ccc43125a 0x26746fc8ae308c6 0xeb43194f3590aa 0x357c2d58d7d0cc2))) (q (q (w 0x147c291846308ca 0x37ac2e5874b16ae 0x3c404480831cd6 0x3b0c68c89ad02a6) (w 0x233448f88e110fe 0x1afc4bd87d3017e 0x1fb43eb899f0eee 0x34240188ef90eba)) (q (w 0x11960d08c43125a 0x239c42485291981 0x8e45ec83308c67 0x1b163628a0c8e97) (w 0x29fc04884330a46 0x1e0c7248d7d15c6 0x6c6ae4c4392f6 0x237446489ab1886)))) (q (q (q (w 0x35f4730842f1de2 0x267c35f897b0fa6 0x45c4af8ec69887 0x7941634d0981e2) (w 0xce418e4deb9476 0x1aa44d980c50e92 0x6c7358a0d0e82 0x23246ae89ab02a6)) (q (w 0x37ac43b88dd122e 0xc6c68484bf070a 0x130c26684d509b6 0x25ec024800f1886) (w 0x1b8c360899f0d7e 0x2424d9c7ed0fae 0x26ca362c4330d8a 0x1d2e232874b04ca))) (q (q (w 0x1732319c6130c65 0x118c1c28b490af6 0x2f1c31984bb097e 0x251477884c3099a) (w 0x1e0c3db87770fae 0x16944bd899f0fda 0x35dc2148f288b9b 0x56c2e688510a52)) (q (w 0x155c4d9813d0ce6 0x17363a5846504ca 0x25ec3948a711d5d 0x12fc7938b908c67) (w 0x20723a5c1191abe 0xc6c3a589b39b82 0x3bc426184cd09be 0x3ca23a5c7ed0fae)))))) (q (q (q (q (q (w 0x2c3c4074c439c92 0x363c4288293066e 0xbf46fc836b06ce 0x267c0fd87290eee) (w 0x2e4423180d112f6 0x255c18d81171abe 0x1c9c4648c43099a 0x11942a786330e96)) (q (w 0x48c18746338b9a 0x1d2e4d981d103aa 0x133426f8f331421 0x4324d9c7271de2) (w 0x2eac506801b0d92 0x23ec4248e6b1896 0x12ec086c99f0d7e 0x133426f84d509b6))) (q (q (w 0x1f5c4a28ef10986 0x1b2617385a50fda 0x12ea508cc9111fd 0x21442948a110a0a) (w 0x2fc09e81590d92 0x17344d980db01a6 0x357c30f45058c66 0x26cc06980db0a0a)) (q (w 0x3aba282c6330b9a 0x68428245cd86aa 0x153c7918ae28a0b 0x1b2619b82ea8c67) (w 0x23324d9c2390662 0x1ddc79a4a119dde 0x242587c8cd133e 0x1d043638e93086a)))) (q (q (q (w 0x6c08086b50d5e 0x296c19d88848123 0x25ec3948c23174a 0x1ca4051836a8d5f) (w 0xa6c74a40a392f6 0x5d473780b901d2 0x28c409806b035e 0x148c20f86af106a)) (q (w 0x21fc5718d7d0a42 0x164a363c07711c2 0xce411788850b9e 0xe1459783210676) (w 0x1ad425f851f018a 0x1cfc3a084630de6 0x135426d8f231abe 0x2c3c3638c438986))) (q (q (w 0x54c4d68e6b0036 0x21fc132854f1a32 0x1afc024891f11c2 0x1b8c360899f0eee) (w 0x26cc46687ed0fae 0x1b1e49689b31422 0x5da508c6c91d5d 0x204c07181af0d92)) (q (w 0x148c35780a3106a 0x238443f899d135a 0xfc4290899f0d7e 0xf72364cae31afa) (w 0x147c00d8aeb009e 0x34640a989ad1cd6 0x357c55684630ae2 0x136c4ae8f23021e))))) (q (q (q (q (w 0x1b2426184cd09aa 0x1afc3bb87c30fae 0x153c4cf8b1f0fda 0x1d7405f891f10fe) (w 0x155c3638a11119a 0x43e282892d08ca 0x1f5c07884c31e55 0x2eac57189330f86)) (q (w 0x18cc3068b1f0fda 0x24b4232815b133a 0xf76087813d0a0a 0x28c400883371a4d) (w 0x2e401f827d052e 0x20d440981af016a 0x148c20f86af0146 0x21fc5718d7d0a42))) (q (q (w 0x6c621892111c2 0x1b043eb80f1135a 0x2eac73586bf0eee 0x153c4cf86e30fda) (w 0x247c470887f04ca 0x4f40af88cd0092 0x11941ee805f00b2 0x28e0878505125a)) (q (w 0xf7626184bb1e45 0x2442abc04f19dd 0x238443f82651206 0x1ddc7358bab123e) (w 0x328c4cf86bf0312 0x4f45718d7d0a46 0x153c06980db07ba 0x119408780a30eba)))) (q (q (q (w 0x24e2048c1a10a0a 0x28e04888a11b2a 0x14a44c084291e25 0x28c0488939021f) (w 0x149c6608f1287bb 0x11945f2893c88cb 0xf7442b897b0f06 0x28c11c80911272)) (q (w 0x1734232893c87bb 0x1e0c49c810f10ae 0x28c04883dd12f6 0xf76063851e821f) (w 0x1d547498bd516d5 0x1e0c6608523133e 0xefc05b446592f6 0xc6c25f83a71372))) (q (q (w 0x23d472484c308ca 0x26ac078801b0c26 0x2054049806b12c2 0x215c5c7827d0526) (w 0x28c491888317ae 0x43c467899f0d7e 0x11960488939125e 0x28a282c4370d89)) (q (w 0x6c25746338c26 0x3304262851115d6 0x3a4c1c68c7716d6 0x18cc47a84291c92) (w 0x1e2c05f89231106 0x25ec3c1890508ca 0x24bc4cf87670eaa 0x146a319c0911272)))))))) (q (q (q (q (q (q (q (w 0x267c3bb8ae3107a 0x1adc2d485928d5f 0x2cc419d83390c6e 0x13c026851f1136) (w 0x10cc2828741127e 0x1fb43eb899f0eee 0x147c2b88c068a0b 0x130c25d8463155a)) (q (w 0x1abc2918505130a 0x1f0c3eb89ab0036 0x346473586bf0eee 0x220c4cf8b1f0fda) (w 0x127c05f892311c6 0x1024282c1530232 0x2baa362c93904ca 0x250c1d586c78116))) (q (q (w 0x2d441c283a7082e 0x330423a84c3090a 0x23d454b84291c92 0x267c3c187550d8a) (w 0x2fc319811912f6 0x43c46784650f16 0x248c441854f0146 0x43e0488939125e)) (q (w 0x24145d581071c8d 0x119649188e31106 0x18ce5d580f10d5d 0x56c42b852908ca) (w 0x12409e80911272 0x148c39b4465821e 0x258472d81070202 0x248c47188831cd6)))) (q (q (q (w 0x267c35f8049027a 0x1abe48288cf1cd2 0x1194357813d0c65 0x1b160488939021e) (w 0x39244c283ad127d 0x2ab40f284c30b32 0x248c49a8571058e 0x1f5c58f87c3093e)) (q (w 0x26ac00d80f10fda 0x233c68c899f0d7e 0x1b243068c5a8d93 0x3c4978d1901e2) (w 0x24e423286af119e 0x43c36285250a46 0x38e448244658122 0x215c29486330d5f))) (q (q (w 0x11943c5813d02b2 0x1ad2319c10f0122 0x148c362c7410aae 0x258435789ab020e) (w 0x39ac73486bf0eee 0x238c4418905133e 0x233c05f813d1246 0x28c13285048d5f)) (q (w 0x24e43578a970812 0x1e2c06d80d3125e 0x18cc467810f08ca 0x5ea048c1a10122) (w 0x211a051c203093a 0x398441d83d10c0a 0x1d9c4b485291daa 0x2d3c72184cd15c6))))) (q (q (q (q (w 0xc471f899f0fda 0x1d02087c6011366 0x70431f43d18a4a 0x1d0435a8465837e) (w 0x27fc08381010716 0x1d9c24ec46d0f9a 0x1fb44b48e610f8a 0x1e242ad85250a46)) (q (w 0xeb439b4505933e 0x1f344ff81070202 0x35f43b3850510ee 0x148c3f689691cc2) (w 0x267c3c4855b0a4a 0x18ce10e8ab28a0b 0x15c41aa83310d1a 0x141447f8901120e))) (q (q (w 0x156c3da8ed50a42 0x2a1c4cf87890ece 0xfcc3ea4505963e 0x2edc593863b08e6) (w 0x3b447868d31068a 0x1f7c3f687c5163e 0x1abe47d88d512f6 0xcc40ec86331929)) (q (w 0x1f42319cc3d06aa 0x18cc78685270d5e 0x23fc47e89010ae2 0x141426684d509b6) (w 0x153c1738b1f150e 0x2e2282c0490622 0x180428246c9835e 0x2ab2087c091021e)))) (q (q (q (w 0x174407885db1816 0x181442383d518f2 0x14842948c970ae2 0x137c7978ef68a0b) (w 0x2a1c2828ae30986 0x2d3c72187d70f8a 0x141601887ed163e 0x43c04886011366)) (q (w 0x24fe2b88632907b 0x3a42319c9f50c65 0x17442eb873b0442 0x181447b83d51632) (w 0x185c2b8863311ca 0x2c7c543899f0f12 0x764051868a8c67 0x28e61e835500d6))) (q (q (w 0x148448e8e991022 0x24c4051880e9287 0x38b44a186331232 0x398429085230a4a) (w 0x1fb44b48ae30f6a 0x181476040a38062 0x2ab4078811718f2 0x1fb43e287d70ae2)) (q (w 0x9344c046338986 0x246c46f8e99126e 0x25ec3ef86170c66 0x24fa126c4db09aa) (w 0x20ca319c355141e 0x18ac31988110d92 0x18415f8c950c52 0xd54198832f00b6)))))) (q (q (q (q (q (w 0x137c58f8a87049a 0x12340bd405b9c5a 0x351423c849106a2 0x45c55d84bb0602) (w 0x24644ab880f00d6 0x28c2618e2d00b6 0x3c048854f0062 0x24202dc83d021e)) (q (w 0x180402d80a38c0e 0x15c4357405b8122 0x135426d88ff1202 0x293c5718981099a) (w 0x389c4e4410f8a9e 0x43a126c54f1af2 0xb9c12682c3183e 0x3cb43a5424d8622))) (q (q (w 0xeb432387d48c67 0x12a405f8c210c7e 0x24c44f4857108da 0x148c2928e99120e) (w 0x35f43da8ed51cc2 0x25a44cf876715c6 0x2602364c7ed0f8a 0x240429385710d5e)) (q (w 0x135426d8f0d11fe 0x153c17386c9099a 0x1b262368a788d5f 0xc4412685cd0d5d) (w 0x244300805b0c66 0xdac124836680b7 0x1ca429288e5195a 0x2b8c3da8a5b12fe)))) (q (q (q (w 0x181c02d424d92f6 0x3ad4018405b8122 0x3c4302899f0d7e 0x1abe048800f18b6) (w 0x327454b47d580b6 0x24fe3008090907b 0x216a3eac0a30fa9 0x27fc31f8c21075a)) (q (w 0x1f144cf876708da 0x253476f485b8fda 0x216c18d89438232 0x156c2af85230a4a) (w 0x23144bd878305ce 0x232c2b880bf117a 0x2ab242dc0911192 0x216c26188c11a12))) (q (q (w 0x1f5c4cf86bf0a9e 0x15c443287ed0f8a 0x127242dc8c91196 0x18142368ea91d46) (w 0x39843f687c50eee 0x156c29285230fa6 0x3b5418d897b0f06 0x16c048899f0ece)) (q (w 0x55c1ec851e893b 0x283439c86a91646 0x1f344ff8023075a 0x1c9c236892b017e) (w 0xc6c76a849d10ee 0x216c4cf87770ece 0x1f4c730855f0faa 0x1e0c2ad85250a46))))) (q (q (q (q (w 0x1d2a0abc05b12f6 0x2443ea81571286 0x12fc01a8d5e82af 0x130c266831b1a12) (w 0x16c4cf86bf02ae 0x24430380910c02 0x25ec394875e80b7 0x127644c8eae82af)) (q (w 0x316a3afc41f0c61 0x10c1e547d5929a 0x2f2471f40438b86 0xc457184c3099a) (w 0x170e09e815b192e 0x260a42dc7b513d1 0x43a42dc85b02b2 0x18cc42d84cd1b9e))) (q (q (w 0x43e188805b05ce 0x56c2e1850508f5 0x16c048810f001e 0x357c684831a821f) (w 0x34243ea4505899a 0x93426685050636 0x181c087899f0d7e 0x20f2087c93f0122)) (q (w 0x55a126cbc70c0a 0x43e0878ae30a42 0x146a282c74b1391 0x14a45d58777018e) (w 0x2354424899f021a 0x14140ad824d021b 0x24402d813d05ce 0x136c26a84df099a)))) (q (q (q (w 0x12ec086424d821e 0x93406980db02b2 0x130c02d813d05ce 0x136c26a84df099a) (w 0x181c357410d821e 0x43402d81630122 0x34c3038aba821b 0x24402d810d01b2)) (q (w 0x43666c878c80b7 0x3c7a02dc1a100b5 0xf546cc410f98f2 0x1804302893511ea) (w 0x24bc4cf8755120a 0x20f40788e30849b 0x244126860511ea 0x16c4cf86bf0342))) (q (q (w 0x244303805b1142 0x43c0788204849b 0x22840d0824d0122 0x1c6c78f410f80b6) (w 0x267c35f810f119e 0x16c45081a10122 0x250455040a38146 0x209a087c2fb0cda)) (q (w 0x29b4639424d8332 0x2c23c8aa889bf 0x2c56243a38746 0x170e1618c1e8a0b) (w 0x2e8a319c4ef1b5d 0x87455846af89da 0x1f5624784b68e97 0x2ada1cdc39b13dd))))))) (q (q (q (q (q (q (w 0x2044cc476f8ede 0x226615682ec90b7 0x209a450c18f0ad9 0x35fc496493f89a6) (w 0xe7c25c4941916e 0x255e1a48a949287 0xc2a44fc941113d 0x2d42185c1e103b6)) (q (w 0x255c4834941870a 0x255e42489011206 0xe0a4aec3b9096d 0x68c42149839242) (w 0x1a5449d49999046 0x69c40c499d8d3a 0xbc01584be834f 0x1a5434b8938935b))) (q (q (w 0x6740c987f69367 0x22c407c882e93d3 0x29e603f88169423 0x2a864af8771146d) (w 0x243a556c1a111d1 0x66440c4ab38342 0x5241a08a4c958b 0x25641b5434187aa)) (q (w 0x1bee0f786fa92b3 0x2c3e39486cf0e35 0x24f255bcdaf156d 0x64c5624b4f933a) (w 0x2dae7808910958b 0x15b25dbc3d515ed 0x20125e3c455036a 0x1a8447a4bc9833a)))) (q (q (q (w 0x52419e8a4c97ab 0x243c4258d73044e 0x6840c9884a949b 0x38c088813a97af) (w 0x279e08d89e697cb 0x27ba621c2271601 0x1a8449e4c9189da 0x22544004c9d8d36)) (q (w 0x225645f88cb1086 0x2d3a656c19310b1 0x2fac42349b39366 0x203c0f787fe969f) (w 0x1ac036823e97d7 0x12fc2318bba99b3 0x13c42b64bbb8976 0x349e21489329a13))) (q (q (w 0x23dc4788e8b0ba5 0x105c1ea8d269abb 0x2dac48a4d278832 0x321634d8c8496d7) (w 0x357e24684931671 0x22da6bcc19d0fd1 0x1b7a6bfc92d03de 0x6844894d9985a2)) (q (w 0x15b422c89e89b83 0x357c66d4deb831e 0x29b447a4d5f9672 0x2e7469e8c3e9bf3) (w 0x32a408c81c49a7b 0xaa453141c585f6 0x2ee2100c20105f6 0x1a6c4834a638d36))))) (q (q (q (q (w 0x389e34d89309773 0x106271cc69b1251 0x23da3cac38d0f2a 0x1a6c49b4e3f8d36) (w 0x27de4fb84ae9c87 0x22ca723c38d095d 0x232415b88ff1906 0x277c2b14c839166)) (q (w 0x11b45a7431f863e 0x2d3e47389df91ee 0x10541ea8db11201 0x2a8607d8aa09cc3) (w 0x360e0c3895f1b05 0x357c59e8b4d19a1 0x2d36301860516be 0x3c22734c23310d9))) (q (q (w 0xe344e24e6f80fe 0x3a4603f818a9d17 0x98a282c02b0a09 0x2dfc20b4e938466) (w 0x3aa6035817496ff 0x3abe26b84dd0e81 0x6e605b806d0371 0x105a2bac11b0ae9)) (q (w 0x14942ae4ec1811e 0x319c2e34ec38842 0x319e07986b48b8f 0x3b1e24080cb0e6d) (w 0x1ad270ece1d0a65 0x9c4061802100a2 0x25c4718818904e6 0x2ea4b8c08f0d9e)))) (q (q (q (w 0x253454b41b98372 0x3040c3494d8016 0x2f2060c0f3024e 0x5f2768c13b1292) (w 0x28fc09d40af815e 0x2547434a3f8ad2 0x5d409a80bc9d0f 0x25ec70b4ed580de)) (q (w 0x3b7e57d856e9c2f 0x253a777c3491b3d 0x8245c142898512 0x2ac24a7c36b06ce) (w 0xb455d47238e46 0xb0c0698334805b 0x18fc5f9851e9def 0x31dc50185969df3))) (q (q (w 0x10743058aa49407 0x3c060a18a14954b 0x27fa784c755194d 0x15c449a4f138ece) (w 0xc6c5f6886c9e4f 0x1dc63b8851e9e53 0x2d9c41a8305116d 0x38dc56e4f2b973e)) (q (w 0x140c41c819901f6 0x180c4fc4e378986 0x181428184ef0986 0x11342a28b95031e) (w 0x321471c8c9d1556 0x51471b444d93ca 0x113442c84ef1772 0x17ba226c9e5193a)))))) (q (q (q (q (q (w 0x1a6c22649cd939a 0x27e63028c84889b 0x32921f1c3f707c5 0x190420f846d0ea2) (w 0x38e45e086710ace 0x27e471f838d089a 0x180c71385711772 0x327464286011c86)) (q (w 0x14843cc475193ca 0x1d442d1862d0ace 0x18047138e430ae2 0x2ee44fc8e3f0c06) (w 0x18b622689e5190a 0x1d4603f8a271d21 0x2d323ccc307036d 0x38e4226862d179a))) (q (q (w 0x11364f28c85193a 0x2442316c6a71af5 0x2d424f2c6a70d4a 0x27940b085670736) (w 0x11343028db91b5e 0x11343078aca93f3 0x1c444564a279b72 0x242446b890d121e)) (q (w 0x18145134bb98d4e 0x18144f249f993f2 0x1c5a64ec4ef190b 0x32744fc4e2781f2) (w 0x76c0ef862c93f3 0xd4c3164c9d83c2 0x38de2268ccb0d12 0x27e471cc6051b71)))) (q (q (q (w 0x38fe35088ce93f3 0x35aa721c6a51305 0x1a4416e8ad704a2 0xe04329853f0bfa) (w 0x2794221843f1c86 0x52418f45fd889a 0x1a9c425846d067a 0x3cbe2e08e36863f)) (q (w 0x17f2799c6a71219 0x6da2fece390c0a 0x11b44814f358612 0x845f14f378d4a) (w 0x1d9c2cc8b5d095e 0x1f1c3e483db130e 0x24b42b886390f4e 0x21fc470891f1266))) (q (q (w 0xb7474a43db9206 0x2b4c4de8cb70f8f 0x10741c283da95a7 0x9c428d8077028e) (w 0x1f2c3e486ff0eee 0xf3456986410c72 0x24b41d585710f4e 0x1a944c1893310aa)) (q (w 0x148410e865d1e6e 0x159c2a1853f0a8e 0x184c018844d13ca 0x181430980311526) (w 0x183c4fc8e390bfa 0xc241838d6a828f 0x51e305814687b7 0x19c22fec6a7121d))))) (q (q (q (q (w 0x1a9c45647a79b46 0x1f2e3528e948f93 0x151c2b68f351c71 0x18144f28567089a) (w 0x2b4c3cc87ca95a7 0x11342a3856d1c72 0x1e6630289e50ace 0xcf4154832d1199)) (q (w 0x1f141b1863f066e 0x1a943bc87730e66 0x2b4e1a9833086c7 0x146c2b1813d119a) (w 0x2a4479b857106c6 0x215429089f90c26 0x182c49989e50a8e 0x16ec49686a5089a))) (q (q (w 0x63c0a38e390ce2 0x1a944c187990ada 0x27942b3853f0a86 0x2d9a4c1c605089a) (w 0x63c45b8c811752 0xd8c2b14b6790aa 0x16461e8571119a 0x183c0388933125a)) (q (w 0xa9454882630c16 0x1a1479b8b670c26 0x240c42a89830d06 0x1e640eb81df0d4a) (w 0x14842a18547031e 0x27e422685670ada 0x1c630289e5028e 0x110c21f8a271c85)))) (q (q (q (w 0x1c630289e500e2 0x51e6dc84ff13c9 0x34aa1b1c6a11269 0x18140a344438d42) (w 0x26c40c4479980e2 0x1b445438c109307 0x2d9e3508836944f 0x2ee418182ff0c59)) (q (w 0x279421f8e429753 0xaa408788b69773 0x1f0c2cc863f03de 0xcc3b28761130e) (w 0x130c1c283a913fe 0xce481846d125a 0xcc20e80771459 0x184c49980310ae2))) (q (q (w 0x20d4307860b125a 0x225c0c786a51206 0x2ee4721837f0a86 0x36e44f284f90a06) (w 0x130c4fc844d0c0a 0x1a1a019c79900e2 0x390c1fc83f70cda 0x18146dc89e509f2)) (q (w 0xcc3cc8071089a 0x1c635088568067 0x2152087c6a51199 0x1a9441a43a98d4a) (w 0x13e6352890287f3 0x1b4c3b18f370955 0x13e40a280fb15ba 0x13bc30283a907f2))))))))) (q (q (q (q (q (q (q (q (w 0x63c0d981b51c72 0xcc2b3856b0986 0x11244f24799990a 0x146a5dcc0330896) (w 0x2f8e3688a1d1e6e 0xfe429084f915ba 0x2f1c0c7814513f2 0xea41bd8147112e)) (q (w 0x151c3028db91c86 0x1e64642853f0a86 0xce5dc8033089a 0x29320a3c77719a9) (w 0x113453b854b0d4e 0x148464e8a2b0066 0xcc35388e88f33 0x11cc15d8ef893f3))) (q (q (w 0x2ee63d685ee949b 0x88e11582231399 0x27ea0aac1551499 0x273672b89f90986) (w 0x2ea2526c5f714ee 0x180c30b8a2b0cba 0x279430380310c02 0x84c71b4ba993c6)) (q (w 0x95c5d44c119456 0x29dc3cc8a6a9753 0x3274515844d139a 0x18042fe86031e66) (w 0x278c4f286070062 0x17424e6ca2b0cda 0x19b45154c8587aa 0x27943158c109c6f)))) (q (q (q (w 0x28ac79786309823 0x30445268e3993ca 0x28ac22689cd1c6e 0x17f43018f33193a) (w 0x395a4e6c9e50c02 0x278c1138799063e 0x38e41c185210a96 0x18c433483c70d0e)) (q (w 0x18042fe8c9d1456 0x2b344f286070062 0xc7e22689cd0bb6 0x11346088ba90d11) (w 0x2043538808878f 0x19b41e3479993f2 0x28ac4e685db063e 0xf1e14f862c863f))) (q (q (w 0x27943018a031e65 0x13a472b841f13f2 0x130c64e8a2b09ca 0x175a4e6c31f13ca) (w 0xf5411384150f52 0x278c30085fd0ae2 0x260a501c9f913ca 0x8741548335027a)) (q (w 0x2a1c3e185d70c76 0x10543ab874f132a 0x18042fe857107aa 0x3ccc50186870c82) (w 0x273422e83fd0c06 0x27e44f28033089a 0xf0464e8949083e 0x18a418f43c1863e))))) (q (q (q (q (w 0xc7c2728acd13ca 0x1e644f2844d193a 0xc7e4f287150782 0xc7c3508aab125d) (w 0x302c29085188783 0x11b43b085db143a 0x288c1ea859713f6 0x130c2268aa70782)) (q (w 0xd8c0198bd5063e 0x76c0ef84428783 0x150c171444383c2 0x180430183c088bb) (w 0xc7c226844308ba 0x1e6618f8aab0783 0x246428c8a1f0b2d 0x180c29083d508da))) (q (q (w 0x23b44fa88fd123a 0x130c019844d0f32 0x165e18f83c109de 0x165c2a1866d14d5) (w 0x180418f83c1089a 0x165e350892e8783 0x32323ccc6a51259 0x2bd4123801d0192)) (q (w 0x16640258b1b0bae 0x32242b8838d13f6 0x261c4e788e1125a 0x147c3e187651502) (w 0x11b42558761143a 0xcc30886a507aa 0x13bc27c82650986 0x3ec1e0831f1b72)))) (q (q (q (w 0x140c1fc84ef09f2 0x1d861e0831f1b72 0x13e428180fb07f1 0xf0418f8db909de) (w 0x260e0cc8e328ecb 0x1d942558769132a 0x13bc27c84c308da 0xf046dc850307f2)) (q (w 0x1d863b08031063e 0x1d9601986a511e5 0x664516808f1e29 0x13e426186a51266) (w 0x36e428183f909de 0xf043b28761063e 0x151c0d98568863f 0x12ac65a84148783))) (q (q (w 0xe3c1c38763139e 0x62c3a886d30daa 0x18243cc476180fe 0x1df429e851a8ed3) (w 0xf3c575873b029a 0x1df650e89cf082a 0x2d4427c838d0ed1 0x273c20a83d51266)) (q (w 0x312c3de86d5070a 0x33b41d48c8100fe 0xcc35c81b11026 0x159c20f86a51242) (w 0x279418f8569031e 0x1284264877c8ed3 0x3a443b086d10daa 0x6dc07d807f02ca)))))) (q (q (q (q (q (w 0x21fc353844d0ce6 0x159c20f891f11c2 0x279418f8569031e 0xe1c1c7876907f2) (w 0x24ca250c6a51026 0x287428f83d50c12 0x32042368b9f0da2 0x1e6425083c10752)) (q (w 0xc7c352844d071a 0x12863b483f913ca 0x11b407d89f7173d 0xc7c22683c10752) (w 0x3ec3a844c993ca 0x1a9425084c91026 0x15a40c78567083e 0x1da41fc89e5063e))) (q (q (w 0x54c1aa810e87f3 0x36c0db87bd02f6 0x117c1ff847901a2 0x107c22689b90976) (w 0x240c3b48569031e 0x33b4352881307f2 0xc7c4f285670066 0x344078875081a3)) (q (w 0x63c2b3841f1026 0x1a944f2831f0ad2 0xb742fa87ca81a3 0x113434586870b4e) (w 0x32fc3298ad71b72 0x36e42268455089e 0x279418f85671242 0x33b44a080d0821f)))) (q (q (q (w 0xcc1fc8903021e 0x279418f85670d4a 0x64c5f18f2a81a3 0x14846dc84f91902) (w 0x3442a383a90d4a 0x105a087c44d13ca 0xf3c045873b087a 0x28744e7851d0632)) (q (w 0x6dc36886d50142 0x2a7c078812f030e 0x21fc353846308d2 0x150c290891f11c2) (w 0x14fc5a883850756 0x30ec44b818f063e 0x36e4490810f13de 0x3442a386a51902))) (q (q (w 0x24ca0bdc44d13ca 0x23c2b880310c1a 0x26543e28c4b0c72 0x5ec28d87790ee6) (w 0x151c1d485211902 0x225c0c78c3f0f32 0xef433886411876 0x27944f7853f16a2)) (q (w 0x36e408786a51242 0x34622680d1063e 0x2d2c087ccf10ce1 0xea64e98d7482f7) (w 0x194c1fcccdb08ed 0x11de3208670887b 0x4f431e8bf30a35 0x1f5453d44a18552))))) (q (q (q (q (w 0x10541ea84c986c6 0x1ef436a8385139e 0xea40c781451896 0x110c668807f089a) (w 0x34418f8567083e 0x20540d888571456 0x110c1d481b50d42 0x28ac226831f01a2)) (q (w 0x514769836289f3 0x1fc27c85210c02 0x6d4350881510ae 0x110c1d4818f0362) (w 0x113418f80d11456 0x1a840a2885689f3 0x181c018808f1da6 0x14842a3860106c6))) (q (q (w 0x28ac22183a9031e 0x18f6226831f01a2 0x18a61aa86290d19 0x105c1ea83850991) (w 0x26ac36a89cf082a 0x38fc20f8cd1031e 0xea422c81b70c52 0x18f418f85670886)) (q (w 0x11340688a2b09f2 0x13e635088148993 0x116427c807f0991 0x344515863d0ace) (w 0x6c403844c9863e 0x62c62580fb16ce 0x165a27cc18f1456 0x1b544e78c770c06)))) (q (q (q (w 0x110c1d4841f09f2 0x113418f80d11456 0x3422cbc4c91446 0x2bfc03846298c02) (w 0x1b4450e862906c6 0x159c290854709f2 0x28ac22183a90b2e 0x288c226831f01a2)) (q (w 0x23c38a40718992 0x342038c0d100e2 0xd8e04780310c0e 0x18c2221c08f0061) (w 0x6644ea44c9962a 0x29ec4e78db089f3 0x2d8c20f86530daa 0x23fc459856719a2))) (q (q (w 0xc0c0ed83631e66 0x1c4068844d063e 0x15a40d888408b2f 0x6246c487c9028a) (w 0xc0c1b1818b16c6 0x17f231ec071063e 0x159c3a8c60107aa 0x273c63b8419083e)) (q (w 0xc7c1c6863d0daa 0x333a31ec0d106c6 0x159c2b4865308b2 0x113472b831b19a2) (w 0x1c406881db063e 0x1d8431e85968ec3 0x10622cbc0d10c06 0x3e41ea818b144a))))))) (q (q (q (q (q (q (w 0x27541c287c90bfa 0x194c1848b5119a2 0xd8c2cb860115ae 0xc7c068830303b6) (w 0x13222cbc44d00e2 0x17046af8c3b0426 0x273c730463d8c06 0x362420f818b0daa)) (q (w 0x1a0c10983090c62 0x17041b1860115ae 0x165c31e86030606 0xcc18f80d100e2) (w 0xc2427c4597889a 0x63c1d4859700e2 0xc7c22681db0b2e 0x151c6f5459781a2))) (q (q (w 0x34418f844d0ad2 0xf1c26445c1831e 0x15242df8457060e 0x1c4068831f089a) (w 0x2f5c4d88c9d0b2e 0x18b21e3c5c109f2 0x1134183863d9a72 0x2f5c2cb807101a2)) (q (w 0xf1e1e385c109f2 0xf544d585db144d 0xd5c2fe89e30d22 0x18b46d18bf117da) (w 0x11342dc8d391e66 0x165c1b1807101a2 0xc7c3d344f9878e 0x34422684f90c7a)))) (q (q (q (w 0x88a27cc59700e2 0x17442eb8c17128e 0x2a1c3eb839102aa 0x39fc7698b710ae2) (w 0x26ac0a986d10da6 0x2fb42fe89e307aa 0x185c226867317e2 0x3ccc2d183c706c6)) (q (w 0x55603880d10b72 0x395c59c843d0d0d 0x17f41ea85710f2a 0x55431685f90c02) (w 0x168c2df85b91e66 0x34418f8033089a 0x5562cb836300e2 0x395a2dcc6a71485))) (q (q (w 0xe1428f846d16a2 0x1b4450e831f16e2 0xd8c27c85b90312 0x18042fe44f9878e) (w 0x194c3a884f88b83 0x34418f844d0ce2 0x19c20aac15500e2 0x170227cc071063e)) (q (w 0x16e62a485b91da6 0x34422684f90b7e 0x32741e3836300e2 0x34227cc1550a42) (w 0x32741e383630b72 0x16e622681550a42 0x395c61d8cb30991 0x3ccc2b88b0b08da))))) (q (q (q (q (w 0x1a14320831f0c06 0x16fc2cb86550c5a 0x113427c80d10b72 0x278c09e83d500e2) (w 0x18a42fe8ed302a6 0xd8c0aa8521078e 0x15c42368c4282ab 0x3264641831b112a)) (q (w 0xc409783051776 0xa7c1278299036e 0x132430185210a8e 0x16fc22989d319a2) (w 0xd8c18f803306f2 0x7740388155078e 0x172c068844d03be 0x54c44a44f987aa))) (q (q (w 0x34e422c83531da6 0xcc4f785670d1a 0x5541e38363063e 0x34422685f903be) (w 0x1a1a27cc4f90b96 0x13e429085b999a6 0x77c0388155063e 0x13e6068844d0bf2)) (q (w 0x27c464c8db31195 0xc436a81b7060a 0x312c13e829f049e 0x180c42984c90c0e) (w 0x27bc55e86010b7e 0xf1c1b1853f0a8e 0x13e41d481dd00e2 0xc7c068815503be)))) (q (q (q (w 0x77c2fc85b9089a 0x1c40aa831f089a 0xb746b244f981a2 0x33443298a7b0d22) (w 0x359432a86708b83 0x17022f8c5f10c5e 0x17062b385f11b5e 0x35922f8c6011239)) (q (w 0xe0a2fec6011426 0x17f42c386831386 0x17062e0853f0a86 0xe0c2df862b0991) (w 0x17dc2c38cd1157a 0x194c29f8b448bfb 0xc7c068807102aa 0x1c40aa85fd089a))) (q (q (w 0x17f6226831f01a2 0x1d3c3e184770c71 0xe343ca84190b46 0x11de23683d50ae2) (w 0x18a60a987711355 0x18ae6c78ccb1191 0x11b4290817b1e51 0x54c3148ed308c6)) (q (w 0x180c6c7862b0caa 0x13e401985c107aa 0x17f41b18597078e 0xc7c068807102aa) (w 0x30bc5b8417b889a 0xc440a986290636 0x17040bd847707aa 0x5542cb83c709f2)))))) (q (q (q (q (q (w 0xc7c038836301a2 0x39942b34629889a 0x3b4c36a8521139e 0x2d7a315c3d50312) (w 0x180c2b38f2908a6 0x13e42e0817b08ee 0x3440aa80330b2e 0x113418f807106c6)) (q (w 0x1e04665884282f7 0x1a44229843c88ef 0x151c1e4856702f6 0x18a4315814508ee) (w 0x13e42e085fd0c06 0xd8c18f8033089a 0x1c40aa83c70b2e 0x23b42dc407181a2))) (q (q (w 0x2f544fc831f089a 0x2ca403887650066 0x2f542b38cd10ca6 0x1d944fc803311da) (w 0x346226831f00e2 0xa7414c8dbf036d 0x16fc2b284c90a8e 0xc7c1d480d113de)) (q (w 0x2f544fc844d11da 0x55603887650066 0x35b445f824f1931 0x19c410986550e22) (w 0x23ac45481550062 0x132435286a111a6 0x23c44f785bf0aca 0xea45ea80d10c02)))) (q (q (q (w 0x1d94476831f13f2 0xcc03888ef089a 0xc1414f81b682ab 0x55418182ff1ada) (w 0xea42b284c90a8e 0x23b44fc89ef0b7e 0x1d940198bd501a2 0x180c226831f00e2)) (q (w 0x3082019c0710eca 0x2204425407188da 0x272a068c0331186 0x6ac71641558066) (w 0x68c5ec87f082f7 0xc146718827108e 0x35b42fc86710b7e 0x31820d1c30305fe))) (q (q (w 0xfbc60e828103d2 0x2a1c1138cdd0bae 0x181c44841ab963e 0x18ec15881ab0533) (w 0x1f1430088f10ae2 0x219c30b86730fda 0x19ac26441ab8482 0x5ec402829f09ca)) (q (w 0x22442fc868d11da 0x6ac45f83530c0e 0x23bc0d186410ca6 0xcc18182ff1ada) (w 0x209a0bdc6030c0a 0x18140bd81a3860a 0xe146b7898882f7 0x23bc3038b511122))))) (q (q (q (q (w 0x3084329846d11ce 0x5ec30180330c82 0x35bc14c41ab8c0a 0x6ac33885a30b2a) (w 0x5ec3f687d711de 0x15c401986050c06 0x6ae301860511de 0x18140d5860111e1)) (q (w 0xa6614386bc8357 0x2c8a14ecd6f1b35 0xa4c5c7429f88da 0xd8e34b88f6863f) (w 0x209c07d81991755 0x2b721e3c3050066 0xa4c68943c98332 0xdac0a8814d0726))) (q (q (w 0xf24257818b1a22 0x12ba226c0fb0332 0xd4c2fd44778ece 0x13e6019899e8993) (w 0x2c7a2b2c193108d 0x3a8c73345978dca 0x2874297852b0a3e 0x2c7c573838f070e)) (q (w 0x30821c3c3d50fde 0x175a295c5810af6 0xe1a2dcc1bd0382 0x11b43f7852b06da) (w 0xf5458f8a870b72 0x14ae047818c870f 0x147c0c68411095d 0x198c3d18da68b73)))) (q (q (q (w 0x241c6988b8315c2 0x1706019886b11f6 0x17f604b80390175 0x18a64e48dcf1b95) (w 0x18b667d8b9d1869 0xc2426189f31209 0x18be4838de70276 0x3c431eca5f030d)) (q (w 0xcc436803b0c5e 0xd441aa834d02d2 0x373c09e8de7066e 0x18be35f84f882d3) (w 0x1a0e078866b830e 0x240a342c13d1bce 0x3484316880712d6 0x23f42618a6111f2))) (q (q (w 0x1e0c39480331bce 0x15745c18dd88dcb 0xd9c48284d509b6 0xc245308527160e) (w 0x1e0c3728a3f11f2 0x1b443678a1d0e52 0x379c46a886b11f6 0xec10381d9027a)) (q (w 0xcc342831b1b9e 0xc430988e68e23 0x37bc6d580850e9f 0x34341a386b1039e) (w 0x235443588fb06ce 0x241457c80ff1bce 0x61c10388ab0612 0x1c446f3813d0312)))))))) (q (q (q (q (q (q (w 0x27ac28347118066 0x1d3a1ddc3bb0a92 0x379c4038dc30fd2 0xeec0b3813a8a0f) (w 0xdc2838d210166 0x379c47e818900ee 0x373c01d8169027a 0xc2410882130636)) (q (w 0x3ac0b58d568777 0xb4433284c30276 0xd9c1b582490dbe 0x1b4c36789690e52) (w 0x23ec18489050776 0xc440b28de710d6 0xec10381d902d2 0x241c01986851b9e))) (q (q (w 0x2f201dc31b0e22 0x21b21ddc9030df2 0x141e07481671d36 0x1a1633682e10619) (w 0x5b42ad810d0179 0x1a1434585211292 0x373c01c8de711fa 0x436261803311f2)) (q (w 0xdac104863505d9 0x1a046f783470d62 0x2824027867b16b2 0x6240c3851d0e66) (w 0x1c3c4ed878d0f0a 0x1b9453089dd0d9e 0x130c08689070a4e 0x379c46a886b11f6)))) (q (q (q (w 0xec4558169027a 0x23f469088f90636 0x4ea086c5db0066 0x61c03b80f10a0e) (w 0x1c4609e8de70312 0x9f414085fd0061 0xfac3a08b8306d6 0x157423f841f0766)) (q (w 0x147428d868114c2 0xac09d45fd8a4e 0xe405e80bb02ce 0x1d3e6e489028d03) (w 0x3ac28384e5012e 0x376a283c03911fa 0x1a2c283817d05c2 0x1a0420f855d0a42))) (q (q (w 0xdac0198de704fa 0x1ca43c185fd120e 0x1b443678a1d1412 0x23ec2ed810d0e22) (w 0x4f46f388d510d6 0x373c01c803b02d2 0x23f469088f90636 0x1dc736410d8066)) (q (w 0x1b3c3c481890aba 0x149c1b587290e62 0x59c0b5868d120e 0x373c01c813d1bce) (w 0x3c44a9836a82d7 0x4f46f3816b0276 0x241a0b5cdcf0072 0xdac344873119be))))) (q (q (q (q (w 0x130c0198de70d0a 0xc6c01d816902d6 0xcc47e8d2111f2 0x13943a7416b821a) (w 0x59c43680bd1d26 0xe447e80eb01d2 0x2412283c27d1b9e 0x1ac427e820f0cce)) (q (w 0x2cc6f7834700de 0x1dc027836716b2 0x61c583873312d2 0x276c3c687870312) (w 0x241c3728a610d9e 0x23ec26186850d12 0x4f46f388d510d6 0x23e46e780391156))) (q (q (w 0x9f401988fd1a42 0x5a401d810d02d6 0x1a3448345fd8636 0x2cc615816d0a4e) (w 0x1a04078802b083e 0x9f428385fd0276 0x379c019810d02d6 0xe401d8169027a)) (q (w 0x348447c831b1b9e 0x3a04481403b91fa 0x5a61a88e8e821b 0xea0b5c8fd1a41) (w 0x2a4746416d835e 0x190c6fd87408153 0x156c2ae84db09aa 0x5dc36f86b70a42)))) (q (q (q (w 0xd9c19b82cb0492 0x1b3c50487290f06 0x62c57789650da2 0x4ec18480f1120a) (w 0x379c46a886b11f6 0x81c0b283111156 0x141e03b814f0066 0x2414086c4e50219)) (q (w 0xc2410980bd1126 0x23f40e8806b0126 0x141c07180eb1bce 0x5ac47c803f02da) (w 0xf2c71745fd835e 0x864482810d017a 0xbc44983090426 0x141c07585fd012e))) (q (q (w 0x23e40d78de711fa 0xbe0b6803f02d6 0x1ca424489710e81 0x13f4482836b0cca) (w 0x148448186f91daa 0x107c21284290842 0x1e343ec855f0ab6 0x235443588fb12c6)) (q (w 0x23e40d78de711fa 0x5b401981d902d6 0xd542ff410d8986 0x18c409b860102ee) (w 0x336419843cb83ae 0x2f41e581710c02 0x2ec410c81370152 0x240c184803f035e)))))) (q (q (q (q (w 0x239c086827d050e 0x23f404b80991126 0x4de0b6814f02d6 0x5c603784510179) (w 0x2f402b8607013d 0x3ac27242198c0a 0x23f410c81af0152 0x4dc0b6803f035e)) (q (w 0x379c30f4219805e 0x23f403784fd120a 0x130c019816b11f2 0xf2e10c8903005e) (w 0x1ccc0498d9f1125 0x38c3c6833703a2 0x2524054897502f2 0x240c1e580bd083e))) (q (q (w 0x6bc6f388fd0432 0xcc01f816b11f2 0xbc09b84c302da 0x86607181748153) (w 0x156c743852103a2 0x258c086878d11ce 0xa6c05380ab1126 0x130c09b80a904fa)) (q (w 0x23e40d78de7005e 0x5b4019803f02d6 0xc2430f8904805f 0xd9a053c0331bce) (w 0x29c47c40a99dd6 0x252405440a782d6 0x2a60198de711fa 0x4ec0788e310e29)))) (q (q (q (w 0x1e3439989950152 0x112c4ba80eb11ce 0x1be405d841f09ca 0x379c47e80a71206) (w 0x7640b588f9035e 0x29e017816d007e 0x7402582cb175d 0x1c640c582ef05e2)) (q (w 0x1574615878d132a 0xcdc12481770a42 0xf42054c36b06ce 0x7402580c90d6a) (w 0x61c17782f10aba 0x1b3c38787890316 0x107c05487290e62 0x241405d84db09aa))) (q (q (w 0x4ec184821301e2 0x379c46a886b11f6 0x5ac47c81af1156 0x5b4019803f040e) (w 0x29e05384c3005e 0x7441c183b9006d 0x844059806b00de 0xfc0d7812b0426)) (w 0xbc47e80e301d6 0xa7814e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(22,8486326530506415587471),(23,529893349174641869461971394646),(24,1425454),(25,129),(26,69521020050158875686846614),(29,529893348842600477235247980630),(30,65289410570967669760229511),(33,4888595568657767060404891605606545),(45,74961887142613322904313953),(50,1053937981860438171),(56,70376529608791),(57,544755279439118145865691332752),(72,74962256289190918019350625),(81,9150620989088540393569),(83,529901509903593659520437592150),(87,544756790596415182150296567953),(96,10552798666438186573843),(103,8117414157133615882380),(104,11806925115755695177760),(111,64383048328715367900954771),(114,38690090862204860565749792),(115,8117409665079062012051),(122,1139547610761994428),(135,75264635318065312367788238),(143,963855542610223238),(159,15089733908563463725062),(160,123615100178949695544115210),(163,1932103070188691482),(165,14351864159359312551942),(167,117660227911766),(170,491552),(171,9335043363591919697952),(175,12483526811),(176,1026944424327389391),(180,7896057746692873887830),(181,8301998689811487137878),(182,64684246671375855040733270),(184,72845344589573134576918664),(189,9335174030109896532046),(200,1008892084880678937),(202,576514083986317326),(207,1585329197751664657),(209,1121509569194475544),(211,702645106968297489),(213,1139547611097399374),(214,6509953049),(220,554660008236503444125805297800),(225,576517383058546767),(226,64986515114354248252702858),(227,842273747645841542),(228,1917155),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,194620672491619),(245,13208413748962376736809),(250,10846928735012546469894),(251,2069053383298060412922936460328966),(252,10847144912192706764806),(254,788223404620783751),(256,4685689757393953524968308997357594),(257,136355885252788),(258,69520134534379144305860742),(268,66496823744058005826723980),(269,128103306305670),(273,168798665395774055638519414805783537401862),(278,10994520702001000833034),(279,10994736874783114616842),(280,10994736881380184383498),(287,1053937981860438154),(294,113259898847265),(324,1360149213027319825),(332,4722875446807511818272),(334,767592345192441872949510070319),(335,103375185313602399407554632),(338,131953275027600),(339,14832787602),(341,2028404386284037923462673126735878),(346,68917073721255861844885649),(350,11289668611578937106450),(354,100067639189650),(355,837770147146154130),(361,15385107008019447037972),(362,12550840490),(369,1139547061341618381),(373,794684),(389,15369420952),(395,91276150149420264703877134),(396,856684733725530249477381898246),(397,14362820694),(399,70376327741457),(405,56826413423925238221193362),(416,37782879880563535940763677),(432,2434136767347830231678982132613144),(433,1135020364452995150),(442,14794739153262386675778),(451,576529478961520719),(458,12027664488512367419398),(459,12027736546106405347334),(460,12027736550504451858438),(461,76472970819354333479035079),(462,70126220951342823417389230),(464,1040450275608486038),(465,118211392749703),(468,9335137994166656237728),(477,4340950692645365682779890639568982),(480,1139534415279661201),(483,9187406390841748078618),(484,157236001456153),(489,9187505493132019638479),(493,1121521663084945561),(494,1558286154745438227),(497,121509860958346),(508,8486475167988299972808),(542,626472924550613972558475280584),(545,11677589519),(550,3813863037900892635981432742699575842760310809),(558,1139547061341659341),(560,1080987070167130256),(562,24830951459),(568,1414189110826254383),(571,1932092074401251350),(590,6936818045462168944774),(592,806229553235853394),(612,1139531665762640045),(615,8855401009271242760281),(623,916151798998420677817390448690),(626,1085492868750647441),(636,428),(638,1121521666105114777),(642,14429577351),(644,1117015867454570648),(645,9150688561780017922200),(646,819754099772031030),(647,74961665925842512922214550),(661,1288072927291588630),(662,70370489188366),(665,123315045737123898500644930),(666,123314123386407213708361757),(668,846779545692635274),(674,9187505493131415257245),(676,1139536064882999453),(678,9298172441827256565916),(683,1558293301570953227),(684,316950433453554853059289120856),(688,9335151511563211866289),(689,1558296054108479517),(690,113260167282721),(697,175930249535536),(698,972895730905047175),(699,1139547061341356205),(711,61479310120979048118855463603131711554),(715,70376529477682),(718,1049465721267609810),(723,626472924366164552817562976456),(729,13282160193960348811304),(730,13282196222757367775272),(731,13282196226605859799080),(732,856757880894989669439354650646),(736,7626809997434823876970453330796584),(737,626468388938756412872705859722),(738,76473708734157127096631496),(739,8855486620552029077654),(740,74962293209714411527602344),(742,76471457997153916479946886),(757,76473708756678421285077164),(758,307042076882487431396084695084),(759,13429788193594314162220),(760,16175112298),(765,1139531665762648237),(783,4722911480553474293792),(788,529895163227562166648887623766),(789,68010046828691326589157390),(790,8892357587948841181337),(791,287),(793,136904567431383),(798,576493739799953430),(808,112443752373287389384572978),(811,136355885293748),(812,138554908508340),(813,13872496542763753201752),(821,2147696662),(833,10133700634),(841,3473536),(852,14351864145614343323654),(853,8892393620597372199057),(854,14499438098204019736582),(855,123709488226505),(856,14315123789751604543522),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,1026944424863801489),(861,231450889044006),(862,4722875446807511826464),(863,3514655),(864,3547451),(865,8301953677456122576942),(866,3858165046749624543627380540409872119138213894),(867,247613398214211335395356065807),(868,1666390692912095282),(869,118477903405421912725274630),(870,3514649),(871,3383583),(875,70370891898894),(876,75264524628598619060306077),(877,14499591230488700059682),(878,14647165183078376472610),(879,2515266397298923014271456770277404),(880,14499591248083033849922),(881,3539072),(883,3186983),(885,3285287),(886,1139544862049927341),(887,3186987),(890,3350827),(891,38688541083473598684069905),(893,4722830383870988599310),(894,24181431311148993462222862),(895,3547439),(896,2271877479334687806636249575604240),(898,3186995),(901,3350835),(902,1085491220019650705),(905,1080977166776803345),(906,1974318),(907,32439284269078),(908,3547447),(909,1288072928097067040),(910,3416379),(911,9187564041576979857568),(912,13208332681418425950255),(913,8707921652069984190620),(914,3350845),(915,1035908187906162790),(917,563013731270230048),(918,4464621029226359152672),(919,13355929156954645553199),(921,3547457),(922,70372435574806),(923,2028448957264014187361744988487686),(924,3187015),(925,14647165200672710262850),(926,1288059731944095769),(927,14942313105852063088706),(928,15052993570294320398402),(929,3285329),(932,15089945614031377539106),(933,129758144315435),(934,1661872248267030542),(937,111225787599529900205940815),(938,3514703),(940,6510051360),(942,1080944184179867760),(943,1085497268139065425),(945,3449175),(947,3514711),(949,563012083009773610),(951,623997044287575777869322453192),(952,157785422118938),(955,3514715),(964,3514721),(965,1116972981198831736),(967,1053922586415644778),(971,2941056),(975,118761684885527),(978,108208048433055081740124230),(980,2974031),(981,65591900352349801517555852),(984,12618036865563303231567),(986,68725987016736),(988,1666400589724663858),(989,1666400589724704818),(992,1135043453593067613),(993,3416435),(994,3449203),(995,1080967825961844848),(998,188022394642454),(1000,68725986951200),(1003,3449191),(1005,122408203798455938494070850),(1006,1013428677374484683),(1008,576529479565672508),(1009,119305602539624),(1011,53199119357155448965939336),(1012,1288072926284955665),(1013,68727597662268),(1014,3440768),(1015,4722758341122505392198),(1017,12322906983028797079631),(1021,8301994203254759858316),(1022,6973711533054597242934),(1038,684627416971264024),(1054,8486470661086043586694),(1069,37783101309046414865981457),(1070,846779544618852499),(1072,819735405792378934),(1074,837749804301860922),(1076,927821796849270862),(1078,963869287847886934),(1080,1008886590141939808),(1082,7822338331537795268742),(1084,68727597858920),(1086,9187505470039792181420),(1088,1441222253462421533),(1090,2454431560583041301546289728946210),(1092,1135006073687965820),(1094,12766687180663011598369),(1099,9335174022963675136160),(1100,170427993727014),(1101,576493741612023834),(1102,1360181098931675150),(1103,93700606493217123155705906),(1104,123709555343393),(1105,1013428126947156118),(1120,9150593984536695742522),(1183,7600743172038122463310),(1184,118761685942343),(1185,7969961829224621981831),(1186,196819561537603),(1187,196819561537571),(1188,125359158403281),(1189,1116971880479072305),(1190,69521167655635012883234963),(1191,1012731670923939723002725548064),(1192,2629919),(1194,9150621011627119288416),(1195,940910601039015845912944279638),(1196,190773857746976),(1197,1292603465826435104),(1198,972895731106586825),(1199,157234122457110),(1200,10552654605132086648854),(1201,238052857741344),(1203,563016481660346471),(1204,3449209),(1205,1441222257086300177),(1206,123157785346075),(1207,1026940026482163865),(1208,1022662088029662530512739385376),(1209,1139539913106481325),(1210,193520556769360),(1211,126456320278555),(1212,38689205292379183065022478),(1213,3383424),(1214,2150183021712667094620374800023562),(1215,70376865300568),(1216,576514084792041504),(1217,1288077327485755417),(1218,576514084523606048),(1219,3481959),(1220,576519583088295974),(1221,3088512),(1222,139104597278781),(1223,563012083009585200),(1224,576522881690370096),(1225,1026937277300465809),(1226,3547423),(1227,11142297321521979711530),(1228,837755302798901281),(1229,4169401060405050466336),(1230,138554572284025),(1231,3506304),(1232,7896026202251343618098),(1233,2176931999321182961678),(1234,1288077326143643680),(1235,1080949679992578107),(1236,108205613165563492789141574),(1237,157234122457102),(1238,118761685377159),(1239,11142315338119512449038),(1240,15033565217),(1241,138555110064257),(1242,8633918497494601515146),(1243,13577348635934796931113),(1245,1771099123350495248398),(1246,139104596893867),(1247,2629947),(1248,2028478670243140771177216585777168),(1250,188022327394326),(1251,1139513522008596634),(1252,963850593868234838),(1253,8590426144),(1255,3481935),(1256,2744448),(1257,1085491219751575712),(1259,3449143),(1260,916151800548483178192161341490),(1261,3383643),(1263,12766281919373274439758),(1264,8264992611671437213754),(1267,972895730502393991),(1268,10470162465),(1270,9335079445721024561305),(1271,1139536065151606984),(1272,3481903),(1274,16980418780),(1278,391843407506702362),(1279,188022394642502),(1280,4722830383871055749134),(1282,1040432131183337622),(1283,9150593984536427307062),(1284,3416445),(1285,68008792688825782694953014),(1286,14315123807345938333762),(1287,16980418748),(1288,125906296438807),(1290,1414163272303042586),(1291,3383631),(1292,2892111),(1293,9335137994166656278737),(1294,3416411),(1296,190221686333466),(1298,2744607),(1300,136355549806721),(1303,138548934582331),(1304,70372771102752),(1305,68722698223645),(1306,1035930179346415677),(1307,190221686292539),(1308,1135035759427665981),(1309,13208413754460270542886),(1310,2535600816102142132265419658395682),(1312,1053965465020031072),(1313,123155772080155),(1314,118211795427475),(1315,1035913683047768091),(1316,70370891841550),(1317,3481969),(1319,138553498763357),(1320,1441222252657115153),(1321,6494024117452704669832),(1322,136351657074856),(1323,1711436585998450748),(1324,7969930299079226892424),(1325,70376865202264),(1326,12550840474),(1328,12987084357369814777888),(1329,68726658031645),(1330,14228807835),(1331,2028404384168011861222355525255174),(1332,2170465435547780508135207559380998),(1333,1139544862318362829),(1334,1135020363916157006),(1335,170428262178838),(1336,175934545068064),(1337,38687840102695747849551898),(1338,1414162722278686746),(1339,1121521666105204940),(1340,1134986279256711183),(1342,1666385743700254775),(1343,12987016787981636993041),(1344,3481963),(1345,9335169523762295701716),(1346,11806997188738197872672),(1347,3416427),(1348,117657945169943),(1349,139102986403949),(1350,4722848401019082522671),(1351,1085491220020134095),(1352,131953073455153),(1353,131951059410991),(1354,14020088508102268911676),(1355,8486470663288824971398),(1356,14228807815),(1357,13577366650333239574576),(1358,118211594215559),(1359,8412710711340798935190),(1360,3394592767814075154457),(1361,1103507267595632840),(1362,8154397743114857177230),(1363,1026944424662982860),(1364,968389382498336903),(1365,1121521666642092236),(1366,123159127375905),(1367,16644415640),(1368,129758144315562),(1369,128657893703713),(1370,931007081019907730490600194160),(1371,9187577558973267247304),(1372,1914056233065988110),(1373,8486326530506415587462),(1374,1085492869623087313),(1375,1135044010866049236),(1376,14564352146),(1377,118210788769938),(1378,10470228001),(1379,123709555318944),(1380,123709823721632),(1381,9335174029561080512725),(1383,247614305056154502556540813318),(1384,95667175931953),(1385,1139513521673158810),(1386,8855450584058294812829),(1387,136905573990569),(1388,819750799357165583),(1389,827042477460455760500823244872),(1390,1288077324331466777),(1391,576493741612130330),(1392,8389599320),(1393,576514084792107040),(1394,70374918864922),(1395,576519582350196815),(1396,68725986967626),(1397,247613398214211335395356065798),(1398,1121520016703504534),(1400,175930249314333),(1401,1053958323832209555),(1403,13356005721448725102666),(1405,1026944424662892697),(1406,190221686226973),(1407,1558304301116940317),(1408,3948044635120364806186),(1409,1288061931168702486),(1410,1040449725315375251),(1412,576504186167099418),(1413,522471439019425866),(1414,13577312604388663763017),(1415,1445698915055034400),(1416,102815746965565),(1417,265742616732319766),(1419,13577312604388730871887),(1420,12987052816778052313120),(1422,576509136654090262),(1423,3408000),(1424,1116992771535577142),(1426,238047958712342),(1427,576529479565672540),(1429,576529479028670524),(1430,1288072928097067030),(1431,576493741612089370),(1432,576493191252230170),(1433,118761685926023),(1434,53332488683545),(1435,576490992228941846),(1436,8486475169637500305608),(1437,616567892894588977933727752392),(1438,1121520017039089872),(1439,544999334170386520),(1440,1288077325875019802),(1441,2068998919981883390543564107759622),(1443,4612167947020373565454),(1444,13208413754460270772294),(1445,1121530463808970968),(1446,75264524628598618725212360),(1447,12766281923774676959310),(1448,118761685942470),(1449,15089733922307694616582),(1450,9335169523212002951373),(1451,190221686227003),(1452,175930249486368),(1453,14315123789751940145186),(1454,7302553858654636807934968194465862),(1456,170430141227058),(1457,1288077325875019790),(1458,190221015138363),(1460,2951834876848168452110),(1461,9298240005718076661856),(1462,1040450275608510671),(1463,972895730301067417),(1465,1040450275608289415),(1466,1823994135250690054),(1467,13577380161132188794897),(1468,576522881958805521),(1469,157240564908054),(1470,9335151511563212128460),(1471,100953275899579284265820174),(1472,1012721393541574235948188811274),(1473,15089999657227509891106),(1474,8892357587952868188320),(1475,4722929492201660964893),(1476,16617114724944771795730637837180223498),(1477,2842752),(1478,104581381609634147943546934),(1479,8590327840),(1480,950361788238839958),(1481,11879317536),(1482,123708816728209),(1483,123616539322239865447612450),(1484,2914851302415557541920),(1485,2951834876848168452113),(1486,1026944424931295389),(1488,13429788193594314203180),(1489,118761685901513),(1490,1441222253462593568),(1491,1441222257891827744),(1493,70370891874326),(1494,1558304300445851707),(1497,14905419600110645796898),(1498,4722929496602325114972),(1499,13356005721448725102671),(1500,14315231909132372639788),(1501,65289927034732197483986958),(1502,114852675792873177769017395),(1503,70374918905882),(1504,9298280537015480721624),(1505,576504185160417297),(1506,1932092624492707862),(1507,1013428676904296593),(1508,113259361976353),(1509,1139544860908806301),(1510,1135044011470029001),(1511,1338782651207984607975840436797446),(1512,203421664428114),(1513,1013430876330262673),(1515,15033663521),(1516,12684623904),(1517,1666400589724794962),(1518,247614305093061503154592694290),(1519,8633913996085943459883),(1520,203421664575586),(1522,65289927079803932852248712),(1523,13208332681419164295238),(1524,68723436552224),(1525,8486322008206566809616),(1526,1139547609687875765),(1527,103366642786331),(1530,544757697290793403921059741836),(1531,968390481405984914),(1532,846779546498138282),(1533,247605539200129040543652315146),(1534,7383693401798483610300883088785451),(1535,1504253408134668358),(1536,1049457474863268041),(1537,13355924648406880313355),(1538,8296332496021207130562548075782162),(1539,262466865186225991416331493382),(1540,235851150450710),(1541,1139547061006074073),(1542,190221350682683),(1543,4103505916690493054526937070523963172245274690),(1545,1630362445917511759),(1546,118207567044679),(1547,1630361895557636173),(1548,14020088512500718198876),(1549,7637771781922016583734),(1550,307042983687456028022492430370),(1551,76473192009122789901680778),(1552,70376529608786),(1553,175928370495513),(1554,576529479901216860),(1555,103916064104594),(1556,842273197286178962),(1558,3506273),(1560,846779546028187787),(1561,1058449279075721355),(1563,1558304300781396027),(1564,1085481871217631337),(1565,14430118089),(1566,76472970648196653763477643),(1567,127008090284233),(1568,103366643761299),(1570,968376736504135827),(1571,968382781602865235),(1572,1139539913106366621),(1573,157232310493198),(1574,134702389682322),(1575,896344759033901351275193958474),(1576,98416425255046),(1577,3367548648892260790728930442054176270729756678),(1578,842273197621723275),(1579,170428262178854),(1580,8265082711149895884847),(1581,69520097640890996886749318),(1582,2089335797133173826439968242941962),(1583,1666395639640449079),(1584,576487143736950822),(1585,15369625702),(1586,29922832695026112912244742),(1587,123615100178949695544049670),(1588,70376529518642),(1589,94912114091322507063074863),(1590,13060772240176380764199),(1591,8486511180284925698087),(1592,68917073748281311054004381),(1593,1666395640982986802),(1594,113259361722383),(1595,12322888959833724805134),(1596,576504186167099414),(1597,1540279456911474743),(1598,62266542601580736218923030),(1599,1080966175620202523),(1600,131951865233435),(1602,1630362445917470799),(1603,12322934001327489499150),(1604,827016490278240978391219650574),(1605,68723436568618),(1606,163425616307353245215308726278),(1607,13577348635934797389872),(1608,9335079445721964552407),(1609,842269349062525062),(1610,1139547061005811892),(1611,138548934877277),(1612,9334894774494990540970),(1613,127558852591782),(1615,6863013050369096958087),(1616,1008908581582118970),(1617,968389380350853254),(1618,1504261104783188038),(1619,1504261104783187982),(1620,968374537145409671),(1621,972895731240321170),(1622,138548935098401),(1623,7600878270131204579382),(1624,1035927977034801206),(1627,9335151511563211866284),(1628,1139513522210095274),(1629,123709823385689),(1630,1013397885478183005),(1631,1026944424327389329),(1632,12987016787981905813536),(1633,8855450581309045489808),(1634,13577348635934797389871),(1635,65289410570967669760229521),(1636,9187564045973885362352),(1638,231453774987314),(1640,8892357587952868196564),(1642,1558304301116940314),(1643,9187505493132220924064),(1646,13355929156955920621615),(1648,4787193422950786419182440184782988),(1650,794672),(1651,9150548933144977547322),(1652,1117015867252736089),(1653,1135035757279961163),(1654,1080981022584717456),(1655,190221350682650),(1656,8597218685024632193230),(1657,16443400338),(1658,626471413208890032881357258924),(1659,941344690761965702),(1660,626464157735231702525732356240),(1662,68915671624569631903293579),(1663,911200340408682802216799174704),(1664,1010267275345448851108805279782),(1665,8855364996965891448886),(1666,8412728725739174199456),(1667,927841582420713487),(1668,1013428127618302105),(1669,14832787611),(1670,1441220608355901472),(1671,136903627759817),(1672,175929444130848),(1673,1582191371073917348503010435743750),(1674,563013731270000669),(1675,1612347497450889254),(1676,70372703862806),(1677,8486470661086043488339),(1678,9298194954321929101383),(1679,9298276032309361516649),(1680,1026944420635943057),(1681,14462490573459618586630),(1682,8265069165717538734161),(1683,100954161428872561093558286),(1684,9150639029324163661929),(1685,1116991675178483832),(1686,12618581870388051640342),(1687,1558304300445851674),(1689,1630361895557521450),(1690,1117027412192166038),(1691,10470252679),(1692,1139543211641249949),(1693,203417436569687),(1694,8523422706478744264861),(1695,9298276004824792498293),(1696,846779546565165223),(1697,56826413428426639160983694),(1698,8412557571359201657000),(1699,1135039055613829232),(1700,188022394642457),(1701,13208413754460539248710),(1702,13872528070710125273191),(1703,106390195001530327400448017),(1704,68915671624569631903293594),(1705,129758144053323),(1706,18777373921608059924081185396179214370),(1708,9335169525961721348268),(1709,76473708756678421285077169),(1710,896344759624742151614636867626),(1711,8486497688185728516296),(1712,576504187979350030),(1713,810742502202212376),(1714,1053941280395296874),(1715,70372703862798),(1716,846779546028318867),(1717,1026919682631098536),(1718,927840490828922958),(1720,15975362285431414972430),(1721,1008919573410086987),(1723,544988887400448032),(1724,157235464585233),(1725,1008905284121591904),(1726,544988887132012576),(1727,8855473083357954695207),(1728,1504246261309030417),(1729,1288131758478589974),(1730,12483526683),(1731,963872585039691799),(1732,117659959230487),(1733,100953939941889616323723278),(1734,810742502202146832),(1735,1035926881885814886),(1736,1396172513293557807),(1737,9150620988537844391975),(1738,70376327864352),(1739,1504245711217672239),(1740,2515308499047396165929477815418908),(1741,170430141227046),(1742,1693419988130340967),(1743,11806492730052850343968),(1744,1139540463197847709),(1746,1008919572671488015),(1748,123155503644705),(1749,14942159963120948363279),(1750,70371898474513),(1751,16711983320),(1754,11807051242930184871984),(1755,131953275027628),(1757,594274089419844137426158207116),(1758,126454038577185),(1760,136354475212833),(1761,86446091957475162175307802),(1762,11437828105237896060950),(1763,122408351372412926619615298),(1766,10847144907794660253719),(1767,7896048723000072126550),(1768,7627097173532180577970737516093488),(1769,1914089222441812010),(1770,2028404386283927211470834052063238),(1771,13429788193594314154028),(1774,1013428677307007121),(1775,62126433886240),(1776,1288059732145324039),(1777,8412728726285708402833),(1778,1711436585662947388),(1779,14362001441),(1780,792729753094307879),(1781,1085491219751206945),(1782,4722929486154749444125),(1783,14351864157160289263626),(1784,8412728726838752960665),(1785,4612122911575667638294),(1786,8389091360),(1787,8412728728488490205391),(1788,1135043459364593742),(1790,10884029392041627942946),(1791,487304290122605574901487157182466651111458),(1792,117659489140822),(1793,891425031574052344718489354278),(1794,1441222252254461969),(1795,117659489091670),(1796,33067857343278268256500813882572209388418291269666),(1797,76473745632151621244133533),(1798,4722911480553876881456),(1799,1441218404366417937),(1800,75264044999739703767072925),(1801,576519582752784426),(1802,67133518578305132504567109716080394274),(1803,8590426160),(1804,503638508511075218679651362702857299361826),(1805,576519583088328746),(1806,435582699842282609671284381821941234024480),(1807,188031051685910),(1808,2515266397298923009767857142906908),(1809,108202661326189092844003375),(1810,576504185160384529),(1811,32439284269081),(1812,1080977169931051089),(1813,100948589850123809736286222),(1814,70371898556433),(1816,1288072927291637782),(1817,10551929466763308433433),(1818,231453103939606),(1821,1080943082922696719),(1822,76473450448206100000374941),(1824,1950129010549981201),(1826,70375254450201),(1827,12618036865013211848726),(1828,4722875442959758254112),(1829,1139543211641364653),(1830,100067572031634),(1831,1134986277444886544),(1832,238046415110158),(1833,85772310036623),(1834,123616354679154344234074141),(1836,481938491744428046),(1837,4722803382616873984032),(1838,4722848400468722704410),(1839,68723436544032),(1840,100953940049993599566864398),(1841,1053921482944110608),(1844,64684431242410379890196566),(1845,576514083785015322),(1847,12322934004626561294353),(1848,2535548817784198423396314847182882),(1849,9297978721614015414304),(1850,102266795638811),(1851,66498483964537087903039633),(1852,9297978721612069257263),(1853,4722929486155219427360),(1854,166029410197518),(1856,66528037167136),(1857,8264983604474263158880),(1858,1441222257086529583),(1859,62871780292669494613074056),(1860,13208332681419566997542),(1861,1540287703248658454),(1864,1288072926284922897),(1866,1080962878159519856),(1867,1666385744035799095),(1868,1135035756072149085),(1870,576529479901134930),(1871,1396172515172605999),(1872,1558304301452484637),(1873,190222692925451),(1874,104580717310647218790326330),(1875,13208350699117684908079),(1876,66496823744058005491163275),(1877,1630361895893065770),(1878,1288061931168702478),(1879,123314123386405014953541657),(1880,931005871798895159291025457210),(1881,8855491099955487432747),(1882,10552465453942837608470),(1883,86445796998759650817335328),(1884,1288131758478589966),(1885,68725987016733),(1886,85772108308513),(1887,8855473044873370263623),(1888,1504246261309030447),(1889,12987084341975443939360),(1890,136351925075995),(1891,16617236416925606785221221818539524102),(1892,9298275989428407902297),(1893,1288055334098878481),(1894,9298240005716868702286),(1895,7707939643711617773674649356976188),(1896,37887480728195765903539943364824760456),(1898,36558171682014199202284711022618157201),(1899,396364599924097046),(1900,138550948364315),(1901,10552375358860546015254),(1902,9150593986187239162008),(1903,68917073743773313178796185),(1904,10552618576334530281486),(1905,76171477301772560941129816),(1906,9298212957725321977899),(1907,1010193227901060130431339872281),(1908,91284451130204739908780043),(1910,1135043461646254168),(1911,96718788498665282604367901),(1912,576527280341049432),(1913,111225787599529899735777297),(1914,563016480049291293),(1915,842273747041968275),(1917,6774938895399978805198602399047727),(1918,8120565792),(1919,1053939631262097546),(1920,1414163272303042589),(1921,1062978718367301770),(1922,8486466127797655748697),(1923,1080949682677350433),(1924,1932103069383385102),(1925,1892398),(1926,9298167937122211668057),(1927,487301631484064890391735115939970007236679),(1928,8855473062466562695215),(1929,235851150450758),(1930,1925166),(1931,138554236698702),(1932,1288114710880976913),(1933,1414163272303001629),(1934,138554639351886),(1935,136355616063566),(1936,1414228696466153519),(1937,9150666047630171045977),(1938,2454461271749148072789298374869026),(1939,1117021358502240355),(1942,69521167570066619963170950),(1944,226506979008544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc05382130175 0x53a017c03f035e 0x5a419782c514ba 0xec005814f005e) (w 0x18a473440a7835e 0xec0538c310662 0x53c0178169035e 0x2a652e886c814f)) (q (w 0x264c481899b11cd 0x5e405a852109ca 0x3ac074886d00da 0x2ae0d78de711fa) (w 0x6bc0b9806d0151 0x8d44e440a982d2 0x2ac195886d0072 0x5a405480e301d2))) (q (q (w 0x29c449803b005e 0x5ac47c814f035e 0xa540f785c08077 0x1cfc3818673085e) (w 0x8240e786dd0dbe 0xdac1b382f10492 0x156c2ae84db09aa 0xb241838033120a)) (q (w 0x5cc290806d10da 0x275c394878302ee 0x1b4c36780e312d2 0xac0c58dcf0242) (w 0x235443588fb01e2 0xc4445580a11bce 0x5ac47c81af02ca 0x1dc0a7802f02d2)))) (q (q (q (w 0x190c36f40a78076 0xd9c3338249041e 0x1e1c399896906d6 0xcc2ad80e50f1a) (w 0xb2418384c3120a 0x1b4052886d0276 0x23ec0bb81730a42 0x5941888de710d6)) (q (w 0x5a40b588f9035e 0x29c01d814f005e 0x107c21483ba814b 0x2f42728902814f) (w 0x1e344b1827d050e 0x224c47380a70aba 0x23f401c80970132 0x18419540a79bce))) (q (q (w 0x148401980a71392 0x3a4436806d02f2 0x5b405280eb01c6 0x23e401781690076) (w 0xbe0a781af02d6 0x1f8201dc49b01dd 0x2e3a030c5dd0d2e 0x3b9c2ae40a59bce)) (q (w 0x2a606e82c4814f 0x27bc055c501178d 0x1a946ca40e58d72 0x4364498de701df) (w 0x582090c4290abd 0x4ae2b3868b0ca6 0x1b7c3f682cb0d75 0xd9c1b582490522))))) (q (q (q (q (w 0x23ec0b2897b0e52 0x19cc1888de710d6 0x10cc234873e826f 0x14a4735855d0a36) (w 0x23e20b4cb1f143a 0x4f46c4816901ca 0xbb417882a9065e 0x73c40387ed13ae)) (q (w 0x9241a182910526 0x1e0c1b3836b066e 0x235443588fb0e52 0x4dc42488fd1bce) (w 0x25ec0a788ab0066 0xbc6c441378066 0x1c64424880705e2 0x2e3c3718af10526))) (q (q (w 0x4dc483897b0e52 0x4de4558de70066 0x255a0b4c0771ca1 0x14ec4ab416b8a62) (w 0x29c20b6c849120e 0x76601987291bce 0x2fe4119830910d9 0x32da108c14f021a)) (q (w 0x84414ac1dd0caa 0x35da108c6170b96 0x1adc39f8535085e 0x135426d8343039e) (w 0x187c1b38291051a 0x21ac47d89051dfa 0xb160198de711aa 0x157a053c0a71669)))) (q (q (q (w 0x14d4164c43309ba 0xa341a186b7014e 0x20a40d683670522 0x21ac47d82c50422) (w 0x1ca40198de711aa 0x2682108c1d90f06 0xa34162c6df0596 0x20a40d683670522)) (q (w 0x23ec1088849005e 0xc444558de710d6 0x19cc3948033029e 0x10dc67f8d4e8423) (w 0x379c10888070526 0x7643db87830066 0xeee1498ef28423 0xa4405382c91c39))) (q (q (w 0xbc41481ad129e 0x241c0b683bb100e 0x235443588fb0422 0xcc09b86171bce) (w 0x1edc3c187290b96 0x745ba40a78fbe 0x73c6c4818b1756 0x21ac47d8367068a)) (q (w 0x1afc09b8de711aa 0xa341488033133e 0xbc0b58848826f 0xdaa0b5c9070c2e) (w 0xcc6f3816b026e 0x241c3ef87290b96 0x4dc4b58806826f 0x4de39480331bce)))))) (q (q (q (q (q (w 0xcc3948de712d5 0x5b647e80e482d7 0x22ac6c48dc50e79 0xb140b68829029e) (w 0xd9c148828d02da 0x19cc0b58807171e 0x76405388f9026e 0x267c37186bf0e32)) (q (w 0x22ac6f3886b11f6 0x1ca4019814f0622 0x434703803312f6 0x2a041ea85d4814f) (w 0x29c700410d8d26 0x53e0d8862c826f 0x2920b5cde706d5 0x2e0c611416d8066))) (q (q (w 0x212401788291d5e 0x21ac47d85370a76 0x29c434541ad91aa 0x395429a41d98ca6) (w 0x2c641b3802f1092 0x241c0ec890519d2 0x23ec140827f035a 0x224c6f388d510d6)) (q (w 0x116447c88fd09ca 0x29429080a71206 0x26044bd87830e52 0x240c22c88f9130a) (w 0x4dc20f8de7014e 0x24043cb8ea6805f 0x239c2ed8c84814b 0x23fc48085710c0a)))) (q (q (q (w 0x18043498a810c06 0x5aa0d6c0a71206 0x168c0d6863104fa 0x224c30188ff014a) (w 0x18044bd87291156 0x29609b80a71206 0xbc4038081194d 0x267c3aa80a5083e)) (q (w 0x1804302890111ce 0x4dc44980a71206 0x41409f402f8066 0xcb2052c1890316) (w 0x18c2032c32f00ca 0x11b469740a789ca 0x4fe45488b5026f 0x5ae26284cb0e81))) (q (q (w 0x1d020d6c9d10fe5 0x37b20ecc4270846 0xcf444d42118d32 0x2c72164c149058b) (w 0xb3c53343bb871a 0x49c10680190492 0x62c094836b0182 0x30619f8b2a8033)) (q (w 0x49e21884351419 0x4a659e84ef1abd 0x23cc71483d51735 0x2202106c8131266) (w 0xb8465b42cf8326 0x350411d82331ad6 0x3a521e5c1fb1242 0xf2c1a7c34f06a6))))) (q (q (q (q (w 0x7ec3e343cb83f6 0x11460c9885487a3 0xf441a8803317b2 0xf440ff849c87a3) (w 0x5640ad875c8937 0x14ee1e88d688a0f 0x9f414b89e91465 0x17c11988551a86)) (q (w 0xf2c49d853b0eba 0x7fc24d850707a2 0x24e46a38d1487a3 0x24ec17e82ff1e0e) (w 0xf4474a853110aa 0x21541e5893b03f6 0xf2e0ff849b0a0e 0x67413d80931025))) (q (q (w 0xcc1b2836704fa 0xf4619b897b0e52 0x126e11c83cb0066 0xf54481877719dd) (w 0x24cc09e883d133e 0x1844306849d11e6 0x126c00780090c26 0x1f144ec449b8066)) (q (w 0x28c224ecd5b0fda 0xfbc60e4507833a 0xd5478383668a77 0x35142f58301066e) (w 0x25ec39482bf1242 0xcc3f687c513b2 0x1706154860d0c22 0x25c409819d0311)))) (q (q (q (w 0x127409e827b00ee 0x170411983530662 0x1fb435f87c513b2 0xf2c308860d133e) (w 0xb0c3ae82bf0552 0x204a24ec0330936 0xcdc04b83311e32 0x2e3c13e836704f6)) (q (w 0x267c35f861311e6 0xcc0cc86e30e66 0x3a541198305106a 0x1d7415f849d0606) (w 0x126e1e5849b0586 0x127617e83011d29 0xf2e1e5849b05f5 0x1afc394801906cd))) (q (q (w 0x25ec5d5804b0d9a 0x23840cc8a49133e 0x66019891f10fe 0x240c13d82390389) (w 0x66452484d300ee 0xbdc17c80f10032 0x24e401982130796 0x126e24e8e95106a)) (q (w 0x622e0c23905a9 0xb540e2890309a6 0x3c449c849b0b82 0x20d41e582f705f2) (w 0xc0c74a4019893a 0x18f200cc01905fe 0xcd419b813d0332 0xf2c17b80f1065a))))))) (q (q (q (q (q (q (w 0x20d401980190466 0xf443ae42d5860a 0xb540198aaf0226 0x64119832d1dee) (w 0x661e582f905ee 0xb5608c811b0eb9 0x214a1e5c033163d 0x214a1e8c9370a62)) (q (w 0x2d5c421449b8326 0x170658f8a1d15fa 0x379a2fec033171d 0x28743b385fd111a) (w 0x14840198b1f133e 0x18a60c988568bff 0x13c4261827d0bfd 0x23322ffc6b91bba))) (q (q (w 0xadc598462d82a6 0x9be143826e8c7b 0x237a32ac697133d 0x1a061b783730ba2) (w 0x37bc18e83390d61 0x1b041558735030a 0xd9a155c0330dc6 0xcc10482ed0626)) (q (w 0x1aee3a686248d0b 0x3462069c0d310b9 0x6bc66346cd81f2 0x116e56a845a8da7) (w 0x1b762a381b10ad5 0x5ca372c0d91ca5 0x14042e246f982b2 0x2c405744fb89f6)))) (q (q (q (w 0xa4c4ad87e8815f 0x1c0e214898e8163 0x23c447786c911cd 0x24340cd88308e1f) (w 0x1cf60d08da88e23 0x2a6a3a6ca411219 0x6cc66b474f850e 0x8fa3a8cb9d172a)) (q (w 0x13223b0c0b704a6 0x31cc42944c98a86 0x133e26789108a87 0x1c8a3b2c5e117f5) (w 0x8d41314723847a 0x1da6143893a84c7 0x2ac23bec28711e5 0x28946cb43e187c2))) (q (q (w 0x56c75447819c62 0x1e160c78bd71362 0x24423c3c1a11215 0x26c23cace291a4a) (w 0x21f2059c18f0166 0xf545b44797857e 0xa5c0184799921e 0x1ef621684168f4f)) (q (w 0x1f1e45481610a89 0x1f261d683b10c41 0x37921b1c36311e5 0x282418e8a370c6a) (w 0x54c368871d143a 0x34a368c5271356 0x239a069cef704a2 0xf1e197813d078e))))) (q (q (q (q (w 0x58208fc11f1575 0x2b1405985450ff6 0xac5d587cb831e 0x4f401980f1004e) (w 0x20d456e8902804f 0x1b8c39989951a22 0xcc3e58605027a 0x9c17d802d0052)) (q (w 0xf1c3078305023e 0xcbc196824f04a6 0x24b2013c1df0062 0x3262014c9330d92) (w 0x393411f402d83ba 0x24cc0538810823f 0x3aca053c287050a 0x2c796423f850e))) (q (q (w 0x1f2e34d8ba6878f 0x29823eac6a51b3d 0x1a8c09046998d32 0x16e34f805a8243) (w 0xd02102c00b0409 0x1a9477743418a62 0x170e00785c28d3f 0x38122ffc1b50bfd)) (q (w 0x36bc5e047d98d42 0x1fc60de897c8fc3 0x370a3f9c0dd0975 0x140c27d485d9bce) (w 0xd8e1b18ece89f7 0x2ed2435c9b31569 0x1a9435e46978d2e 0x21f634e8e0c8d7b)))) (q (q (q (w 0xd9a021c3790085 0xdc476348918d4a 0x22ae0d78ed4912b 0x1f1a22dc37908b5) (w 0x1a9c30f47c79162 0x1a9e6d7876e8c3f 0xa62111c1bd0445 0x30cc39142998d4a)) (q (w 0x29e13e80a68d4b 0x10f2391c69d1ba1 0x2674771443d8cd2 0x170601985c08edf) (w 0xda20abc6a102ad 0x197402d46a18066 0x23e634e8ef080b7 0x30923f9c0d50fe5))) (q (q (w 0x1a6c060494f8d2a 0x1a6e3518e488183 0x2532021c4570085 0xdf422d46a38232) (w 0x29e48e80a688b7 0x391a3b7c65d0edd 0x15f42ca494d8212 0x148450e856292a7)) (q (w 0xc22b1cb1f08da 0x9ec30a41fb83f6 0x35cc0a98b9a92af 0x20aa4adc8090812) (w 0x146a0c8cebd0322 0x1640be496588c6 0x22fa0afc16302be 0x1bb4343496b82a6)))))) (q (q (q (q (q (w 0x20ac36688c28d0f 0x17c0b146cd915a 0x243c4ad88c282c7 0x18c1f346ed91d2) (w 0x25f60a2884092b7 0x266e0c7817917ad 0x244448989550cc5 0x1e64474499d9452)) (q (w 0x268634d89388f33 0x1ea62e887a90829 0x23da4d9c96f17c9 0x23c47949b98a4e) (w 0x210c1a488d09387 0x57c0bb49cd945e 0x27563728aa482bf 0xdaa1cdc39b096d))) (q (q (w 0x1e6a4eec7410e92 0x3afc47949e38e72 0x27ae08488b293cb 0x27aa4f9c4291199) (w 0x12ac2548c7b195e 0x22cc64788b893ef 0x109429949f9916e 0x14ca4fdc55b0abe)) (q (w 0xd545624a03876e 0x18632180609427 0x11562a284550ea1 0x116a37cc0e30df1) (w 0x2a8a50fccbf08b2 0x288e2a383c11592 0x34145538449143d 0x140c6ee4a1f972a)))) (q (q (q (w 0x289e10e8d52944b 0x151c514c193109d 0x151c0728ac49457 0x27a2515c9e91456) (w 0x96c3464a2d8a8e 0x96c07a4a2f84ae 0x9f470b40f584ae 0x165a519c033067a)) (q (w 0x28cc420846d056e 0x19c43208a2f0a8e 0x2a82519c03301ea 0x14842368819158a) (w 0x28cc1828a2f0a8e 0x158e51780330ac6 0x5144acc9590a35 0x148413e846d158a))) (q (q (w 0xcc1828a2f0a8e 0xcb423684a09467 0x93c51988430662 0x19c432085470a42) (w 0x3d612b8a2f01ea 0x2562250c02d1085 0x9f429081450326 0x28bc2a384a108da)) (q (w 0x158c01980f5049e 0x17f207ac27d02da 0x27bc1dc856d031e 0x77c13e80f516a2) (w 0x335207aca2f0a7e 0xe346a5416d9716 0xb7e16f813a849f 0x12862a3884f13dd))))) (q (q (q (q (w 0x312c4248e331031 0xcf44234563811e 0x22a43f487fe9093 0x2eac4cf81090d7e) (w 0x28be20f856e92b3 0x28ce042808b159d 0x398251bc1e31841 0x6740584a3f93a2)) (q (w 0x29060ce87fe8163 0x258a23dc0d708f5 0xcc5498813033a 0xfc10980bc949b) (w 0xde41018b7c817b 0x31a44804a5f86ee 0x31a44734a61821a 0x29c62168b7694cf))) (q (q (w 0xbd42d0807712ad 0x63c1dc83c30312 0x169c5558ac90ace 0xcc4cf86bf0392) (w 0x2aac09543c38812 0xaa401983c314ce 0x13240ef8cf315da 0x96c4b986870c82)) (q (w 0xcc409e8c410bf2 0x1a3412a832d05ee 0xa4481412b86a6 0x9ec04b8cec8053) (w 0xa21e1c1ff0c26 0x10242248ad10c4a 0x169e20f80330c2a 0x169c307845b1a6d)))) (q (q (q (w 0x1fb434987c51496 0x158a1e1c0330786 0x183c6768a6701ca 0xf2c3e186c30b4e) (w 0x1a4c525899f0d7e 0x3234530445b8066 0x624045859708e6 0x116c132861314ce)) (q (w 0x267c54386bf0d02 0x74c0248cfd0796 0x9040ef81d70786 0x190426483110066) (w 0xaa4620825b0bb6 0x954198813d065a 0x1a342fc897314be 0x63c2b3820306a6))) (q (q (w 0x1a1c09586570ad2 0x1a0c69a420383ba 0x195c2b4818f0406 0x4f434381dd0256) (w 0xd4c34682550662 0x2dc5df885c8257 0x1b9455289ef077e 0xcc0ef899f0d7e)) (q (w 0x4f4130825b0a42 0xcc419686130062 0x4ac2a3825506a6 0xe6c25989d48407) (w 0x13240ef8203153e 0xcc4196853f08f2 0x151c12a83531882 0x14fc0ef81610256)))))))) (q (q (q (q (q (q (q (w 0x63c68842038256 0x184c01887330ada 0xf0e0ef8aaa84c3 0xaa43e282610051) (w 0xe6c01386e30fda 0x584204820519e6 0x77c019812b0a7e 0x325434486130786)) (q (w 0x183c1a981dd0406 0xe6c01342058992 0x81406982f719e6 0x325434486130786) (w 0x13240ef81dd0406 0x182c204812b06a6 0x8dc3528f0281a7 0x80e1a984c90bea))) (q (q (w 0x16455580f504c5 0x5741a984c903be 0x18546b482330662 0x151c1a981dd192a) (w 0x16606982030256 0xcc402f8d430c29 0x16412d82550a72 0x4ac2a3820301a6)) (q (w 0x2a9c61f405986a6 0xaa43208a6680bf 0x4f4198832f137a 0x27bc02f88e7177e) (w 0x14841a984c903be 0x2efc5f7859682bb 0x14841a9820588da 0x98609586410066)))) (q (q (q (w 0x379c4818d951125 0xcc02c861104c2 0xcc0b6890084c3 0x26f4198813d177e) (w 0x574290835304c2 0xcc069820300b2 0x17c4f7415d8256 0x13240ef805902ba)) (q (w 0x2af466440598256 0xf0c07a853f13de 0x4ac02c85770bf2 0x1661a984c903be) (w 0x17e12c80b50549 0x164a07ac6130061 0x2684489412b9e1e 0xfcc2e8415d91ea))) (q (q (w 0x15ac4d8420387d6 0x15c44644259831e 0x32c445a42619196 0xa96113899684c7) (w 0x16da1cdc0330dc5 0x1bcc11843c38f46 0x1441c8873687d7 0xeb423984691a66)) (q (w 0x15c466a84190406 0x273c1ea8ca715ce 0x267c3bb86931502 0x12ce0ce881288b7) (w 0x6743fa880d029d 0x6d46ee44c98332 0x386c2ee89308a73 0x3c8c6be45638baa))))) (q (q (q (q (w 0x27d22d3c9391222 0x122c09d45b78a42 0x243c3a68c4e8917 0xf2441946259222) (w 0x3bfc3b046839202 0x1a1c5888dde8d0f 0xd2442846878062 0x34ec47d46a59262)) (q (w 0x205a361c5810af6 0x1c8a372c8150f76 0x205440788170b4a 0x11344174723833a) (w 0x15a2226c87311b6 0xf4e2a28e1107a6 0x10241828dbd089a 0x582226c18f0066))) (q (q (w 0x9642b48cf9092e 0x1c8c5168059141e 0x12cc4f4846d089a 0x379c4d88365066e) (w 0x1ccc3db87d3031e 0x25ec5c786bf0ece 0xcc549899f0dc6 0x27a212cc0f50c1e)) (q (w 0x181412c444d8992 0x244c396891084b3 0x9242448f248e47 0x2e3c33288e110fe) (w 0x1ccc333872d1846 0xfc44bd87d30dc6 0x24123b0c98515c6 0x1d8601987611c8a)))) (q (q (q (w 0x1d8441b861f1069 0x1c8e674873d0e46 0x24bc496861f1219 0x1c8e39e8ce90e46) (w 0x32da3b0cd111259 0xcdc06986410c16 0x1cb44e5886b0cca 0x1d84391897b0fa6)) (q (w 0x34e01986e30e66 0x1cb64828d49106d 0xe2c1f986451381 0xa1c43e8cc50cb6) (w 0x34c396465b93fe 0x2702069c4f90ece 0xa1c43e8cc507e6 0x209441a84d1098e))) (q (q (w 0x134c542472d9052 0x344449c47bb8e5a 0x2843b080d30f76 0x25ec3db86e30e66) (w 0x102458f87c30d86 0x964391854f0066 0x1eee0cc883681a7 0x209441a872d0cb5)) (q (w 0x379c6de87bb0332 0x1b0c391854f01a6 0x1d9c3db87d30f86 0xcc27c897b163e) (w 0x102401882590142 0x76c15140a18c0a 0x6d405d85ff00be 0xc0415140d38892)))))) (q (q (q (q (q (w 0x26401c80bb00be 0xa8e0198b9280bf 0x964302805f031e 0x1a1c24e465b8142) (w 0x26401c80090c16 0x9741298330893b 0x34dc32d80b7093a 0x181402f818f035e)) (q (w 0x28412c80990072 0x1ccc68885a680bf 0x2552129c0330dc6 0xcc14389910342) (w 0x12760d0891084bb 0x107c129825d84ba 0xe430280d300be 0xc412c80990142))) (q (q (w 0x1afc5bd833080bf 0x2866ef84f9066e 0x17e309860f00bd 0x182c01440d3860a) (w 0x1b8c39982a91a22 0xa60198b1f0f86 0x63c39e84551589 0x1814014803084a7)) (q (w 0x17c12c80d304a6 0x272c19b80268053 0xcc17f800d0052 0x34c12984090606) (w 0x9e307825900be 0x1d9c6d784c31a91 0x9c47e882f09f2 0x9e30980d300be)))) (q (q (q (w 0x2e945ad814b0791 0x238448f887f119a 0x1afc3998287106a 0xcc27c86e3171e) (w 0xc6c014c031002e 0x1cf43028613004e 0x25444af40d3860a 0x130c76b42538f96)) (q (w 0x20bc6d7819901f6 0x2c64f4259918e 0xc6c30280288b4f 0x2b12014c613060a) (w 0x964014818f07a6 0x15d2014c3050636 0x9c014825989de 0x2aa2014c0d304b2))) (q (q (w 0xa42ba811b1582 0x46c1d140298016 0x4ec24980ae81a7 0x95c05a899301d6) (w 0x32057c7e700da 0x1e1c17e80af0602 0x26c404c803917ae 0x122a04cc113031e)) (q (w 0x26439e40af8922 0x15b451482b48133 0x2b1427889e9031e 0x2b1408b811397ae) (w 0xad64508bd684b3 0xad457d84030f55 0x2f5c2ff8449031e 0x1ae44f48ac51452))))) (q (q (q (q (w 0x27a45eb8a29158a 0x260430e80c0856b 0x121433d40c197d2 0x2e0c3a0864d12fe) (w 0x25ec3ef872906ca 0x25ec3db86230b5e 0x212c3398c9685fb 0x28f41658e148747)) (q (w 0x1a743318d4d0b62 0x179c39f85e90c86 0x1fb43f5894f0f8a 0x1a74422883b109a) (w 0x1f4c1e9c6430d2e 0x1a7426a84db12f6 0x15641d1884b10ae 0x190c34e884b0746))) (q (q (w 0x1a7433243a390ae 0x215c34e898b0c86 0x1a742d786628807 0x3904306883e8917) (w 0x15340c781b50fee 0xf4c23e84d91032 0x25ec37187d30916 0x1a5c42984030986)) (q (w 0x215c32186730d3a 0xa4c77e43d38746 0x6d60c781b50fee 0x32f2201c4c315c1) (w 0x215c1d183d3036a 0xfb456d8846836b 0x1fdc3a387410892 0xdac18f8d0d0e92)))) (q (q (q (w 0x1ca4422883b109a 0x138426c899f0eaa 0x1a744bd87d31a9a 0x107c2b4818f0c86) (w 0x148440c84d30ace 0x6d457084c307a6 0x31ea0dac3a310ae 0x37c42b443a38986)) (q (w 0xa4c40843d38ad6 0x124e277856c8917 0x28da26cc95d1671 0x1acc57587910c92) (w 0x21ea270c3d707aa 0x15360de81c11a66 0x5b6487816d11d1 0x62c0c3807b0295))) (q (q (w 0x15660d98a1e80f7 0x288c3fd806d19e9 0x151c2b58b95197e 0x17a65d28dd48b63) (w 0x261429184250e81 0x1e247618eaf15c6 0xa045c7464d933e 0x5341ee8baa8cb7)) (q (w 0x8421eec99f0eee 0x16401646658852 0x4042dc467b8466 0x87413d446f88de) (w 0x1a1e6338eae8b73 0x2b8a391cb831395 0x73c6e3873f09aa 0x1f6414584350862))))))) (q (q (q (q (q (q (w 0xa2e4bd87291a1a 0x55a218c9d31739 0xf5420c44d389a6 0xacc235863e8e5b) (w 0x1eb43d786a90e76 0x83c30d85ef183a 0xec4027801f0496 0x1bfc68b827518c2)) (q (w 0x1f0c34989870dc6 0x15c470983ef163e 0x1f242ed8a828567 0x20e40958b4913de) (w 0x190c32287b7130e 0x169459f897b0d26 0x130c24f882d0d3a 0x20bc55383e909da))) (q (q (w 0x11ae277883709ce 0x20d23a3cae11071 0x20c42b8860508d6 0x209c3078833104e) (w 0x20da235c8270c16 0x20e23d5c4ef0806 0x13bc27387ab0b8a 0xda22e2c4ed105e)) (q (w 0x1ccc19b8355034e 0x10542ed87570d1a 0xa1c21680810d76 0x312c3678f30834f) (w 0x2e5440c8ac5011e 0x1a741ea81a70fea 0x207c419883713de 0x17143088603106a)))) (q (q (q (w 0x13b44178aa708d6 0x20dc261874709de 0xb3c40c41a789de 0x1bf404087f48d77) (w 0x1bf6417841f197e 0x1bf42b5818f1731 0x184440f8227050e 0xf540d3882309ce)) (q (w 0x27bc2e2883308d6 0x20d2273c4ed105e 0x1fd2273c4e70c06 0x1bdc40c86fd8ab2) (w 0x11ac41782270682 0x20dc34a85c51066 0x208c785833f09de 0x63c2738839034e))) (q (q (w 0x20621a0c82f170a 0xd042908b9d1dea 0x13bc41b84ed105e 0x139c41c81a71046) (w 0x1fd442d8f0a8683 0x17745c388190ab2 0x20e434a8341106a 0x69c41183d509ce)) (q (w 0x20cc2778837105e 0x1f8a0d3c46b0b8a 0x20dc41a85a50d3a 0x69e0d3883109de) (w 0x2a9c27689ef05c5 0x69e41781a709de 0x20dc41c869512fd 0x190c27781a70986))))) (q (q (q (q (w 0x13bc41b81a71072 0xd063218836834f 0xda4235c2850fe9 0x15a42b3818f08b2) (w 0xda60d3867f0a42 0x2e12273c18f1c59 0x15643fa84e70862 0x1f7c1b483491032)) (q (w 0x20bc40f897b0e52 0x1a541a08607034e 0x2d321a0c839106e 0x69c4178b3d08a6) (w 0x2f346af43698682 0x18141a081a706d2 0x274465243418c06 0xf540c7878086d3))) (q (q (w 0xea40788607103e 0x20cc5a88827070a 0x33444f78ba30c02 0x10c61a0882f034e) (w 0x91c16686451109 0x174431f88370406 0x1f143388ca50b26 0x19044e789871502)) (q (w 0x2c2c58087750ee6 0x10c425d84630a32 0x1804419857107aa 0x2e8c1c283bd104e) (w 0x20c4412881b16a2 0x69c66889ef0a42 0x1a32218c341105e 0x176c40c882306aa)))) (q (q (q (w 0x18ac3d4814502a6 0x1804419857107aa 0x107c41783a9031e 0x11643fa807f1062) (w 0x14fc54788270ace 0x180c0d383410862 0x206414986fc8683 0x20d441782cf171e)) (q (w 0x25ec39480330682 0x151c2b443a98066 0x114e0c78ac50863 0x2fa21d4c1a70752) (w 0x1aea273c293033a 0x1ca427387f50ab2 0x20bc1d4883912f6 0x208c0198341106a))) (q (q (w 0x18446ef881e8753 0x20d44178d3d158a 0xef435344e78682 0x20dc23184b70fc2) (w 0x69c27387eb15ca 0x20e429080330682 0x1fac55f883689cf 0x2e742a08b51077a)) (q (w 0x69c41781451032 0xef627388390a42 0xc62273c571176d 0x7a40f881cf16ea) (w 0x207c143808f04e6 0x2a1c27388330c1a 0x1b8c1e587770dfe 0x2e8c41888270caa)))))) (q (q (q (q (q (w 0x20645ce83ab1a7a 0xef41a48347068a 0x20b4412881b1072 0xd0441a81a7105e) (w 0xc620f4c5210066 0x267c5d5801b0eee 0x206c5d188270dae 0x114c2908033105a)) (q (w 0x20bc4f783ab034e 0x7a42a38819028a 0x13642478b7c83d3 0x23c01886110c1a) (w 0x113c41388190dae 0x20bc22483c1197e 0x159c22980330682 0x2a2a1dec1a703d2))) (q (q (w 0x6dc20f8b7906aa 0xef42b385690fea 0x20d41d481e90066 0x20ca1d4c1a70682) (w 0x38b44c780310c1a 0x298c41943bd8526 0x206434f80310c1a 0x1fd42248559104e)) (q (w 0x20bc3718733077a 0x20e41a088350066 0x63c2b3841f0752 0x69e0f481a70ad2) (w 0x7a603f8b7f1d21 0xd0620985550a39 0xea629185251419 0x22a21dec35f18d5)))) (q (q (q (w 0x22da227c7ff00fe 0xb6c65b44538c06 0x34b216dc0650bd6 0x69a276c82b01fa) (w 0x34cc6b641a781f2 0x69e0d38a888a7f 0x181c04b894b1271 0x1eea2aac27d04f6)) (q (w 0x95c6958a310602 0x7fc2aa833704f6 0x141c40a45c58066 0x7fc2aa85c5012e) (w 0x2c19b8c2705ae 0x241216bc3310066 0x37462886c91946 0x1f1449782d70f16))) (q (q (w 0x24d401982a90fda 0x181c49c42d78c1a 0xcc3498a8109ce 0x141c30689348a0f) (w 0x141e30988f5127a 0x3234314808b0dad 0x18fc2e8824708e6 0x24d42b883d51a66)) (q (w 0x141c1aa88570c1a 0x1fb434987c51502 0x23d4132831111c6 0x184c15483310092) (w 0xb5e01982d7125e 0x174457386751841 0xcc1ea86931502 0x1cec5f383688a0f))))) (q (q (q (q (w 0x8b464686f10722 0x1fb43eb83d51c26 0xb5c19a45558066 0x269c2288a3085af) (w 0x2ef22e2c033119a 0x25ec5978ae50fbe 0x16bc52d462b8066 0xcc1b245af8066)) (q (w 0x19d60198b0886cb 0x19d447b8e5f117d 0x1a5604980308cff 0x1c234ec19d101d) (w 0xcc74240718066 0x1aee0198c7c8d3f 0x2642371c03318f1 0xcc52446f18066))) (q (q (w 0x1bc614386f08def 0x1fd209fcb41027d 0xc7a37ec19d0332 0x2f0a3a3c033033a) (w 0x1dd60a987738066 0xc7a3c0c1b510a9 0xcc716431f8066 0x1ea669489328f17)) (q (w 0x158e01983d50ac5 0x1eae019846d1d39 0xc760a9833f0639 0xcc29785e7164d) (w 0x5441eb851e8a5f 0x11be0a6846e87af 0x2cda2f3cbdd0829 0xcc31e82b704da)))) (q (q (q (w 0xdae019836a84db 0x156a2afc0330abd 0xcc333455b8066 0x198601986608ccf) (w 0x1882331c0330cc5 0xcc31146218066 0x19f6019867c8c47 0xd9a2aec0330ab9)) (q (w 0xcc31343678066 0x1ebe0198ae28c4f 0x1fba39ac0330e69 0xcc4bd47c98066) (w 0x1f8e019897e8fb3 0x1a4a3f3c0330fd9 0xcc57346938066 0x1fbe0198b308fdb))) (q (q (w 0x2e920e1c0330385 0xcc4c247f58066 0x203601989888ff7 0x260240fc0331841) (w 0xcc59348298066 0x20fe0198b2e906f 0x2a32422c0331ac1 0xcc518484b8066)) (q (w 0x21760198c6090b7 0x2942435c0331cb5 0xcc50048938066 0x24160198e6a91f7) (w 0x381244dc0331135 0xcc6d6494b8066 0x25760198e2492af 0x3ac24bdc0331c89))))))))) (q (q (q (q (q (q (q (q (w 0xcc0ca497f8066 0x26060198ade832b 0x296a4c2c0331acd 0xcc04849898066) (w 0x262e0198d188123 0x802051c0330145 0xcc37d42018066 0x26460198ae48df7)) (q (w 0x258a4cfc0331d85 0xcc5df49638066 0xb3e01982ce9343 0x220231ec0330c79) (w 0xcc1dd48818066 0xe1e01983868777 0x384a36bc0330dad 0xcc08649bd8066))) (q (q (w 0x6b601981ac821b 0x2c72296c0330a59 0xcc73d49c18066 0x165e01985969397) (w 0x25e2058c0330161 0xcc51f49798066 0x2566019895893a3 0x2772164c0330591)) (q (w 0xcc53849d38066 0x27760198e5c93ab 0x1b324fdc03313f5 0xcc10246cd8066) (w 0x196e019865a840b 0x116a0b6c03302d9 0xcc060445b8066 0x28060198c688183)))) (q (q (q (w 0xbf2326c0330c99 0xcc2f442fd8066 0x138601984e08bd3 0xf72162c0330589) (w 0xcc53943dd8066 0x1c8e0198722943f 0xaca145c0330515 0xcc1b442b38066)) (q (w 0xda64d388cc8067 0x1f9a511c33d02a9 0x3b2448a4a2d93ae 0x18966b986249463) (w 0x51e298814709f1 0x2afa51bc6430cc5 0x4251ec4bb08ea 0x1cd214bc29b052e))) (q (q (w 0x15c46e94a3f856e 0x23bc4788a498d26 0x296e26187e294a3 0x214a52fc4631759) (w 0x20344644a618dae 0x1f643db4a639196 0x29c62d28d1694cf 0x2292539c76709f1)) (q (w 0x29ee46588c91d4e 0x11b427c876718f5 0x2a162198d549507 0x22fa544c5210f5d) (w 0x2a2e46688c30d36 0x12f2546c2b713b9 0x6943d744bd9a16 0x13dc2778821115a))))) (q (q (q (q (w 0x69642084c30a42 0x22b4544c4c31511 0x6a4547c8b11922 0x2a6e4588c91115a) (w 0x22e454d8ae11175 0x69642084c3034a 0x1eba54dc4031171 0x22ea54fc4c30a52)) (q (w 0x22e40c98a9b02ae 0x6960d288410986 0x13dc0c88a9f1081 0x6460d284ef115a) (w 0x2b620d2c5291081 0xddc76e4a9b8c26 0x2a8634d88b6953f 0x1eba551c33710b5))) (q (q (w 0x210426181a50352 0x2a9630788a8834b 0x176c14989f913aa 0x1ffc22e8c0b116e) (w 0x140457d80e513de 0x1f643db88b10a06 0x1f346c481a5115a 0xbc26184f90ece)) (q (w 0x1d9c70f41a58322 0x27560c8802f09f2 0x21042618ebb1159 0x140c6c449f99176) (w 0x6440d289d513f2 0x64457088b88323 0x64626181a51176 0x36240d2cc0909f1)))) (q (q (q (w 0x140c4fcc02f13ab 0x130c20188b909de 0x1bdc54d844e8807 0x64427f88b10ea2) (w 0x1d446c487ff032e 0x64445884ef09fe 0x130c4fc47519042 0x151c261815693f3)) (q (w 0x1ffc0cb87511172 0x22ec45889f90ab2 0x65e41081910806 0x22d4227841f1e11) (w 0xf4c36e84f91416 0x65c0d884fb01ca 0x22c420188bb0a8e 0xb6419741978322))) (q (q (w 0x3a8c2f988b485b3 0xea43fe86a90d1a 0x1ebc1d688bb0a42 0x13f40d089750f6a) (w 0x22c4453885f115e 0x1e0c0cb88ad0986 0x100e27c87770fb2 0x1aa40a885570311)) (q (w 0x35f43d783ad0752 0x1afc0d28101020e 0x68427dc4f90eee 0x1d9c4ff84031172) (w 0x69427c81070202 0x217c457802f08da 0x65c45684c3114e 0x1d460d088ac8807)))))) (q (q (q (q (q (w 0x4d405a49f9832e 0x33c0be8c1b026b 0x67c45487ff00de 0x1ff417188b70242) (w 0x1ebc45d841f0a42 0x1e244fc87b51afa 0x25bc27b88b909f2 0x64426188b10806)) (q (w 0x2fd20cfc197115a 0xdf454f806f17da 0xb94345440386aa 0x33c0be849701da) (w 0xb62067c19106aa 0x143a076c35502ce 0x5dc09e866b01e2 0xd540738ac101da))) (q (q (w 0x20840cd8509019e 0x195c0c88197115a 0x6441aa868b092a 0x100c53b40cf8a42) (w 0x6444588521019e 0x22b4410897b005e 0x66c26187af032e 0x33e0cb88ad1042)) (q (w 0x1a345f6840517e9 0xd5453b84e90a96 0xb940ee807281cf 0x2a7c547868b0cae) (w 0x22c41aa80cf01ce 0x25ec017819b0322 0x39cc0cb88ad1042 0x130c0cf88210336)))) (q (q (q (w 0x22e2039c197115a 0x1f6426187d30cce 0xcec5cb85fc819f 0x191432381550e82) (w 0x33c1da87e301cf 0x6844ba87af07e2 0x22bc45c87d90f06 0x22b426188a710be)) (q (w 0x33e03988a5032e 0x164c5ef840b0bad 0x22d413185a30062 0x180431888b30c0e) (w 0x1f5c34d88b70c06 0x107c3498a810fce 0x130c0cb88ad0ff6 0x59e0cc882081db))) (q (q (w 0x5de1b287d90e51 0xd720cdc1931081 0x34840cd419f84ae 0x2b476f419b9162) (w 0x2b60208b9d00de 0x66e520819b0ea1 0x59a12bc9cf0d25 0x6cc6f141678336)) (q (w 0xb96458819705b3 0x10b420b8941005d 0x38443e3844f1cde 0xb942b487ff0a82) (w 0xd7645b81971162 0x3672201cc710ad1 0x22dc202c7d90fa6 0x1d541ae88b91642))))) (q (q (q (q (w 0xd7645988b70caa 0x6cc3ff829306d5 0x22ec3ec872906ba 0x1ffa1aec8b702ce) (w 0x22dc1ae83c1063e 0x7a218fc19702ce 0x222a1aec567083e 0x1ffc0b3878b0c0e)) (q (w 0xd7218fc31f05ca 0x3a440a78d891a7a 0x59c45882e50ffe 0x1afc454831f032e) (w 0x2f3a1aec4f90eaa 0x78c31c863f059a 0x8c28b8b750f22 0x329c20a80c302a2))) (q (q (w 0x3a443f487bd130a 0x229c42f87ff089e 0x1d5435f88a902ce 0x10b43f387c509f2) (w 0x22dc17288a90ffe 0xb9618f858b06ba 0xb96172860f063d 0xd5436e83fd0d19)) (q (w 0x17e41518630863f 0x115c35542a38b7e 0x75c1738a5486bb 0x102e250869087fb) (w 0x63c38f8a1b112d 0xd762df835c88af 0x77c1ae85491a71 0x2f5c4d8835d8bf2)))) (q (q (q (w 0x77c1fe845707fa 0xd642fc8da087fb 0x77c151854888af 0x2022151cd3907fa) (w 0x243c1ae8ca700fe 0x18043498829139e 0xa8c20f81ab0a42 0xa8e69c845707fa)) (q (w 0x1f9c3d7876309d9 0x130c53b84fd005e 0x34e4290854b0546 0xff40ef82e708ae) (w 0xa8c1ac85768547 0xd7619e89808547 0x9a422d41498292 0x181c45f80311a66))) (q (q (w 0xcdc34685210c0a 0x218c46585fd02aa 0xff42fc88c5117a 0x37fa22bc6931502) (w 0x254c0f784958502 0x17f4303803103de 0x1f9c3eb82410c2e 0x190431d81bf055a)) (q (w 0x17e422b83530d12 0x9063f387c507fa 0x33c222bc60511e1 0x29c2df8669087a) (w 0x81410e802f10ba 0x7bc22b8409005a 0x148432086530062 0xd4c34686890c0e))))))) (q (q (q (q (q (q (w 0xb9c120857104c2 0x29e300865d0bf2 0x15dc102c33702a9 0x10f630288ee8483) (w 0xd4c346852115fe 0x29c464892b10a2 0xf2c50e82410c02 0x29e15183fd0bf2)) (q (w 0x906523835d10a1 0x29a1aec33d1e01 0x18042a141498292 0x8142fc86890c82) (w 0x1f9c3e282410292 0xa8c1fe80a7056e 0x51433a40a78c06 0x373417641498326))) (q (q (w 0xa0c139424185de 0x60c6f786b103ce 0x315c636863a8507 0x1acc141879105a2) (w 0x260431e821f044a 0x41407f817f13ba 0x1bfc38c87c5147e 0x87e15b839b0fce)) (q (w 0x1ed2112ca2b17ad 0x22b4261828382ce 0x25ec01742a3832e 0x22c427e882114ee) (w 0x207a177c197115a 0x114a1fec4670912 0x22b43fd8aa50852 0x114e0b384c3032e)))) (q (q (q (w 0x3662233c4fb13fd 0x83c12483b501ce 0xdac61189890fc6 0x119c017896f1042) (w 0x14943b187291172 0x1f643fd82ef0f6a 0x22bc26187af0fce 0x22c40b388a710be)) (q (w 0x65c456819102ca 0x1e343998d1081cf 0x6bc06741218242 0x39c0cb8a9f0322) (w 0x10dc17188b6819f 0x130c3fd80cf0ffe 0x152c0cb88ad02ce 0x163a171c0e70322))) (q (q (w 0x10d429187c50a22 0x1fec3d787e7137a 0x59c45388af04c6 0x28646c542ef916a) (w 0x22a421580810abe 0x59c5ef82ef0c1e 0x180445b40819116 0x1a84398878914fe)) (q (w 0x17cc3468337050a 0xfa4040854b02ce 0x20632e88bb1116 0xd5c28682a101d9) (w 0x22dc69c85f70d1a 0x65c45681670852 0x3b607381910a96 0x2f7c22982631379))))) (q (q (q (q (w 0x39c1e683df116a 0x2f7c52442ef9116 0x22cc2ed85f3116a 0x22a4177860f080e) (w 0x1ffc037841f01da 0x152c17184c30102 0x39c44588bb0322 0x130c3fd8197115a)) (q (w 0x2060cb88ad02ce 0x152c040866d1795 0x3b607388bb0322 0x1fec21b80cf0ffd) (w 0xd5471e88b701da 0x59c26188bb0102 0x65c45681911162 0xa8c073837d06ee))) (q (q (w 0x22cc10e8a488103 0x18445fc88b50bb6 0xd545f6860d0d1a 0xa0c45d40ed8a96) (w 0x6442618a9f01da 0x2040738197115a 0x10dc30388b681db 0x22b40b384c30ff6)) (q (w 0x6bc3ff8081032e 0x1ce039819101da 0xeb401181010d89 0x6944c2852302a6) (w 0x1fec3b18a1d13fe 0xbc3d787e70796 0x229c42f88af0986 0xfa40cb88ad02ce)))) (q (q (q (w 0x39e03988a501ce 0x182c31b89bd1169 0x13c45483210a3e 0x1c740a98085009a) (w 0x59c4c283cb143a 0x19340938d1281db 0x3cc07686b50d52 0x26144c5852301ee)) (q (w 0x217c45787af0ff6 0x22b42618167114e 0x22940408265032e 0x39c27b882100e6) (w 0x33c309844e81cf 0x1cc45289850102 0x195a039c16701ce 0x2a8445640818cda))) (q (q (w 0x2baa067c1671152 0x1f143f340e78996 0x49e62f88ac81db 0x24420c8ca1d0795) (w 0x11dc27c419781de 0xa8e03088888507 0x26044d086790b2d 0xf2a171c2b708da)) (q (w 0xc8654a82ef9412 0x184c29087ed11d9 0xed6306891d13ea 0xcfc19e840b1251) (w 0x161c2c4837b066e 0x27d42a3835a87bf 0x77c2c481e10d12 0x1ca434f435b8b0e)))))) (q (q (q (q (q (w 0x18043ec80311242 0x11646c6440b8c1a 0x78413e82850c62 0x161c2c281df03b6) (w 0x692215c2871242 0x20bc261886d01f6 0x76c1828daf0c66 0x1eaa21ac1e103be)) (q (w 0xed448e88890ae2 0x77c0ed81e10c1a 0x163433343b588da 0x27fc55d82a90c7e) (w 0x23b402f81a501e2 0x21b423689250386 0x1f9c3e2876312d2 0x7840ed81df1b1e))) (q (q (w 0x20c44e8f0280bf 0x1262c3837f0092 0x10e221bc2470461 0x10dc1448271011e) (w 0x1cec37a875b0092 0x323c43e83f30e82 0x15e448e86011242 0x126188854f11b6)) (q (w 0x24a4344833706c9 0x134402485710f56 0xc4215805f098e 0x292c4f88729076a) (w 0x161c2c486930fb2 0x21b46c78435124a 0x1260ed81e103be 0x1f64394842b06c9)))) (q (q (q (w 0x188202fc8c707be 0x184c4764289883e 0x183448e8bad076b 0xf2c50e805f0062) (w 0x77c436846d118e 0x12602481db03c2 0x11642e4827d06c9 0x18144768d791b1a)) (q (w 0x7840ed858706f6 0xa8c48e405f83be 0x231c1ef840b06b6 0x24840ef81e103b6) (w 0x1afc3ec872900be 0x54c1ef892509f2 0xc3a02fc435118e 0x76c0f084bb09e2))) (q (q (w 0x8f40cc80a08547 0x46c08b8875105e 0xf1c23c82a301e2 0xdfc1bd860d0062) (w 0x17c02484350702 0x2d44261866680bf 0x24742b88b49070a 0x24941c085a500be)) (q (w 0x1f5c4b48049086a 0x76c0ef8d8f0fce 0x10ac38a405f83c2 0x20bc22c8d088143) (w 0x63c51481990992 0x2484050836b0547 0x1241cd873300be 0x17e304891c8093))))) (q (q (q (q (w 0x2474187c3d51b2d 0x7942d08609070a 0x16142c1808f04e6 0xd9630788ec86b7) (w 0x1a4c4f889cf06b6 0x12430880310856 0xc404783648093 0x228c508435b8c22)) (q (w 0xd9645882f101e2 0xc2e18585031b5d 0x318c1ad872d11d9 0xa8c77e435b9232) (w 0x28618589250142 0x246402fc35b00bd 0x273c05089211476 0xe143f386930fae))) (q (q (w 0x28b46cd88fd06ca 0x124458830b124a 0x7bc07a88ec8547 0xe142d08d8f071a) (w 0x160c0f0846d095e 0x7942c281df03b6 0x77c43681090ec6 0x22c43f381db03c2)) (q (w 0x17a151c2a30092 0x36745a88919070a 0x22245708d3f0986 0x77c0f081db0702) (w 0x1a4c4e787e712d2 0x284490830b124a 0x552024c0490546 0x283c2a38337044a)))) (q (q (q (w 0x54c4c0405f93ea 0x12602f80488143 0x1814476808f08b5 0x149c46d88730af2) (w 0x76c44480491216 0x181c01881e103be 0x180c48c405f8be2 0x2a1c29f405f80be)) (q (w 0x18146c785710796 0x77c0ed81e10c06 0xc4300891d044e 0x9f43af42a38c0e) (w 0x161c2c2885b1052 0x6a44fa8521066e 0x231c5078355109e 0x124485805f0546))) (q (q (w 0x6a608d85a680bf 0x1e1a151ca851051 0x2c34299430b8092 0x21cc2bc85dd0e46) (w 0xa44024890b11b6 0x280a1adc05f1242 0x33043a982910e46 0x21cc2bc87030d36)) (q (w 0x1edc024890b11b6 0xd9602f89210fb2 0x1f643db835b0bf9 0x121c21789d286b7) (w 0x1a5c3d7855d16b2 0x23b46318b0d06b6 0x21cc2bc85dd06ca 0x30b43c4830b11b6)))))))) (q (q (q (q (q (q (w 0x1edc39480491216 0x2484306891d0fb2 0x2a246d7437b80be 0x242c1bd892913ea) (w 0xed21bdc30b0092 0x248461687891982 0xc2c024890b00be 0xd6c60c437f8b6e)) (q (w 0x22241b288ed18c6 0x1f7c1bd892506fe 0x247461687d90f12 0x77c0f081db0c1a) (w 0x17c49080491216 0xc2c07740498616 0x17c49080490062 0x17e1c2830e8093))) (q (q (w 0x21c2072c04901c9 0x26c404a81db8342 0x244462c898e83bf 0x2df40488915121e) (w 0xc4247848d156e 0x264c22084450c16 0x183c309841f0892 0x1242ba8605083a)) (q (w 0x20740cc86f683c3 0x3c40f08077012a 0x45c258857501ae 0x564ab801483c3) (w 0x17f2185c07d0ded 0xc454981170dfa 0x7860f086050c26 0x200476d81530ee1)))) (q (q (q (w 0xc3c5518330861f 0x1a403386fd0616 0x18140188a93002a 0x3c41e684630c26) (w 0x45c258857501ae 0x3bc16a401583c2 0x66430986050062 0x12c42ba80d7103a)) (q (w 0x33cc55b42d5822e 0xc2e30786051746 0x2dc10b8ba3008d 0x1cf2187caaf1b6e) (w 0xc2c187435b8ada 0x15d430986050836 0x2332185c05d012a 0x35c185430f81de))) (q (q (w 0xb5400a81170962 0x5d200ac47b03c2 0x11ea02ec05d00ce 0x3aa200ac015096a) (w 0x47c4da4067835e 0x3b2c408411f9852 0x38ec4c7881683c3 0x24f203ec18b00fa)) (q (w 0x149c76c42d59e1a 0xbc2185c8290cd6 0xd961cd871903de 0xdee76d80671b05) (w 0x15c20e860508c1 0x15e0ba806700ba 0x63428d826d1941 0x63c0b380571b0a))))) (q (q (q (q (w 0x16943e0405d86f6 0x23345be8ab71322 0x9b446488c314f6 0x61c0c6860502ce) (w 0x1ddc3eb805d027a 0xc427c87e70d7e 0x3c4004811d0c26 0x35c6798ba308c6)) (q (w 0x2d44246849106fa 0x11ec30784b1096a 0x333202ec0150c16 0x21942b887e7056e) (w 0xe6a136c78f0e4e 0xd94018437b964a 0x9b408a86130e22 0x183c23180f102ce))) (q (q (w 0x174305847b002a 0x1f4476c437f81ae 0x19ac3668b7d0703 0x45420e8605083e) (w 0x21821dac0f10056 0xf941bf83b504da 0x35c679846300ba 0x12d45a8848d06fa)) (q (w 0x182c23d860f0962 0x4f408f405d802a 0x35c07886130cd6 0x47e305805d002a) (w 0x47c0ed81150e79 0x30a208fc47b01ae 0x1a6335813d00d2 0x107c2ae8b7d149d)))) (q (q (q (w 0x290c034841d0c0a 0x1dc33587d90f06 0x4bc02b40698dee 0x1e14335813d00d2) (w 0x17408f8009023a 0x33cc1be8491091a 0x5406b80f116a2 0x182c23d84b50962)) (q (w 0x10743ee83e480af 0x3c441b28ad880bb 0x1afc0f0807d0dee 0x15a40c7803109f2) (w 0x123c246860f16fa 0x11240b08447087e 0x176024805d083e 0xac08e85390139))) (q (q (w 0x35c078861300ba 0x11ec25a84b1002a 0xa9c2b3402b80ae 0x35c02b847b0962) (w 0xae305802a80bb 0x584246812f0ad1 0x15c23d84b100ba 0x540158009023a)) (q (w 0x203200ac04901ae 0x1242ac402b83de 0x199c32182d480af 0x1241c1405d8cc6) (w 0x1f602489ec80d3 0x25ba04ec04913dd 0x12455340d78092 0x47e0248b3a823b)))))) (q (q (q (q (q (w 0x4a097c0491555 0x12400840138092 0x36024800c8023 0x25220b0c04914ed) (w 0x1242a441e18092 0xa9e0248cbe84db 0x35421b2c0491a89 0x124708437f8092)) (q (w 0xed602486b88707 0x34821efc0490a89 0x1246b543e58092 0x102e0248c3c87e7) (w 0xf6a20dc0491739 0x12427243db8092 0x10d60248ed08857 0x34120a7c049029d))) (q (q (w 0x1242ff44378092 0x10fe02489928873 0x1e5a222c04919f9 0x12422a44478092) (w 0x114e0248df6889f 0x16c21e9c04907a5 0x12438f44558092 0x118602486d888b3)) (q (w 0x2b214bc049052d 0x12416c40ad8092 0x100e024840285b3 0x3672024c0491365) (w 0x119e3f389690c86 0x42451f4477922a 0x121e2f3841688f7 0x1f141b8837317b5)))) (q (q (q (w 0x89c4de44978fce 0x22f41b9836f0062 0x2db400a83a08943 0x13e43aa8d96802b) (w 0x29f21d0c36f06da 0x2d92258c37106e6 0x12c225ac37106de 0x42414144b181da)) (q (w 0x13961d088d28993 0x1a4a258c4b11179 0x7bc2cc84e9930e 0xdcc1b68607111e) (w 0x2092276c60311ba 0x66440188d701ca 0x209227ec19d0342 0xac46f4125824a))) (q (q (w 0x234c307860b11ba 0xae447836d0742 0x26f20c8c1910969 0x182c46f86810eca) (w 0x164c31f85a9055a 0x1a4c3eb87c51502 0xdbc1b683110fce 0xdc400188d906e6)) (q (w 0x13b4470802b04ca 0x1a02001c8dd0962 0x164c20986190c1a 0x1a4c3eb89cf1502) (w 0xdcc1b7836d0fce 0x13b447088dd0056 0x18fa001c00311a6 0x184400140ed81da))))) (q (q (q (q (w 0xdcc07640038056 0x180c470402b86e2 0xcf478d40ed81de 0xaa43eb89a88963) (w 0x235a25ac02b0fce 0x26f446f44ed99ca 0x223c13d860d043a 0x794276827d04d6)) (q (w 0x1bdc3eb80770b32 0xdcc1b7836d0fce 0x3c446e88d70342 0xdcc1b688dd096a) (w 0x22f21b7c003114e 0xdb414141918322 0x183c1b744b586e2 0x184444744e589ca))) (q (q (w 0x1bc21b7c36f09ca 0x15b447085a3083e 0x238c2778b4b0ce2 0x190427e88e5092e) (w 0x63c1b88373103e 0x1a7a272c36f01da 0x180c16d88e1066e 0xe6c250873300b2)) (q (w 0x125c472860911be 0xc453836f0cba 0xc1409242db911e 0x13e425a87670952) (w 0xdc41b682db11c6 0x23540768003114e 0x19c2076c88f09ca 0x23845a488e309de)))) (q (q (w 0x1f5c4a285a30c0a 0xdb440f87e70c82 0x23741b7837106e6 0xe84447412581da) (w 0x238a092c12511a6 0x130c32f85a30ce2 0x19043eb84a9128a 0x13e440f87e70ece)) (w 0x23741b8837306da 0x3b609288d501da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,548919),(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,127008090284239),(12,1080966727188471920),(19,963884132261617799),(20,136903090692231),(21,548914),(22,1139513522277163178),(23,14362787926),(24,1425454),(25,58829241442374),(26,69521020050158875686846614),(29,995394484165582994),(30,65289410570967669760229511),(33,72845750544066088493457553),(36,64987289796530653948436616),(43,123709487816849),(44,1139534413333717165),(45,1035928528602734689),(46,113648325319804159288877160),(47,1504311684130005039),(48,563016481458970684),(50,8633923006042299809964),(51,66496713050082214595928203),(52,14228750536),(56,7785431127),(57,14564114486),(61,963203791195364248659031146513),(62,1139534414675706009),(64,16443449524),(72,9150666050926625734753),(76,1008920128266493985),(78,139103322218696),(80,4027015223),(81,1117019163707097185),(82,1012721392766761445256486690830),(83,139104395567159),(84,116010692018355),(85,123708548259985),(86,68007981018575742002372745),(87,7859263322892843270280),(88,508950192628908049),(89,8264934056631018258465),(94,7674606730971398152332),(96,4612194978517769216032),(103,8855446074959027961910),(104,11806925115755695177760),(105,118211393020039),(107,119311441690777),(111,64383048328715367900954771),(114,139103321661585),(115,16617317561422626852111848241207853062),(118,1425475),(119,7583686688),(122,1695790),(134,59380809195562),(135,75264635318065312367788238),(137,118207970197537),(142,123709622509772),(143,75264635363109005894017224),(144,4169401058206027210784),(147,111833903275417130838450235),(148,75264118786712700137881800),(149,59485062437019639940397353020015870024),(151,136904298930380),(154,537328847096122236276697055372),(155,1558304300781395994),(159,856740954015589664296890794010),(160,123615100178949695544115210),(163,563008782595235866),(164,5301985309),(165,14351864159359312551942),(167,132506251927705),(170,491552),(171,1139531660124684320),(174,74962256262181963698995232),(175,66497856892333821558685842),(176,136903762043084),(177,102264984453263),(179,12214255649),(180,238053864243226),(181,123314123386405015691821122),(182,8634085146068742012954),(184,72845344589573134576918664),(187,491568),(189,9335174030109896532046),(200,1523779),(202,53331682893838),(203,1080987062314065952),(205,100065826226209),(207,1135011022429913265),(209,1121509569194475544),(210,5906292758),(211,123705259122711),(212,968376186748395655),(213,1139547611097399374),(214,481941790816600143),(218,1116978477884383260),(220,554660008236503444125805297800),(225,56630755123279),(226,64986515114354248252702858),(227,842273747645841542),(228,1917155),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(236,123314603015258981840576578),(237,1008886590141939745),(239,8265073670418691309601),(240,14832836817),(241,194620672491619),(244,827030392408698227366784401425),(245,13208413748962376736809),(250,10846928735012546469894),(251,2069053383298060412922936460328966),(252,10847144912192706764806),(253,100616656707630),(254,788223404620783751),(256,571983612963129055019895357466),(257,1630361895557537869),(258,1548320),(262,594281948618137126052137533466),(264,563003285104230429),(268,66496823744058005826723980),(269,128103306305670),(271,279804674459222268203969560609),(273,20605305834445075151186452002658992134),(274,139103053250593),(278,10994520702001000833034),(279,10994736874783114616842),(280,10994736881380184383498),(287,8855491099951259574315),(288,93702598165046504173453352),(294,113259898847265),(295,108203325476540737525571663),(297,68723436421142),(299,335),(300,118209782186017),(302,74962256289213454383177761),(304,1053968769124950074),(305,1053968768856514614),(310,139103053611165),(311,1360149213027319846),(321,47834259308566),(324,1657439569421631592),(325,20771641853318679663114797128268120081),(330,9335174029561348718773),(331,810745251450986635),(332,508963937866604576),(334,767592345192441872949510070319),(335,103375185313602399407554632),(337,18777373921610477886373849802238869536),(338,91277847448039477437923375),(339,123709286916241),(341,16616688732438838410733783525577801734),(345,168798166894700920821188868643951332343842),(346,13892812833),(350,11289668611578937106450),(354,32438411829274),(355,837770147146154130),(356,3959767069),(359,21475319837),(361,15385107008019447037972),(362,9298276029016866521177),(363,74961887160650264221007992),(364,123709554925713),(367,7969808679346279465096),(369,562997786136993818),(370,123707273224246),(373,794684),(375,381),(382,20771641885508445931559944649900884002),(389,9297996736011987845142),(391,1080966169043001376),(395,91276150149420264703877134),(396,856684733725530249477381898246),(397,14362820694),(398,172631714652210),(399,76472860116363095112392857),(400,563012083009683516),(405,56826413423925238221193362),(416,856755456070445147123125329946),(423,9335133469124001595504),(429,972891879459979297),(430,172627285434397),(432,2434136767347830231678982132613144),(433,940910601039015841510602686524),(434,842273747646120104),(435,21475328032),(436,1080966175620202557),(437,21475229728),(442,14794739153262386675778),(445,3691298838),(447,6899906535768945041562),(448,9297996736011987845147),(449,9187491980133442781341),(451,68726658097231),(458,12027664488512367419398),(459,12027736546106405347334),(460,12027736550504451858438),(461,432),(462,70126220951342823417389230),(465,1540350375411466295),(468,14315123814493904764994),(474,123709823328401),(477,463919145969901590),(478,94912114086816708009779233),(480,1139534415279661201),(481,15053083657681976754216),(483,8486470650642897944723),(484,157236001456153),(485,416),(488,1135035759427666013),(489,1013430876330262681),(491,190221015179275),(493,136900741783705),(494,4966318099),(495,1121520016233332893),(496,1062978718434410635),(497,121509860958346),(498,123705595469969),(501,14905446625006609326090),(505,98967590625448),(508,8486475167988299972808),(510,53882311598165),(513,1013428677307007133),(514,66528239034471),(517,9334894775043940892811),(525,123709890822301),(533,132505379938449),(536,1139534415279685789),(538,4482848325663525781442146834940040),(539,1013428127618662560),(540,1013423727491358865),(542,132506587021390),(543,116562259992721),(545,11677589519),(546,6899906535768945041547),(547,1121499123834839212),(550,132506251821089),(551,1121520013012082833),(552,131951865233441),(553,1013430876934668495),(554,626470204061668936626499461265),(555,132506855489614),(556,1121528813467697312),(557,264950301936689644872428437518),(558,1139547061341659341),(560,9187564039927443488925),(562,24830951459),(563,68727597834343),(565,684626311486234648),(567,12766687287315572318227),(568,1414189110826254383),(571,9298167885994182631520),(573,5838954551),(579,6774572421924750987607332689690638),(581,1053921485226065969),(585,1121520016703488160),(586,3991996744684384869592982791661288652735299618),(589,128653330300961),(590,131956428636193),(600,172627285393437),(601,131951059927073),(606,8154433776309922652310),(612,47834259308599),(615,8855446079355061403737),(617,9335043359741346840601),(620,8486475169637500330190),(623,916151798998420677817390448690),(624,170158133145859495819728945311153234526214),(627,13356005721448725143631),(628,359),(636,428),(637,2454419179369407341816532271644704),(642,14429577351),(643,563008783870738511),(645,9150688561780017922200),(661,1288072927291588630),(662,1745010702),(663,68727262289997),(666,123314123386407213708361757),(669,307042983687451524422865059874),(678,199027308748835),(682,9774940824157369107820706218047308518519583424522),(683,1558293301570953227),(685,1585320401323098144),(686,1585320401323032608),(688,9335151511563211866289),(689,109417084870027133808402474),(690,113260167282721),(697,175930249535536),(715,7785300018),(718,1049465721267609810),(723,837770147750133895),(727,66528037503049),(729,13282160193960348811304),(730,13282196222757367775272),(732,792729752825872427),(736,102265051119690),(737,76473192009125538680750227),(738,1080966175620202544),(739,8855486620552029077654),(742,76471457997153916479946886),(756,53171148235782918548197830368734437382),(757,76473708756678421285077164),(758,307042076882487431396084695084),(759,13429788193594314162220),(765,1139531665762648237),(766,393248),(783,544997683829080096),(784,1657386792527921232),(785,1657386792527921200),(786,7342856270845887814182774099501152),(787,1657386792259289136),(788,136349911810081),(789,563000534983204890),(790,131953878499355),(791,287),(798,32439284351002),(806,123314123386399516724035609),(808,112443752373287389384572978),(812,138554908508340),(813,3154452512),(816,1693419988130267224),(817,206716307144808),(818,4612194978516896579613),(819,206716307046488),(821,2147696662),(826,43433863675930),(829,1139534413333651629),(830,1711436585663037500),(831,9298086856930588098586),(833,10552591570132613808154),(834,792375319070627035314632597536),(835,16617317561419301641822431885672923142),(841,424),(842,79724190720046),(844,1585335794821431328),(845,508960090113040416),(846,126453501706273),(847,175929444237359),(848,175925887369248),(849,8486470661088258408595),(850,1135033560404377661),(851,76171514195260714602135752),(852,14351864145614343323654),(854,14499438098204019736582),(855,123709488226505),(856,14315123789751604543522),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(861,7600896313664087523350),(862,508963937866612768),(863,3514655),(864,3547451),(865,24832032869),(867,247613398214211335395356065807),(868,1666390692912095282),(869,118477903405421912725274630),(870,8264979114618329497632),(871,3383583),(872,4612122900580551360526),(873,65289410557456870878118033),(875,2147721230),(877,14499591230488700059682),(878,1139534414742790297),(879,2515266397298923014271456770277404),(880,14499591248083033849922),(881,43433863675926),(882,111834936590338226538299408),(883,3186983),(885,3285287),(886,579423645832352694956880166944),(887,3186987),(891,2147663886),(892,56826413324833400894414988),(893,463901001343385614),(894,10201727009),(895,3547439),(896,2271877479334687806636249575604240),(898,3186995),(901,3350835),(902,1085491220019650705),(903,111834272426525270594928690),(905,1080977166776803345),(906,1974318),(907,32439284269078),(908,3547447),(909,1288072928097067040),(910,3416379),(912,13208332681418425950255),(914,3350845),(917,563013731270230048),(919,13355929156954645553199),(921,3547457),(922,3691397142),(923,2028448957264014187361744988487686),(924,3187015),(925,14647165200672710262850),(926,15033630753),(927,14942313105852063088706),(928,15052993570294320398402),(929,3285329),(931,925713),(932,15089945614031377539106),(933,129758144315435),(934,1053968771675086944),(935,13577366650333239574575),(938,3514703),(940,6510051360),(942,1080944184179867760),(944,11806997197535364636704),(945,3449175),(947,3514711),(948,1135039055814598703),(949,563012083009773610),(951,1135039062928728152),(953,43432856993809),(954,43434668982289),(955,3514715),(958,1080977165501472815),(960,1117024659453222940),(962,8265132239754171080737),(964,3514721),(965,3154378769),(970,1080987069696835665),(972,579423645831947335801749323790),(975,118761684885527),(978,108208048433055081740124230),(979,97318390079534),(980,9150666053128802877545),(981,68727597711447),(983,53332488683552),(984,12618036865563303231567),(986,68725987016736),(988,1666400589724663858),(989,136349643374625),(990,12322933991431280402446),(993,3416435),(994,3449203),(996,391858252860178502),(997,175930249535520),(998,188022394642454),(1000,68725986951200),(1002,1441214007192444960),(1003,3449191),(1004,413),(1005,122408203798455938494070850),(1008,1135044010866090200),(1009,8121122904),(1011,420),(1012,1288072926284955665),(1013,68727597662268),(1014,58830046773327),(1015,32438948806682),(1016,262473513392659557448776220682),(1017,118761685672083),(1018,175925820301344),(1021,53332220182560),(1030,58830784872486),(1039,7785431122),(1044,53332488618016),(1051,68727262249052),(1054,8486470661086043586694),(1055,32989308665882),(1058,43435675926542),(1060,927827290380279867),(1061,481918149437308975),(1069,4026925088),(1070,26391433527334),(1076,927821796849270862),(1077,436899747228770336),(1080,1008886590141939808),(1084,68727597858920),(1088,175925820129309),(1090,2454431560583041301546289728946210),(1092,1135006073687965820),(1094,12766687180663011598369),(1096,175929444237344),(1097,175925014822929),(1098,2028471242300489109506482273075206),(1100,170427993727014),(1101,32989308600346),(1103,93700606493217123155705906),(1104,123709555343393),(1109,4462667441652123926058495919726737),(1120,9150593984536695742522),(1148,66528037625944),(1149,463901001410535438),(1154,53331481591834),(1183,7600743172038122463310),(1185,7969961829224621981831),(1186,196819561537603),(1187,196819561537571),(1189,175924612169745),(1190,12618036865013211848759),(1191,68727597793372),(1192,2629919),(1194,9150621011627119288416),(1196,7600878292671192629274),(1197,128656686538895),(1198,43432856961041),(1199,157234122457110),(1200,10552654605132086648854),(1201,29058531360),(1202,190229672329242),(1203,563016481660346471),(1205,113262180548635),(1206,123157785346075),(1208,1022662088029662530512739385376),(1209,1139539913106481325),(1210,193520556769360),(1211,126456320278555),(1212,3579064711049474424846),(1213,6510272537),(1214,100066027552795),(1215,113648177709826069249294394),(1216,32989308706842),(1217,1288077327485755417),(1218,3959685134),(1219,3481959),(1220,8121024600),(1221,3959685142),(1222,139104597278781),(1223,563012083009585200),(1224,6174687258),(1226,3547423),(1227,11142297321521979711530),(1228,837755302798901281),(1229,8265132240304329556001),(1230,113648177709826071799431264),(1231,1585320400450592800),(1232,6174728218),(1233,2176931999321182961678),(1234,1288077326143643680),(1235,1080949679992578107),(1237,157234122457102),(1238,118761685377159),(1239,11142315338119512449038),(1240,15033565217),(1243,13577348635934796931113),(1244,1135020362305347662),(1245,1771099123350495248398),(1246,58830449360938),(1247,2629947),(1248,48384350666774),(1249,1080977167783157775),(1250,188022327394326),(1251,1139513522008596634),(1252,963850593868234838),(1253,563003285574213664),(1254,138550948626493),(1255,3481935),(1256,8634112172063478898702),(1258,963870386016682071),(1259,3449143),(1260,916151800548483178192161341490),(1261,3383643),(1263,12766281919373274439758),(1264,8264992611671437213754),(1265,2957639),(1266,8855473096552094556231),(1267,972895730502393991),(1268,10470162465),(1269,1035927976699158551),(1272,3481903),(1273,8855274878243026100282),(1275,103371644007166285533864018),(1277,8276094665860160089353458796740640),(1278,391843407506702362),(1279,188022394642502),(1280,7785340978),(1282,1040432131183337622),(1283,9150593984536427307062),(1284,3416445),(1286,14315123807345938333762),(1289,1139514622124163105),(1290,1414163272303042586),(1291,3383631),(1294,3416411),(1295,2213875027614258954266),(1296,190221686333466),(1297,3959685149),(1298,9187491972433707212945),(1299,129758143275051),(1303,1013430876934242385),(1304,9298276029012705771609),(1305,247614305056168015556996513807),(1306,1035930179346415677),(1307,206716575621224),(1308,1135035759427665981),(1309,13208413754460270542886),(1310,76171514159224220598583443),(1311,3959873558),(1313,123155772080155),(1314,118211795427475),(1316,59380809392170),(1318,1950190589711351855),(1320,8634112167667311427626),(1321,6494024117452704669832),(1323,1711436585998450748),(1324,7969930299079226892424),(1325,14563614836),(1326,12550840474),(1327,1558361476728217659),(1328,1053928081825464334),(1329,8634112156669644849190),(1330,14228807835),(1331,369),(1332,2170465435547780508135207559380998),(1333,1139544862318362829),(1334,1135020363916157006),(1335,170428262178838),(1336,13208413754460539248678),(1337,343),(1338,1414162722278686746),(1340,1134986279256711183),(1341,886435798775119776134115835951),(1344,3481963),(1345,5906292791),(1347,3416427),(1349,72543814246066556087255072),(1350,481917599413035034),(1352,131953073455153),(1353,131951059410991),(1355,8486470663288824971398),(1356,14228807815),(1358,118211594215559),(1361,12683968544),(1366,123159127375905),(1368,129758144315562),(1369,128657893703713),(1372,1914056233065988110),(1373,8486326530506415587462),(1375,1135044010866049236),(1376,14564352146),(1377,118210788769938),(1378,10470228001),(1379,123709555318944),(1380,123709823721632),(1381,9335174029561080512725),(1383,247614305056154502556540813318),(1385,1139513521673158810),(1386,8855450584058294812829),(1387,136905573990569),(1389,827042477460455760500823244872),(1392,8389599320),(1396,68725986967626),(1397,247613398214211335395356065798),(1398,1121520016703504534),(1400,175930249314333),(1401,1053958323832209555),(1403,13356005721448725102666),(1409,1288061931168702486),(1410,1040449725315375251),(1414,13577312604388663763017),(1415,1445698915055034400),(1417,265742616732319766),(1419,13577312604388730871887),(1420,12987052816778052313120),(1424,1116992771535577142),(1430,1288072928097067030),(1433,118761685926023),(1436,8486475169637500305608),(1438,1121520017039089872),(1440,1288077325875019802),(1441,2068998919981883390543564107759622),(1443,4612167947020373565454),(1444,13208413754460270772294),(1447,12766281923774676959310),(1448,118761685942470),(1449,15089733922307694616582),(1450,9335169523212002951373),(1453,14315123789751940145186),(1454,7302553858654636807934968194465862),(1456,170430141227058),(1457,1288077325875019790),(1460,2951834876848168452110),(1461,9298240005718076661856),(1463,972895730301067417),(1465,1040450275608289415),(1466,1823994135250690054),(1472,1012721393541574235948188811274),(1473,15089999657227509891106),(1476,16617114724944771795730637837180223498),(1478,104581381609634147943546934),(1480,950361788238839958),(1482,123708816728209),(1488,13429788193594314203180),(1494,1558304300445851707),(1497,14905419600110645796898),(1499,13356005721448725102671),(1500,14315231909132372639788),(1501,65289927034732197483986958),(1506,1932092624492707862),(1508,113259361976353),(1510,1135044011470029001),(1511,1338782651207984607975840436797446),(1512,203421664428114),(1513,1013430876330262673),(1515,15033663521),(1519,8633913996085943459883),(1520,203421664575586),(1522,65289927079803932852248712),(1525,8486322008206566809616),(1526,1139547609687875765),(1531,968390481405984914),(1533,247605539200129040543652315146),(1534,7383693401798483610300883088785451),(1535,1504253408134668358),(1536,1049457474863268041),(1537,13355924648406880313355),(1538,8296332496021207130562548075782162),(1539,262466865186225991416331493382),(1542,190221350682683),(1543,4103505916690493054526937070523963172245274690),(1545,1630362445917511759),(1546,118207567044679),(1547,1630361895557636173),(1548,14020088512500718198876),(1551,76473192009122789901680778),(1555,103916064104594),(1556,842273197286178962),(1558,3506273),(1563,1558304300781396027),(1564,1085481871217631337),(1565,14430118089),(1567,127008090284233),(1568,103366643761299),(1570,968376736504135827),(1571,968382781602865235),(1572,1139539913106366621),(1574,134702389682322),(1577,3367548648892260790728930442054176270729756678),(1578,842273197621723275),(1579,170428262178854),(1581,69520097640890996886749318),(1582,2089335797133173826439968242941962),(1586,29922832695026112912244742),(1589,94912114091322507063074863),(1591,8486511180284925698087),(1594,113259361722383),(1595,12322888959833724805134),(1597,1540279456911474743),(1599,1080966175620202523),(1600,131951865233435),(1603,12322934001327489499150),(1604,827016490278240978391219650574),(1605,68723436568618),(1606,163425616307353245215308726278),(1609,842269349062525062),(1610,1139547061005811892),(1613,127558852591782),(1618,1504261104783188038),(1619,1504261104783187982),(1620,968374537145409671),(1621,972895731240321170),(1622,138548935098401),(1627,9335151511563211866284),(1628,1139513522210095274),(1629,123709823385689),(1632,12987016787981905813536),(1633,8855450581309045489808),(1634,13577348635934797389871),(1642,1558304301116940314),(1646,13355929156955920621615),(1648,4787193422950786419182440184782988),(1651,9150548933144977547322),(1653,1135035757279961163),(1654,1080981022584717456),(1655,190221350682650),(1656,8597218685024632193230),(1657,16443400338),(1659,941344690761965702),(1664,1010267275345448851108805279782),(1665,8855364996965891448886),(1667,927841582420713487),(1668,1013428127618302105),(1670,1441220608355901472),(1671,136903627759817),(1672,175929444130848),(1673,1582191371073917348503010435743750),(1675,1612347497450889254),(1677,8486470661086043488339),(1678,9298194954321929101383),(1679,9298276032309361516649),(1681,14462490573459618586630),(1683,100954161428872561093558286),(1689,1630361895557521450),(1691,10470252679),(1699,1135039055613829232),(1708,9335169525961721348268),(1710,896344759624742151614636867626),(1711,8486497688185728516296),(1713,810742502202212376),(1714,1053941280395296874),(1716,846779546028318867),(1718,927840490828922958),(1720,15975362285431414972430),(1721,1008919573410086987),(1723,544988887400448032),(1724,157235464585233),(1725,1008905284121591904),(1727,8855473083357954695207),(1728,1504246261309030417),(1729,1288131758478589974),(1730,12483526683),(1731,963872585039691799),(1732,117659959230487),(1735,1035926881885814886),(1736,1396172513293557807),(1737,9150620988537844391975),(1739,1504245711217672239),(1741,170430141227046),(1742,1693419988130340967),(1746,1008919572671488015),(1749,14942159963120948363279),(1754,11807051242930184871984),(1757,594274089419844137426158207116),(1758,126454038577185),(1760,136354475212833),(1763,122408351372412926619615298),(1771,13429788193594314154028),(1775,62126433886240),(1776,1288059732145324039),(1778,1711436585662947388),(1779,14362001441),(1780,792729753094307879),(1781,1085491219751206945),(1783,14351864157160289263626),(1785,4612122911575667638294),(1786,8389091360),(1788,1135043459364593742),(1790,10884029392041627942946),(1793,891425031574052344718489354278),(1796,33067857343278268256500813882572209388418291269666),(1797,76473745632151621244133533),(1799,1441218404366417937),(1804,503638508511075218679651362702857299361826),(1808,2515266397298923009767857142906908),(1809,108202661326189092844003375),(1811,32439284269081),(1813,100948589850123809736286222),(1817,10551929466763308433433),(1818,231453103939606),(1829,1139543211641364653),(1831,1134986277444886544),(1836,481938491744428046),(1839,68723436544032),(1840,100953940049993599566864398),(1841,1053921482944110608),(1847,12322934004626561294353),(1848,2535548817784198423396314847182882),(1850,102266795638811),(1851,66498483964537087903039633),(1852,9297978721612069257263),(1854,166029410197518),(1856,66528037167136),(1857,8264983604474263158880),(1859,62871780292669494613074056),(1860,13208332681419566997542),(1861,1540287703248658454),(1866,1080962878159519856),(1867,1666385744035799095),(1868,1135035756072149085),(1871,1396172515172605999),(1872,1558304301452484637),(1873,190222692925451),(1874,104580717310647218790326330),(1875,13208350699117684908079),(1877,1630361895893065770),(1878,1288061931168702478),(1879,123314123386405014953541657),(1882,10552465453942837608470),(1883,86445796998759650817335328),(1884,1288131758478589966),(1888,1504246261309030447),(1890,136351925075995),(1894,9298240005716868702286),(1900,138550948364315),(1904,10552618576334530281486),(1906,9298212957725321977899),(1908,91284451130204739908780043),(1910,1135043461646254168),(1917,6774938895399978805198602399047727),(1918,8120565792),(1922,8486466127797655748697),(1925,1892398),(1929,235851150450758),(1930,1925166),(1931,138554236698702),(1934,138554639351886),(1935,136355616063566),(1936,1414228696466153519),(1937,9150666047630171045977),(1939,1117021358502240355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16644a2820b03e9 0xc000837306da 0x2372000c0ed04ca 0x1c1c37580010c22) (w 0x1f9c16687d7057a 0x141b9802b103e 0xc44076800306e2 0x53c22f40018322)) (q (w 0x39403e831f0ad6 0x622001c5471592 0x502002c08502a2 0x19aa015c00101e6) (w 0x32076c82b01f2 0xf2447341258606 0x35e44074141904e 0x25441b5419191de))) (q (q (w 0x64466420b8312 0x9fc14086b685b7 0x2b1402b86fc863f 0x37a1b7c73d06db) (w 0xd7c15140df88ea 0xa4436f85290002 0x1f2c46642a3851a 0x3bc47943719276)) (q (w 0x23404386a886e7 0x1446f740878002 0x21c13a80010cea 0x3bf406282cb16b6) (w 0x35fc49c82f105da 0x3bc48f887f116e 0x27c43f389d706e6 0x3ba2043c1550d26)))) (q (q (q (w 0x2d6c5d98def1b56 0x227c17880c50596 0x3bf44eb89f10d7e 0x1f9c34984f902aa) (w 0x21fc48f82651afe 0x183c0008939116e 0x53400f8b42811b 0x19ac14184cb0096)) (q (w 0x423681a50dee 0x164c1d786608743 0xbfc09243c98b56 0x12c5ff8736824b) (w 0x2bac42285190a3e 0x423684d1098e 0x7047448876892f 0x37bc1d441c18376))) (q (q (w 0x1ebc35f8425000a 0x128600084f90ff6 0x15441d483af0065 0xe1c49844a98002) (w 0x13960008b88896b 0x13b600683651971 0x2f9212bc2571d81 0x13f627881b1042e)) (q (w 0x226c35f82691d59 0x215446684f90b8a 0x16ca284c45106d2 0x103c3fd450d8f46) (w 0x1bdc267840f9382 0x684481883501f6 0x15c449944cf9222 0x133e26788f28a1f))))) (q (q (q (q (w 0x24ca280c5010835 0x1ec228dc8f3194e 0x1d543b384130a22 0x23cc49689e509f2) (w 0x13e43aa84868a23 0x14ce4c088cc890f 0x2e229cc41f090d 0x112421c80bb015a)) (q (w 0x100c28083d2815b 0x5642e640bb8362 0x268221cc00f0016 0xf1421b45018a42) (w 0x2f9427e804506ee 0x23343168b12808b 0xf545fe8d32886f 0x1403c843a8a7f))) (q (q (w 0xea439d8def0eb6 0x29a22a0c0010a46 0x43ed45438002 0x1e00080068a8b) (w 0x1ad22a4c0010d65 0x45c0454b8002 0x157e0008c0e8ab3 0x1cfa1bac00106e9)) (q (w 0x4506456b8002 0x15de00087408aeb 0x1aa22bcc0010dc1 0x435645838002) (w 0x161e0008c048b0b 0x2d4a2c4c00116e9 0x4646458d8002 0x16860008c5c8b1f)))) (q (q (q (w 0x371a2d5c0011109 0x462945b18002 0x17160008daa8b6f 0x52a2e4c0011bdd) (w 0x42f6414b8002 0x14d600085348b9b 0x88a2f3c0011d5d 0x44b842238002)) (q (w 0xaae00082aa8bdb 0xd82052c0010149 0x40b543618002 0x76600081d882d7) (w 0x27ea2f8c0011a25 0x422d45f98002 0x17fe000864c88b7 0x17a217ec00105f9))) (q (q (w 0x427045e98002 0x18660008bce89c3 0xaca03dc00100f5 0x414542b38002) (w 0x155600085548517 0xea2318c0011ce1 0x434343a98002 0x13ee00084fa8c67)) (q (w 0xdea000c001043d 0x87e45b80311afe 0x2021bdc3470b55 0x118422c408185c2) (w 0x62418b86a085c3 0xe6c35f87330dfe 0x11344d8446189f2 0x18de13e885a889b)))))) (q (q (q (q (q (w 0x193647c8c151475 0x34cc2e882470b1d 0x13a468b465587aa 0x195e5ff816a89d3) (w 0x1cd427c86351789 0x225207ec0fd0fc6 0x1bda31ac3ad07e2 0x260c411440f881e)) (q (w 0xaa4500465f917e 0x20e431789828cc3 0x31fc284462f91ee 0xf661ec8c028a13) (w 0x193c07082af05a5 0x16142bc86db0672 0x1ac2070c1f50dd2 0xf9441a41f58b92))) (q (q (w 0x12cc0d081991222 0x3e421b42af88a2 0x8ac34282aa85a7 0x18f44c287290e32) (w 0x247c2fe87d90736 0x552228c93310fe 0x10dc08284510676 0x14ca259c8cd0c5a)) (q (w 0x2144c245338c5a 0xc6c1368d0f11e6 0x12cc4fe85c91892 0x233443f82b7086e) (w 0xc1c1848e950c5a 0xda448f887f0d62 0x10de466833f1276 0x10de21b82d31069)))) (q (q (q (w 0x59a327c5830d61 0xc140b346699302 0x1fac4c08dc10cdb 0x1a062ee810c8cf3) (w 0x2f42159c2b31491 0x5442a545178a2e 0x132c2628aea8d0f 0x70c236846f0f92)) (q (w 0x1ddc3b386bf071a 0xe34422469789f2 0x1aae394836a8d53 0x1ab650a89bf06cd) (w 0x23dc4dc80c1117d 0x1ad602785f08d67 0x152a35cc52102ad 0x1bdc335808b029a))) (q (q (w 0x217c45785ff0056 0xae27c86bf000a 0x108420a83ed1051 0xc62362c4f90eaa) (w 0xd2a18cc1890116 0x179c31987250396 0x72e07b85270a4a 0xe641e787390ae9)) (q (w 0x1e0c50b8417082a 0xd9c14681cb0aba 0x26ac0c580f706d6 0x135c3998995000a) (w 0x656214819509ba 0xa342da85cd162d 0x62436786ab0522 0x15e429385150f3a))))) (q (q (q (q (w 0x1054653899f0aba 0x6543ab878d0f7e 0x65621484dd09ae 0x72e15e82cb06cd) (w 0xd2e04583910831 0x19ac0c485410631 0x105e2c183a88733 0x104c20a801f075e)) (q (w 0x135e002814d0a2a 0x22c26ec5850d95 0x145600289ab12be 0x172425084d50ae9) (w 0x149627c86bf000a 0x108421284290731 0xe6627c87770d7e 0xce419d82090e01))) (q (q (w 0x15061b38efd05da 0xb7a2bcc0f90dc5 0x37022dac1150072 0x40b345cd8fd6) (w 0x233c57088d08003 0x1fac29881b48d97 0x17140e741b58cba 0x16162c287448db3)) (q (w 0x2162370cc3b0835 0x45401e46e98f02 0x3ac23c403d89ea 0x35c41cd46eb8976) (w 0x11e2378c90f1186 0x182448640af815e 0x1bd60b388fb0de2 0x1a4006839f14b1)))) (q (q (q (w 0x2d2006c06f00da 0xe7e0c78039135a 0x63c1cf856d1361 0xd6a1cfc18f06b6) (w 0x5bc01e435b831e 0x3201ec56f0836 0xe42da813b01d6 0xd6c08a803d1362)) (q (w 0x2f5a006c18f073e 0x360c7800d0ada 0x230a01ec1a11219 0x141405a416f8342) (w 0x35c037818f0072 0x3427889b117ae 0x106c2b4400d86de 0x1bf44d889e909e2))) (q (q (w 0xd6e00683c5031e 0x1cf41cfc0571589 0xe61ad80390b6b 0x15a420d84791285) (w 0x45409d800b01d6 0xe40c7836d09e2 0xd6c01d856886b7 0x45427882df0276)) (q (w 0xe4005818f06da 0x3ac54c8b328077 0x1cf401c81150276 0xe601d818f17ae) (w 0x23e401e83a517ed 0x370426181150016 0x13ac21582af09ee 0x1cf401c800d1362))))))) (q (q (q (q (q (q (w 0x68448a400d8076 0x5e4074819e8073 0x11a01dc06b00ce 0x11e05a80b9042a) (w 0x45608e86e10ad1 0x28409dc1931085 0x15c4e6825902ce 0x33da050c39f01ca)) (q (w 0x340c78be509fa 0x2b1c22f417989e2 0x12e210ac4f1031e 0x8541dc83c5015e) (w 0x28fa057c4f1031e 0x2004057821581e2 0x27a40bc814f033a 0x32aa057c0a10dfa))) (q (q (w 0x33b40578167022e 0x27a42788179029e 0x11e2050c0a10dfa 0xdf41fd83ff0432) (w 0x184412b8030815f 0xe9c1c28aad083e 0x5e605083b9001a 0x8661ac83570021)) (q (w 0x2ba12cc6091565 0x2f5c0c784c114ca 0x2be39e80d709d6 0x58c0bb827d0165) (w 0x4b40af8175066e 0x63c05781330222 0xffc0f0817917ae 0x2be050873d01ae)))) (q (q (q (w 0xc2059c215097d 0x2cc0b7412d84f6 0x5e40578b6f02ce 0x59a050c0a10e7a) (w 0x2be0788117147e 0xe419f89810cd9 0x1cf400a81531596 0x138c1d78a3a8167)) (q (w 0x1d2413d876d03ca 0x226c4c482cd043a 0x26c13e835f107e 0x255401886270cc6) (w 0x1f5c0598dc104ba 0x1f643f387b70fa6 0x21bc484891102a6 0x11f400a803d0342))) (q (q (w 0x1104225843f01ae 0x1cf44d8816f0246 0x56050841f093e 0x112437e80bb13d1) (w 0x26c200ac0a1002a 0x2860c786fd1a12 0x2aea059c0151141 0x36440b341238fe6)) (q (w 0x77c091c1110246 0xf41cd8719001a 0x3409141338062 0x3c8455d41238062) (w 0x9f4152819b022e 0x1ac30580b91566 0xc4099812303b6 0x1c7437f87190c26))))) (q (q (q (q (w 0x340c783cb0736 0x5bc5eb80150142 0xaba091c0b3007a 0x130c01e860511f2) (w 0x16d409184f11b82 0x1062050c0150142 0x3422091c7bd1cc6 0x4ce1b78015031e)) (q (w 0xf20bcc6a318b5 0x4cc6e08643080a 0x190c19f867c8337 0x66c30082ae83c3) (w 0x198a0cdc1330072 0x18ec23482b10b56 0x15c42f185e50a0e 0x1f0c5438ab30a9a))) (q (q (w 0x66c6e086430796 0xe46e087df03c2 0x2ab401e87d90fa6 0x66e099816f0142) (w 0x191c32286b70aed 0x59c15b81eb0c76 0x2d241c2838916de 0x251c2b885df0bc2)) (q (w 0x15fc3f387d70b4a 0x8562b883d50ba2 0xa1c07881790de9 0x5bc0068da5165a) (w 0x4cc55684f90d7e 0x20bcc0310142 0x33142bf817900b6 0x5bc006860d0062)))) (q (q (q (w 0x16944a387d90f6e 0xf43f387d71b82 0x370410a8ab30266 0xf41e587c3150e) (w 0xdbc099816f155a 0x6099849d0142 0x2acc75582270e29 0xf41e58a870c02)) (q (w 0xa5c05c4179955a 0x101c1ab895b07ce 0x89c2ed803119c2 0x15c41ea8eab0ba2) (w 0x2ab40b7818f1566 0x2d545eb89b100de 0x13ac27a80d704da 0x2a1c0cd81790002))) (q (q (w 0x2f5c0b7803d0796 0xdbc05080150266 0x9b430286a68003 0x1cf427b8bd71a1e) (w 0x20f2050c18f0926 0x10402480af815e 0x340508d5f06ee 0x1cf427b89b117ae)) (q (w 0x2ba020c18f0926 0x1b4c1fc40a1801a 0x4440718a45152e 0x26c45eb800d0142) (w 0x39da050c73d09ee 0x291425d806901b6 0x1e92057c11101c6 0x12ec25f8cf3070a)))))) (q (q (q (q (q (w 0x15c43f387d70262 0x76c3058e871566 0x340508d0f015e 0x13dc01e89b117ae) (w 0x124c0b780410e7a 0x600a8001031e 0x19c0cf81630171 0x28f2020c06b02be)) (q (w 0x1fb455985d90b36 0x2e404f8a05061a 0xb74009819f04a2 0x118c06d80dd02e6) (w 0x2f9425d84bf007e 0x400a800d031e 0x2ab40718111001e 0x190c52d8dc080cf))) (q (q (w 0x19c050c4f71b82 0x1bc20083f70c1e 0x106c13680690072 0x19e2908001148a) (w 0x36ea05cc4f50da5 0x78404f80390bee 0xf2c0b38a09140a 0x63c2ed825f1302)) (q (w 0x369204fc337001a 0x21143aa87770682 0x2814334413189f2 0x101c1e681310062) (w 0x13045568385013e 0x2c1419b816f1b82 0x13dc09e80db01b2 0x2bc0ba817d09e2)))) (q (q (q (w 0x2e4034806700de 0x4440078015031e 0x19e0718001148a 0x19c4d884f10089) (w 0x444089800d031e 0x14840a98678808b 0x9b401c816f067e 0x2cc5eb8001187e)) (q (w 0x3c4375817c8003 0x63c4c08a3f066e 0x1ac0b7816702a6 0x2f5c006804503b6) (w 0x19e05980011362 0x57c16e82190081 0xc0425d847901d6 0x2f5c00a818f022e))) (q (q (w 0x11405981db1362 0x60338001001a 0x266c0be81630269 0x1064d88bd7031e) (w 0x9b401c833f0fd5 0x13d400a80410a42 0x1ac27b8dc102de 0x2f5c006804503b6)) (q (w 0x10600084f11362 0x14841368a570071 0x1cbc559406797ae 0x22ac01d85db0be6) (w 0x2a1c5048067080e 0x1ac0b7818f0796 0x2ab401889b117ae 0x77c031809302c6))))) (q (q (q (q (w 0x13ac27a8069002a 0x1140ed84f71b82 0x427889b1001a 0x2d201dc041066e) (w 0x76c035803b0272 0x42788bd71362 0x54006818f008a 0xd340b9400186de)) (q (w 0x1114195401581d2 0x1be40ed815b046a 0x7740eb806d06a2 0x1cf4000800d031e) (w 0xcaa01dc9b117ae 0x63c00080150602 0x11615081708083 0xd5401c80a10e79))) (q (q (w 0x19f2031cbd70002 0x2acc1f085db05de 0x3702030c64300c2 0x11424e806115ae) (w 0xec008873d007e 0x19640c78bd71362 0x1732022c03906fa 0x1cf43c283090a42)) (q (w 0x1a41dc80bc80c3 0x11401c806101d6 0x10419b835500c6 0x26c4007803b0022) (w 0x1cf45eb815b002a 0x2672033c18f0002 0x190c3f58c3f0a4e 0xc246e0406d8cba)))) (q (q (q (w 0x10c3ec87d300da 0x184075806900ce 0xd5401c8063008a 0x3c4d88041066e) (w 0x2f5c0ad80150022 0xec0c780010e7a 0x3c1098a52801f 0x56c00a8011007e)) (q (w 0x2f5c39e8001031e 0x10d2007c03b1362 0x5d4009803f0426 0x56408880e3002a) (w 0x340c7800f03b6 0x26c45eb873d0002 0xb0406f400f8076 0x1b4c01f80690026))) (q (q (w 0x1240ac811101c6 0x1ac03781db01ae 0x2f5c4d8803b001e 0x4006818f0e7a) (w 0x3e1d384bc801b 0xc00ac0e513d1 0x34000818f06de 0x47c2ce86708003)) (q (w 0x123424c81930dd2 0x27a46f580ab054e 0xdbc278856d0ad2 0x454000800d031e) (w 0xdbc278856d158e 0x18aa000c00d031e 0x1e62006c33f0a4e 0x1e7c4c8403b9b4a)))))))) (q (q (q (q (q (q (q (w 0x267c292403f8cd6 0x1063ec87831316 0x10e2ba8739072d 0x2032022c08b0b19) (w 0x26f200ec01d003e 0x2eca024c05100a6 0x12942c340618b12 0x8cc01840638202)) (q (w 0x1b635c87ae80cf 0x23d2037c27d06d5 0x24e49a893d070e 0x27e172897d0cd5) (w 0x28661684fb1e25 0x18d2059c0490311 0x1ebc3fd88eb10ce 0x1bdc025801f081e))) (q (q (w 0x13e43b384ab0cd6 0xeec3b388e9095a 0x103c48640b589f2 0x17c205ac0b511de) (w 0x1ce41d440b9803e 0x1d9c4ff83ad053e 0x2f627c87af0ff6 0x1aa206bcea30b05)) (q (w 0x2b3c042818900a6 0x273c5ff84250f62 0x1fec08389950ec6 0xe6c3f386930f5e) (w 0x62206cc38d0776 0x1afc4828cef180e 0x152a06fc4f90eee 0x5ac08080e3820e)))) (q (q (q (w 0x3a605e83a1120a 0x13e407487771d45 0x217c06c88a881d7 0x44608488af0212) (w 0x22c1418bff159d 0x220c4918cc1071a 0x1f643c18f2311ea 0x132c26684f90eaa)) (q (w 0x12e37b866b0096 0x44e477869b1259 0x129403186571981 0x23d444189230852) (w 0x1f643c18f230096 0x12e26684f90eaa 0xea4080810701ad 0x24d4441846d10d6))) (q (q (w 0x132c26688c112c2 0x12944c540d78636 0x45e43f80a0822b 0x1fea098c6410cc1) (w 0x160c3cd41338866 0x2d40888112826b 0x4461828dc0816b 0x4e616d87751025)) (q (w 0xe6c0188a9312c5 0x5c66fa88f682c7 0x15ba0b9c1091d15 0xa0c261817f0a02) (w 0x13e43b3818f13fe 0xb94420417588da 0x3a42ab898482f3 0x1ddc45688a51cea))))) (q (q (q (q (w 0xf2c3e1846509f2 0xe844b640e988da 0x119407481091682 0xf2c35f87c30d86) (w 0x3a6017846d09f2 0x9ca0becdfd0481 0x14720cdc275047e 0x14920cfc829081a)) (q (w 0x231446788a51632 0x77627c8789133e 0x24d425085c90951 0x1afc00289231172) (w 0x297c25d41e189f2 0x246a109c073116a 0x8563d6857b0a7e 0x86646187cb1229))) (q (q (w 0x230a0f4c4c303d1 0xf742c141dd83ba 0x22bc45a857507aa 0x8ce27c86bf000a) (w 0x8cc02085c90429 0x67c0f085231632 0x142a68789133e 0x1afc0c4808b0cd6)) (q (w 0x15c18d41e189f2 0x8ce07281a6842b 0xcfc12980f10401 0x2ecc2fe420182a6) (w 0x230405042358b8a 0x8ac155423f8636 0x315c082833b0412 0x26143568efd0c7a)))) (q (q (q (w 0x23d447888a91316 0x23ac43388bf12d6 0x1592115c39b0e32 0x9061268aad029e) (w 0x9460b7814f1045 0x2334129c0ef1e15 0x9ee077803084bf 0xdcc14bc1530ce9)) (q (w 0x3c2a14fc6110062 0xa7c12f42a18cea 0xa440fa425f8c06 0x262c19d8339009a) (w 0x20fc3f785fd130a 0x22e449c81f5856e 0xa7e0a989231106 0x10602084db0941))) (q (q (w 0x2bc23c849102bd 0xcdc0d784bb187e 0x57e307825e815f 0x6be2a381b317a5) (w 0x97e467861f1185 0xa960af8603055d 0x13e43bb8bad04b1 0x379c556816f08da)) (q (w 0x27fa153c15f0002 0x1e442a28549071e 0x14bc23783d703c6 0x1ddc32183870f56) (w 0x13e446889950ece 0x200441180e50736 0x231443188bf119e 0xff429e42b188da)))))) (q (q (q (q (q (w 0x1dec3c981e30f56 0x20420f1c5830a96 0x1ddc5e48bad0c12 0x46f3846d09f2) (w 0x18a41f287ba85b7 0x7c263804285bb 0xa0c0d2818d075e 0xfb41cd89950a56)) (q (w 0x11b427c87770a3e 0x1540f140439342 0x41c0808271135e 0xc414380430306) (w 0xfb416d82dd0c22 0x1f0c28f86c308ca 0xf2c4d086ff0eee 0x64c0d0839b09f2))) (q (q (w 0xa9c158815308da 0x379c0ce8199054a 0x183c2c5815f0002 0x106020898a80ab) (w 0x2004411809b0159 0x108429b855c8137 0x78e2f385f882bf 0x1bca152cc7508c1)) (q (w 0xac611782a78a92 0x1fec4ca875503d1 0xaaa0f4c39b09f2 0xa3414880850116) (w 0x1fda16dc5fd0dee 0xd7442b42dd81ca 0x2c5a16fc8cf1172 0x17e2177c57d0afe)))) (q (q (q (w 0x57c58c857709aa 0x1f6439482ce861b 0x6ec137887e859f 0x1bdc022866a8657) (w 0x41407f854a808b 0x38ac4ae4341808a 0x1d5445f880100fe 0x3bc49c435789f2)) (q (w 0x1aec02b8c7486b3 0xd6e27c86bf0316 0x63c05d8bd30df9 0x22fc75288c286bb) (w 0xdbe6b98cee86db 0xf7400b85830f59 0xf54002805b0a7e 0x232c4528261133e))) (q (q (w 0x218c45f88cf1186 0x13e435f87d90f06 0x3c42d3803086fb 0x24d44c5805b0e36) (w 0x13e435f890f11e2 0xe7e0d4805a872f 0x12ec05185a70069 0x2eb44744035897e)) (q (w 0x1ddc25d8463006a 0x434528403589f2 0x2b0454e82c6821b 0x88a163c0a30016) (w 0x34cc1ee85d10116 0x23a40b68c17130a 0xb1c3a6896d1ae6 0xe5c4af80f1006a))))) (q (q (q (q (w 0x13e435f86170ce6 0x119420b40358c02 0x27fc2368083075a 0x1f1427c8767130a) (w 0x88e3fd87af0fce 0x35c05185a70062 0x1b0c27c87770d7e 0x41c07887e70f8a)) (q (w 0x15418d898b0202 0x28c4b6836e8147 0x15427c8777072e 0x2a1c01a86010636) (w 0x78201ac0550796 0xd445688a91cea 0xf2c3bb8a8706fa 0x19cc02a860109f2))) (q (q (w 0x213402040358c2e 0x18f41678849037a 0xdb406882df142a 0x1f6439482e71b0a) (w 0xe6c36084f90eee 0x1cd41218e208083 0x3bf41b38eab03d6 0x232c464826103ba)) (q (w 0x231443188bf119e 0x1f5c3ec872905ce 0x1541e58a870fce 0x782020c04102ca) (w 0xb9c27c877702a6 0x1c6c3f485408147 0x25b443789091226 0x10415b822b0146)))) (q (q (q (w 0x1afc3ec872905ce 0x2a1c3f389d709f2 0xd430080a38796 0xd630286170ce6) (w 0x18f403b85b90061 0xadc0a9898508e2 0xc2068c39b0d82 0x231411f41dd9bd2)) (q (w 0x78646188cf10c6 0x25fc26a86470545 0x1f4c12f8efd06ce 0x230c46687d90e52) (w 0x1544628863119e 0x24211fc0350ce6 0x22e401880f10b4e 0x13e435f835912c2))) (q (q (w 0xa8e077862c84bf 0xa8e151867506e5 0x45c34d88670141 0x1f1418d86c3099a) (w 0x10a42af41178fce 0x22dc6608b1909aa 0x22cc45488af019e 0xa8c0188117073e)) (q (w 0x1e0c01a867304be 0x33e02a87d90f6e 0x18b40a582ef0d61 0x1dc2dc42c792d6) (w 0x82416381890c7a 0xcec0f281bb0042 0xbb413e87170672 0xc414f8efd06ce))))))) (q (q (q (q (q (q (w 0x33c17382b7010e 0x1f643db8729006a 0x1f9c4eb84f90d7e 0x79432640cf80aa) (w 0xb1e0d48a971722 0x11b43d8838d092d 0x1a143f842df8202 0x18f477e86470486)) (q (w 0xc6c16388ad133a 0xc404580f105be 0x24444c2898b000a 0x244c48688e90e36) (w 0x33c4b6886f1212 0x1f643e98729006a 0x1ddc3b387550d7e 0x1f9c3eb89d709f2))) (q (q (w 0xfb460340cf80aa 0x6c4d08c0d0202 0x172c30580ce858f 0xce40fb423f847e) (w 0xbb41468291020a 0xadc77e82db06ce 0x23bc48b88771166 0x1f9c4eb87d90e52)) (q (w 0x2c6426a855e83ef 0xbbc214869b1982 0xe7c151803086b3 0x154173825f022e) (w 0xa7c4674117806a 0x19cc02088a484bf 0x28c45b4041847e 0x28e11f80350ce6)))) (q (q (q (w 0x15dc07085c90089 0x164c60b83910aea 0x6ec146829107b2 0x17f426a85a50ae2) (w 0x1a6c66081f714e2 0x10406780a305de 0x21c115825f1632 0x1f643db8783022e)) (q (w 0xf2c54387e70fae 0x10602a8035047e 0x694080822303c1 0xc418d86c301ae) (w 0x24400b861301a6 0x1f1427c87770d7e 0x15401a823f0fce 0x12cc45b40458082))) (q (q (w 0x33e309827a8147 0x8fc02080450146 0x11a42ba4041806a 0xe2460b83dd0b06) (w 0x5b46b983d9175a 0x243c27c877711d2 0x1682022c90910de 0x20c2f083390576)) (q (w 0x3d46628ddf08e2 0x26145388025008a 0x244c48689111692 0x25b448788c31212) (w 0x1f643db80410e9a 0xe6c36087e70fae 0xd411f83cb150e 0x1ca410c403580aa))))) (q (q (q (q (w 0x52c35840418fb2 0x190c293872a808b 0x119c46440a3867e 0x35e46788cd11a2) (w 0x1e0c3db83591e2d 0x24c449e893b0fb2 0x149c06040e18b96 0x35c07080a31272)) (q (w 0x28e01a860100aa 0x244c48684771221 0xd402a86010146 0x178c145843a8147) (w 0xc342fe894f1052 0x1c2438587430b62 0x80c41440c18e0e 0xd1c31884d50b56))) (q (q (w 0xd9c0f586cb0cc6 0x18ec06680c1057a 0x1f145438d0d0792 0x1ccc3c487d30fae) (w 0x1f643f383cb0c2e 0xe6c32184f9103e 0x2344464826101ae 0x231443188cf1196)) (q (w 0x1eb413f85ee8183 0x19d4047814b08c2 0x33744de83ef1e3a 0x5c30380311dca) (w 0x15c4443861700b6 0xf2c5438931126e 0x9f40f280d081af 0x35c45d8efd18ae)))) (q (q (q (w 0x24f449b839b0e32 0x15401a80a30182 0x34419f875881a3 0x15401a80a30182) (w 0xb545b78a3081a3 0x347c49e86670986 0x1740788c4681af 0xadc39a863f0c3e)) (q (w 0x2d241c280d71176 0x24dc49d85711a3e 0x1f643e98931127a 0x1f2c3f387c50fae) (w 0x30406887d90e52 0x104051803500aa 0x375c4de4035806a 0x1f3c32883130ba6))) (q (q (w 0xce419d86b70f66 0x13a2020c7e70f8a 0x17f4020820f0412 0x2a1c020c57102aa) (w 0x180449a80a38796 0x24bc44189230c2e 0x142a060c8cf00aa 0x6cc02b868b1592)) (q (w 0x215c07285470782 0x1d1c4408337102a 0x1f6439488cf02aa 0x6c027854881a3) (w 0xc4c3358189137a 0x1f3c32882bb062a 0xce419d86b7039e 0x1f9c3e284f90d7e)))))) (q (q (q (q (q (w 0x5542fe829101af 0x34449c40e18ae2 0x30601a893d0182 0x346428814f1061) (w 0x17a42a480790311 0x1c0403d80f701e6 0xb6203dc1cf0d62 0x29ba08bc8170986)) (q (w 0x1e2c38a414b834e 0x3ada0b6c0e51002 0x2004302865f042a 0x5b430380310f16) (w 0x5b601a84f90d7e 0x7862b882271c11 0x214c428883b109a 0x1fe440581e083ef))) (q (q (w 0x151c3868811101e 0xc4142828103ee 0xce419d85fd0c0e 0x180430b8035067a) (w 0x5b402a83cb150e 0x14ec2eb416d82aa 0xc4772865b19ba 0x185c19c833b0c0e)) (q (w 0x2a1c49b888711a2 0x24dc2b881550796 0x154300816d1262 0x17040ec86b482db) (w 0x208c31080f701e6 0x176c6c18eb90a42 0x1a2434580e50782 0x191426188010d6e)))) (q (q (q (w 0xa3414886410c8e 0x17f44bf88f90e8e 0x1f4c3db8337061e 0xd427c86bf0fb2) (w 0x23342d28863118a 0x15446480c102da 0x134c10a41e182aa 0x20c43a38547101e)) (q (w 0x3c520fbc92d10a2 0x1ea10ac3691a22 0x247c41a85ad1526 0x367433183c110fe) (w 0x1a2c0ab86410986 0x1ca40fb82150a8e 0x13e435f87d90fa6 0xcec19c833d066e))) (q (q (w 0x1d1c16e41f78bfa 0x32ec0ab421586d2 0x7dc10a85470362 0x176c1444157867a) (w 0x6c15d82b083ef 0x6f41348243009a 0xb245818ead0962 0xe6c36084f90d7e)) (q (w 0x3040ab81548433 0x78401a805502da 0x2ec0a9819082af 0x14444d0422381ca) (w 0x348a115c62d0176 0x15c436d8593004a 0x1694688829114e2 0x28d4429883b109a))))) (q (q (q (q (w 0x6cc22a402586d2 0x204c147807a847f 0x247c41a823f1526 0x8fc407407b90fe) (w 0x159c0fb869084bf 0x23e46ce84c30c82 0x1ec3a3825f0b4a 0x1ca40a580250a8e)) (q (w 0x1afc3ec87d30f6e 0x1f9c3eb89d709f2 0xcec19c833d066e 0x8ac18d40258bfa) (w 0x88c26184f111f2 0x6c436e8569083e 0xcf401282150a8e 0x55c0aa84f90d7e))) (q (q (w 0x5b4060803503c2 0x1d1c08b402580aa 0x55449d89cd0ede 0x9402a80c1006a) (w 0x37d4467402582da 0x253a03dc025006b 0x11fc2d585e3182e 0x5545708663068e)) (q (w 0x1ca43e98a871a1a 0x9843ec83cb103e 0x190c43188c91196 0x154300807b1bea) (w 0x1014466407b804a 0xd46fa86431192 0x96012805500f6 0xd621484d71981)))) (q (q (q (w 0x1c5a03dc0d11219 0x46c02d40c18212 0xa4414682aa81a3 0x203a08bc5fd010a) (w 0x52e486883101ca 0x22dc48882331025 0x25e04b803082af 0x149c3da84c3007d)) (q (w 0x1ca4686823482db 0x41c24b41b18fb2 0x70c1c6846f1d16 0x1ddc3b387550d7e) (w 0x41c0c641e189f2 0x14f43bd8583003a 0x3a8c3d583fd0576 0x182c487874d0d92))) (q (q (w 0x33bc1f681e1155a 0x268435f87770f8a 0xf40c984f90fce 0x21bc6e088c300aa) (w 0x379c23681a11212 0x6844b680250002 0x3a2c497401d804a 0x25ac7458976831b)) (q (w 0x13e43b38de702fe 0x60c29c41f78002 0x11bc0e18175090a 0x23d41c689a11d16) (w 0x1afc6f38883125e 0x1b0c27c87770ece 0x70e00087e70f8a 0x1a7442883e51b79))))))))) (q (q (q (q (q (q (q (q (w 0x154012801d0326 0x1f5c6f381c103c2 0x43f387c50d86 0x9400e81f70386) (w 0x259c47b421580aa 0x90407288f314da 0x8541268bc911de 0x9400e81f70386)) (q (w 0x16443d541f780aa 0xa1c76c817504e6 0x233401880e50892 0x94404d88011046) (w 0x6740008de7031e 0x54c6c281810332 0x1bfc00e89771d8a 0x7dc01280550736))) (q (q (w 0xf4c1ae8ac480ab 0x379c4d08521031e 0x940fb80550002 0xdd43bf401d803a) (w 0x13442d740258a7a 0x83202ac0011bce 0xcc402409b8c5a 0x1edc31382930916)) (q (w 0x4541ab41f78fb2 0x2a4208ac7fb03ee 0x26c2d186bd0c22 0x122c652880483ef) (w 0x13e42fe87470eaa 0x15da106cb51070a 0x1fe44cf895f00c6 0x13142658357100a)))) (q (q (q (w 0x15f43c186bf0eaa 0x1f6427c87fb0e8e 0x194c106831b022a 0x1bb404d81f70ce2) (w 0x7430187950c12 0x1fec4b680ec80c7 0x35e4404409b80e6 0x1fec35f88e912da)) (q (w 0x1e5403184c309f2 0x7a472740638c06 0x180c3ca88291372 0xcfc05840ed80c6) (w 0x25b440489151222 0x3602058c8c311d2 0x1d544dc8e4f094a 0x13e43fd88290616))) (q (q (w 0x454076831a822b 0x180c3ca80630162 0x21fc48f839880c7 0x2ba058c62d11e6) (w 0x3c442388270a42 0xb3c713803f1302 0x10a445f896b1316 0x96c70540af8162)) (q (w 0x287c03b88490372 0x35b447882271376 0x10a414388bf12d6 0x182401885bb083e) (w 0x16f43088b730436 0x2bc68182ff060a 0x3b600e860300c6 0x45631682a111e5))))) (q (q (q (q (w 0x82a076c60301da 0xc46d281b9850e 0x7a6488896d0c22 0xb6c4c2801b022d) (w 0x3b40f441f7915a 0x154405e40ed8c06 0x1afc187886b0e36 0x1b0c2c58f0b09f2)) (q (w 0x2f618d87e70f8a 0x2f4474896d0541 0x2442076c60301da 0x6e66d2896d0372) (w 0x3b600e866f01d9 0x18cc2c183a90ab5 0x1b3c3c4895f01e6 0x1ca439880830112))) (q (q (w 0x219c4b588270416 0xa1c68888eb117e 0x454106c4290866 0x7418286110062) (w 0x1a41f4860303d2 0x3b43388653187e 0x2bc68141e9803a 0x23a40fb8910815f)) (q (w 0x7de461886f1212 0x18c30181e9015e 0x454217820c80c7 0x180c30880310372) (w 0x18e00e806309ee 0x3ec05e83051055 0x1afc30880311d6a 0x230a057c31b09f2)))) (q (q (q (w 0x19c405e8641024e 0x2bc18d87e70f8a 0x130c5418072817b 0x18c18d80af017a) (w 0x18e301801d01da 0x233441181950241 0x146a057c08f118a 0x1b544e782990c12)) (q (w 0x162c32e80af0e36 0x2be0478305093e 0x2be057829911e5 0x1ccc4ca8d111dc1) (w 0x2f60478ec10eae 0x1e2475a863312e9 0x1cc404180890d9e 0xa1c688820b0e52))) (q (q (w 0x23cc433896b104e 0x1a41c283e9017a 0x168c338865316a2 0xc1461f80af0afa) (w 0xf343a589a280d3 0xec5b482870bea 0x23a44b689111af6 0xc40348da51186)) (q (w 0x1a618182ff0c22 0x344431689c312f1 0x130c4ba878d0e66 0x268c2f98a26815f) (w 0x58401d8b69050e 0x23a44b689111b4a 0x184401880af1186 0x3ac06f403b80d2)))))) (q (q (q (q (q (w 0x128c760846512d6 0x1b0c3aa87fb094a 0x40408387e70f8a 0xc6c27c86bf1d6a) (w 0x162c01d8f0b032e 0x9b462484b28077 0xc1c18483691d2a 0x22dc16988351302)) (q (w 0x7461f862d119a 0x2be53382ee80d3 0x18c01d825300d1 0x26a034c01d0c06) (w 0xec03484c309ee 0x1a600e860300c6 0x233445280351681 0x1b1c4c2409b90c6))) (q (q (w 0x1afc42f846f181a 0x269427c87770ece 0x1afc3ec87830136 0x132c26284f90eaa) (w 0x1b0c07481f70ff6 0x1a418d87e70f8a 0x162c00e80630076 0x110c368403b8c06)) (q (w 0x24ec466833f0402 0x1acc47940638852 0xc2031c06300d3 0xcfc1008891161e) (w 0x230c47489151222 0x2f6148836a8137 0x18c03483810541 0xadc18e40638136)))) (q (q (q (w 0x10a436088bf11ee 0x1a668180b10736 0x233445b833f1301 0x234204dc62d1276) (w 0x3b640fa40b18fa2 0x259206fc8871176 0x1cc3c184bb13b6 0x260418d855d01e2)) (q (w 0x54c4e585271be6 0x2bc06f80e9867e 0x3a447b40df8162 0x1a404d80b101be) (w 0x180c01d806303ee 0x18e4f988be8077 0x365a034c08b1bc1 0x1bbc2c1822d0722))) (q (q (w 0x174429f82470f5a 0x26f4543899f000a 0xf743c186bf0eaa 0x1f6427c83d50796) (w 0x232445f82611196 0x346c18d409b90c6 0x28c47840df8b4e 0x197447788eb10ce)) (q (w 0x19d438a40a3803a 0x26c0a980a301d3 0x3ae30b86730c02 0x103459c846315d1) (w 0x1f4474586f70636 0x1ed426184f90ece 0x11f400b8aea81db 0x12fc5dd83f9074e))))) (q (q (q (q (w 0x41c34b41159672 0x3c40c281150636 0xc645e6814d01da 0x1afc3bb84250986) (w 0x149c27c87d10f6a 0x218c46488d1117e 0x3a447b40ed918a 0x54c00680ed02a6)) (q (w 0xec00e80eb01da 0x3a61878f14801b 0x3ae07482971e29 0x3cc32d833b0db1) (w 0xc441387d50fea 0x2614394860d060a 0x23cc43387d91316 0x3ae07480eb11d6))) (q (q (w 0xe441ee80050b05 0x20a41ea86bf0952 0x232c27c87fb0066 0x218c46488bf00c6) (w 0x246c2ff4115918a 0x118c28a854b175a 0x153441e8a97017e 0x2a1c078801b010a)) (q (w 0x262c4c286bf0eee 0xb9c24f84f90796 0x5b40704121822a 0x23ac479886711e2) (w 0x19740d4812111de 0x38600e811502a6 0x5b406bc57101ad 0x219c478865b1bbe)))) (q (q (q (w 0xa5c47788eb11e6 0x4540a980e10062 0x7401d865d01d6 0x5ac4ff40e1801a) (w 0x40416384e50a96 0x2414291804f0036 0x21ac606898b130a 0x1d9c2e580e902a6)) (q (w 0x1f1423284f90eee 0x27fa074c46d0fce 0x15dc0b581130716 0x13c00d81010a96) (w 0x262c4c289050a46 0x4540a9886b181a 0x1f14361846501d2 0x13e43f387670eee))) (q (q (w 0xec070831b08da 0x3bc78a400d801a 0x13e00686011222 0xc41b780df1759) (w 0x19ac33a877701e2 0x25b447488c309f2 0xec006804f121e 0x9f410e8de8801b)) (q (w 0xadc2fe8a7505da 0x5b433f88bb0062 0x275c4c2815300ee 0x13e1cd86c10fce) (w 0xd8456583ab07f1 0x3c407c80df8976 0x1214058866b0636 0x267c6608b410986))))))) (q (q (q (q (q (q (w 0x22945458063006a 0x231443188bf119a 0x1afc3ec87830cba 0x10da031c4f90eaa) (w 0x18f419c833b0d0a 0x1ca445b85330bfa 0x743f389d70fb2 0x2fc1d58aea8163)) (q (w 0x11e41fc841308ca 0x12fc25d838508c6 0x2bc34d84c31596 0x67c29180b10852) (w 0x1f1427c87770eaa 0x13c0a986010fce 0x261400d80f1003a 0x134327404f9316))) (q (q (w 0x18f407f83390676 0x219c45480bd142a 0x6c02788eb11e6 0x1ca44c5898502a6) (w 0x18041cd86c10fb2 0x119407388a8809f 0x33bc05a84c50202 0xc6c361846d0212)) (q (w 0x26140a9804f0036 0x1f1430080631316 0x7427c87e70eee 0x3b2027c00d0076) (w 0x185c00e809b0ce6 0x15ec25484a08137 0x1f3c3798651045e 0x17242a483390676)))) (q (q (q (w 0x18f450a80ff0682 0x142a6819f056e 0x5b405182130e36 0x4fc078801b0636) (w 0x19740a9898b130a 0x1f1427c87770d7e 0x2a1c1cd86c10fce 0x26c30b801d0796)) (q (w 0x114405781168137 0x84c2a68a150676 0xe6c36084f90eee 0x262c00d80f102a6) (w 0x35c50a40a3930a 0x219c45488f1017a 0x28c47788eb11e6 0x54c09f831b02da))) (q (q (w 0x1afc3ec87290cba 0xe6c36084f90eee 0xf2c543809b00c6 0x13c006803b003a) (w 0x35ec05389148077 0x244418483070f96 0x26143948105022e 0x22b436687d91316)) (q (w 0x230c437890911d2 0x3600e800d0076 0x36201dc4f30739 0x37d449b404f82d6) (w 0x26e645893080c7 0x23d2051c44f1001 0x68437840af927e 0x423d8de68163))))) (q (q (q (q (w 0x36607e882281af 0x3862908d851341 0x24c2073c181062d 0x7c51d40e982da) (w 0x1f5c08281f30dee 0x136c09940eb8fce 0x3f62ac804e81db 0x41407f85850729)) (q (w 0x1dac15941018212 0x4541c98542822b 0x298c2d482b9055a 0x23140f78a7b05e6) (w 0x232c45288c910c6 0x4563f387d713ae 0x144121854907d5 0x4140c286fb11f6))) (q (q (w 0x14c643405181fe 0x22fa042c0850312 0x29cc08bc8c91d16 0x23bc26f88f48243) (w 0x12a439c8ada824f 0x5ae3e888ba8267 0x36667380d9119d 0xc20cac23b0061)) (q (w 0x8e401841b983fe 0x7d613c803083d3 0x18520fbc29b0061 0x9dc01841ff84ca) (w 0x82e1328af28403 0xc2106c2651575 0x99460f421398aa 0x7f60fe8030842b)))) (q (q (q (w 0xc210dcca90061 0x9946dd42239ad2 0x8b613283c68457 0x170a0e2c1c50061) (w 0x994032422f84ca 0x6600c803080cb 0xc2119c67b0061 0x324c018423585ae)) (q (w 0x87e132821e8473 0xc20b1c26502c5 0x99401d41398272 0xc60d480308077) (w 0x15a20d4c0011bcd 0x8960c78431044a 0x8ee468864312fd 0x91e2c0857b0c75))) (q (q (w 0x3bc4668d7f18ad 0x3c541cd871905ce 0x8c406282a684a3 0x13400d81bd048a) (w 0x265c62b82ed05e2 0x3862129c1ef11f6 0xcec62b833903ce 0x94c4648877056e)) (q (w 0x172c129c2870d3e 0x1bfc3ec87290ce6 0x1f14361839b0e32 0x3c5412880010fce) (w 0x944157801d0cba 0x1bf45ca8ac484b7 0x89412fc503025e 0x6a40a982e284cb)))))) (q (q (q (q (q (w 0x94412d816f0072 0x9de0d9844e84b7 0x63c09d819d0145 0x63c1c1835c8147) (w 0x96c06b80a28277 0x112128c251003a 0x1804128404583da 0x232471188be84a3)) (q (w 0x8240dd817c84b7 0x17f462b833b0672 0x91c1cd871902aa 0x5f615b87e70f8a) (w 0x1c643608c6b0ae5 0x188a104c33f0e66 0x18241284279850e 0x9ee077893a84a3))) (q (q (w 0xa2649680411265 0x3a5a145c0f50019 0x2acc01e816f0ae2 0x1f9c3e2828b0352) (w 0xd64495428b84a2 0x243c499893511e2 0xa3e3ec87b70f06 0x2a1c43f80411259)) (q (w 0x1f1415b82470796 0x2b2c22942918fce 0x74060802f09de 0x69a060c28b05ce) (w 0xb6c429848b07ca 0xa4e47882cf0bfa 0x5f214bc50f1259 0x343c08f42998ae2)))) (q (q (q (w 0x18ec3648641005e 0x187455186908537 0x13466a84150a42 0x11cc32085550092) (w 0x1d5431f863b0906 0x1f9c3e284f90eee 0x177c2f085db1d56 0xf2c54383d50ba2)) (q (w 0x105424081d8853f 0x1240268cd50a3e 0xa7c1568bfb0d6e 0x3aac1ea85d10bc2) (w 0x1ddc3aa80f5117e 0x218c1e58a8709f2 0x232c13088c9118a 0x1f6439488cd017a))) (q (q (w 0x3d445f41d984a2 0x23340ec88d109ce 0xf2c54388c91196 0xa6c00e41d984a2) (w 0xb3c2a388528537 0xa2c0ec82510182 0xa6e2b8829a8183 0x1f14173817d0182)) (q (w 0x76415b828b0fce 0x1f1414d817c8183 0xa2c15b80630fce 0x76412880c105ce) (w 0x43e277810e8183 0xa4e43d82931265 0x1c3c08481c105b5 0x91c3eb82e7005e))))) (q (q (q (q (w 0x7063f387c5056e 0x7432e810f0522 0x18fc31d84630c82 0xadc12382930532) (w 0x30433987e70f8a 0xa46128828b03b2 0xa4e0de8eab10cd 0x118c320810f0039)) (q (w 0xa640e0863f0c76 0xadc14587e70f8a 0x94414880c100c6 0x1ca4148837103b2) (w 0x1f406c40c18fb2 0x6a4000818f0146 0x43e132801c81b3 0xe3436482e914c5))) (q (q (w 0x23244658121117e 0x43c145412184a2 0x8ec467410f8182 0xa2c3ec87d30146) (w 0x2042051c10f0182 0x63c24d819d089e 0x30406b80a2821f 0x24ca060c30f0147)) (q (w 0x1c643ec872904a6 0x3043e282b7048e 0xe6c37f87e70146 0x94405189331d02) (w 0x2f4022826e8383 0xce419d8d91125a 0x89c546884b0656 0x30415b82470382)))) (q (q (q (w 0x1c6437f87d90e52 0x28c3f387c50736 0xb3440f40458ce6 0x9bc25385430c7e) (w 0x1c842d4810b0206 0x232c466811503de 0x2314464826114f6 0x1f5c1cd86ff05ce)) (q (w 0x28c12887e70f8a 0x36444f58a3e8183 0xb9c02281a90182 0x116051839b0e32) (w 0x107c03b841d117d 0x66c1c283cd0822 0x7bc3908af70e9e 0x98446588cd11a2))) (q (q (w 0x1bfc3ec87b71192 0x2a1c3f387d70736 0x11405182510796 0x89c6c8809a8183) (w 0x82449b409b856e 0x114060809b8136 0x9441cd87190146 0xe8c2b440459e16)) (q (w 0xf5423685190a42 0x232c0b780d9117e 0x1ddc3b381a9031e 0x28e06b825109f2) (w 0x32b40ce844f102d 0x18b454640c1831e 0xc3c02240d99266 0x42e0de832a8207)))))))) (q (q (q (q (q (w 0x94408180ef01b1 0x40e05180d9808a 0x15b208ac16f01b1 0x63c1ef89990a06) (w 0x26dc1f882fc8337 0x4540cd88cf1832 0xa1c3a785dd083e 0x231446588cd11a2)) (q (w 0x3643ec87df0f6e 0xe6c37f810b0206 0x36d208ac04504a2 0x40c12887d90e52) (w 0x39c4254103822a 0x1bfc06c8103151a 0x11408a82b70736 0x1b0406c8115077a))) (q (q (w 0x116022839b0e32 0x1b7a06cc5470e19 0x1c5402240e7855a 0x114302800c8207) (w 0x92414080e6822b 0x1c640aa85fd05da 0x9fc4cb40e78736 0xd0c24a419b8442)) (q (w 0x9840aa85fd01ce 0x197433980450c2e 0x1f5c0f788c510c6 0xe6c37f819b0fce) (w 0x94446588c9003a 0x36451a41c18206 0x224c0f78155101e 0x4540228c570206)))) (q (q (q (w 0xe6c38c87d90e52 0x28c02286030382 0x265403c80b28147 0xae439a40798736) (w 0x380c0f985490b92 0x2e0c0e786b10f46 0x1ca41b38345068e 0x1e43f387d70fb2)) (q (w 0x10203cc8011296 0x1ca43e5817d110e 0x91c1e58a870fb2 0x1063f387c5056e) (w 0xd9c2fe83450929 0x1f9c3eb87d90e52 0x7bc08ac19b0167 0x232c13088c911a2))) (q (q (w 0x11430b8863118a 0x944051839b0dfe 0x7432e81030136 0x944051839b0e32) (w 0x40a0bec16f0207 0x1e206bc17d01ae 0xd9c4e682e10366 0x1f6439480450c2e)) (q (w 0x94446588c510c6 0x7432e80a311a2 0x2324128826101ae 0x7432e804080f3) (w 0x1e403180450c2e 0x6a2020c2510146 0x1f1402080f50242 0xc7406040638fce))))) (q (q (q (q (w 0xe6c36080d7003a 0x18c15b80410146 0x984302825a8083 0x9443f387d7008a) (w 0x26c08181a90082 0x28c1cd87190082 0x2e0c286404184a2 0x104301804480c7)) (q (w 0xcf410c885a8083 0x1162e58041114a 0x206203cc3051b0d 0x6bc562409b9d5a) (w 0x1f60c7807d0dfa 0x3d445b816701dd 0x6ac73c40a38082 0x229407a840900e6))) (q (q (w 0x11206bc01d0082 0x22b4172884102ce 0xb12022c04101ae 0x21040a1804517be) (w 0x28c06b88ad05ca 0x11607a8041114a 0x1cf2051c30f01e9 0x11400e80d7860a)) (q (w 0x33c48f8288808b 0xe6c54386ff0216 0x182c00e865d0796 0xc3a051c0a301ea) (w 0x183c07a80a31cbe 0xad409d80450147 0x11630280a3003a 0x16ec01d400d801a)))) (q (q (q (w 0x37e443c88f68077 0x1a4c4c385a5049e 0x2be05787cc8147 0xe340c68f050f99) (w 0x2102057c9c5015e 0x229417280cf9446 0x288c42941038082 0x2cf4531880d0a8e)) (q (w 0xe141dc81e51e2a 0x2e4423a83f9157e 0x2bb42e3883d097e 0x40c01884ef0606) (w 0xc60068045003a 0x2b546618cf1157d 0x342778d8300ae 0x151c6c14121808a))) (q (q (w 0x2b2c23c84d9167a 0xc407881190242 0x114081839b132a 0xc6006801d09de) (w 0x55440780571469 0x25dc02288ef0ee6 0x2012018c00d0062 0x1e408b41218e8e)) (q (w 0x11427c87670636 0xcf4072881880f3 0x360c07d8155139a 0xe6c4ca800d04ee) (w 0x74018831b022f 0x287 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(1,9335065914028267380889),(2,157235464634379),(3,1805962143481282566),(6,15033909280),(7,4665501443627175622582528554221702),(8,98967590600843),(9,98967590600851),(10,1139534411253096481),(12,1080966727187955758),(14,2031802),(18,307039356430458417006519058460),(19,963884132261617799),(20,136903090692231),(21,6715051735428465164313),(22,1139513522277163178),(23,14362787926),(24,8855473101504862601248),(25,58829241442374),(26,479173073694554328114105977979566263894043),(28,138553498501153),(29,9187519004480523280431),(30,126458870415393),(31,972895723186290714),(32,1523767),(33,36573769629541363930578966),(34,1695930),(35,515043508537341656271311437958),(36,58830448975883),(37,41210936202299091192641994486895534112),(39,8275478164164698871879740156035104),(40,262474420308425731350481559575),(42,66528037380129),(43,123709487816849),(44,1139534413333717165),(45,1035928528602734689),(46,113648325319804159288877160),(47,1504311684130005039),(48,30225064172451617707352070),(49,2535578530763325079249585648762914),(50,8633923006042299793455),(51,102815948431406),(52,1288072927828508679),(54,1139477232688496672),(55,21476286496),(56,7785431127),(57,14564114486),(60,9187514494281879838778),(61,8892366527523834789912),(62,139103322103841),(64,2007257),(66,100955857984391787460165643),(67,74962256289203565623631904),(70,74962256185607575356956704),(72,9150666050926625734753),(73,9298276034513887756375),(75,79724190687278),(76,1008920128266493985),(77,86443952171176564472610830),(78,139103322218696),(79,1013409975340630038),(80,36573695829054822650495008),(81,623996740801251321610825949271),(82,123623216840922668328001550),(83,139104395567159),(84,116010692018355),(85,123708548259985),(86,68009715026031669142495374),(87,846825948758482372526382702614),(88,70730425426496750723801102),(89,170161124152290926953622000538060406931488),(90,4868347825001918953359860426268704),(92,193140106259071069617402273802),(93,123708950945945),(94,175929444081696),(96,1135044010395533345),(103,819740898048262176),(104,8486470648441726771297),(105,118211393020039),(107,136904231542817),(108,1139543211976663185),(111,1551071833202109006510950138189964007591383916254916608024),(112,121508518395991),(113,15089828484155235778570),(114,139103321661585),(115,2515266396392117946574745557532700),(116,76170813106325545887727642),(117,4464621029224144437255),(118,544997683828957216),(119,7583686688),(122,1695790),(126,389300143596480480023804098059995686486026),(128,23576710133417695477161994),(129,123707541864480),(133,166042362306595),(134,8634112167667311665194),(135,1121524965176066081),(136,1008906932113571873),(137,72544035606949261717733408),(138,27587237364549848229505221950135171011674642858016),(139,9187316297958479585312),(142,123709622509772),(143,75264635363109005894017224),(144,113259362263118),(145,100953939662628506208616462),(146,136901479989383),(147,916151800548438126794470178866),(148,75264118786712700137881800),(149,59485062437019639940397353020015870024),(150,792727004046802990),(151,136904298930380),(152,16443138135),(153,3724370105957341653705348253007804044759613512),(154,1625818158386462726),(155,1558304300781395994),(156,72542301333788652472746016),(157,1121520016166199329),(159,856740954015589664296890794010),(160,10552501493742019657754),(161,72544035516900906119839776),(163,563008782595235866),(164,5301985309),(165,9335088385292863995920),(167,132506251927705),(170,491552),(171,76473413347497387160166416),(174,74962256262181963698995232),(175,12987070831176561827872),(176,136903762043084),(177,131951059394592),(179,12214255649),(180,238053864243226),(181,9297978721613478543392),(182,968342645871214618),(183,123157785034785),(184,1135020361030000672),(185,1540287703248658487),(186,1013424271206694945),(187,491568),(188,123707272380444),(189,9335174030109896532046),(200,10552573551335520911386),(202,129205167022126),(203,1080987062314065952),(207,104575662479390321840177167),(209,1121509569194475544),(210,5906292758),(211,123705259122711),(212,704545),(213,1139547611097399374),(214,481941790816600143),(216,309521583516948913875557957647),(218,702630269467631676),(220,100616522227758),(225,74961887331804089134882842),(226,64986515114352048893673518),(227,842273747645841542),(228,1917155),(229,96725355237781912846336018),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(237,1008886590141939745),(238,792727002435403815),(239,8265073670418691309601),(240,4464575991580751159330),(241,8276094665860160089348510792810521),(244,102815813951534),(245,13208413748962376736809),(250,11476787246),(251,97318121644078),(252,10847144912192706764806),(253,100616656707630),(254,765704855117422638),(255,1080992568866095151),(256,11879669806),(257,1630361895557537869),(258,1548320),(261,1053958323831988271),(262,8486326530504804843567),(264,563003285104230429),(265,842273196212314158),(266,76473192009122788559372335),(269,968374537145081902),(271,8855473083357954695190),(273,846779545893888046),(274,139103322177569),(277,594274089346003109689253003311),(278,8486470650642897723439),(279,76473192009125537338515503),(280,10994736881380184383498),(281,1139534413333635118),(282,74961887160647514367918126),(284,842267148361449518),(287,76473413581746696365514897),(288,132504976212001),(291,24831107122),(294,113259898847265),(295,108203325476540737525571663),(299,43985767284783),(300,127008626262049),(302,74962256289213454383177761),(303,136904298930209),(305,1053968768856514614),(306,139104932864033),(310,139103053611165),(311,1360149213027319846),(315,136904298438801),(316,1657386792527921199),(317,1135039055814582304),(321,47834259308566),(327,5030631863655118206320157563633696),(329,1630416321987272739),(330,9335174029561348718773),(331,1080992568865325155),(334,767592345192441872949510070319),(335,344384532839903060427222800715097192120352),(336,126998894870554),(338,7600707109153491247136),(343,16107044897),(345,2515283741154743727621145616498722),(350,11289668611578937106450),(367,471007627090023058829571673810345438404614),(370,123707273224246),(373,794684),(375,1657386792058101839),(382,2535600816102105216254874847871010),(390,1010265462141227400649450840096),(391,1080966169043001376),(397,14362820694),(399,15089887040847741313058),(400,563012083009683516),(421,1504258905692782599),(423,9335133469124001595504),(429,68010010381118367158501398),(433,940910601039015841510602686524),(434,842273747646120104),(435,21475328032),(437,21475229728),(441,1080977165501456416),(445,2535600813684069037527286237528098),(447,6899906535768945041562),(451,68726658097231),(458,12027664488512367419398),(460,247617327296930064287672827930),(461,432),(474,123709823328401),(477,463919145969901590),(481,15053083657681976754216),(484,113652235457531251960594505),(485,416),(488,1135035759427666013),(491,190221015179275),(493,136900741783705),(494,4966318099),(495,1121520016233332893),(497,121509860958346),(498,123705595469969),(505,98967590625448),(508,8486475167988299972808),(513,1013428677307007133),(517,9334894775043940892811),(540,1139513522344140947),(542,132506587021390),(547,1121499123834839212),(550,16174415905),(551,1121520013012082833),(555,132506855489614),(556,1121528813467697312),(557,32342566154381060164829198),(558,1139547061341659341),(560,265738769448304654),(562,24830951459),(565,684626311486234648),(567,12766687287315572318227),(579,247614305093066008950760161294),(585,1121520016703488160),(590,131956428636193),(596,117269752556264099083395151),(602,9298194899894627131471),(612,47834259308599),(615,8855446079358685610096),(619,454664764135704246773122379615954704531483),(620,8486475169637500330190),(622,212942008510136900825406062598),(624,20771256487531676735806756017280270342),(626,2028456387322359838346022978994186),(627,13356005721448725143631),(628,58830852251686),(630,76471457997162163891142791),(636,428),(642,14429577351),(644,1080966175620202543),(651,1666430274995052571),(661,1288072927291588630),(662,1745010702),(663,68727262289997),(666,15052993577442286829597),(673,264949393471234821048244518918),(676,1823976541990764550),(677,1841990940500246534),(678,199027308748835),(688,9335151511563211866289),(689,109417084870027133808402474),(690,113260167282721),(693,1824012830304206920),(700,355814610286411801),(705,1751918947952836614),(707,1012735900393213761052850970642),(708,222653386547206),(711,17531121683048928624328710),(715,7785300018),(720,255045873156951779398740230154),(729,13282160193960348811304),(731,411077715827796721407849408258558233034758),(738,1823983689890152463),(740,1751930493898776586),(755,15052993577442018426905),(757,76473708756678421285077164),(758,124836680667673518697365536),(764,1010265462141132823407404638240),(765,1139531665762648237),(766,393248),(767,15052993577441346977817),(780,143617366974359995321851920390),(786,7342856270845887814182774099501152),(791,9298086838244058259503),(795,11878760480),(806,108206793631067478386597926),(810,7342497225311909192203862630547462),(813,3154452512),(815,86445796998757453740326959),(817,206716307144808),(818,4612194978516896579613),(821,2147696662),(826,43433863675930),(830,1711436585663037500),(832,563012083009577002),(833,10552591570132613808154),(835,1841990941104291846),(841,424),(842,79724190720046),(844,1585335794821431328),(845,508960090113040416),(846,126453501706273),(847,175929444237359),(848,175925887369248),(850,1135033560404377661),(852,463918595677175822),(853,27649245216),(855,123709488226505),(859,15089887040847405711394),(863,3514655),(865,24832032869),(866,436892599731879950),(875,2147721230),(876,247603725626923168463912583183),(877,14499591230488700059682),(879,2515266397298923014271456770277404),(881,43433863675926),(882,111834936590338226538299408),(883,3186983),(884,1135043461646614556),(887,3186987),(891,2147663886),(893,463901001343385614),(894,10201727009),(895,3547439),(898,3186995),(903,111834272426525270594928690),(905,1080977166776803345),(906,1974318),(908,3547447),(909,1288072928097067040),(912,13208332681418425950255),(921,3547457),(922,3691397142),(926,15033630753),(931,925713),(934,1053968771675086944),(935,13577366650333239574575),(938,3514703),(942,1080944184179867760),(944,11806997197535364636704),(947,3514711),(948,1135039055814598703),(949,563012083009773610),(951,1135039062928728152),(955,3514715),(958,1080977165501472815),(964,3514721),(965,3154378769),(979,97318390079534),(980,9150666053128802877545),(981,68727597711447),(983,53332488683552),(988,1666400589724663858),(989,136349643374625),(993,3416435),(994,3449203),(996,391858252860178502),(1000,68725986951200),(1002,1441214007192444960),(1003,3449191),(1004,413),(1008,1135044010866090200),(1011,420),(1012,1288072926284955665),(1013,68727597662268),(1021,53332220182560),(1030,58830784872486),(1039,7785431122),(1051,68727262249052),(1054,8486470661086043586694),(1058,43435675926542),(1060,927827290380279867),(1069,4026925088),(1070,26391433527334),(1076,927821796849270862),(1080,1008886590141939808),(1092,1135006073687965820),(1094,12766687180663011598369),(1098,2028471242300489109506482273075206),(1100,170427993727014),(1149,463901001410535438),(1154,53331481591834),(1190,12618036865013211848759),(1196,7600878292671192629274),(1201,29058531360),(1205,113262180548635),(1209,1139539913106481325),(1211,126456320278555),(1213,6510272537),(1219,3481959),(1220,8121024600),(1222,139104597278781),(1223,563012083009585200),(1224,6174687258),(1226,3547423),(1227,11142297321521979711530),(1230,113648177709826071799431264),(1231,1585320400450592800),(1232,6174728218),(1235,1080949679992578107),(1240,15033565217),(1244,1135020362305347662),(1246,58830449360938),(1249,1080977167783157775),(1251,1139513522008596634),(1252,963850593868234838),(1255,3481935),(1256,8634112172063478898702),(1258,963870386016682071),(1259,3449143),(1260,916151800548483178192161341490),(1263,12766281919373274439758),(1264,8264992611671437213754),(1265,2957639),(1267,972895730502393991),(1268,10470162465),(1269,1035927976699158551),(1272,3481903),(1275,103371644007166285533864018),(1279,188022394642502),(1280,7785340978),(1283,9150593984536427307062),(1289,1139514622124163105),(1291,3383631),(1294,3416411),(1296,190221686333466),(1298,9187491972433707212945),(1303,1013430876934242385),(1305,247614305056168015556996513807),(1307,206716575621224),(1308,1135035759427665981),(1313,123155772080155),(1316,59380809392170),(1318,1950190589711351855),(1320,8634112167667311427626),(1326,12550840474),(1328,1053928081825464334),(1330,14228807835),(1333,1139544862318362829),(1340,1134986279256711183),(1344,3481963),(1347,3416427),(1353,131951059410991),(1361,12683968544),(1366,123159127375905),(1368,129758144315562),(1369,128657893703713),(1372,1914056233065988110),(1377,118210788769938),(1378,10470228001),(1381,9335174029561080512725),(1383,247614305056154502556540813318),(1385,1139513521673158810),(1392,8389599320),(1398,1121520016703504534),(1400,175930249314333),(1414,13577312604388663763017),(1420,12987052816778052313120),(1424,1116992771535577142),(1438,1121520017039089872),(1440,1288077325875019802),(1443,4612167947020373565454),(1444,13208413754460270772294),(1447,12766281923774676959310),(1448,118761685942470),(1453,14315123789751940145186),(1454,7302553858654636807934968194465862),(1456,170430141227058),(1457,1288077325875019790),(1461,9298240005718076661856),(1473,15089999657227509891106),(1478,104581381609634147943546934),(1488,13429788193594314203180),(1497,14905419600110645796898),(1499,13356005721448725102671),(1500,14315231909132372639788),(1508,113259361976353),(1513,1013430876330262673),(1515,15033663521),(1520,203421664575586),(1525,8486322008206566809616),(1526,1139547609687875765),(1533,247605539200129040543652315146),(1536,1049457474863268041),(1545,1630362445917511759),(1546,118207567044679),(1555,103916064104594),(1556,842273197286178962),(1563,1558304300781396027),(1564,1085481871217631337),(1565,14430118089),(1568,103366643761299),(1570,968376736504135827),(1574,134702389682322),(1586,29922832695026112912244742),(1591,8486511180284925698087),(1595,12322888959833724805134),(1597,1540279456911474743),(1600,131951865233435),(1604,827016490278240978391219650574),(1610,1139547061005811892),(1613,127558852591782),(1619,1504261104783187982),(1622,138548935098401),(1627,9335151511563211866284),(1632,12987016787981905813536),(1633,8855450581309045489808),(1646,13355929156955920621615),(1653,1135035757279961163),(1655,190221350682650),(1657,16443400338),(1664,1010267275345448851108805279782),(1665,8855364996965891448886),(1667,927841582420713487),(1670,1441220608355901472),(1672,175929444130848),(1675,1612347497450889254),(1678,9298194954321929101383),(1683,100954161428872561093558286),(1691,10470252679),(1699,1135039055613829232),(1708,9335169525961721348268),(1710,896344759624742151614636867626),(1713,810742502202212376),(1714,1053941280395296874),(1718,927840490828922958),(1721,1008919573410086987),(1723,544988887400448032),(1727,8855473083357954695207),(1732,117659959230487),(1735,1035926881885814886),(1737,9150620988537844391975),(1739,1504245711217672239),(1741,170430141227046),(1742,1693419988130340967),(1746,1008919572671488015),(1760,136354475212833),(1775,62126433886240),(1778,1711436585662947388),(1788,1135043459364593742),(1793,891425031574052344718489354278),(1799,1441218404366417937),(1817,10551929466763308433433),(1818,231453103939606),(1829,1139543211641364653),(1836,481938491744428046),(1840,100953940049993599566864398),(1847,12322934004626561294353),(1854,166029410197518),(1857,8264983604474263158880),(1861,1540287703248658454),(1866,1080962878159519856),(1868,1135035756072149085),(1871,1396172515172605999),(1872,1558304301452484637),(1875,13208350699117684908079),(1877,1630361895893065770),(1884,1288131758478589966),(1894,9298240005716868702286),(1910,1135043461646254168),(1917,6774938895399978805198602399047727),(1918,8120565792),(1925,1892398),(1930,1925166),(1935,136355616063566),(1939,1117021358502240355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2500257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4847378c371021 0x1a4c4e780451e2a 0x1e40a184f90eee 0xc418d800d0206) (w 0x45c0c84079803a 0x265403c88c912ee 0x114018831b0736 0x9dc4d34031803a)) (q (w 0x2334479813902aa 0x340208031116e 0xa92018c01d008a 0xc418780451526) (w 0x19d44248dde80f3 0x1e413b81530a12 0x74022830f001a 0x3bc018cf0b0062))) (q (q (w 0x142413b8a4c80f3 0xc400e80790736 0x23c04d4031801a 0xc1456240799c66) (w 0xc1437e409b889e 0xc40b3801d0207 0x35c0b341178082 0x26c00e80410062)) (q (w 0x59c00e818f022e 0x1c54018c0410062 0x10406788a48137 0x34018814f060a) (w 0x5ec0b840cf803a 0x13bc0188045117e 0x151c2df87e081af 0xc40228b3d0252)))) (q (q (q (w 0x25ac0a0411789de 0x1c6c4544121808a 0x1060228041114a 0x95c75c841f022d) (w 0x1afc02080d7011e 0x3c425f838509f2 0x13bc04d804506b6 0x11aa020c01d001a)) (q (w 0x1e4719846104ee 0x48427c86bf011e 0x7427c86bf0cbe 0x34022809b019e) (w 0xc2006c0410636 0x164a006c00d0c06 0x15c466e827d1872 0x5bc0188ab30162))) (q (q (w 0xe3463b841f0c02 0x2a1c27c8755007a 0x6a434989870796 0xc40068241011e) (w 0x382020c0450136 0x1134020845904ee 0x6a40c7801d0062 0x360188603001a)) (q (w 0x203200ec56b1765 0xc649889371a3a 0x32da020c3110019 0x29429a4045989a) (w 0x24f203cccc10822 0x28da04dc92f0ed6 0x1f4c49a89370f52 0x221c03c40b18fb2))))) (q (q (q (q (w 0x26f45a4857f1176 0x15c4524876b1aba 0xe6c4ca87d90f06 0x3b43498a81130e) (w 0x24c433288ee80f3 0x1034052407980f2 0xa5c1868211137a 0x21fc48f88f31276)) (q (w 0x1f643c18079116e 0x24e203cc39b132a 0x2dac52440a58136 0x32067c90f121a) (w 0xb0400640d7857e 0x45e1a6800c81c3 0x32090c2370019 0x6540064139847a))) (q (q (w 0x53e194800c8287 0x320a9c3250019 0x564006415b82b6 0x5be196800c82b3) (w 0x320b8c3310019 0xcbc006417d8666 0x6461aa800c831b 0x8c20cac3350019)) (q (w 0x10415e419b8082 0x19e033800c835f 0x320e0c1e90019 0xc8c00641d98586) (w 0x7ce1a9800c83d3 0x32104c3510019 0x1044f04211864e 0x82e105800c8433)))) (q (q (q (w 0x32113c9730019 0x3104006423197da 0x84e109800c846f 0x163a10ac2150019) (w 0x2974006423b8082 0x9261b2800c847b 0x2fea128c37f0019 0x88c00642538082)) (q (w 0x96e02086de8447 0x32130ce830019 0x102c006422d845a 0xa2e622800c8513) (w 0x32117c22f0019 0x64006406580ca 0xa46223800c8033 0x3214ccc290019))) (q (q (w 0x164006402d805a 0xa6e509800c80b3 0x32151c0410c31 0x9c00642a59c96) (w 0x8ce119800c804f 0x3211ac2350019 0x71c00642398472 0xe001800c838f)) (q (w 0x32153cad30019 0xd3c00642ab89da 0xad621c800c8563 0x3215bc0410ca9) (w 0x1040e5400d938e 0x14602080508397 0x39a14fc041053d 0x91442d40418082)))))) (q (q (q (q (q (w 0x98c31f40e78486 0xaee07f80c5018e 0x772073c0e70475 0x4245b182f300ee) (w 0xaaa03bc719132a 0x5a41cd41dd83e6 0x5a4037812c82d3 0x23d2037c7d90e52)) (q (w 0x281c266892f129a 0x18e20b4c02f13ee 0xaae13188bb1642 0x17aa15ecf27125d) (w 0xafe0f480e181c2 0x38603380e10471 0x632160c33706cd 0x38678a820501c2))) (q (q (w 0x19c070800b0089 0x38678a8205031a 0x2acc5568eab0079 0x1a4c540821d01c2) (w 0xd9a070c0f51e2a 0x5c419b819117ae 0x3861cd873301c2 0x198c26a820306f5)) (q (w 0xa5c49d87d1055a 0x22dc6a389d91dda 0x1f643e9887f125a 0x1f9c3e286931502) (w 0xe6c39980b106ce 0x177475589308407 0x27642b181268587 0x1f9c3e286931502)))) (q (q (q (w 0x5a62368168858b 0x17742f080bd04b5 0x80c16282cb037e 0xe6c399807906ce) (w 0x2c4086857f014a 0x33c07a81a100f3 0x2960708f15043a 0x33e154833702f9)) (q (w 0x1ccc1b3833702e1 0x18940d081bf8736 0x2a0405280f50162 0x2960708f150d26) (w 0xf7405e82d118c9 0x22b40aa80eb000a 0x2654399890d1226 0xbbc47540e18736))) (q (q (w 0x5ae681816a8407 0xb164598eab1151 0x35dc32085210d1d 0x1f4c30d861d0cc6) (w 0x23ca163c5db0fb2 0x3bf2164c92d1d56 0x3aac47a42c7858e 0x43416482c7125e)) (q (w 0x84403c8673051e 0x2a04052821d0286 0x5ba163c0f50d26 0x814166c237008a) (w 0x3c54163802d059f 0x90c12286a0805b 0x41402682bb0476 0x5ac03c866b0312))))) (q (q (q (q (w 0x26543e28f15005a 0x4f41cd87e70e66 0x12ea016c0f5014a 0x1d9c0b4404d8986) (w 0xb400081a909f2 0x38415b402d81ea 0xdac002899d051a 0x1ccc4ca87d31502)) (q (w 0x1f6434980eb07ba 0x22b44878d730736 0x23a448689131222 0x78448640799e2a) (w 0x6a4474886f1212 0xb448980f500f2 0x3428b89bc805b 0x1f1447888470ae2))) (q (q (w 0x153426b40798fce 0x2654214869b1982 0x1d543ec87830736 0x2963498a8109f2) (w 0x5c4477821d00f1 0x29203cc8470322 0x2963ec87b70406 0x24cc15b8069116d)) (q (w 0x51403c80a5052e 0x265478a814d02a2 0x3863498a810736 0x14a4054800d108d) (w 0x13dc183803f0976 0x26540c380f1104e 0x130c06f403f8736 0xfc0cf869b0a46)))) (q (q (q (w 0x127c27c87770cba 0x26540c380f10312 0x1edc10189050736 0xac45440a98fb2) (w 0xadc499402b81f2 0xfc0548005052e 0x62415d801b0056 0x265478a80e1030e)) (q (w 0x1f143498a810736 0x5cc45b403f8fce 0x119403c8035125a 0x2d409f846d028a) (w 0x1f1401f802f0d86 0x1e0c3aa87670eee 0x1f6427c87e7132a 0xb407a8f150736))) (q (q (w 0x12ec5658a64806b 0x20b41cc8826807f 0x1cc27b87fb1036 0xbc015803f0986) (w 0x4f40c3813f01e2 0x13e43bb839b132a 0xb401a80f51e2a 0x4043cd8b5c8057)) (q (w 0xf7415b402d8b92 0x15c40428069006b 0x24c449b88f719d6 0xe6c4ca8f151276) (w 0x1a4c54084f90eaa 0x2a67668a5080f3 0x2a421482c91265 0x94c2d4812a816b))))))) (q (q (q (q (q (q (w 0x15c412282d10c92 0x3b344788363106e 0x80c052842f11de 0x1f643ef87b71e2a) (w 0x149c3e88693130e 0x1a415b40df82a2 0x37c14b88f31266 0x127c0b6814d02a2)) (q (w 0x2a041cd89951e2a 0x103405c40e18d26 0x5340a88519095e 0x4fc236810916c6) (w 0x2d40de80e1005e 0x1f4429387130766 0x1ddc54080790d32 0x5ac4ca87830ece))) (q (q (w 0xe6c3ec84f90d26 0x68401580f51e2a 0xf743a682b68057 0x23a46b9800500d2) (w 0x1a4c4ca8a8101ea 0x22b478a890f0736 0x108c51940698056 0xeec35487c90766)) (q (w 0x23a46b9838d035a 0x42478a890f01ea 0x242443780690352 0xac4568911121a) (w 0x15c401a402b8e2a 0x2a04498893719d6 0xe6c4ca80050d26 0x1e60688ac280d3)))) (q (q (q (w 0x12e473804b0141 0x3aac04283dd01cd 0xe1403c804b07aa 0x26542b882931692) (w 0x261c27c87550736 0x6410186931502 0x5c00587d90f6e 0x1334099404b8122)) (q (w 0x44c1ea8cc10852 0x1e0c076804b11de 0x6410184f90eaa 0xd2025c7d90f6e) (w 0x23d415e83d5010a 0x1d541cd89950096 0x643498a8109f2 0xa3c01ac091002e))) (q (q (w 0x3a64660404b8ce6 0x12c01a807991e2 0xd600c87d90f06 0xf4556824f1b81) (w 0x6401a81a91566 0x28201ac693130e 0x1c5401a404b899a 0xd607a8f150056)) (q (w 0xadc04583911089 0x7840d483dd000a 0x244c3a68d7311d2 0x2434484886f121e) (w 0x1a4c4ca8a81006a 0xd678a80f50736 0x87419b813d02f9 0x19c17f83f2810b))))) (q (q (q (q (w 0x25ec6b1408b8606 0x27240ea81d3060a 0x3c401f40a18606 0x4f40ca40b58cd6) (w 0x2e607882f70cd6 0x4b401f80810ac1 0x6e428281dd054e 0x22c05c883d024a)) (q (w 0x88a01fcf150606 0xfc009c01303e6 0x161a01fc30305fe 0xe34745804f08de) (w 0x23c44808429133e 0xe6c4ca887b1256 0x1ddc3b387550f06 0x1f643db820309f2))) (q (q (w 0xaa414f870e8103 0x1f1400881f302de 0x502008c5710fce 0xbec09e82a9053e) (w 0x4940dc8305054e 0x26542b880110142 0x1f643db82030736 0xc0c009808b0172)) (q (w 0x4da008cf150102 0x4447788ff014a 0x1ddc17f80190102 0x4678a803f09f2) (w 0x2a40b68b0d01bd 0x1edc24f88f71d9a 0xe4403440138fb2 0x4c2148bb70066)))) (q (q (q (w 0x1e43498a810ae2 0x3a2009c7d90f06 0x4e00988ef014a 0xaa41b180851441) (w 0x239c38789b90152 0x153400f8582807f 0x330465384a907ba 0x1a6c1ea8033000a)) (q (w 0x1f14101803f0852 0x1f7c3aa87771502 0x2044ca87830f6e 0x13e434987e70026) (w 0x64008839b0fb2 0xac01a8f1501ea 0x15c41a582b68023 0x25ec0d1401387aa))) (q (q (w 0x11bc071804e803f 0x1449589011d16 0x4638a80108057 0xe3423683d50f91) (w 0x6a4559803d155a 0x2a0400280128067 0xf7434986bf0eaa 0x243c6b988e909f2)) (q (w 0x3d40198011121a 0x7a42f540119e2a 0x1ca4160818c8067 0x1c5415f80358fb2) (w 0xfe0338f150472 0x1c5401a8c270089 0x19c78a803f0016 0x43416182c88017)))))) (q (q (q (q (q (w 0x2a0410e80a90162 0x3d438a8f150d26 0x5e2005c1bf0016 0xbc0c48b63028a) (w 0x2e3201ac4f90d7e 0x1dac407403f85ca 0x11653c88131022 0x3a027c2c51169)) (q (w 0x15c1da80ab1a6e 0x1fa4022800f89e2 0xbc0c48d590152 0x13e43bb86bf027e) (w 0x19ac02781a701e2 0x1c543498a81027a 0x50c033821101ea 0x13e0058011043a))) (q (q (w 0x13c0088233059d 0x330c25d40799e2a 0x13c400782c1046e 0x19ac01780f1034e) (w 0x4f4008813f007e 0x1f64394804f0016 0x3c5427c87770d7e 0x2e38a807901ea)) (q (w 0x2d046c480e5007d 0x1ddc35f89590cd6 0x1bf2007c02f09f2 0x3aac25a404f8176) (w 0x89438a80b10152 0x440848e350986 0x1f9c00581670352 0x3c5407a86931502)))) (q (q (q (w 0x5600a829a80f3 0x8cc38a82cd0322 0x87478a800b0022 0x12d4477408180f2) (w 0x6a405882af0146 0x3d478a8081010b 0x1c5403c821d046a 0x89404240798016)) (q (w 0x11b40e189f70986 0x1d9c03c813d0e2a 0x2c0d4801109f2 0x1bf2005cf1501ea) (w 0x63c0018191047e 0x30ec1fc84d880f3 0xf6c05b81b68103 0xddc1df854700ea))) (q (q (w 0x2040948b3d0926 0x2b2c0fa820116a2 0x32da03ac23309de 0xbc102818d0262) (w 0x3d478a800b00ea 0x1d610980110466 0x9f40c28077013d 0xbc42d800f006a)) (q (w 0x35406e833715da 0xa640ca81710552 0xe6c008800b00ea 0x47a01ac0f51e2a) (w 0x30ec26c8081091e 0x30043f0407589de 0x1d40948b3d06f2 0x12d4495407589de))))) (q (q (q (q (w 0x1da040c0a91d16 0x5c415483370c6e 0x20410e839b032a 0x1d9c50e803f0212) (w 0xd403a802f09f2 0xf2c008800b01ea 0x13bc05a40359e2a 0x4407a800f027a)) (q (w 0xd409e8f150016 0x3d403a800e807f 0x3c5401a813d007e 0x3e38a800b0022) (w 0xc8201ac21d02e1 0x43c060898f06be 0x15b420f8265055e 0xfe0c785690a42))) (q (q (w 0x2c0078f150e2a 0x140c4ea40758022 0x4400580750986 0x2e00780010352) (w 0x3a546b684e71111 0x1c2007cd8f1aca 0x1c647788f10ae2 0x268467783d507a1)) (q (w 0x1de045800a80eb 0x552019c0d70065 0x6340068337002a 0x3c5400580110066) (w 0x114091400d80ce 0xdc374838500ae 0x92410b8af10e8e 0x141410d811b00d2)))) (q (q (q (w 0x6400880170372 0x1ccc27c87550002 0xce0058f150736 0xde40a864d101d) (w 0x15c51c80130d49 0x7940aa8747006e 0x8e405f828b0232 0x261c54080050066)) (q (w 0x13e434986bf0eaa 0x3c5407a80110152 0x34033821d0032 0x1382002c00b0002) (w 0x70c2138ceb03c2 0x5fc08389d10a3e 0x6a4040846d0306 0x153427c87770ece))) (q (q (w 0x1b0c05486931502 0x554009c7e70f8a 0xce19b821d0032 0xcc23781a902a9) (w 0x2a4008818d066e 0x13e43bb87670d7e 0x201a019c00b043a 0x10b44e840378dca)) (q (w 0x1a04341404580fe 0xd141a381cf0b12 0x13e435f806902aa 0x1b0c3498a810a9a) (w 0x1fe78a87e70f8a 0x2a40d4846f0025 0x13e43bb87670d7e 0x3400280328027)))))))) (q (q (q (q (q (q (q (w 0x1fa019cf1501ea 0x71c10380170602 0x2a400980330492 0x19c0e0800d000a) (w 0x3c5407a8011043a 0x42002c00b0032 0x361028191002a 0x6fa00ac00502e2)) (q (w 0xc448340338002 0x7940fd8251036a 0x922018c171066e 0x71a03fc1f70f4e) (w 0xc409680970d2a 0x1c3c022803700fe 0x5401981950552 0x1411a87e70f8a))) (q (q (w 0x2c00c8f1501ea 0x4412f803e800b 0x1dc0df80159e2a 0x19aa002c715000a) (w 0x13e435f81890036 0x19c78a8d588037 0x24d2018c0050422 0x1343b740338136)) (q (w 0x71411c82f901b6 0x53c0e0800b0436 0xd240da4037800a 0x6e417d403f8dd2) (w 0x1a401f81590472 0x4c335801b01e2 0xcc01b80f50152 0x53c10e813d0022)))) (q (q (q (w 0x3c540058019000a 0x17aa009c7150062 0x5ba00cc0d702a6 0x4c0028019001a) (w 0x4400580591e2a 0x55419b816e801b 0x1bf2018c0130033 0x3c0e881fd0602)) (q (w 0x3c5400581170412 0x5bc002815b02b2 0x3d401881930dd2 0x1a4c540800d0026) (w 0xc60dc806e801f 0x1a403a81471201 0x56c374883d169e 0x6c0788031038e))) (q (q (w 0x1ddc009813d0cd6 0x3d400281d909f2 0x2c78a800d001e 0x70c3dc8cea8027) (w 0x6a4387846d19de 0xaa407a80130002 0x1f9c3bb87c5001e 0x1409e801109f2)) (q (w 0x3638a800d1e2a 0x5400c800f80ee 0x540374011801a 0x4f4007801105ea) (w 0x1c54005800d000a 0x281c23684c8800b 0x13e43b3802f13fe 0x361c388108017))))) (q (q (q (q (w 0x12007cb611159 0x35fc6cd40059e16 0x21c077808c8023 0x27ac0c080428027) (w 0x9bc13889971b26 0x6a434989f1050e 0x1f0c00086c302ce 0x59c00880050796)) (q (w 0x1f9c4eb80130352 0x622009c21d000a 0x6fa00ac6f700a2 0xaa40be40198026) (w 0x5dc06787348063 0xa1c0b381a90212 0x640d481670022 0x1400987e713ae))) (q (q (w 0x4e07780048023 0x6600a860b1385 0x22dc43f84f90d7e 0x172c0098005125a) (w 0x4141a185428067 0x87c0aa82810576 0x1f0c15980410bfa 0xcc49983cb101a)) (q (w 0x247c45b892d1afe 0x14339801310fe 0x21fc2e580188067 0xa5c08a89328033) (w 0x1a4c35f89f10032 0x24b449d8d7f09f2 0x3bc43f891f116e 0x4432e80050066)))) (q (q (q (w 0xce10e81948033 0x2fac637827710a1 0xca01bc00503de 0xdc179826f0552) (w 0x4240d08193033a 0x1a4c4f881670352 0xabc00287e713ae 0xfe0878ab28067)) (q (w 0x64c0ce80371b35 0x275c0b381a90342 0xcc00c40378fce 0x6630080118022) (w 0x1e6c32385b30cc5 0x1b42e48c6509b6 0x174c2ea814b00a6 0x6242ed82bb01f2))) (q (q (w 0x9ac1338c950dee 0x3bf4495833704fe 0x7b40f38e0f06ce 0x1afc0dd8d9303de) (w 0x1f643e9872909f2 0x1f9c3e286931502 0xae42e24033800a 0x21ec48d8bb305da)) (q (w 0xacc30288668083 0x203427480438afa 0x1bec4cb808f0082 0x275c44c869313e2) (w 0x15f42a140418fce 0xaec082828109d2 0x1afc37b88fb002a 0x275c44c87c509f2)))))) (q (q (q (q (q (w 0x17f2022c1bd0fce 0x104022c04504d2 0x150c2e282748083 0xbc415c8bb3020a) (w 0x363c1768efd040e 0x21dc48b892f1256 0x29c01988990082 0x1a4c4f886730c2e)) (q (w 0xce00287e713ae 0x29242ed82c11929 0x258a020c7d90e52 0x72c31d404d84ce) (w 0x150c00386470e0e 0x1bdc15d8023000f 0x1f143ec872904d2 0x22d4114885f0fce))) (q (q (w 0x1342ca85ad0b32 0x261c131839b115e 0x1044b188b30d26 0xcc45988b9116a) (w 0xc2019c0050736 0x640194031843a 0x10c40640338022 0x1bec04784571d4e)) (q (w 0x261c0f7804503de 0xc2441840418d26 0x363c30288ef0af2 0x10633980a70082) (w 0x7c41f785831771 0x27c413a8a49137a 0xe4409a40438d26 0x10c133880d1c06)))) (q (q (q (w 0x30c024828104fe 0x19d4371808f0bfa 0x1cc13188b50356 0x185c020885f1166) (w 0x1a4c4c3865d0ce6 0x4400280330c02 0x1afc73e80148067 0x5634989f109f2)) (q (w 0x2b8433183b700c5 0x10639487d306ce 0x15240f5857d039d 0x8a411085711d4e) (w 0x1bec00a82bb020a 0x261c4f886f71cfa 0x7bc44c87c50d26 0x1b62022c7e713ae))) (q (q (w 0x292442e824b10ce 0x15c415c81eb0a86 0x1814478812711d6 0x22640228089011e) (w 0x1f144eb8693130e 0x11600281ef0fce 0x83c114854b1a01 0x23ec37d82bb020a)) (q (w 0x16543f387c50dee 0x136349898703de 0x24d4026808f1e3d 0x185c0228883057a) (w 0x16243d04045800a 0x2b8433183b70b66 0x190c3ec87d303ce 0x83c3314051820a))))) (q (q (q (q (w 0x226413982750a86 0x62415d810500a2 0x1f4c27c86bf0dee 0x275c34989f10fb2) (w 0x245c43b87e70f8a 0x10f2028c6431256 0x24c40288063811e 0x185c0028045125e)) (q (w 0x19f41fa8894808b 0x33415182cb0fd6 0x7c4011880c80a3 0x1bdc0c4804900a2) (w 0x18ec3ef84f90d7e 0x261c1e487e70f8a 0x1463ec87d30d26 0x144033c6051a0d))) (q (q (w 0x98c45c8b21116a 0x22bc45982ab1176 0x1f9c3e2804510be 0xcc00880050032) (w 0x542b8804c808b 0x5634989f11cfa 0x20341d8802d05e1 0x23ac43385711d4e)) (q (w 0x23c041860511e2 0x197430b81ef002a 0x1f9c4eb8693130e 0xd140304015800a) (w 0x62408281550bfa 0x1427c86bf0dee 0x54498891710ee 0x64002801500c6)))) (q (q (q (w 0x5600880450066 0xec4107854b0785 0x203427482730046 0x2ecc1a281548033) (w 0x640f8854912c6 0x62415d802d8092 0x217c32e86170dee 0x1afc1cd88bb115e)) (q (w 0x1f1434989f109f2 0x22d413188b30fce 0x11400a860100ce 0x5600880050066) (w 0x6840c9819900f5 0x6a474f81668067 0xcc00287e713ae 0x4611e80150022))) (q (q (w 0x1a4a00ac3b10201 0x190c02040459572 0x136077892c8083 0x1f5414380bd0b6d) (w 0x270c47588671132 0x3fc02681ef0c16 0x19d4335801b0312 0x13e435f8011027a)) (q (w 0x1a4c4f887d90e52 0x1430087e713ae 0x6c07788b68037 0x165200dc0050c02) (w 0x21fc14b8721002a 0x1360f78693130e 0x219c75380151019 0x18143b0401591e2))))))) (q (q (q (q (q (q (w 0x2032031c00511de 0x7bc00a40678566 0x1814688804c802b 0x6240418063002a) (w 0x1ca409e866b0cea 0x1f5c1cd89950fb2 0x6c00880050fce 0x3bc30288b6802b)) (q (w 0x4409e86751152 0x23ca00ac015000a 0x1ca4047860f1a22 0x180c00280150fb2) (w 0x247c5d9401b802a 0x8a42a482871132 0x3fc38c827504e6 0x1bfc73e86f7020a))) (q (q (w 0x349a026c0050736 0x26240ae4063870a 0x12fc2d184c309ee 0x20d42a780631936) (w 0x258c688877d02ae 0x1ca402681e50f16 0x3c427c87550fb2 0xbc307839b01f2)) (q (w 0x13600286f70212 0x1402680ef1265 0x6e00a801b0c06 0x52026c05f097d) (w 0x4c45b405f8c06 0x182400d805f00d3 0x10449c401b802a 0xa1c140810b123e)))) (q (q (q (w 0x1f642fe86ff0ed2 0x182400a40418736 0x20d427b804c80bf 0x3c42fe82871266) (w 0x2d8c017875501f2 0x17c37b84f90d7e 0xbe0028373000a 0x1401780ef1385)) (q (w 0x142c58040805f 0x6e00d8015005e 0x6a017c54304e9 0x5430780150c06) (w 0x5600a860300d2 0x1a6c12b80f11829 0x18200dc4290dc6 0x1da408389391a1a))) (q (q (w 0x17f437182a101de 0xe6c37f810b0e66 0x21c400d88688083 0x17d41f18ab08037) (w 0x6c0928121044e 0x2e441e401b845a 0x8b400d80090272 0x1a1c2ff401b800a)) (q (w 0x1bdc33a80f301ee 0x270c4798911106a 0xc1400d891f10fe 0x6e00280150c12) (w 0x1361758b8303c5 0x1b1427c865b0f12 0x23cc49d8911106a 0x4c48f887f1386))))) (q (q (q (q (w 0x5400283050036 0x152c2ff84dc8037 0x5c02fc0c302a2 0x244437b86750122) (w 0x247c43f89c311e6 0x1400a82e70026 0x6e304801b093e 0x186686831f0619)) (q (w 0x29340c480571901 0xe6c35f80ef1386 0x6e00d800509f2 0x1b140c4805301f9) (w 0x2444481892d1912 0x3bc48f89c311e6 0x1afc3aa86ff0216 0x182400284f90736))) (q (q (w 0x9dc64040538036 0x270c526818900af 0x13e41cd86bf01de 0x24b2029c053000a) (w 0x247c49c890303c2 0x1bfc085837301de 0x1400d80530736 0x1234345401b8c12)) (q (w 0x14e25b8b5119e6 0x82c145859f0981 0x35c2f540698232 0x17ec0b0406580ca) (w 0xe1442a805304da 0x1d5c3bc8d271d42 0x5c2029c93311e6 0x9b409e868d04aa)))) (q (q (q (w 0x39644ca88550312 0x23cc034803b00a6 0xac414a8e951266 0x72400281ff0606) (w 0xec18284ce8077 0x144e1801b002a 0x2b0a01dc0131222 0x1bdc078875500c6)) (q (w 0x240a029c8f309f2 0x21fc48f80530096 0x4f411789391222 0xec00288f30cea) (w 0x1400a80131386 0xc1441a403b8036 0x244448f85f90bce 0x3792025c91102be))) (q (q (w 0x12c5c186b70c96 0x21fc48f878d0fca 0xa0413f89111276 0x8c2c44053800a) (w 0x12c3c18a171a4e 0x6241a28b831766 0x1ccc4ca83670316 0x23cc43f891f00a6)) (q (w 0x1414089111276 0x12c2f686aa80a7 0x1402989630f1a 0x12e49d88f310fe) (w 0x17f4399878900c1 0x12c49c839b09f2 0x270c479893b1222 0xec009891f10fe)))))) (q (q (q (q (q (w 0xee00d8005002a 0x140b180570ce9 0x8146ac404b91e6 0x130c776405380b2) (w 0x10448140578976 0x6bc3dc846300ae 0x24ec6868b5b0e0a 0x1f1407880c300a6)) (q (w 0x17f437b86750e66 0x12c49c839b0fce 0x21fc48f800505ce 0x14440f404191e6) (w 0x270c02081fe8097 0x1400a803b0026 0xee301801b8036 0x20cc020c0f700bd))) (q (q (w 0x20c2028c91b121e 0x62020c90d0082 0x15c4024804304ce 0xe6c37f8e7d0186) (w 0x14c48b804080a7 0xb9c24f830500a2 0x19d4339865d0c2e 0xe6c37f8e7d0dc6)) (q (w 0xaa020c08f0c02 0x1d9c35f890f0d8a 0x20c2015c4f90eee 0x23fc7198051860a) (w 0x19cc32e802b00a6 0x19d427c86bf0dc6 0x23c1cd86ff1cfa 0x245c029891a8057)))) (q (q (q (w 0x19d413f80410056 0x197430b85fd0dc6 0xec04786730c02 0xae00280150036) (w 0xa9411883031ad9 0x23a426187af0a42 0x6c00a802b02f6 0x3c4148820c8057)) (q (w 0x16409280050dc6 0x29ac32080708083 0x13fc09788e7013a 0xac020817b09de) (w 0xec00d80150c02 0x1e240af804c8057 0x2434028804189f2 0x17f414089171262))) (q (q (w 0x23c1cd86ff1cfa 0x243c0208832809b 0x1242d04041926e 0x14c2b883450166) (w 0xa0413f80c30082 0x5541cd86ff1cfa 0x12407b82a28083 0x73448d8247105a)) (q (w 0x30c3f387c50af6 0x1b8c32e82e70082 0x1bfc73e85fd0cea 0x134182808f0736) (w 0xba020c6010c2e 0xa045ad86e703f2 0xec44f18394805f 0x9ac4068d171c06))))) (q (q (q (q (w 0x2f82026c5710112 0x7942d082fb0c96 0x3c406180490032 0xa0402686f70312) (w 0x13e435f857104fe 0x1f143eb839b0dfe 0x17f400f804d8fce 0x219c47488f111ee)) (q (w 0x185c02088ef11d6 0x214200fc6010cba 0x24ac4078277168e 0x1404786011262) (w 0x204413b8a608083 0x2922028c005011e 0x15e13381550cee 0x79417d82a90c76))) (q (q (w 0x15c402980490032 0xa1473e804100a2 0x1f1407880c304fe 0x1b8c33a85fd0dfe) (w 0x23c32e839b0fce 0x6600286170c02 0x17f413b89df0099 0x13e43c58777100a)) (q (w 0x23ac43388f111ee 0xac00f801911de 0x1432e86010076 0x6600d8617002a) (w 0x365c13a85cf0c75 0x1c140118021035e 0x9d200fcb5b005e 0x1d5400f40218336)))) (q (q (q (w 0x39f43f387c509f2 0x7e047839b0dfe 0x6c406580c90f71 0x1f9c3e2866b0dee) (w 0x31406385968057 0x191c322801c805f 0x106300801a803b 0x24bc4b1827f00a5)) (q (w 0x23c33a86e3126a 0x280402f40518736 0xaa41238963003a 0x2c640048017042a) (w 0x1e24173805b0d8a 0x1b8c3f387c509f2 0xe6c37f808f1cfa 0x3aaa004c675027a))) (q (q (w 0x24345218191006a 0xf2c5438009121e 0x260288675027a 0x52440780d910a1) (w 0x26341b340178f16 0x12ec4f38cf3013a 0x207a00ec11d107a 0x24042b8845b0a26)) (q (w 0x140478e7d03c2 0x240201ac39b0dfe 0x1ecc5d081e11826 0xa0401a86470d6e) (w 0xf2c543896304fe 0xe6c37f808f1cfa 0x398436180050cea 0x2422e8017003a))))))))) (q (q (q (q (q (q (w 0x1ccc27c8755045e 0x23c3f387c50736 0x19d409e86e301e2 0x26002861700a2) (w 0x99c4068391000d 0x9fc14080490086 0x249c49b89630ae2 0x30c02880091262)) (q (w 0x23c37186751cfa 0x1bfc399861705ce 0x143f387c50736 0x18ec3238542800f) (w 0x65440682a90046 0xa04021821d04ce 0x4f4061804904fe 0xe6c37b818912c6))) (q (q (w 0x1f9c3e284f90d7e 0x9ac03340098ae2 0x762fe801784d2 0x219c47a88f10012) (w 0x10400388ef11d6 0x1400d8617002a 0x82003c0190076 0x9fc5ad85a10dde)) (q (w 0x54437f8e7d12c6 0x343427c86bf0312 0xac017839b0e66 0x24bc15e802c8043) (w 0x23c73e8923126a 0x19d4061839b0dfe 0x7c4b140238dc6 0x30c1cd89171256)))) (q (q (q (w 0x12a00fc6e30cea 0x1bfc73e80210ae2 0xa8a010c6430736 0x91c68b804903e2) (w 0x842be857b1236 0x8c3218d0d003e 0x1b8c33a8e7d0186 0xe6c37f8733011e)) (q (w 0x7e3f387c50fae 0x84015802f0361 0x23ac43388f51bf2 0x19cc300801f11de) (w 0x1400c803b000e 0x6c30b801505ce 0x1e7402b8e02800f 0x1f5c32e864b0db6))) (q (q (w 0x17f4140827f0fce 0x6e30580068033 0xa1c49680531265 0x1bdc0c4896304fe) (w 0x13e435f839b0cba 0x15fc13c891e803f 0x7449940218afa 0x7c01080ef125a)) (q (w 0x19cc302860f0216 0xe6c37f801b000a 0x7600387d90f6e 0x2f82011c60f000d) (w 0x24b414b820d0032 0x7c07780f11266 0x42c3f387c50dee 0x1edc010839b0dfe))))) (q (q (q (q (w 0x178c567401f8fb2 0x207c4068a490716 0x641358269009a 0x24cc49682970bfa) (w 0x20c044827b0026 0x140858021003e 0x1bfc014865d0812 0x18143ec87b70736)) (q (w 0x54003801d0046 0x34c01340198036 0x7602c80648037 0x6cc03580ad008d) (w 0x5c551401f8892 0xaa44ec8673003a 0x1b5c33580f1041a 0x25400f88551902))) (q (q (w 0x24b449988130eba 0x1e2c0cb86af0026 0x1f643db822d0042 0x1408587e70f8a) (w 0xe6c37f860b0122 0x24e400b8008803f 0x1a846ef892d1266 0x1ccc339801d066e)) (q (w 0x261cd86ff0216 0x240c14b87ab1275 0x65c00480131272 0x1f14048801f0d86) (w 0x8c30580050fce 0x6c00a80070032 0x1c3028015000e 0x260608914800f)))) (q (q (q (w 0x1cd4022813d0061 0x2ab410c8da50a56 0x424339826517ae 0x4e0d484f90d7e) (w 0x121a00ac52f09c9 0xf5c26384e50846 0x694237808f0506 0x24f447b888708da)) (q (w 0x1ddc3b386bf1276 0x91412d401789f2 0x1a7c15681e7008a 0x36940078d9b050e) (w 0x59c33982251222 0x1c6439981930342 0x841cd86ff0216 0x3e0d487d90f6e))) (q (q (w 0x14ac23781510029 0x2ab41578643098e 0x1afc0008dc10016 0x42c27c87770ece) (w 0x3c00b839b0dfe 0x843f38e350986 0x59c08487d90f6e 0x1484517400b8352)) (q (w 0xe3c2708519082a 0x11b42378283075e 0x1d5435f818f011e 0x42c27c87770ece) (w 0x1edc010839b0dfe 0x38d426180050fb2 0x3e0d481090fce 0x214a00ac14510b1)))))) (q (q (q (q (q (w 0x14ac00a8145070e 0x1ddc35f8001169e 0x2ab200ac1a909f2 0x1d3c20f83df070e) (w 0xa1c00980150012 0x4240c782af007e 0x140d487d90f6e 0xbf2009c0070342)) (q (w 0x1df44798ecd0a5e 0x190c6cd81e7001e 0x130c1128093002e 0x840098e350016) (w 0x1bfc38c87b70216 0x18241cd87d90fce 0x6a40b38109000a 0x2e301858b000e))) (q (q (w 0x14b438c808f0539 0x6a40b381090736 0x4409e8005000e 0x1224012400b8016) (w 0x147c4c88a01079e 0x5c40b7813d0552 0x13e43bb86730322 0xe1c12c400f88da)) (q (w 0x370402a800f0072 0xa1c022821d060a 0x2ab439e89111b4a 0x1f9c3e286c317ae) (w 0x64c0d080010352 0x107c1ef8564801f 0x2401f874f070e 0x63c15782650c12)))) (q (q (q (w 0x6840d487d90f6e 0x14003800b001e 0x2b1407286e88013 0x4e003819313d2) (w 0x20ca00ac60900f1 0x3200bc1a9070e 0x360d4801707ca 0x3431783e5102d)) (q (w 0x6640ce81a90c12 0x3c0048013002a 0x36003800b000a 0x345e483e50499) (w 0x1400780090026 0x2630180070016 0x2ab439e81e10221 0x1f9c3e286c3007a))) (q (q (w 0x4a006c0010352 0x3e0038ac5060a 0x20c2009c2770205 0x2bc07d810705be) (w 0x1ddc3b387550f76 0x1f9c3e286c309f2 0x3bea00ac0010352 0xabc1f2869d03c2)) (q (w 0x43f387c50d86 0x1d540078013002a 0x1bfc085800d09f2 0x2400281a90736) (w 0x23d2007c0070016 0x9dc0018df91b3a 0x1594479824d11de 0x42c006800f1792))))) (q (q (q (q (w 0xe6c3ec86ff0fa6 0x240058007031e 0x5d40064003800a 0x95c37f841f1cfa) (w 0x9041c6808f0736 0x2c00480030066 0xe00381a9000a 0x28944f440098c1e)) (q (w 0x2e0c7813b158a 0x11b40a285311321 0x1f40d48cad0dd2 0x2e00380030016) (w 0x154c24283ed0049 0xa0c5108cef075e 0x440848c7b027a 0x13e43bb876702ce))) (q (q (w 0x243f387c50d86 0x1c0d4846d0002 0x1c0048036801b 0x3e003873d060a) (w 0x1ac14481d70455 0x76c0ef8261083e 0x26415a805b04ba 0x63c0028673001a)) (q (w 0x5944d880090006 0x1c0078dc117ae 0x3c6e085a500ba 0x1f643e9803d093a) (w 0x600380090002 0x130c446852117a5 0x1ddc3b3818f0806 0x2c02781a909f2)))) (w 0x181400380030002 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2500257 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3902,(R u1 Z11 1),(R u1 Z11 1)⟩,Z961,(R u98 Z1948 98),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z310,Z4010,Z310,Z310⟩,(R u32 Z1187 32),(R u34 Z2122 34),(R Z3201 u61 61)⟩,⟨⟨(R u15 Z525 15),Z4119,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u92 Z1428 92),Z2267,Z3546⟩,⟨(R u15 Z726 15),(R u98 Z1742 98),(R u34 (R u18 Z2561 18) 34),Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3923,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,Z2013,(R Z2880 u55 55)⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,Z1227,Z2172,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R Z564 u79 79),Z4146,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1473 u31 31) u61 61),Z2329,Z3596⟩,⟨(R u32 (R u15 Z787 15) 32),Z1789,(R Z2644 u123 123),Z3799⟩⟩,⟨⟨⟨Z185,Z3944,Z185,Z185⟩,Z1076,Z2041,Z2965⟩,⟨⟨(R u1 Z411 1),Z4054,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1267,(R (R Z2222 u111 111) u123 123),Z3339⟩,⟨(R u15 Z620 15),Z1510,Z2368,Z3641⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z2691,Z3833⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3984,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),Z2063,(R Z3092 u59 59)⟩,⟨⟨Z469,Z4095,Z469,Z469⟩,(R u92 (R u82 Z1329 82) 92),Z2243,Z3493⟩,⟨(R (R Z668 u79 79) u109 109),(R u32 Z1622 32),Z2472,Z3718⟩,⟨(R u82 Z914 82),Z1888,Z2757,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3909,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),Z1958,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R u15 Z317 15),Z4016,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1192,(R u34 Z2134 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u15 Z531 15),Z4133,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u92 Z1440 92),Z2272,Z3560⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1752,(R u98 (R u82 Z2587 82) 98),Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,Z2019,(R u119 Z2888 119)⟩,⟨⟨Z383,Z4038,Z383,Z383⟩,Z1235,(R (R Z2191 u47 47) u59 59),Z3317⟩,⟨⟨(R Z590 u28 28),Z4152,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1490,(R u45 Z2333 45),Z3614⟩,⟨(R u32 Z793 32),(R Z1796 u97 97),Z2654,Z3808⟩⟩,⟨⟨⟨Z194,Z3950,Z194,Z194⟩,(R u18 Z1087 18),Z2046,(R u57 Z2971 57)⟩,⟨⟨(R u1 Z423 1),Z4059,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,Z2227,Z3422⟩,⟨(R u45 Z628 45),(R u32 Z1516 32),Z2374,Z3661⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),Z2697,Z3840⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3994,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1132,(R u57 (R u45 Z2070 45) 57),Z3111⟩,⟨⟨Z497,Z4105,Z497,Z497⟩,Z1355,Z2252,Z3500⟩,⟨Z703,(R u32 (R Z1630 u31 31) 32),(R (R Z2484 u111 111) u128 128),Z3724⟩,⟨Z924,Z1905,Z2768,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3913,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u92 (R u82 Z998 82) 92),Z1971,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z323,Z4022,Z323,Z323⟩,(R u32 Z1200 32),(R u98 Z2152 98),(R Z3229 u128 128)⟩,⟨⟨Z542,Z4137,Z542,Z542⟩,Z1447,(R u45 Z2281 45),Z3574⟩,⟨(R u15 Z778 15),Z1765,Z2610,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3934,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1048,Z2026,(R Z2911 u128 128)⟩,⟨⟨Z399,Z4043,Z399,Z399⟩,(R u57 Z1242 57),Z2200,Z3323⟩,⟨⟨(R u92 Z599 92),Z4157,(R u92 Z599 92),(R u92 Z599 92)⟩,(R (R Z1497 u95 95) u125 125),(R u45 Z2339 45),Z3618⟩,⟨Z816,(R u34 Z1802 34),Z2665,Z3816⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3955,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1107 82),Z2053,Z2991⟩,⟨⟨(R u65 Z441 65),Z4064,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1306 18),Z2231,Z3462⟩,⟨(R u45 (R u15 Z633 15) 45),Z1534,Z2446,Z3683⟩,⟨(R u82 Z901 82),Z1855,(R (R Z2721 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4000,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R u57 Z2080 57),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2256,Z3521⟩,⟨Z717,(R u34 (R u1 Z1668 1) 34),(R u57 Z2499 57),Z3735⟩,⟨Z936,(R u34 Z1916 34),Z2781,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3918,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u92 (R u82 Z1011 82) 92),(R (R Z1984 u47 47) u55 55),Z2871⟩,⟨⟨Z333,Z4027,Z333,Z333⟩,Z1212,(R u98 Z2160 98),(R u63 Z3267 63)⟩,⟨⟨Z554,Z4142,Z554,Z554⟩,Z1464,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3579⟩,⟨(R u32 (R u15 Z783 15) 32),Z1770,(R (R Z2620 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨Z172,Z3939,Z172,Z172⟩,Z1063,Z2033,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z403,Z4048,Z403,Z403⟩,(R u57 Z1251 57),(R Z2218 u111 111),Z3331⟩,⟨⟨(R u92 Z611 92),Z4163,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u32 Z1501 32),Z2344,Z3633⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1826 98),Z2678,Z3827⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3960,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1114 82),Z2057,(R Z3015 u121 121)⟩,⟨⟨(R u65 Z449 65),Z4087,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1322 82),Z2239,Z3467⟩,⟨Z650,Z1546,(R Z2456 u47 47),Z3690⟩,⟨(R u82 Z907 82),Z1868,(R Z2751 u125 125),Z3864⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4006,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u119 Z1171 119),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3196⟩,⟨⟨(R u15 Z518 15),Z4115,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u92 Z1375 92),Z2261,Z3539⟩,⟨Z721,(R u98 Z1736 98),Z2541,Z3741⟩,⟨Z941,(R u98 Z1937 98),Z2794,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3904,(R u1 Z14 1),(R u1 Z14 1)⟩,Z964,(R u98 Z1949 98),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R u15 Z314 15),Z4013,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1189,(R u34 Z2125 34),Z3220⟩,⟨⟨Z528,Z4120,Z528,Z528⟩,(R u92 Z1429 92),Z2268,Z3547⟩,⟨(R u15 Z729 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2577 82) 98),Z3758⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3924,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,Z2014,(R Z2881 u55 55)⟩,⟨⟨Z363,Z4033,Z363,Z363⟩,(R Z1230 u96 96),Z2174,(R u63 Z3272 63)⟩,⟨⟨Z565,Z4149,Z565,Z565⟩,Z1478,(R u45 Z2330 45),Z3602⟩,⟨(R u32 Z789 32),Z1790,Z2647,Z3800⟩⟩,⟨⟨⟨Z186,Z3945,Z186,Z186⟩,(R u18 Z1077 18),Z2042,(R u57 Z2966 57)⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1273,Z2223,Z3341⟩,⟨(R u15 Z621 15),(R u32 Z1512 32),Z2369,Z3642⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),Z2692,Z3835⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3985,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1126,Z2064,(R (R Z3093 u28 28) u59 59)⟩,⟨⟨Z486,Z4099,Z486,Z486⟩,(R u82 Z1332 82),Z2245,Z3495⟩,⟨(R (R Z670 u79 79) u109 109),(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2474,Z3719⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1900 u97 97) u109 109),Z2761,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),Z1959,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R u15 Z318 15),Z4017,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u32 Z1196 32),(R u98 Z2145 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z532,Z4134,Z532,Z532⟩,(R (R u92 Z1441 92) u96 96),Z2273,Z3561⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1754,Z2594,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3931,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,Z2020,(R u119 Z2889 119)⟩,⟨⟨Z389,Z4039,Z389,Z389⟩,Z1236,(R (R Z2193 u47 47) u59 59),Z3318⟩,⟨⟨(R u92 Z594 92),Z4153,(R u92 Z594 92),(R u92 Z594 92)⟩,(R Z1494 u95 95),(R u45 Z2335 45),Z3615⟩,⟨(R u32 Z794 32),Z1799,Z2655,Z3809⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3952,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),Z2047,(R u57 Z2972 57)⟩,⟨⟨(R u1 Z424 1),Z4060,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1293 18),Z2228,Z3424⟩,⟨(R u15 Z630 15),Z1525,Z2375,Z3670⟩,⟨(R u18 Z887 18),Z1850,Z2700,Z3841⟩⟩,⟨⟨⟨Z275,Z3995,Z275,Z275⟩,Z1135,(R u57 Z2074 57),(R u92 Z3112 92)⟩,⟨⟨Z498,Z4106,Z498,Z498⟩,(R (R Z1362 u28 28) u31 31),Z2253,Z3503⟩,⟨Z704,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R (R Z2485 u111 111) u128 128),Z3726⟩,⟨Z926,(R u34 Z1906 34),Z2776,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u82 Z1007 82) 92),(R (R Z1979 u47 47) u55 55),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z329,Z4023,Z329,Z329⟩,(R u32 Z1202 32),(R u98 Z2154 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z546,Z4139,Z546,Z546⟩,Z1452,(R u45 Z2283 45),Z3575⟩,⟨(R u32 (R u15 Z780 15) 32),Z1766,(R (R Z2615 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3935,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1051,Z2028,(R u57 Z2920 57)⟩,⟨⟨Z400,Z4044,Z400,Z400⟩,(R u57 Z1245 57),Z2205,Z3325⟩,⟨⟨Z600,Z4158,Z600,Z600⟩,(R Z1498 u125 125),Z2341,Z3619⟩,⟨Z818,(R u34 Z1810 34),Z2670,Z3817⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3956,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1108 82),Z2054,Z3003⟩,⟨⟨(R u65 Z443 65),Z4079,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1311 u28 28),Z2233,Z3463⟩,⟨(R u45 (R u15 Z634 15) 45),Z1535,Z2448,Z3684⟩,⟨(R u82 Z902 82),(R u45 Z1860 45),(R (R Z2722 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4002,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1154 u31 31) u55 55),(R u57 (R u45 Z2083 45) 57),Z3177⟩,⟨⟨(R u15 Z513 15),Z4110,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1367 u31 31) u59 59),Z2257,Z3524⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),Z2511,Z3737⟩,⟨Z937,(R u34 Z1917 34),Z2787,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3920,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),(R u119 Z1987 119),Z2872⟩,⟨⟨Z336,Z4028,Z336,Z336⟩,Z1214,(R u98 Z2161 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z558,Z4143,Z558,Z558⟩,(R (R Z1469 u31 31) u61 61),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3589⟩,⟨(R u15 Z784 15),Z1777,Z2623,Z3793⟩⟩,⟨⟨⟨Z175,Z3941,Z175,Z175⟩,Z1064,Z2034,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z404,Z4049,Z404,Z404⟩,(R u57 Z1254 57),(R (R Z2219 u111 111) u123 123),Z3333⟩,⟨⟨Z613,Z4164,Z613,Z613⟩,(R u32 Z1502 32),Z2345,Z3635⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2681,Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3981,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),Z2058,(R Z3016 u121 121)⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1323 82),Z2240,Z3488⟩,⟨Z652,(R Z1547 u96 96),(R Z2458 u47 47),Z3691⟩,⟨(R u82 Z909 82),(R u45 Z1872 45),Z2753,Z3866⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4007,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1176 u95 95),(R (R (R Z2116 u97 97) u109 109) u121 121),(R Z3198 u61 61)⟩,⟨⟨(R u15 Z519 15),Z4116,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1393 u95 95) u123 123),Z2262,Z3540⟩,⟨Z722,(R u98 Z1737 98),(R u34 (R u18 Z2551 18) 34),Z3742⟩,⟨Z948,(R u98 Z1942 98),Z2799,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3906,(R u1 Z16 1),(R u1 Z16 1)⟩,Z966,(R u98 Z1950 98),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R u15 Z315 15),Z4014,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u32 Z1190 32),(R u34 Z2128 34),Z3222⟩,⟨⟨(R u15 Z529 15),Z4122,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u92 Z1430 92),Z2269,Z3553⟩,⟨(R u15 Z735 15),Z1746,(R u98 (R u82 Z2583 82) 98),Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3926,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,Z2016,(R Z2883 u55 55)⟩,⟨⟨Z380,Z4034,Z380,Z380⟩,(R Z1232 u96 96),Z2179,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z572,Z4150,Z572,Z572⟩,Z1479,(R u45 Z2331 45),Z3604⟩,⟨Z790,Z1792,Z2652,Z3803⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3947,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),Z2044,(R u57 Z2968 57)⟩,⟨⟨(R u1 Z420 1),Z4057,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1285 u121 121),Z2224,Z3382⟩,⟨(R u45 (R u15 Z622 15) 45),(R u32 Z1513 32),Z2370,Z3644⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1838 98),Z2693,Z3837⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3986,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1129,(R u45 Z2065 45),(R (R Z3094 u28 28) u59 59)⟩,⟨⟨Z489,Z4101,Z489,Z489⟩,(R u82 Z1334 82),Z2247,Z3496⟩,⟨Z671,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2476,Z3721⟩,⟨Z917,(R (R Z1903 u97 97) u109 109),Z2762,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3911,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z982 18),Z1962,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z319,Z4018,Z319,Z319⟩,(R u32 Z1197 32),(R u98 Z2148 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z536,Z4135,Z536,Z536⟩,(R (R u92 Z1442 92) u96 96),Z2274,Z3564⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1763,Z2597,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3932,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1044,Z2021,(R u119 Z2891 119)⟩,⟨⟨Z392,Z4041,Z392,Z392⟩,(R u57 Z1239 57),(R (R Z2195 u47 47) u59 59),Z3319⟩,⟨⟨Z595,Z4154,Z595,Z595⟩,(R (R Z1495 u95 95) u125 125),(R u45 Z2336 45),Z3616⟩,⟨(R u32 Z796 32),(R u34 Z1800 34),Z2656,Z3810⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3953,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),Z2051,Z2977⟩,⟨⟨(R u1 Z426 1),Z4061,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),Z2229,Z3437⟩,⟨(R u45 (R u15 Z631 15) 45),Z1532,(R Z2380 u109 109),Z3680⟩,⟨(R u18 Z898 18),Z1852,Z2706,Z3848⟩⟩,⟨⟨⟨Z287,Z3996,Z287,Z287⟩,Z1141,(R u57 (R u45 Z2076 45) 57),(R u92 Z3113 92)⟩,⟨⟨(R Z509 u66 66),Z4107,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2254,Z3505⟩,⟨Z706,(R u34 (R u1 Z1663 1) 34),(R (R Z2486 u111 111) u128 128),Z3732⟩,⟨Z934,(R u34 Z1910 34),Z2778,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3916,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1008 82),(R (R Z1982 u47 47) u55 55),(R u119 Z2855 119)⟩,⟨⟨Z330,Z4025,Z330,Z330⟩,Z1205,(R u98 Z2157 98),(R u63 Z3265 63)⟩,⟨⟨Z547,Z4140,Z547,Z547⟩,Z1453,(R u45 Z2285 45),Z3577⟩,⟨(R u15 Z781 15),Z1768,(R (R Z2616 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3936,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,Z2029,(R u57 Z2922 57)⟩,⟨⟨Z401,Z4045,Z401,Z401⟩,Z1247,Z2211,Z3327⟩,⟨⟨Z606,Z4160,Z606,Z606⟩,(R (R Z1499 u95 95) u125 125),Z2342,Z3620⟩,⟨Z821,(R u34 Z1811 34),Z2671,Z3823⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3957,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),Z2055,Z3004⟩,⟨⟨(R u65 Z446 65),Z4081,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 (R u82 Z1316 82) 92),Z2235,Z3464⟩,⟨(R u45 Z637 45),Z1536,Z2450,Z3686⟩,⟨(R u82 Z903 82),(R u45 Z1866 45),(R (R Z2724 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4004,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2094,Z3194⟩,⟨⟨Z516,Z4112,Z516,Z516⟩,(R u92 Z1369 92),Z2258,Z3525⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R (R Z2538 u97 97) u121 121),Z3738⟩,⟨Z938,(R u34 Z1922 34),Z2788,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3921,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R Z2006 u111 111),Z2875⟩,⟨⟨(R Z347 u79 79),Z4029,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1218,(R u98 Z2163 98),(R u63 Z3269 63)⟩,⟨⟨(R Z559 u79 79),Z4144,(R Z559 u79 79),(R Z559 u79 79)⟩,(R (R Z1470 u31 31) u61 61),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3591⟩,⟨(R u32 (R u15 Z785 15) 32),Z1780,(R u119 Z2626 119),Z3794⟩⟩,⟨⟨⟨Z176,Z3942,Z176,Z176⟩,Z1069,Z2037,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z405,Z4051,Z405,Z405⟩,Z1256,(R Z2220 u123 123),Z3335⟩,⟨⟨Z618,Z4167,Z618,Z618⟩,(R u32 Z1503 32),Z2355,Z3637⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2682,Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3982,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),Z2059,Z3071⟩,⟨⟨(R u65 Z452 65),Z4091,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u92 (R u82 Z1325 82) 92),Z2241,Z3489⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1548 u96 96),(R Z2459 u47 47),Z3692⟩,⟨(R u82 Z910 82),Z1875,Z2755,Z3868⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4008,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1182,Z2117,(R Z3199 u61 61)⟩,⟨⟨Z522,Z4117,Z522,Z522⟩,(R u92 Z1423 92),Z2265,Z3542⟩,⟨Z723,(R u98 Z1739 98),(R u34 (R u18 Z2557 18) 34),Z3745⟩,⟨Z949,(R u98 Z1943 98),Z2802,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3907,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,Z1955,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z316,Z4015,Z316,Z316⟩,(R u32 Z1191 32),(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z530 15),Z4123,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u92 Z1436 92),Z2270,Z3559⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1751,(R u98 (R u82 Z2586 82) 98),Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3928,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,Z2017,(R Z2884 u55 55)⟩,⟨⟨Z382,Z4036,Z382,Z382⟩,(R Z1233 u96 96),Z2185,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R Z588 u28 28),Z4151,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1481,(R u45 Z2332 45),Z3613⟩,⟨(R u32 Z791 32),(R Z1795 u97 97),Z2653,Z3806⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3949,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),Z2045,(R u57 Z2969 57)⟩,⟨⟨(R u1 Z421 1),Z4058,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1286 u121 121),Z2226,Z3385⟩,⟨(R u45 Z625 45),(R u32 Z1515 32),Z2371,Z3651⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z2696,Z3839⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3993,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1130,(R u57 Z2067 57),(R (R Z3096 u28 28) u59 59)⟩,⟨⟨Z491,Z4103,Z491,Z491⟩,Z1341,Z2250,Z3498⟩,⟨Z702,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R (R Z2482 u111 111) u128 128),Z3722⟩,⟨Z922,(R (R Z1904 u97 97) u109 109),Z2767,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3912,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),Z1965,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R u15 Z320 15),Z4020,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u32 Z1199 32),(R u98 Z2151 98),(R Z3228 u125 125)⟩,⟨⟨Z541,Z4136,Z541,Z541⟩,(R (R u92 Z1446 92) u96 96),Z2275,Z3572⟩,⟨Z777,Z1764,Z2598,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3933,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1046,Z2025,Z2897⟩,⟨⟨Z395,Z4042,Z395,Z395⟩,Z1241,(R (R Z2196 u47 47) u59 59),Z3321⟩,⟨⟨(R u92 Z597 92),Z4156,(R u92 Z597 92),(R u92 Z597 92)⟩,(R (R Z1496 u95 95) u125 125),(R u45 Z2337 45),Z3617⟩,⟨Z814,(R u34 Z1801 34),Z2664,Z3813⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3954,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1103 82),Z2052,Z2981⟩,⟨⟨(R u65 Z437 65),Z4063,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1305 18),Z2230,Z3460⟩,⟨(R u15 Z632 15),Z1533,Z2435,Z3682⟩,⟨(R u18 (R Z900 u2 2) 18),(R u45 Z1854 45),Z2719,Z3849⟩⟩,⟨⟨⟨Z288,Z3999,Z288,Z288⟩,(R (R Z1151 u31 31) u55 55),(R u45 Z2077 45),(R u92 Z3117 92)⟩,⟨⟨(R Z510 u66 66),Z4108,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2255,Z3517⟩,⟨Z715,(R u34 (R u1 Z1666 1) 34),(R Z2487 u128 128),Z3733⟩,⟨Z935,(R u34 Z1911 34),Z2779,Z3884⟩⟩⟩,⟨⟨⟨⟨Z88,Z3917,Z88,Z88⟩,(R u92 (R u82 Z1010 82) 92),(R (R Z1983 u47 47) u55 55),Z2859⟩,⟨⟨Z332,Z4026,Z332,Z332⟩,Z1211,(R u98 Z2158 98),(R u63 Z3266 63)⟩,⟨⟨Z548,Z4141,Z548,Z548⟩,Z1455,(R u45 Z2294 45),Z3578⟩,⟨(R u15 Z782 15),Z1769,(R (R Z2619 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨Z139,Z3938,Z139,Z139⟩,Z1058,Z2031,(R u57 Z2932 57)⟩,⟨⟨Z402,Z4046,Z402,Z402⟩,(R u57 Z1248 57),(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨⟨(R u92 Z607 92),Z4161,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1500,Z2343,Z3632⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1813 34),Z2673,Z3826⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3959,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1113 82),Z2056,(R Z3013 u121 121)⟩,⟨⟨(R u65 Z447 65),Z4085,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1319 82),Z2236,Z3465⟩,⟨(R u45 Z638 45),Z1545,Z2453,Z3688⟩,⟨(R u82 Z906 82),(R u45 Z1867 45),(R (R Z2726 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨Z300,Z4005,Z300,Z300⟩,(R u119 Z1159 119),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3195⟩,⟨⟨(R u15 Z517 15),Z4113,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u92 Z1370 92),Z2259,Z3536⟩,⟨Z720,(R u98 Z1735 98),(R (R Z2539 u97 97) u121 121),Z3739⟩,⟨Z940,(R u98 Z1936 98),Z2793,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3922,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,Z2011,Z2878⟩,⟨⟨(R Z352 u79 79),Z4030,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1224,Z2170,(R u63 Z3270 63)⟩,⟨⟨(R Z560 u79 79),Z4145,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1471 u31 31) u61 61),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3595⟩,⟨(R u15 Z786 15),Z1781,(R u119 Z2639 119),Z3795⟩⟩,⟨⟨⟨Z184,Z3943,Z184,Z184⟩,Z1072,Z2039,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z406,Z4053,Z406,Z406⟩,Z1262,(R (R Z2221 u111 111) u123 123),Z3337⟩,⟨(R u15 Z619 15),(R u32 Z1504 32),Z2367,Z3639⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2690,Z3832⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3983,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),Z2060,Z3085⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,(R u92 (R u82 Z1328 82) 92),Z2242,Z3491⟩,⟨(R (R Z667 u79 79) u109 109),(R u32 Z1620 32),(R Z2460 u47 47),Z3716⟩,⟨(R u82 Z912 82),Z1881,Z2756,Z3873⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4009,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 Z1184 32),(R u34 Z2119 34),(R Z3200 u61 61)⟩,⟨⟨(R u15 Z524 15),Z4118,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u92 Z1424 92),Z2266,Z3543⟩,⟨(R u15 Z725 15),(R u98 Z1740 98),(R u34 (R u18 Z2560 18) 34),Z3746⟩,⟨Z960,(R u98 Z1944 98),Z2804,Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
