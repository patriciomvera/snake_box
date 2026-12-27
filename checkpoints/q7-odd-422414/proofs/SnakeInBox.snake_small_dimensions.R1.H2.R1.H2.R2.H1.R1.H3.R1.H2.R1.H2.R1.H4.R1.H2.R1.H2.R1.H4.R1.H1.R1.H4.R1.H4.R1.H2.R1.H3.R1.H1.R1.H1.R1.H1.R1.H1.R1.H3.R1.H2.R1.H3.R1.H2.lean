import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2576101 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133053121708086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 12470404363979179180050) (lf 3547567)) (node (node (lf 43432789811215) (lf 16643981413) (lf 43432789811215) (lf 43432789811215)) (lf 26941189333009) (lf 68725987057741) (lf 3342667)) (node (lf 30238650327047) (lf 12416639145) (lf 15638257891) (lf 3408255)) (node (lf 8043618171440365453450) (lf 1646665) (lf 134706483716307) (lf 100066161770526))) (node (node (node (lf 4764917767) (lf 1597518) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 14832804051) (lf 3522845)) (node (lf 711647915559436422) (lf 102816619602099) (lf 139103322218701) (lf 3408225)) (node (lf 12282159239) (lf 12550824107) (lf 1049465172316979368) (lf 119856431841296)) (node (lf 10551960966121102950414) (lf 99740291233316286277107722) (lf 68727597867061) (lf 12215148598))) (node (node (node (lf 110512261177481) (lf 16912449603) (lf 110512261177481) (lf 110512261177481)) (lf 102816082649227) (lf 2040009) (lf 3309867)) (node (lf 936845489248239752) (lf 11363716797751741530132) (lf 6375989279) (lf 3391851)) (node (lf 32437539397651) (lf 1135009372759752860) (lf 7315742765) (lf 10201096216)) (node (lf 53328528777233) (lf 15906513101) (lf 16712114409) (lf 15704342563))) (node (node (node (lf 13624369291) (lf 133055537627226) (lf 13624369291) (lf 13624369291)) (lf 1433647) (lf 121510733439131) (lf 3359035)) (node (lf 14161436819) (lf 100617327796375) (lf 8634112179769926238370) (lf 3252619)) (node (lf 120407194837147) (lf 1679561) (lf 7315726385) (lf 100066027552796)) (node (lf 1482921) (lf 53331750412361) (lf 8658067553) (lf 15369355310)))) (node (node (node (node (lf 1597575) (lf 13087752250) (lf 1597575) (lf 1597575)) (lf 127005875298439) (lf 133605361361107) (lf 3244303)) (node (node (lf 43433863536651) (lf 128658296356966) (lf 43433863536651) (lf 43433863536651)) (lf 11879702701) (lf 68725718491165) (lf 3457359)) (node (lf 87421443301511) (lf 12416622745) (lf 15504007335) (lf 3539327)) (node (lf 10478164982626875817996) (lf 15638012103) (lf 134156727894226) (lf 10603839518))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 1745045) (lf 3473695)) (node (lf 783713206178758790) (lf 102816619585683) (lf 139103053652125) (lf 3514795)) (node (lf 31337759301641) (lf 102816283967642) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 10671571094) (lf 1053954476615417994) (lf 136905641320629) (lf 1597603))) (node (node (node (lf 2885787659) (lf 827470) (lf 2885787659) (lf 2885787659)) (lf 8633859947400709554314) (lf 15101239449) (lf 3457327)) (node (lf 3422740499) (lf 1515701) (lf 12986944728738600452128) (lf 3244397)) (node (lf 50031738724379) (lf 581699) (lf 139104127639757) (lf 123155503644696)) (node (lf 352291) (lf 8707854109071898132620) (lf 2072701) (lf 16643981347))) (node (node (node (lf 9887797121270329483274) (lf 15369764960) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1360113478899417102) (lf 120960977551514) (lf 3506491)) (node (lf 46731190542357) (lf 100617260679318) (lf 860261) (lf 3449251)) (node (lf 120409073885339) (lf 1876173) (lf 8657903665) (lf 10469621788)) (node (lf 1876149) (lf 5436465169) (lf 3162371) (lf 136351119769646)))) (node (node (node (node (lf 1335443) (lf 12483076154) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 133605361344659) (lf 3522833)) (node (node (lf 43433863667727) (lf 133056611369066) (lf 43433863667727) (lf 43433863667727)) (lf 11879686289) (lf 123709890977949) (lf 3342675)) (node (lf 10268893319) (lf 16711622809) (lf 1908841) (lf 9663963152)) (node (lf 10537312397) (lf 1908937) (lf 1099011914909499570) (lf 126454441230366))) (node (node (node (lf 11208417415) (lf 15435874371) (lf 11208417415) (lf 11208417415)) (lf 58827831877675) (lf 1630359) (lf 3227941)) (node (lf 114908697059469) (lf 6863008549520194945170) (lf 9298167940976811278492) (lf 3342691)) (node (lf 10268893321) (lf 2072763) (lf 15906726115) (lf 138548129792016)) (node (lf 18144022470681) (lf 7315529805) (lf 9298262528114529304756) (lf 14631067738))) (node (node (node (lf 2885902347) (lf 16241279054) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 16711753881) (lf 3309875)) (node (lf 10134659219) (lf 1499191) (lf 15101305041) (lf 3457393)) (node (lf 50029859659787) (lf 1630403) (lf 1135037413930598572) (lf 128653061865496)) (node (lf 1400995) (lf 43435743043599) (lf 1711438235534458972) (lf 100067235512366))) (node (node (node (lf 95118293082253) (lf 136354475212896) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 53332555817037) (lf 3178821)) (node (lf 954862087519248530) (lf 31339772715033) (lf 1908965) (lf 3187075)) (node (lf 120407194820747) (lf 56630151028807) (lf 1657395038864932912) (lf 15369207836)) (node (lf 30239724199943) (lf 6510223377) (lf 3285391) (lf 13087719478)))) (node (node (node (node (lf 1006706695) (lf 133053390143546) (lf 1006706695) (lf 1006706695)) (lf 11879653543) (lf 7852433491) (lf 3490073)) (node (node (lf 96216999387271) (lf 138554706460786) (lf 96216999387271) (lf 96216999387271)) (lf 32439284441139) (lf 121510733389981) (lf 3490139)) (node (lf 12282159251) (lf 172627285393450) (lf 8121032777) (lf 102264245534736)) (node (lf 18144022454295) (lf 58829979639883) (lf 66528306159701) (lf 138549069316126))) (node (node (node (lf 84122371432583) (lf 16241279043) (lf 84122371432583) (lf 84122371432583)) (lf 90067113590792198824411146) (lf 1745049) (lf 3162407)) (node (lf 936828446616682632) (lf 1482805) (lf 6510338127) (lf 3457383)) (node (lf 17044376608787) (lf 2072757) (lf 15772246187) (lf 10939990040)) (node (lf 53328528793625) (lf 14832738507) (lf 1693423836756607080) (lf 1335397))) (node (node (node (lf 10403045515) (lf 14630559834) (lf 10403045515) (lf 10403045515)) (lf 1450157) (lf 12765570287955625001034) (lf 3424567)) (node (lf 12013723795) (lf 1396146674501730326) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 85232590957988797898440714) (lf 11953940565911115726914) (lf 1925295) (lf 86871887822876)) (node (lf 1384611) (lf 12322848423038629232654) (lf 1056863) (lf 11677581358))) (node (node (node (lf 17043571204103) (lf 15704342629) (lf 17043571204103) (lf 17043571204103)) (lf 792729753094504590) (lf 68725718605901) (lf 3211591)) (node (lf 17044108140551) (lf 66524279021593) (lf 1612345848116297798) (lf 3416479)) (node (lf 6862900449933387776138) (lf 15503794375) (lf 1666395641519816786) (lf 136349911810076)) (node (lf 88859811084653856798556166) (lf 114912656949392) (lf 3416479) (lf 12214640694))))) (node (node (node (node (node (lf 1138823) (lf 136351656640566) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 12470512450370236071954) (lf 3383707)) (node (node (lf 43433863553039) (lf 16644874360) (lf 43433863553039) (lf 43433863553039)) (lf 3288719401) (lf 53332555702301) (lf 3359055)) (node (lf 87421443301523) (lf 12416639129) (lf 15638257831) (lf 3441023)) (node (lf 1286173) (lf 7047028807) (lf 134706483716275) (lf 102265185058846))) (node (node (node (lf 4765048839) (lf 14630469699) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 16443416787) (lf 3359007)) (node (lf 783705509597364358) (lf 133602945179827) (lf 123709890863261) (lf 3440993)) (node (lf 6715326495144419672198) (lf 12550824091) (lf 1117020815994978472) (lf 123154966773776)) (node (lf 10551960965571011592206) (lf 129207314784459) (lf 112434676543674628493180980) (lf 12482723875))) (node (node (node (lf 900812294115631238) (lf 16913031292) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167055019) (lf 1646745) (lf 3359023)) (node (lf 1204243) (lf 12416622771) (lf 1843297) (lf 3457387)) (node (lf 50029725442067) (lf 1515697) (lf 8389501005) (lf 13087473688)) (node (lf 53328528744465) (lf 14027432077) (lf 16712114361) (lf 15704809578))) (node (node (node (lf 13624500363) (lf 136354072559706) (lf 13624500363) (lf 13624500363)) (lf 26941189349391) (lf 120960977617098) (lf 3391803)) (node (lf 1220629) (lf 101167352135846) (lf 8929260084949279064226) (lf 3375481)) (node (lf 120407060603027) (lf 1745097) (lf 8657936465) (lf 102265050841116)) (node (lf 1876137) (lf 5436465225) (lf 1056889) (lf 126455514972206)))) (node (node (node (node (lf 1204363) (lf 12482887738) (lf 1204363) (lf 1204363)) (lf 6715398561535624495238) (lf 16309248211) (lf 3375377)) (node (node (lf 25840603750407) (lf 133056342933606) (lf 25840603750407) (lf 25840603750407)) (lf 11879702697) (lf 123709890978005) (lf 3490127)) (node (lf 100615985504407) (lf 16711622837) (lf 127008828350631) (lf 83572547584016)) (node (lf 10537361557) (lf 13490512009) (lf 134156727894194) (lf 119857371365406))) (node (node (node (lf 10134610055) (lf 1876035) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 16443482325) (lf 3490079)) (node (lf 1187857) (lf 133603213631667) (lf 9298167940976811344076) (lf 3539297)) (node (lf 10330428900450345598996) (lf 1532085) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 10671571086) (lf 1679437) (lf 139104664576213) (lf 639011))) (node (node (node (lf 1812062219) (lf 1876046) (lf 1812062219) (lf 1812062219)) (lf 8633913990596238000266) (lf 16711950537) (lf 3506479)) (node (lf 5570224147) (lf 16443187381) (lf 12987084341976450695200) (lf 3375473)) (node (lf 32437673615379) (lf 614467) (lf 139104127639725) (lf 10201374744)) (node (lf 417827) (lf 44535523139655) (lf 14020102025498824900700) (lf 16644333688))) (node (node (node (lf 86321394720907) (lf 126458870415456) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899384334) (lf 120410617757850) (lf 3522875)) (node (lf 86321931657363) (lf 1515577) (lf 893029) (lf 3473785)) (node (lf 102815008776339) (lf 1876181) (lf 7047094321) (lf 119857237147676)) (node (lf 1026919682631073954) (lf 6510223437) (lf 3187075) (lf 138550143057966)))) (node (node (node (node (lf 1597587) (lf 15369453626) (lf 1597587) (lf 1597587)) (lf 3825541159) (lf 8929206032956583854226) (lf 3375385)) (node (node (lf 81605370723237347941498886) (lf 136355146301546) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11879653521) (lf 139103053766869) (lf 3359067)) (node (lf 12282175639) (lf 9150418326558640242840) (lf 8121032807) (lf 10939924496)) (node (lf 14832345229) (lf 1646729) (lf 133605831098546) (lf 128653464518686))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 32438747488267) (lf 14094483606) (lf 3260709)) (node (lf 97316511015049) (lf 8929061901273753084066) (lf 9298154428528259072156) (lf 3359079)) (node (lf 12416393353) (lf 16980074669) (lf 130307900137643) (lf 85772107743256)) (node (lf 18144022470673) (lf 7315628109) (lf 9298276040562678857908) (lf 15033172003))) (node (node (node (lf 5033385995) (lf 16643981390) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 1117015867118911640) (lf 3424565)) (node (lf 10403094675) (lf 30239992635415) (lf 15101296848) (lf 3482023)) (node (lf 50031738740763) (lf 1663171) (lf 1067481769849749676) (lf 133051108442136)) (node (lf 1466531) (lf 12322848423588720623686) (lf 16980549853) (lf 102266258800686))) (node (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 11879702671) (lf 68725987057755) (lf 3195205)) (node (lf 1237015) (lf 66524279136297) (lf 1941733) (lf 3219847)) (node (lf 120409073901723) (lf 56630151012359) (lf 1657395038596497456) (lf 126454307012636)) (node (lf 56628540203047) (lf 123709085556881) (lf 3293443) (lf 12214452278)))) (node (node (node (node (lf 1543626759) (lf 136351925076026) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 7852499029) (lf 3522841)) (node (node (lf 96217938927759) (lf 138555109113976) (lf 96217938927759) (lf 96217938927759)) (lf 32439284424723) (lf 139103053766813) (lf 3539291)) (node (lf 100615985488007) (lf 172627285393434) (lf 8121032745) (lf 9664225296)) (node (lf 17044242358287) (lf 58829174300683) (lf 66528306159669) (lf 11677319203))) (node (node (node (lf 92918464454791) (lf 16241942642) (lf 92918464454791) (lf 92918464454791)) (lf 90068884532266470469812234) (lf 1843401) (lf 3211559)) (node (lf 7674638247921714299016) (lf 3825639475) (lf 6510338079) (lf 3506535)) (node (lf 17044376608779) (lf 1417373) (lf 1062978719843958954) (lf 95667712540696)) (node (lf 53328528793617) (lf 15906480331) (lf 13872528070710125199416) (lf 1876131))) (node (node (node (lf 11476787339) (lf 15369715802) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 12765570287955625000986) (lf 3473719)) (node (lf 14161207443) (lf 1396146124410372118) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 87421711769747) (lf 1646787) (lf 1892527) (lf 10469269532)) (node (lf 1417379) (lf 1712209) (lf 25636634718) (lf 119858445107246))) (node (node (node (lf 25839664226311) (lf 15705350250) (lf 25839664226311) (lf 25839664226311)) (lf 1450033) (lf 68725718605853) (lf 3293511)) (node (lf 30238650343447) (lf 12416639157) (lf 1612345848116297766) (lf 3539325)) (node (lf 8043492070650799079562) (lf 13490512007) (lf 1666395641519816754) (lf 138548935098396)) (node (lf 88859811120682653817520134) (lf 123159329734800) (lf 3449251) (lf 15369420854))))) (node (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 14698586323) (lf 3178765)) (node (node (lf 25840603750411) (lf 16912449637) (lf 25840603750411) (lf 25840603750411)) (lf 3288719377) (lf 68725987057693) (lf 3408207)) (node (lf 100615582834835) (lf 16711622839) (lf 128108608413863) (lf 3473791)) (node (lf 15944730714125) (lf 5436416009) (lf 134706483585203) (lf 10603749406))) (node (node (node (lf 9597689991) (lf 14631329882) (lf 9597689991) (lf 9597689991)) (lf 15637815465) (lf 1810645) (lf 3408159)) (node (lf 783713206245908618) (lf 102816485367955) (lf 139103322218653) (lf 3473761)) (node (lf 1253401) (lf 12550758555) (lf 1925227) (lf 9664503824)) (node (lf 87421577519247) (lf 120410282221707) (lf 112434676557187076642734132) (lf 12483584058))) (node (node (node (lf 900812294652502150) (lf 14630469710) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167022219) (lf 2039961) (lf 3408175)) (node (lf 1812111379) (lf 1482931) (lf 53332555735073) (lf 3539307)) (node (lf 32437539397643) (lf 1507504) (lf 8389500973) (lf 10201186328)) (node (lf 1335331) (lf 15906611405) (lf 16712016057) (lf 16241279011))) (node (node (node (lf 7453250302387237781643) (lf 138553095848026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 25841409253391) (lf 990912328639266970) (lf 3440955)) (node (lf 15944596496403) (lf 101167352135830) (lf 8929278099347788546210) (lf 3408249)) (node (lf 102814874558603) (lf 1876169) (lf 7315529777) (lf 10469531676)) (node (lf 1482925) (lf 6510223439) (lf 8658034785) (lf 128654538260526)))) (node (node (node (node (lf 1335435) (lf 119859250413626) (lf 1335435) (lf 1335435)) (lf 8486285992611741450374) (lf 14698569875) (lf 3457297)) (node (node (lf 43432789794823) (lf 136354877866086) (lf 43432789794823) (lf 43432789794823)) (lf 97318524493969) (lf 123709890977997) (lf 3539279)) (node (lf 10671562903) (lf 12416524441) (lf 15503777959) (lf 85771570872336)) (node (lf 121506572230805) (lf 1712329) (lf 134156727763122) (lf 123155906297886))) (node (node (node (lf 11208351879) (lf 1597541) (lf 11208351879) (lf 11208351879)) (lf 32438747504683) (lf 14832803989) (lf 3522847)) (node (lf 82209907429036952849072140) (lf 133602945163411) (lf 8265136760400524181660) (lf 3162467)) (node (lf 10330428900450345598984) (lf 1532077) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 10671538318) (lf 6241755211) (lf 139104664576181) (lf 1335374))) (node (node (node (lf 2885804043) (lf 15435874382) (lf 2885804043) (lf 2885804043)) (lf 1417261) (lf 15101141145) (lf 3522863)) (node (lf 3422773267) (lf 1482901) (lf 106390194929471084095471648) (lf 3408241)) (node (lf 50029859659795) (lf 680003) (lf 130307900154029) (lf 15369175064)) (node (lf 811043) (lf 44535523139599) (lf 1711438235534524524) (lf 16912449571))) (node (node (node (lf 95117487743115) (lf 128657893703776) (lf 95117487743115) (lf 95117487743115)) (lf 1360112928808026126) (lf 1810525) (lf 3350935)) (node (lf 99516339658901) (lf 31339772813337) (lf 958565) (lf 3506553)) (node (lf 120407194820755) (lf 1026937276964864194) (lf 1657395038865129552) (lf 123155772080156)) (node (lf 1368103) (lf 6510223433) (lf 3195139) (lf 102266795671606)))) (node (node (node (node (lf 873787397950750854) (lf 126456320278586) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825606697) (lf 1744981) (lf 3408153)) (node (node (lf 87420906365067) (lf 138554169589866) (lf 87420906365067) (lf 87420906365067)) (lf 797232803100295312) (lf 121510733455517) (lf 3391835)) (node (lf 100615985488019) (lf 1531963) (lf 7047274569) (lf 95667175669776)) (node (lf 990878240020267148) (lf 1663051) (lf 2007157) (lf 133051511095326))) (node (node (node (lf 13745036271623) (lf 15704342595) (lf 13745036271623) (lf 13745036271623)) (lf 58827831894059) (lf 1843413) (lf 3309861)) (node (lf 114910844559503) (lf 8929043885775664726162) (lf 9298167940976408625308) (lf 3408231)) (node (lf 828746454143238280) (lf 16980074653) (lf 15772442827) (lf 86871619387416)) (node (lf 53328528793629) (lf 7315496973) (lf 2039929) (lf 15033720928))) (node (node (node (lf 9597722763) (lf 16912449614) (lf 9597722763) (lf 9597722763)) (lf 7315234829) (lf 1794139) (lf 3359031)) (node (lf 12013707411) (lf 1396146674501828646) (lf 1859683) (lf 3506545)) (node (lf 50031738707987) (lf 1728707) (lf 1135037413527748780) (lf 136349643374616)) (node (lf 1859747) (lf 12322848423588720623630) (lf 16980484317) (lf 11677491246))) (node (node (node (lf 918828892453707914) (lf 15435874405) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745452175) (lf 53332555816989) (lf 3293509)) (node (lf 17044108140563) (lf 66524279136281) (lf 2007269) (lf 3375485)) (node (lf 120409073868947) (lf 12027628456416746422278) (lf 1990771) (lf 128653330300956)) (node (lf 56628540137479) (lf 123709085524113) (lf 3326211) (lf 119858981978166)))) (node (node (node (node (lf 2617368583) (lf 138550948364346) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 6241820693) (lf 3244315)) (node (lf 96217938911371) (lf 63225878470707) (lf 139103322218709) (lf 3318163)) (node (lf 10671546503) (lf 172627285327898) (lf 136904835915977) (lf 13087408144)) (node (lf 10551960966121102983190) (lf 58829979607051) (lf 68727329415221) (lf 11678277678))) (node (node (node (lf 92919001325703) (lf 16643981379) (lf 92919001325703) (lf 92919001325703)) (lf 102816082665643) (lf 2040033) (lf 3309863)) (node (lf 936845489248256140) (lf 7852171315) (lf 6376087631) (lf 3539303)) (node (lf 32437673631771) (lf 2072749) (lf 1941613) (lf 100065759117336)) (node (lf 18143888220177) (lf 13758980237) (lf 1693423836756607032) (lf 15435874339))) (node (node (node (lf 13624270987) (lf 126458467762266) (lf 13624270987) (lf 13624270987)) (lf 1417357) (lf 12765570287955624935450) (lf 3506487)) (node (lf 12013756563) (lf 101717107957911) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 87421711769739) (lf 1679555) (lf 15705358510) (lf 10940022812)) (node (lf 1482915) (lf 53331750412365) (lf 8658067577) (lf 123156980039726))) (node (node (node (lf 43431850270727) (lf 16241279077) (lf 43431850270727) (lf 43431850270727)) (lf 26941189365777) (lf 68725987057749) (lf 3342663)) (node (lf 30238247673863) (lf 101717107974297) (lf 1612345848116068390) (lf 3359103)) (node (lf 8043618172539944263826) (lf 15503777927) (lf 1666395641519685682) (lf 10940039198)) (node (lf 100617059377319) (lf 123159329702032) (lf 3482023) (lf 126456051843126))))) (node (node (node (node (node (lf 1335431) (lf 12482797626) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 16309199059) (lf 3244301)) (node (node (lf 43432789794827) (lf 16913309820) (lf 43432789794827) (lf 43432789794827)) (lf 3288702993) (lf 68725718556701) (lf 3440975)) (node (lf 10268893331) (lf 136901614297257) (lf 15504007367) (lf 3506559)) (node (lf 10478164982626875818004) (lf 1646791) (lf 133605898215603) (lf 13087522846))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 12416524425) (lf 2007253) (lf 3440927)) (node (lf 783713206245908614) (lf 133603213615283) (lf 139103053717661) (lf 3490145)) (node (lf 31338296188951) (lf 102816351084699) (lf 59930564976683) (lf 15369109520)) (node (lf 87421510402190) (lf 129207314768011) (lf 139104933028083) (lf 1597475))) (node (node (node (lf 1138699) (lf 15033172046) (lf 1138699) (lf 1138699)) (lf 6862972516324592599178) (lf 16711950549) (lf 3440943)) (node (lf 1812127763) (lf 16443154611) (lf 12987084341976450695248) (lf 3178861)) (node (lf 50029725442059) (lf 1597507) (lf 110016824868412175078228012) (lf 119856968712216)) (node (lf 319523) (lf 14832738445) (lf 136905574121656) (lf 16241680498))) (node (node (node (lf 1155085) (lf 15033213024) (lf 1155085) (lf 1155085)) (lf 1360113478899417126) (lf 120960977617050) (lf 3473723)) (node (lf 29139004497941) (lf 101167352037526) (lf 827491) (lf 3424633)) (node (lf 120407060603019) (lf 1745101) (lf 8657903697) (lf 13087506460)) (node (lf 1876141) (lf 53331750412305) (lf 1056865) (lf 133052584837166)))) (node (node (node (node (lf 1597579) (lf 123157785346106) (lf 1597579) (lf 1597579)) (lf 8486322021408760414342) (lf 16309182611) (lf 3490065)) (node (node (lf 43433863536647) (lf 138553901154406) (lf 43433863536647) (lf 43433863536647)) (lf 11879702673) (lf 139103322218715) (lf 3162451)) (node (lf 100615582834823) (lf 16711622825) (lf 1044962122311188646) (lf 86871082516496)) (node (lf 14832345243) (lf 14027399305) (lf 1099011914909499570) (lf 15369224222))) (node (node (node (lf 13355835527) (lf 1876163) (lf 13355835527) (lf 13355835527)) (lf 58827026571307) (lf 1728663) (lf 3178789)) (node (lf 82209907429036952849072136) (lf 133603213598867) (lf 9298167940976811344028) (lf 3309923)) (node (lf 10268893333) (lf 1532061) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 87421510402190) (lf 6241787981) (lf 9150688575524852891828) (lf 14630469667))) (node (node (node (lf 5033287691) (lf 15704342606) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 16711950489) (lf 3277107)) (node (lf 5570256915) (lf 2007221) (lf 12987084341976450596896) (lf 3441009)) (node (lf 32437673615371) (lf 811075) (lf 139104127393965) (lf 126454038577176)) (node (lf 1368227) (lf 44535523106831) (lf 1711438235534524508) (lf 16912769148))) (node (node (node (lf 112710479093899) (lf 133055940280416) (lf 112710479093899) (lf 112710479093899)) (lf 11879702699) (lf 53332555817045) (lf 3547567)) (node (lf 954862087250813074) (lf 66524279136309) (lf 1876195) (lf 3539321)) (node (lf 102815008776331) (lf 1630279) (lf 1657395038865129520) (lf 10469810204)) (node (lf 30239724216359) (lf 5436416017) (lf 3227907) (lf 12214362166)))) (node (node (node (node (lf 1105927) (lf 128655343566906) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 6241820755) (lf 3424537)) (node (node (lf 87420906365063) (lf 136355683172466) (lf 87420906365063) (lf 87420906365063)) (lf 1466419) (lf 139103053766861) (lf 3473755)) (node (lf 10671546515) (lf 32439015923739) (lf 7047274537) (lf 100065222246416)) (node (lf 1302559) (lf 50033081294923) (lf 68727597867123) (lf 136350046027806))) (node (node (node (lf 40133852274697) (lf 15705071722) (lf 40133852274697) (lf 40133852274697)) (lf 58827026554891) (lf 2040021) (lf 3326245)) (node (lf 792713258540826760) (lf 8929061900174174208146) (lf 6510338139) (lf 3424615)) (node (lf 1269787) (lf 1482909) (lf 15772442795) (lf 10200834072)) (node (lf 18144022437905) (lf 14027432139) (lf 66528306077753) (lf 1876003))) (node (node (node (lf 10403029131) (lf 123159932829786) (lf 10403029131) (lf 10403029131)) (lf 1417387) (lf 51133398278171) (lf 3408183)) (node (lf 10403111059) (lf 1396146674501828630) (lf 63229100089443) (lf 3539313)) (node (lf 50031738707979) (lf 1859779) (lf 1925351) (lf 138548666662936)) (node (lf 10773348927599370633250) (lf 12322848423588720590862) (lf 139104597410012) (lf 13087653934))) (node (node (node (lf 1171471) (lf 15436914790) (lf 1171471) (lf 1171471)) (lf 11745419407) (lf 68725718605909) (lf 3342661)) (node (lf 30238247673875) (lf 66524279119897) (lf 1892455) (lf 3391869)) (node (lf 120409073868939) (lf 12027736542807803314182) (lf 64329148424243) (lf 133051376877596)) (node (lf 88858040197222780681601030) (lf 123159329734856) (lf 3350935) (lf 123157516910646)))) (node (node (node (node (lf 4764852231) (lf 639043) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 1745107) (lf 3490077)) (node (lf 96217938911367) (lf 92487031319405306755432466) (lf 123709890928797) (lf 3375457)) (node (lf 12282224791) (lf 1414162721943142426) (lf 136904835915945) (lf 9664315408)) (node (lf 10551960966121102983182) (lf 99740291179273090748661770) (lf 68727597867093) (lf 12214255651))) (node (node (node (lf 92919001391241) (lf 16644595832) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 1843353) (lf 3326247)) (node (lf 936845489248256136) (lf 7852204085) (lf 6376087583) (lf 3359083)) (node (lf 50029859676187) (lf 2072733) (lf 8389501035) (lf 102264782405656)) (node (lf 53328528777241) (lf 14832771277) (lf 1693423836756508728) (lf 15436374118))) (node (node (node (lf 11476885643) (lf 128657491050586) (lf 11476885643) (lf 11476885643)) (lf 1941677) (lf 12765570287405265141786) (lf 3522871)) (node (lf 14161240211) (lf 101717107859607) (lf 133606435250403) (lf 3309941)) (node (lf 102815008792731) (lf 1745091) (lf 7315726417) (lf 95667980976156)) (node (lf 1417385) (lf 5436465229) (lf 1056893) (lf 11677769774))) (node (node (node (lf 25840603766799) (lf 16242221170) (lf 25840603766799) (lf 25840603766799)) (lf 3288719405) (lf 53332555767837) (lf 3162443)) (node (lf 30238650327059) (lf 136901614297269) (lf 1612345298024710182) (lf 3383707)) (node (lf 8043618172539944263818) (lf 1035937878814244998) (lf 1666395090623021106) (lf 95668115193886)) (node (lf 96218610196615) (lf 1728595) (lf 3514795) (lf 128655075131446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x227639182850fb9 0xf4a2a3c4eb0a8d 0xdb244fc3e50972 0x1fc13448a1871a) (w 0x1ace37f86b29147 0x191a452c6ff0c45 0x144c43848a78dd2 0x1ba437348a990d6)) (q (w 0x1b9c37486ce9157 0x22be221836c915b 0x1b8a458c6ff0c85 0x1a8a459c1a1114a) (w 0x1a8e26786e70dd2 0x205245ac5130b71 0x1a7a45bc85d02a6 0x22ee0d088b9914a))) (q (q (w 0x22f630186fd0bb5 0x1a7c45fc6ff0df9 0x230e26788c18bb6 0x1a7c462c6ff0cc1) (w 0x23261f8870e918f 0x75c33a869d0c69 0x17f435c48cb86b2 0x233610d82e48d73)) (q (w 0x176c45fc8bf0dc5 0x23462058462919f 0x1b2a469c3b71141 0x235e37e88d58dfe) (w 0x18b246cc0dd0b25 0x1aa4307462d8c02 0x236e0f982668c1f 0x176a46ec8b10d95)))) (q (q (q (w 0x18ac2ff88df8e0e 0x1924369862891c3 0x23960a9819e91c7 0x1e0c473c23504d1) (w 0xabc00a48e98efe 0x47c0d748eb83a6 0x23be16585b291db 0x23c62ee85a10b99)) (q (w 0x23ce141851b0add 0x23d601983790419 0x68247bc8e3033d 0xac247cc1b901f6) (w 0x107c46948fb8586 0x23f6234846709a6 0x7aa47fc5a70b19 0x1be435049018612))) (q (q (w 0x4340d449038dee 0x241e08681ac920b 0x1e62484c09d0029 0x1aa4353490b867e) (w 0x1a263698688921b 0x113c441490f8e0a 0x1a2e354868a9223 0x17ec32c49138c96)) (q (w 0x245e45c84cc922b 0x1a7c349c6ff0d25 0x246e2ff86689233 0x189448ec6f90cc5) (w 0x246e48d8698923f 0x1ec641287b10029 0x52490c6930de9 0x52491c7cf1086))))) (q (q (q (q (w 0x52492c7b51052 0x5743d2c8090f4a 0x9641a0492782b6 0x19da495c3451253) (w 0x1c0c2ed492d8bee 0xdb2498c5fb125f 0x2402499c4a1093a 0x10e44574901861a)) (q (w 0x24d62fe8648915f 0x22c437a493784d6 0x5fc005817c9273 0x3c009817882fb) (w 0xdb43dd801482ff 0x5b40b880149277 0xd4c1aa8462927b 0x250637f8654927f))) (q (q (w 0x19724a1c2970635 0x197631582d90bfe 0x251627984f50bad 0x123c269846311a6) (w 0x188e46a8622928f 0x175a4a4c9150c4d 0xdb42d7894b8782 0x15cc30086d6929b)) (q (w 0x1fc43d08014929f 0x1924369870492a3 0x254e13586498bb6 0x9ac4aac6010c99) (w 0x256624b836c92af 0x18aa4adc6f90ded 0xa240f5495d8bfe 0x221c3e787eb12bf)))) (q (q (q (w 0x258e4a288fc92c3 0x1fec3d0832d1201 0x17fc32547a18fda 0x193a480c62b04d6) (w 0x17c6319829f0be2 0x18ce4b0828b0fd5 0x7aa327c67106b1 0x7aa3e7c8870f9e)) (q (w 0x17dc31b4961867a 0x2740d545f783ae 0x259608181a88c6f 0xa2c4af496782d6) (w 0x13bc27a858a92bf 0x25ae04e87d892d3 0x25b60e781d305d1 0x5cc0b7816b0f61))) (q (q (w 0x5bc04e81ae92df 0xd441aa843292e3 0x5bc0b5801492e7 0x16406e801492eb) (w 0x47c0d681a905ca 0x195e48e865692ef 0x162a4bcc2db0636 0x45c484497b8b4e)) (q (w 0x6a2484c1a90356 0x1bfc341497d82da 0xf5c4c0c69f12ff 0x261637c86949307) (w 0x18a24c3c5dd0f31 0x262e1eb89898d12 0x26362f085dd10e1 0x263e2f185e710e1)))))) (q (q (q (q (q (w 0x1ed4434896110e5 0x9ac45386588f6b 0x73c0e982e2914f 0x9c416282e292c3) (w 0x3c24afc96112be 0x13043bf49618316 0x144c27e49918fb2 0x1e5c26088529327)) (q (w 0x1e743eb8014932b 0x25cc4b68014932f 0x10b40c680f09333 0x1eb400a418d81a6) (w 0x135c436442d9042 0x266e24c81948f5b 0x26763b6813f10ad 0x267e27784f50b11))) (q (q (w 0x268613588e30341 0x1dca106c1cf0419 0x268e40a8791027a 0x18ae31586a90e0d) (w 0x171a4d2c8e10341 0xb924d3c4f109ea 0x1b42082c1050552 0x11ec42b45fd8bfa)) (q (w 0x1552368c76d10e6 0x1afa4d4c4f30782 0x22b42df46bf8dfe 0x198418e49ab8ada) (w 0x8d418e46618c06 0x77c0f28312935b 0x1b7637486dc935f 0x1bfc36c49b18cca)))) (q (q (q (w 0x1fd40f9885c8db3 0x14a435f86f49367 0x26de1648340936b 0x524dcc8c50dc5) (w 0x26aa4ddc11d022e 0x26ae2ec853f0a26 0x1bd24dec95b0dc9 0x12f442b49419282)) (q (w 0x1bc42f449bf908e 0x75c000862f1383 0x271611782371387 0x1b6a4e3c5970f2d) (w 0x1b6437149c98df2 0x273611a826c9397 0x1ad636d86f90d69 0x3c236dc0b30269))) (q (q (w 0xe4c02144298852 0x271e4e38798939f 0x17a62f585e90001 0x17442f5c95b0d99) (w 0x165c2be49d18ae2 0x275637c864493a7 0x108425a49d78cc6 0x77c0f0834093b3)) (q (w 0x206c11a87e893b7 0x21bc25c885093bb 0x1fdc25c87f293bf 0x12dc25c884493c3) (w 0xa7418f49bf937e 0x1806300866a93c7 0x13fa4f2c6fb13c6 0x13bc27149e783e6))))) (q (q (q (q (w 0x231437a44e383aa 0xa74194880e93d3 0x47449249eb852e 0xfc4142857293db) (w 0x27c628985be93df 0x1e22341c8d50d05 0x1e3246ac4b90976 0x235646a88470982)) (q (w 0xb524f9c5950bad 0xa742bf49f58cae 0x27e602d81aa93ef 0x124c4ac49fb80be) (w 0x6a24fec46312b3 0x5d423349ff81b6 0x1b0e36986c29403 0xa7418d4a038cce))) (q (q (w 0x281e11a852c940b 0x28262968a030639 0x10b2505c6f90d81 0x14aa506c9250972) (w 0xc72501c31d1406 0xc62331c5f90cc6 0x23741344a0f8c02 0x1b064ea86c091bb)) (q (w 0x11aa4eac1f305a9 0x2132508c35306aa 0x1a3a509c86b0972 0x1bc433f468f8de2) (w 0x28562cb88548cff 0x27c250bc3930181 0x14fc2e84a198bb2 0x287621a836c9437)))) (q (q (q (w 0x15c250fc40b08d5 0x1ba435b4a218a7e 0x2336466820c9447 0xdb2512c48d06d9) (w 0xefc1c68a27884a 0x28ae0b681ae9453 0x28b6213839306d9 0x28be21a843b06d9)) (q (w 0x15f2518c44b06d9 0x28ce2cb85bd1396 0x1bba512c48b1449 0x37c0d4495792ae) (w 0x28de14b8328946b 0x174251cc65705ad 0x14b24dac5d9136a 0x24e42e84a3b8d86))) (q (q (w 0x176411a853f04d2 0x26a612f89a89273 0x255e0f989571431 0xba2326c94f0c99) (w 0x1ce400a48cd919a 0x9ec1a247398e86 0x1ec425e842c929f 0x216a51fc117147b)) (q (w 0x1912520c84b097a 0x290e11a82690cc6 0x255c42e855710be 0xbd425e8083050a) (w 0xac42c9894c948b 0x2194523c5d7059e 0x138442e885f1356 0x29143ed855b0ab2))))))) (q (q (q (q (q (q (w 0x2034390886305ea 0xf6c25e87f50e8e 0x2152522c36d0782 0x138442789ab148e) (w 0xf6c2ad8559109a 0x291e429836d0782 0x28e64f1829d1471 0x16542de86610dc5)) (q (w 0x19862ec82b10b1a 0xa54524c2c90689 0x15ca525c1e103ca 0x21342fd85130d9e) (w 0x213c2de85570dce 0x19842c682350b2a 0xac4429880b0bb2 0x165c4a085ce8cc3))) (q (q (w 0xa7442a82d708f6 0x292c3308851129a 0xbd452387d9050a 0x1d1438f88530ed2) (w 0x2914422880b0fe6 0x176409b897502ba 0x3c52083db001a 0x198451c88508dcf)) (q (w 0x1fcc4058149046a 0x180c37a85d08cc3 0x215432a853f08f6 0xca414b833105ae) (w 0x21342ab884f0cc2 0x1da414282f512ae 0x1fcc3a2871f10a6 0x342ec884512d6)))) (q (q (q (w 0x15c2330c05b00ee 0x195429f86030d96 0xa5c19882d710ca 0x4aa4a0c5d90652) (w 0x182c30980ad030a 0x8d413486430c06 0x217c4a08a45101a 0xa144ab885d0aae)) (q (w 0x218c3ed81bd05ea 0x1fd43a3876b0e42 0x3bc0ca8661097a 0x242403b805b1496) (w 0xfcc37383c30356 0x47c07983db09a2 0x10f40068117021a 0x3c21a8a4106da))) (q (q (w 0x217a0c2c43b147e 0x255c49c885d0aae 0x198625e8083050a 0x156442e89ab10bd) (w 0xfa433087db0ab6 0x11405c4661897a 0x1b9e04a80bd0526 0xd6400089c10ce1)) (q (w 0x39401b80350ce3 0xde095812d01d2 0xb5c32a86030c26 0x6ac02d8329052e) (w 0x6f4330880d12de 0x218c43282f50e42 0x1ebc3fa87470ed6 0x11c25e882310b2))))) (q (q (q (q (w 0xde0de803681d3 0x16542cb858d10a1 0x1bb416b85bd052e 0x186430185ff0caa) (w 0x215417a80370c26 0x1d1438f88530ed2 0x1eac40f88490fe6 0x128c1e386e701d2)) (q (w 0x614269846d1266 0x10d421d836d0756 0x47c07985d9087a 0x2904023800f021a) (w 0xb1415840e9947e 0x156c2ac84e0830b 0xa6414d89c28bff 0x174c16785b28cab))) (q (q (w 0x214c25e88628cc3 0x25d40c2858a9273 0x3a2484c9090bfe 0x25cc51740e9885e) (w 0x25ae0ec80149283 0x10cc164831301be 0x156c139837f068a 0x25041f980a3087e)) (q (w 0x1644b9838d1482 0x104c0ec890892eb 0xb2418988ef01be 0x9cc1bf83450866) (w 0x7664b981a90ab6 0x8d42e789e90631 0x217c4328597053a 0x1fd443087db101a)))) (q (q (q (w 0x27942e749098bb2 0x21544058597046a 0x1fcc42887d9109e 0xdfc2ab8909097a) (w 0x37433084330b1a 0x76451e80df02d6 0x176452089391266 0x11b402c813712e6)) (q (w 0x10ec21f84d3084a 0x3a40d681a912ea 0x143413b820c83b3 0x374180843305d2) (w 0x26644b6897701be 0x6b40d4805912e6 0x9dc21e81d884ef 0x25341a040e981d2))) (q (q (w 0x1eec269838d087a 0x24f423081db03ba 0x102c1aa817302c2 0x9641a241d9880a) (w 0x24261a089af04ef 0x3a40ec842f0351 0x25b604a81aa83b3 0x6a40d5805d1375)) (q (w 0x28bc3dd893d08d6 0x26e418d47bb891a 0x20ec2cb829d0b7a 0x20240c282f50b1a) (w 0x5cc3f887430cc2 0x11ac08f810d026e 0x20bc4b9883f1086 0x1eec00987a906a6)))))) (q (q (q (q (q (w 0x10f42ec848b091e 0x24ea3ddc0e903b2 0x1840b6838d086a 0x118c23384d3076e) (w 0x3a40ec87bb127e 0x242415b82e881d3 0x28bc525894503b3 0x7623ddc43f087a)) (q (w 0x1eec1b48a4b129a 0x584205846109a6 0x10f420f81a902e6 0x6020ecc43b087e) (w 0xc0415581eb0676 0x1fca3ddc2e705d2 0x280a49ec7f5097a 0x217c4a6c53f046a))) (q (q (w 0xa144ab885d0aae 0x1f6c390880d10ca 0x155c4a6884e92eb 0x21541428957109a) (w 0x12f438f87d91016 0x12f43a3494d92ea 0x13542c549758e8a 0xcfc0c285b3129a)) (q (w 0x24e4520813702be 0x27124a6c93d1496 0x8dc2d0803701ee 0x1bdc30b82690b9a) (w 0x180c2fc85fb0c86 0x15c436586cd0d9e 0x217c3b588650a7e 0xa144ab885d0aae)))) (q (q (q (w 0x21643d787db0e42 0x17ee17a85d91046 0x155c427853f13a1 0xa1423d8957109a) (w 0x1c7c3ec876910aa 0x7ac10885fb097a 0x25340c0832d0662 0x292c3dd893d05ea)) (q (w 0xc2ec84d307b6 0x24e403b81a9002e 0xeac20f8413087a 0x7644ba8a41145e) (w 0x27c01680970866 0x10fc00280070012 0x3a408e81ad005e 0x3dc2d089c48c2f))) (q (q (w 0x1b9413480370b7a 0x180c2fc86430c2a 0x26d437a86f7073a 0x155c427853f0ba2) (w 0x21541428957109a 0x212438f87d90ed2 0x176442287ab103e 0xfa42fd439d85ea)) (q (w 0x13541ce84bd0e42 0xc8c0f5858b0422 0x24e45208a4b065a 0x11b4520866112ea) (w 0x24f415582e8873b 0x24cc2518181073a 0x104c51783ab0c2e 0x10fc21d81d91482))))) (q (q (q (q (w 0xbc219841f087a 0x1dc04f802d012e 0x5c08e81ad0352 0xc00280070012) (w 0x154c2eb40e981d2 0x278a0ecc36d084e 0x35c0d6439d93ae 0x234c26945f98356)) (q (w 0x180e15583288bf7 0x175a30ac38d09a5 0x13bc2704617884e 0x78c020836c89c3) (w 0x213c25c886c8083 0x1f6425c87dc8c87 0x12bc1b384b08d9b 0x12c61f884ce895f))) (q (q (w 0x11a2372c6a90da9 0x16223ddc4970746 0xe1c21949398856 0x1f4403f8716927b) (w 0x17c62f881d6929b 0x255e0ce88b90995 0x25d6231813708da 0x25de23583b908cd)) (q (w 0x26ae06e832302f1 0x18924dac2ab0b25 0xfcc26949b98df2 0x176c45f85bc9383) (w 0x132a4e8c597138b 0x261438049e59182 0x28e62ed84591407 0x119c23180610751)))) (q (q (q (w 0xb5c4a481a0947f 0xb1c2c285ae9293 0xf544c084c6948b 0x14fc2944a4787ca) (w 0xa41c58044949b 0x293e0a9819c8717 0xdb234ac9b90d29 0x28c24dcc44d0892)) (q (w 0x4fc22e4447888e 0x22e42674a318732 0x22e604083e7033e 0x16fa528c13d0339) (w 0x1cca351c5130d46 0x112529c70b0366 0x295606080bd004a 0x246622d89190995))) (q (q (w 0x18ae2ed862b033d 0xe7c2fa866d0d01 0x1b94353439f8002 0x295e155858a8dcb) (w 0x296628a83ed0ad9 0x1f6a52dc1610355 0x24c432c4a5d8816 0x2540d3465985ae)) (q (w 0x133c4c083d2834f 0x297e470819c9263 0x15b2530c30f03d5 0xf842674a6387ca) (w 0x299e149834494cb 0x1cea534c2190419 0x1c042ed4a6b8372 0x29be24289e494db)))))))) (q (q (q (q (q (q (q (w 0x279219ac3350ebd 0x1be43804a7188e6 0x29ce2ed87018dee 0x19dc1ac4a758b96) (w 0x29de11383448cef 0x162253cc6f50b99 0x29f62138a7b8a62 0x29fe2ed87010ba1)) (q (w 0xc7c540c6010e11 0x19bc32f4a838bb6 0x2a1604b87148cbf 0x1c062ed87010b99) (w 0x2a1e2b686e5098d 0xb6a544c2eb0689 0xf942634a8b8cbe 0x1be435087d9151b))) (q (q (w 0x1bde2ca85cb0dee 0x14c43f585df0b12 0x1fac23984b70a7a 0x1f5c53e836d0a92) (w 0xb0c53046f98fc2 0x1e7454385110b8e 0x10f42d94a618fc2 0x1f7453d87e1058e)) (q (w 0x1f5c1b685490df2 0x22d237cca7d0fc2 0xc41064a7b919e 0x164a547c2e305ca) (w 0x1f6a37cc6f90a62 0xf141dd86f908c6 0x1f843eb8a7d06da 0x179c2c28a608df3)))) (q (q (q (w 0x1bde2f386f694c3 0x1bdc2988a610b15 0x1be429e87d907ca 0x15242a687eb08e6) (w 0x101c1b64531896e 0x1f5c3f085310def 0xf9454345318df2 0x11cc2f384b70fb2)) (q (w 0x144c29e85490fd6 0x1f8c3ee85310fd2 0x1be43eb87e10dee 0x134a298c6f914ba) (w 0x176a52ec3c1078a 0x297429848d791ae 0x1be43eb87e10dee 0x1bde28984f88a63))) (q (q (w 0xb9237cc30105c5 0x155c2984a5d81b6 0xde01b87148a63 0x131a530c2250689) (w 0x12dc2398a7d9182 0x175c2368a7c9523 0x14c454887eb0b4e 0x2a4e3ec83e5096e)) (q (w 0x1dfa54ac5a70bad 0x26ec0838a6b94d6 0x1e763eb879d002a 0x1c1c26186cd0bb5) (w 0xf9426386a70d52 0x118c23687d90d9a 0x130c54987db0746 0x1c1e3f087d706da))))) (q (q (q (q (w 0x1c1e383843d0fb9 0x1fac3ee89331529 0x1f5c3f085df0bce 0xe8c24684629377) (w 0x148254bc7db1527 0xf6c269421f843e 0x2a6e0a9845c9533 0x1c1e29889bb0e0d)) (q (w 0x2a76219811308a5 0xdc433ac67506b1 0x135431a84f90d3a 0x168410a858903ae) (w 0x16fc2b985950b3e 0x1bb435d86d5116a 0x131c2a286a70d52 0xf9428985e3150e))) (q (q (w 0x1b561d184628d4f 0x1a9c23684730fb6 0x1f543ee87d90d9a 0xeac3f187df0f36) (w 0x1fa43f087d706da 0x12fc2ed46ed8e0e 0x2a7c45f85be953f 0x13542c448bf85ea)) (q (w 0x22d427c85951543 0x1bfc37486e30d6e 0x144c2f186fd0e06 0x164c16385b29547) (w 0x2a8c2ed4aa58b12 0x2a8e3f187e90bc6 0x7dc1ac892d0c7d 0x16fc27d859f05f2)))) (q (q (q (w 0x1ba437186b7116a 0x2a7c37e87030dfe 0x1e6c3ea877f117e 0x1fa428985e30fbe) (w 0x1f842e48aa509aa 0xbe646785be83ef 0x47c3e8863f85ea 0xdc41b9843303ee)) (q (w 0x178c25e8aa306de 0x2a5c3f187e90a26 0x1bb43ec843f0e76 0x1f843eb836d0756) (w 0x11b44f941f78e0e 0x1a7c37184c7116a 0x1f641f288bd0bc6 0x178c29887dd096e))) (q (q (w 0x1fac3f187070fd2 0x233c2dc46b783ee 0x175c2ca87d9097a 0x1f5c29886b71266) (w 0x1fa428985e30fc2 0x7dc3f587e30e0e 0x1bb61d189fc8d6f 0x1fac37686b70fb5)) (q (w 0x1f843eb836d03ee 0x4fc19a87d283ef 0x260c267433582a6 0x1a6635486988d6f) (w 0x118a376c43703ed 0x5dc2354703884a 0x22fe54085da8e0f 0x7da467ca7b0fc5)))))) (q (q (q (q (q (w 0x150c543492d884e 0x144c3ed84730d4e 0x1f5429a846307ca 0x1f743ec87df0f36) (w 0x1f8c37687e9086a 0x10942eb87eb0b12 0x1a9e298892d03ee 0x7dc35384350d99)) (q (w 0x1b3645f831a8d4f 0x16ac45fc49d0bad 0x17742f287eb0fba 0x27f62eb87ea925b) (w 0x1a9a540c8c10999 0x7dc37687e9125a 0x280c22d41f78a62 0x1bb60a486a78bb6))) (q (q (w 0x175a496c42509a5 0x155c0fb4a039266 0x6a402c81ac83ef 0xbd417287d0950f) (w 0x1bfc37185bf05d6 0x10fc39d85db0dfa 0x1f643ed84bd085e 0x280c3f585df0b0e)) (q (w 0x144c29881f70b02 0x102c3f087d70fc6 0x10f43f4458183ee 0x176a2c0c581152f) (w 0xee42fd490f921e 0xdb42c085310a76 0x1f843eb81f7080e 0x2a8e040819e953f)))) (q (q (q (w 0x1f4415583190fa5 0x1b8c33585bf05ea 0x1bf438486ff0cde 0x144c21f873b0bb6) (w 0x1f8c14b843d0fd2 0x19ae11587db097a 0x165421e88cf0fd1 0x12f454f866b0b16)) (q (w 0x16062c087d90fb6 0x19ae040898b033d 0x7de0fb840b0b01 0x26ec2c0c5e30fd1) (w 0x138a0fbc53103ee 0x75427044e386ae 0xade0e982b689c3 0x16ba105c1cf0415))) (q (q (w 0x13d42d8453189ea 0x13960ea84e48b5f 0x104a15ac1d30569 0x744123441386aa) (w 0x92e0e8824a848f 0x83a124c1d10491 0xd441bf420f839e 0xace0e982b286ff)) (q (w 0x23ba158c1d30561 0x13d42d945b189ea 0x154e27985528b67 0x234a1d4c3530751) (w 0x13c429046fd86a6 0x148e27885228a43 0x15422aac4f30aa9 0x74c47d455189e6))))) (q (q (q (q (w 0x1f4e27a8a2c8dff 0x29122ffc1d50bfd 0x10ac33048d389ea 0x23be0e788f48cc3) (w 0x168a45ac5e31169 0xd241bb45a389da 0xe861a583a086ef 0x169211dc1c90475)) (q (w 0x72c14f45a589da 0x10061a68400853f 0x8e2201c34d0805 0x71c0fd42398392) (w 0x7e60e381f883f7 0x136a1bac34906e9 0x73426c44db839a 0x13760e684dc89b3))) (q (q (w 0x23e23d0c3030f41 0x12fc52748f58976 0x23ce2f188f291f3 0x12c20c2c1d30309) (w 0xd4c2fd44b18bce 0x23ee2f38a468bf7 0x24c21cfc34b073d 0x130445c49318972)) (q (w 0x262e25b8a709173 0x19aa48cc4b71231 0x1794351466b8982 0x26ee0db88f88d47) (w 0x22f9c5f30001 0x17b400045f58bea 0x62f780008bdb 0x75a2f7c62f03ad)))) (q (q (q (w 0x18d40eb462f8c62 0xb0632982c083af 0x176a1acc67306b1 0x1c142ed46318e12) (w 0xb0637482c08bb7 0x1862306c6d30c19 0x1aa430f46198d52 0x184633786108c3f)) (q (w 0x188230dc66f0c35 0x1bc435646218cde 0x18e637886388c6b 0xd622f6c6f30bd9) (w 0x1b8400043598de6 0x18be370862e8003 0x17ca329c69d0cf5 0x1a7433a45f38d3a))) (q (q (w 0x17d633685f48cdf 0x520e7c1cf0029 0x75400a41dd83ba 0x7160e2801483ab) (w 0x520e8c1d10029 0x76c00a41d383a6 0x19b63dc801483b7 0x52339c77d0029)) (q (w 0x1f1c00a46758f7e 0x1a763ae80148cf7 0x52354c7cb0029 0x1c4c00a46ad8f86) (w 0x1e00381ea802b 0x7aa006c00d03d5 0x1ea40f540118022 0x136e1a784da83d7))))))) (q (q (q (q (q (q (w 0x137226cc34f09b1 0x139c26d44dd869e 0x136627384d889b7 0x138226ec4e709b9) (w 0x13bc27244e186ae 0x17fe27785fe89cb 0x1982369c42311a5 0xd5c0ea466189ea)) (q (w 0x7163d381c483ab 0x7aa336c82d0cd9 0x1e1c33941eb905e 0x19d641986748ce7) (w 0x1a7233dc83b0cf5 0x20fc354469d8ece 0x1ab641b86ac8d53 0x257a00ac71d0029))) (q (q (w 0x12e447d46e18686 0x1bc60dd88b88dd3 0x7da379c5e11315 0x261434241f78aae) (w 0x1c260a4831a8e0b 0x74a389c2dd0dfd 0x134a3aec00d000e 0x1b8c4f8477d88da)) (q (w 0x1ea617a87a7917a 0x1ee63ed84bd0fb1 0x29b23dfc3c109a5 0xe6451c47c3930a) (w 0x1f2e2f18a968f8f 0x20b600280db1199 0xca445cc2570491 0x23ee00580df11a7)))) (q (q (q (w 0x15c24afc1f70ab9 0x10bc172498b91ae 0x19462f98650945b 0x164a49cc4211271) (w 0x67a211c58b0846 0x4dc0d54a399312 0x2872523c077148b 0x154a50ec7d70fc2)) (q (w 0x22fe45f8a4f84be 0x5242e8892108b9 0x1540ca4a7188f6 0x28c254bc15d0356) (w 0xffc5504a9f88f6 0x25b430d80369543 0x1f444cb86c505ea 0x3cc08f8117149a))) (q (q (w 0x6ac0d484d50056 0xffc09b8147154a 0x1f7c3f0845908ba 0xeac1b3879b0faa) (w 0x164a01bc7e90b92 0xb34077461b89aa 0x2a9e0d4819501a2 0x3d426d85f50d61)) (q (w 0x674526808d010e 0x1a5c31686c3033e 0x4fc51881b10d36 0xf5234bc39908f6) (w 0x2aa6040890f921e 0x1c52555c4a31381 0x128c54c8aab1552 0x10fc39d86970ebe))))) (q (q (q (q (w 0xe642ba879b0faa 0x1f0c01b46978fca 0x11ec21e843f0e76 0x1a5c3bf87e50732) (w 0x7dc4af84f7143a 0x17ae2f585cc806f 0xffc1ea870508bd 0x4740d6843300ee)) (q (w 0x5740ad899706fa 0xf0c21f8aa7026e 0x1d7c2518a9909a6 0x13dc34b877f006e) (w 0xe6450e836712be 0xde3ec81f70fca 0x340088007132d 0x1c161ff858c8d2f))) (q (q (w 0x18b40d04aa9852e 0x28e651c83d4955b 0x271219ac3350102 0x140c04aaf85ea) (w 0x6b40d48a870146 0xcd43bf811f1563 0xcc419f875f037a 0x1f443ec871508aa)) (q (w 0xe6421f873b155e 0xf0450187d90b2a 0x1f843eb83db07e6 0x1fac3f481f70fca) (w 0x28e20fbca1d006e 0x134a19ac08107d2 0xffc30d4a398942 0x7dc51c461b852e)))) (q (q (q (w 0x10f450e80370fd6 0x7de29f8a7e806f 0x1f0c22e4a398fca 0x2abe0db833494ff) (w 0x2ace1db848d11a1 0x1f6a4c5c53f1315 0x2ace50e80371566 0xdc3ed848d09a5)) (q (w 0x118a01bcab3143a 0xdf42194ab3876e 0x5b44cb811d156b 0x25dc23183a51322) (w 0xdc3dc848d0816 0xde3e5895f143a 0xf5a3dcc95b0b9d 0x2a2203ec07d06e6))) (q (q (w 0x1ee453647cb84f6 0x1c242bb845a8f73 0x25c0d645778b9e 0xd1413d80ae92bf) (w 0x233a55bc2eb0252 0x6b2467c5970aae 0x150c4654ab981e6 0x9ec2b945438a8a)) (q (w 0x2aee17585b7068a 0x2af61a282590529 0x1b2c3718abb0b7d 0x265a55dc6e30b72) (w 0x15b255fc17102da 0x14fc2b64ac191ae 0x2b1609b819c9587 0x15da563c13708d1)))))) (q (q (q (q (q (w 0x116a2bbc47b0292 0x27f2564c13f08f6 0x20b24fec5950b2e 0xb3c298482d81c2) (w 0x2b2e19582b48a63 0x1ee2566c02f0865 0x14c42eb47b98b2e 0x2b3e33c83768a63)) (q (w 0x11d4568c33f0ebd 0x237c48684c715a7 0x1f8434b4ad587ca 0x2b5e00f83768d2f) (w 0xdb253ec3e514f9 0x185a253c4a70952 0x2b662988617884a 0x146c2b982150b75))) (q (q (w 0x172e29f85ca95b7 0x116a56ec5970b9d 0x2b8609b8adf87fe 0x2b8e18683090d2d) (w 0x2b5e1ea8ad707a5 0x1faa572c4df1549 0x2b4e53e847315a6 0x168e2df82bf0b45)) (q (w 0x109c573c4070b11 0x2b9e2d58ae695d3 0x162a2d1c5a30b71 0xeec1d445ad8b5a) (w 0x75c2a285cc95d7 0x1abc26c857b0576 0x2b6c2dc85190cde 0x22ac36e859713a2)))) (q (q (q (w 0x17f4536895b125e 0x165c2e64adb8bb6 0xce4149869695db 0x70438a833d068a) (w 0x2bbe19b800c8d2f 0xdf4578c1110865 0xf4c02783a095e7 0xef405c4af587ae)) (q (w 0x3d4014873b115e 0x21c07985f50866 0x19dc0cf819d00ee 0x1f5c1ed83e1098a) (w 0x1e6c3ea87df0fc2 0xef600b847d0902 0x6e41b78af10e75 0x1c541de84cf07a6))) (q (q (w 0x58c3bf89970de2 0xe5409b816100c2 0x11b4205846308ce 0x2bb21dec4850ebe) (w 0x22d456d86f18a7e 0xef43f3859707ca 0x1f543ef848108fa 0x2b4c3ed87e90f36)) (q (w 0x24bc45586310c5a 0x24343458a6d12b6 0x1a5c56843bd91be 0x133c3f589c505d6) (w 0x1cea38ac8df121a 0x1a5e0df869715c6 0x1c544fe825f15a2 0xf9426787eb08da))))) (q (q (q (q (w 0xef43f488df121a 0x4740888a6a877b 0xdbc21987158f3a 0x1841f284cf07a6) (w 0x102c2318467072a 0x1a2c48683bd0fce 0x2b4c3ed846d11be 0x1e6e0908ab4877b)) (q (w 0xece1d983ad0a51 0x172a1dec3bd14f9 0xe9c23445cb8b2e 0x265a3efc1770f3b) (w 0xb3c2d949978056 0x29ae079843293fb 0xca255ac2c50569 0x3741724ad19596))) (q (q (w 0x163409b894295a7 0x38447d4adb88ce 0x14fc46787e491f7 0x29b44ad85970b9a) (w 0x2b8e1ca8468919f 0x1fac3f388cf0fd1 0x2bb621d8036919f 0x233e1de87dd119e)) (q (w 0x2bc61e083670a61 0x287630a84d3143a 0x287457bc43b1265 0x1f7446787e10fae) (w 0xef43ee8aed077a 0x1f5e15582e2877b 0x125624c849506d9 0x1c523f0c3e51185)))) (q (q (q (w 0x1c5623481a9074e 0x1d7c0d681c11509 0x1c5455f8161023a 0x29f238ac77f0fc2) (w 0x1f7438a88cf88da 0x5840d447158fb6 0x2a161f284cc943b 0x121426689030ba1)) (q (w 0x36c02e89969207 0x287423384690356 0x121451c499782c2 0x1fac3bf89970ebe) (w 0x28e603b81aa932f 0x1c543ee89970fb5 0xe5451c83d48e2b 0xb0c15b499788d2))) (q (q (w 0x82451cc2e905ce 0xcf434b4abf8236 0xf944cb81610ebe 0x1f843bf85db0d12) (w 0x233c3ed87dd0e2a 0x111439d46978fba 0xdb238ac4cf0372 0x91a21bc441086e)) (q (w 0xc441a2477f80be 0xef41f287148fb7 0x237c48686970fba 0x1524192853a8d2f) (w 0x138a38ac3a30f76 0x10f434b48cf8aae 0x11cc53e4697877a 0x2b5434b49978d2e))))))))) (q (q (q (q (q (q (q (q (w 0x1a5e3ee89970fd6 0x1a5a4cbc1370351 0x164a1dec3bd087a 0x256454a44118822) (w 0x2b5607d819c8d2f 0x2bb61e283bb08c5 0x10da57cc4971529 0x2b0a57dc40b15da)) (q (w 0xa9c2c64ac387ca 0x2bec57c42a78b52 0x235c2b94af9886e 0x2bf61558a8e95f7) (w 0x48a57fc19b08b5 0x8942904b018006 0x45c0ad81a89607 0xef61de87d8960b))) (q (q (w 0x11a2583c6e50ae1 0x15242984b09892a 0xd6433c4b0b86da 0x2c361b184ac86b3) (w 0x289a587c02d0415 0x54c53f4b118772 0xabe15783289627 0x133a58ac66f0dbd)) (q (w 0x10a58bc56d0dca 0x107c20940b38166 0x2c6e37285729633 0xc7258ec1150351) (w 0x24cc585491b9236 0x2c7e49984d29617 0x134a590c29705c5 0x179c3ee4b23891e)))) (q (q (q (w 0x134c2258932964b 0x252607d8948964f 0x2c9421e85810779 0x180418e43bd877a) (w 0x16be21385ae8b03 0x2c1c2584b258b8e 0xb3c2e344b187e2 0x2ca626a84fa960f)) (q (w 0x2cae2d0859f0a85 0x2542596c14908b5 0x260c2634b2f82b6 0x146428d85429307) (w 0x2cce08e81ac9663 0xca2597c15d165d 0x53c2fa4b35848a 0x5442f94b378296))) (q (q (w 0x127c1b64b39829a 0x5cc235449f8946 0x4400689509677 0xeec5174b3d8ff6) (w 0x2cf60038b3c8777 0x254259fc4df15d1 0xf525a0c16f02d6 0x2c542d14b439302)) (q (w 0x2c563fd8b3c8b47 0xa4c59ec30d0689 0xcec19b8b14968b 0x25444758410968f) (w 0x2a845264b498fe2 0xcb41958b149543 0x2d361f287f29697 0x2c525a7c28504d1))))) (q (q (q (q (w 0x67a5a8c309061a 0xd125a9c13f097e 0x7043ac4b558446 0x26b44f48a1a96af) (w 0x25664ac846696b3 0x25545adc1ed04d5 0x2d7e29e857096bb 0x9a235ac6b50af5)) (q (w 0x19341354b6192aa 0x288411a88dc8c9b 0xdb4212846691bb 0x25f608b897c96c7) (w 0x74a515c1171455 0x5c40d54b6581b2 0x162416382b096cf 0x103c46c4b698b26))) (q (q (w 0x2dae0ae81aa91b3 0x6ac08e81711419 0x26fc46a8a2b035a 0x27c4be8a0c9457) (w 0x26fc46a8a2b013a 0x2dbe1c3837e96db 0x102c2c94b718866 0x1624163859296e7)) (q (w 0xac42c94b758816 0x75a5bbc40b16ea 0x9045684b79850e 0x5c40b68a0c96f7) (w 0x2d8a5bec9bf11aa 0x81c1734b6392ee 0x47408b87b096ff 0x203c11a886c9703)))) (q (q (q (w 0x27d64fa831a9707 0x21aa5c2c2e913c1 0x9ac0f98b878aae 0x22c65b687dd1162) (w 0x138c29d83e916bd 0x22c436585d90aae 0xc62458ca1f108e 0x8d44ebc26913ae)) (q (w 0x2db43ee88b10c86 0x22c650f89df13d6 0x2544f5cb6d1139 0x45c515811d141a) (w 0x203c45888d50352 0x2543918a1f15a2 0x45c506805d00b6 0x6a408f89e1023a))) (q (q (w 0x26fc46a8a2b00ee 0x2df404b89ea9163 0x27ae46a8a2b1162 0xc7c4f182971709) (w 0x27ac1348645123a 0x1dc5b687dd046a 0xb40b9880f026e 0xbc219840b13be)) (q (w 0x28ac45881a516fa 0x9a2322c9bf11aa 0x7cc135439d873a 0x155c509889d13c7) (w 0x199c49a8b6d0fba 0x28e44f0829d0636 0x102c4ef864510da 0x25c016802f0866)))))) (q (q (q (q (q (w 0x5b45be81a5101e 0x1dc458813702e6 0x191646a89bf1456 0x6a2360c6c10a59) (w 0xa144eb48b1822e 0x12e45b687d9046a 0x229c16d49d78c8a 0x155c509828503e6)) (q (w 0x202c14e89d70c86 0x25402d871f15a2 0x27843ec842d13be 0x11ac06d8a1f023e) (w 0x1dc32284b916da 0x6a401580f3137e 0x45c50648a791aa 0x6a401588a700ba))) (q (q (w 0x24dc33348a791aa 0x284c18d828503e6 0x1c7c5b687d90aae 0xe7249bc6450972) (w 0x24dc3218235050a 0x28e44ef89e1053a 0xbc38f84330816 0x2df44058097005a)) (q (w 0x191425c8b6d0fb2 0x5b40b9813700ee 0x235445381a5137e 0x190e08b8738873b) (w 0xb921cec39d1455 0x8340f0821b056e 0x22d443846459472 0x229e26b85788fb3)))) (q (q (q (w 0x1c6246ac48516b1 0x8ac51b4937850a 0x17ae2f5856e937f 0xdd24ebc9a71105) (w 0x15f21acc34906b2 0x255413343759392 0x277e14e82d49393 0x139e1a784e71385)) (q (w 0x1a24f0c08304d5 0x2dba303c0010c0e 0x14ea017c433005e 0xe8c23489eb878a) (w 0x155612f8554941b 0x284e322802d1471 0x25cc219837916c5 0x26fe4df82d69457))) (q (q (w 0x99c18c81ed1641 0x2d92590c9550c02 0x2d7e17382e30236 0x25625b6c1f310d5) (w 0x61a5b7c36d0812 0x15ea072c14301ca 0x169c52b414389ae 0x14ec19082b094af)) (q (w 0x15242eb83b9058a 0x2df41aa843696fb 0x169c2c5858901c2 0x7a419882b096fb) (w 0x162c2c480e116fa 0x2443874b7d8b4e 0x1fc38f4b858106 0xe725c4cb850f12))))) (q (q (q (q (w 0xfa42b94b8b887a 0x1926324826c971b 0x2c5e2f383e5162d 0x254a5c7c0911349) (w 0x2db43fb495383e6 0xf945a184ce96db 0x12342344b918bce 0x27541de4b938746)) (q (w 0x2e56205858893ab 0x202c3c4813d0ed1 0x2e6624284ca972f 0xf522b6c5df0ad9) (w 0x179c5314b9b87ca 0x283e507863094c7 0x8e611c85f30c81 0x21fc00680070cf5))) (q (q (w 0xa2c1448006973b 0xa2c144875c973f 0x2e8e12b824a9743 0x204c00680070f49) (w 0x2e9e0b98328974b 0x25925d4c09f0359 0x156c1074bab82da 0x445d2420f84f2)) (q (w 0x11842108412974b 0x1c00686728827 0x1a0c1ea44218f1e 0x11861f483991442) (w 0x10863c780110841 0x2eb62c584230b61 0x2c725d7c3210b15 0xea25d8c2e901ba)))) (q (q (q (w 0x9e21d4c46b12ee 0x1dea10dc2210436 0x24925d9c47308ea 0x2ed6407816f02d6) (w 0x425dbc79b005d 0x6025dcc16b1026 0x47c0d64bbb8816 0x1d7c0df873a977b)) (q (w 0x2efe2ff858a8ebf 0x2f060e183f10d45 0x114c1b2833b000d 0x2f162ad8b709787) (w 0x136a5bcc66f16f1 0xf4a5e3c5f70d62 0xe641ea4bc98732 0x86c02f824a9797))) (q (q (w 0x103c5b8424b8356 0x83e10d820e979b 0x52458c16b1161 0x2f3e04f809b013a) (w 0x2f4608e809f035d 0x7445e9c40d0751 0x9040b98a1117a2 0x47c4cc4bd58486)) (q (w 0x2f6610282e897af 0x26625edc3250355 0x2f7608f8095012e 0x5cc4cc8b19176d) (w 0x12144324bb782de 0x21425d9cbb30ed6 0x165c4484a15942a 0x1cc42cb872c97bf))))))) (q (q (q (q (q (q (w 0x2f8e26b87fc97c3 0x2dc05f83c300e9 0x2b425f3c09717cb 0x10f44014be980b6) (w 0x10a6214813497d7 0x2cca5f6c109007a 0x88c09a4bef813e 0x2fce14581ea97e3)) (q (w 0xea2382c5950e09 0x12ca4ffc00b13fe 0x1b425fac36106c6 0x2fd430a46d19766) (w 0x2fde18783449767 0x1e4a5fcc53f0f25 0x26413c4bfb8aae 0xdb204cc28d03fe))) (q (q (w 0x87a146c3f307ea 0x16bc5fec5c70722 0x2ffe2ef85cc8b5f 0xfee1fd836107f9) (w 0x138a1fec5130add 0xe644874c018b06 0x1840bc490f897a 0x30161cc878a9807)) (q (w 0x2b02603c39908b9 0x148a560c5df0a7e 0x8a62e282290722 0x1e2a291c2350a55) (w 0x179444d45c588e6 0xb8a4c6c98d10e6 0x52453f4c09860a 0x302e180834494ff)))) (q (q (q (w 0x47c1734c0d8516 0x2ec608a8bb0981f 0xb1c2c280e1056d 0xd8c1b383f89823) (w 0x30561cc88949827 0xb9c17180d9056d 0x306608982e6982f 0xcdc2104c1b8432)) (q (w 0x6c456a4c1d8676 0xa441498b1495ab 0x308624888fc983f 0x1cf2611c48d145d) (w 0x2443f94c25887e 0x40c0848950984f 0x13961ab84e49853 0xe722ffc3570bfd))) (q (q (w 0x37c20940e981d2 0x87e278821e8827 0x2c425a8c30316a1 0x42c6144b1186a6) (w 0x2a6e25f8a9a8217 0x1d72510c5df1441 0x177456e475d8022 0x286e2ef8a1a95bb)) (q (w 0x2f62614c10912bd 0x12f45184bd98242 0x2b2625f8ac89463 0x2a7a551c4c11545) (w 0x12fc4724a9f897a 0x30ae1ce83bc91cb 0x139a58bc4b9162d 0x179c54244e7839a))))) (q (q (q (q (w 0x30b649f8a3e950b 0x2afa552c99f1549 0x179c5614abf800a 0x2d662ef8b589587) (w 0x235211cc1c90471 0x269c5fe48d58bce 0x2fb60f08bec97fb 0x29ea4ffc16d13fd)) (q (w 0xc3734a7b8bc6 0x27462ee89d08dcf 0xcd253ec5e714f9 0x13ac2a143358982) (w 0x12c62f384b08a87 0x2caa598c4e91661 0x28445b14b2b89d6 0x2ade0938ab696c7))) (q (q (w 0x29a55dc5e31575 0x1d72052c0a50006 0x179c52c40a783d6 0x296625c8b9a8ebb) (w 0x172a542c4b91509 0x12e45c845cb8bc6 0x2dee0058b7a9723 0x29f25cdc00517d9)) (q (w 0x12f43e34a7d8972 0x2abe2608aae8f8f 0x2372481c5e11205 0x182404948dd8bbe) (w 0xcac2d94bed8002 0x6d43bd4c2f8662 0x204c5d24c3190e6 0x108c2d9858a974b)))) (q (q (q (w 0x2b360158acc8847 0x5e2619c2051471 0x9e20bcc003000a 0xc2c5834c359746) (w 0x30e608e8b2e986f 0x13ea61dc46d08cd 0x24342654c3d89ae 0x21541f38730987f)) (q (w 0x1c341f387689883 0x311616282e49887 0x311e15b80050419 0x2c72624c02b05cd) (w 0x81c5fe4c4b82b6 0x313e2178588989b 0x314600681eb039d 0x2a62629cc4d05cd))) (q (q (w 0x144c44d4c5588da 0x2b4c58e4c57911e 0x2745b54115822a 0x2c7619c842095a7) (w 0x211a62cc5090b15 0x6b262dc72307d2 0xb1c1724c5d8136 0x156c3c84c5f8b8e)) (q (w 0x144c44b4c618a26 0x144c4494c639116 0x4433a4c659112 0xa2c1448b9f001a) (w 0x3400886a898cf 0x25ca634c883000e 0xbec6224c6b823e 0x31b659585d0988b)))))) (q (q (q (q (q (w 0x26d2637c3990a5d 0x44c1724c71885e 0x31d61558bac98e7 0x31de211820309c1) (w 0x2e3263cc4a3145d 0x8643eb4c7b8a26 0x165c4434c7d95fa 0x2e7263fc88310fe)) (q (w 0x4435489230b2e 0x320663f8007001a 0x1c006801103a9 0xa840534c8389de) (w 0x321e00881ce990b 0x218a644c1eb001a 0x2182645c77908f6 0xd12646c77708f6))) (q (q (w 0x165c4014c8f8516 0x324e2ad84e09923 0x17d264ac5130b75 0x17d209cc13b0272) (w 0x5a4234413b81f2 0x32661498420992f 0x326e1a2832d0656 0x1c1a64ec1c10e1e)) (q (w 0x233c29d4c9f874e 0x328608c82e4919f 0xc41008c8505c9 0x25cc1c38a269947) (w 0xcb42104a278866 0xb60168c48994b 0x13ea624c4310a1d 0xcac65246b58d6a)))) (q (q (q (w 0x329e10c8344994b 0x1c3a654cba10689 0xe542354cab850a 0x30ee1ff8c3a995b) (w 0xb9417382031909 0x1ee62ee87b8995f 0x1c1622d87050b9d 0x237c45e86990dea)) (q (w 0x327418687349963 0x10841978759037e 0xe744f2832d0656 0x1e643c684850bc2) (w 0x327619787590662 0x32ce187851f1649 0xb5a65ac30f0b8d 0xc2c6414cb7853a))) (q (q (w 0x320a65ac5c7196a 0x287a183c2ff060e 0x190a65cc05f00c6 0x4439c4643823a) (w 0x1d34003874d001a 0x3400386ac9977 0x239265ec87b0022 0x74265fc08111c2)) (q (w 0x108a660c011000e 0x330e18283011906 0x4400680070859 0x7cc3f94cc59096) (w 0x2d0c2644cc7909a 0x1daa264c0830732 0x67c4728b43827a 0x8d436088e69993))))) (q (q (q (q (w 0x8d409e87748d83 0x189448e83190636 0x169c2e34ccb9992 0x282611a8a08999b) (w 0x1c6440584750991 0x205c3b1880f101a 0xe6442b44c9873a 0x54c5a14ccf908e)) (q (w 0x334619888129687 0x1ffa669c08310a1 0x279266ac7ed046a 0x335e1ce880f0bca) (w 0x1a7449284750f61 0x33660068011000e 0x3400880071249 0x7040df870a99b7))) (q (q (w 0x337e2f288c299bb 0x33860a481530eb1 0x12fe25e84bf0f11 0x1fca671c13f0ec5) (w 0x1c8a5e5c7ff1796 0x2392672c1b70372 0x52471c26911c6 0x21a466d4ce7801a)) (q (w 0x44003867499b7 0x33ae43b8ce9801a 0xf525cec0111739 0x238a489c2691226) (w 0x27243184ced80fe 0x200c0f9888c9393 0x202c1f384c899df 0x1d8c38c81c10986)))) (q (q (q (w 0x25dc51384668993 0x177c2ed4cf18816 0x33d609e8ad499e7 0x6a267bc4270b61) (w 0x33ee0d58cf98056 0x13b410982bf03ad 0x33fe048884699fb 0x148a680c1f31111)) (q (w 0xd7c5524d038a7e 0x1dfa682c35706aa 0x1c5629d87150ab2 0x262a3bfc2ab0b19) (w 0x1172683c5df07d2 0x1fc0cf491b9236 0x11f43374d0982a6 0x34362628a1a9a17))) (q (q (w 0x343e240847d0ced 0x136a240c4811a15 0x16845e34d0b8d5e 0x146433b4bc78b2e) (w 0xbcc17785f69a23 0x34561ca8a9a9a27 0x16de2b785b70b99 0x13ea4b2c15b12c9)) (q (w 0x6aa68bc51303e6 0x1b0c2954d198136 0x347623984cc9a37 0xdda68fc5f51a1d) (w 0x25b2690c5f50cfa 0x53c2f44d2382ba 0x14fc68d8cf29a4b 0x16062c086309a4f)))))))) (q (q (q (q (q (q (q (w 0x34a62e8852708b9 0x1c164ad89850e09 0x68a695c1ed04f1 0x33ca696c31d123e) (w 0xfc468e4d2f8bfa 0x4042f44d1d8bbe 0xc6c61f86689a63 0x178425d813d090a)) (q (w 0x19a634a8a308977 0x26e234ac98515bd 0x11241464adf8782 0xf94351444989a6) (w 0x16542f18c94987f 0x34d64708aa29a67 0xb5269bc3991411 0xb6a69cc2f303de))) (q (q (w 0x349269dc26d0336 0x3fc6984d258296 0x7c40f786549a63 0x173a69ec22d0466) (w 0x8d45074d3f88e6 0x350e03b826a9a83 0x111a6a2c2851441 0x2df26a3c4d30946)) (q (w 0x166c2bd4d4989be 0x352e35781d709b2 0x17ca6a6c27b04d5 0xac26a7c08b010a) (w 0x2b7c56c4d5181c2 0x143a56fc48f09a6 0x1c126a9c55709ca 0x54c4a1847302a6)))) (q (q (q (w 0x355611a83189287 0x16ba6abc2a3151d 0x2c0a6accbfd058e 0xb8a581cccd0722) (w 0x13e2164c2c50592 0x2444724d5b86e2 0x281e1cc8a069abb 0x111a6afc1fd182d)) (q (w 0x24ca6b0c4d307e6 0x358e5938d6107ea 0xed402482550c0d 0xc742e880f501f2) (w 0x18044ad8a510312 0x1aac350862d0c42 0x165c3bd4049827a 0x194414f42558eee))) (q (q (w 0x226c2398862853f 0x181e45d84ce876b 0x566000861d02b1 0xa7e0e580cd053d) (w 0x18761f883e50e3d 0x2112328c13f12ad 0x132c267847307ce 0x255e61387808d43)) (q (w 0x3302613c0910341 0x5ea660c1eb001a 0x19420bdc011001a 0x267c43f465188ea) (w 0x2e7643f8b9c9acb 0x18e031853315d5 0x1f1a299c1cf05c5 0x2c6c5424aeb88e6))))) (q (q (q (q (w 0x11cc3904b1b87ca 0x17143cc4d678e62 0x29c66083288b8b 0x120c23f86769ad3) (w 0x208c3e3883488ff 0x2d741734483869a 0x35ae3168b5296bb 0x2d726b6c15314bd)) (q (w 0x2d764d2863101e6 0x1da26b7c2970d99 0x305a6b8c8450292 0x8d42c04d738406) (w 0x13b427485b89aeb 0x35de1cc872a89d3 0x2d4a6bcc29718e5 0x446734d7b92ba))) (q (q (w 0x54c3f64ce7800e 0x59c0b1842c9afb 0x14ce0e9853282c7 0x31ca4eec9dd1125) (w 0x15ca17ec2fd0546 0xa743664d7f9662 0x360e01f81349b03 0x213a6c2c3c70171)) (q (w 0x28a40ca4d878a7e 0x1c008869c9b13 0x5740d34d8b801a 0x5540ab85f2834f) (w 0x16a62d485c69b1b 0x28c26c7c5830b8d 0x6d43b14d9188ea 0x36560f98c3c9b27)))) (q (q (q (w 0xd126cbc091109d 0x11d453f4d4d9a9a 0x6d409e819e9b33 0x36761498ba49b37) (w 0x6d46b5cd6b0d35 0x4fc19a4d919b22 0x342439543358732 0x366a684c8170f26)) (q (w 0x213c3c987750122 0x6d46644d9b902e 0x21143c5876b0122 0xce46414d9f901a) (w 0x245c5a94da1867a 0x147c6d0491788ea 0x6d40dd870c9b47 0xcf419c8c689b4b))) (q (q (w 0x9ac0cf8caa9b4f 0x162a6d4c9550c5a 0x2d4c6cf4dab859e 0x36be0dd87189b5b) (w 0x2372618cc310f31 0x211c3918c5b0106 0x35ae6b58a9e9b63 0xa560f081e50529)) (q (w 0x2d5e6d28b570e1d 0x36ce40580910f05 0x1e626daca210f31 0x2af26dbc78311ba) (w 0x1c7a60dc3451836 0x23846644db9850a 0x36f61f289169b77 0x1d8a6dfc1b514a1)))))) (q (q (q (q (q (w 0x37066648dad9b5a 0x2a12201c68f0805 0x6cc3b6468f890a 0x1c6409e870c9b87) (w 0x25aa6e3c2851b8b 0x217a6e4c353074e 0x3cc6df4d099a12 0x3400387b09b7f)) (q (w 0x6d43994dcb8022 0x6fc3ac4dcd8372 0x366a6e7cdcd0e6a 0x1aac3168d9f0732) (w 0x37461f28b91099e 0x37426dec0911b79 0x54c40d4dd18122 0x216c6e54dd390c6))) (q (q (w 0x37563938ce69b97 0x337439981c30e19 0x32ec0df8d8a99bb 0x1e0c6d98dac9baf) (w 0x376624287789b5b 0x376e3b4848510a9 0x133c26584731881 0x21543d580489bbb)) (q (w 0x1aac3168d5d0ed2 0x37666ec889a8093 0x2fda347c68f0e65 0x1f5c5924ddf8526) (w 0xc040f08219044a 0x378e09f87689bc3 0x1dec42a809116a5 0x6ec0e187349bcb)))) (q (q (q (w 0x1c3c0dc870a9bcf 0x20c3904de99bce 0xa141354deb908a 0x21526f6c7211bd6) (w 0x6fc3b44def9b0e 0x27445ce4df18e8a 0x320c6348c751be7 0x1dc263ac2eb0f9e)) (q (w 0x375e6eb8cbb037e 0x21326fac2c9182d 0x1d14429871f1782 0x21546c385d09783) (w 0x22c0a58d1e9bef 0x269452f83ed010a 0x37e640f87ab1092 0x2e726fdc9d7014d))) (q (q (w 0xcdc6e54dfd866e 0x18743034dff8676 0x29c4bd46079712 0x2e5c52f4e019b42) (w 0x106c2d14e03971e 0x381e13b80a69c0b 0x2a3c151840b133e 0x2dc2704c2610aae)) (q (w 0x382e17384330066 0x3024706c5090b25 0x363e2808d8e9c1f 0xb9c708c50d0865) (w 0x17041708c489c27 0x102c7078d8f172a 0x383670682e29c2b 0x381a70bc97508d5))))) (q (q (q (q (w 0x267c7068e198546 0x9842ae840b1c37 0x6740488b969c3b 0x2ba45524e1f8342) (w 0x38267048e1c9c43 0x14d42d8842b08c5 0x118a711cbad0b1a 0x12545748e258a6a)) (q (w 0x2dc40bc837b08a6 0x388c16e8cf10866 0x102c4cf8d050aae 0x102c67b858c9c47) (w 0x141c57484529c4f 0x38a616e843306f2 0x16c41b3842b1859 0xc142618e228857))) (q (q (w 0x18438184529c47 0x33c4219899906f2 0x138415682dd0f36 0x388c21585890b1a) (w 0x3824182840b133e 0x385a1bcc1250986 0x3cc09081191b92 0x1c0e20585571c16)) (q (w 0x299c5c44e098602 0x132c355862d0342 0x2d94030846708da 0x3cc70a8e171a0a) (w 0x15743cd8e131c1a 0x3824205830104c2 0x14821bcc1b906f2 0x367a70ac5c70882)))) (q (q (q (w 0x1aac3168dad11f2 0x386670c8a8e9c57 0x155c1308305134e 0xa4412e80ba9c5b) (w 0x114c1b28e069c5f 0x1b4471584ca9c0f 0x2a3c1518e069c57 0x155c703c4c304c2)) (q (w 0x38aa718c4071c5a 0x2bfc6cf4e2b8986 0x1a7c31686931b82 0x1b4471584cb0d56) (w 0xcec6614aff8986 0x30fc43b4dc185f6 0xcec0538cc518d2 0xbac17d8aff1b82))) (q (q (w 0x155c09283ff1c62 0x30fe0dc83791c5a 0x2f026e0c2611c31 0x1ade5c4861d0d6e) (w 0x18b46d680491b3d 0x2bfc265834d0d56 0xa4405d80710da2 0xd9c1fb86b70156)) (q (w 0xdbc1bd838b08a6 0xb745b8802f0866 0x33dc2c4858d1906 0x267c6e082eb05f6) (w 0x130c2ab8e2d187e 0x1260dc8379024a 0xb9a038c3051459 0x30442e3842f0a06))))))) (q (q (q (q (q (q (w 0xdee182855d00e2 0x363c2c485c11891 0x15747098e0d05c2 0x381a1bdc30506f6) (w 0x2bac3e745c1880e 0x1ade6e58cc5197a 0x37746b386a110c9 0x54c48c46a18996)) (q (w 0x2bae0dc8afe9233 0xb8c2848dab0845 0x2e94239891895ff 0x24660dc8dcb0f9e) (w 0xffc57f82a304ee 0xde4024826106f6 0xbec19d89189783 0xde41ff8aeb1782))) (q (q (w 0xbec19d86b69233 0xffc57589190b82 0xde4024837b024a 0x1ade70d85c184c2) (w 0x246617d80a71985 0x1634575c4270b65 0x130c35b82fb1c52 0x984024837b024a)) (q (w 0x138471046b78b82 0x1241bd85c10d6e 0x22ec350404984c2 0x98455e437b9712) (w 0x1a86213858e8b83 0xdee0798a6706f5 0xdea35bcc110b8d 0x329c173437b8602)))) (q (q (q (w 0x6e4024830106f6 0x54c432404986f2 0xcdc6284379903a 0xe4c022437b8676) (w 0x1c840a987189177 0x2f060d0819d00fe 0x1be261fc36708a5 0x330a63bc1e118ee)) (q (w 0x2b143014cc385f6 0x26d435585370c5a 0x1b44079842f0996 0x155c57e8e09065e) (w 0xcb466182e50986 0x1c47074ac58556 0x1c61558305151e 0x320a57ec12103a9))) (q (q (w 0x1c46c7c423065a 0x2bf2038c2ab0656 0x13846384afd8232 0xc0437c820305ca) (w 0x1241558ac500e2 0x2c92024c1b904c2 0x9845478503160e 0x2d62038cc09060a)) (q (w 0x1c2583c485027a 0xe944ba40718092 0xb1415b497592ee 0x12403880d918e3) (w 0x6e45c489a480e3 0x1f3c6f98c689b3f 0x370619d8aee9b57 0x380a6eecb8f1095))))) (q (q (q (q (w 0x6e408c8ddd06f6 0x37ce171803101e6 0x6e46d5833b1c05 0x1246f982eb05f6) (w 0xada038c07101e6 0x1c406c82e10592 0x317c59240718092 0xf9c3964df3860a)) (q (w 0x146384e0790a2 0x10cc0708c709c13 0x3564282830505ca 0x269c17282e71be6) (w 0xfdc7174c71860a 0x114c1b58367014e 0x2a4219838b11de 0xb9415b800b01c2))) (q (q (w 0x23be1f28dda8717 0x230a707c4cb099e 0x2445c84e198c3a 0x21444e888549723) (w 0xba40708a2a9c37 0x6e470c4a2b9472 0x824622838a9c33 0x31c413084c305ce)) (q (w 0x38a6092804900e2 0x28e417480dd1455 0x38ae4608e0e9457 0xbac17d8dab0676) (w 0x6e40388c711c52 0x315a70cce190092 0x27142df8255090a 0x225212ac92f1156)))) (q (q (q (w 0x832714c81d046a 0x98417282e71c12 0x132c12a8dd89c13 0x36ac19d88c104ab) (w 0x386470482eb05f6 0x1240dc807118e2 0x202c6fc885480e3 0x230426584cf07ca)) (q (w 0x207c68f88549183 0xf941f688490f56 0x28e4104899898e3 0x9b4028819e9a3f) (w 0x38263f088529bf3 0x18c44ae89551bf1 0x27426fcc08511be 0xb9c40e881905d6))) (q (q (w 0x37e40cf81ed029e 0x3e44ae8c71010a 0x237c46189e501ea 0x23060dc8e091182) (w 0x367a6b9c1e11ae5 0x299c2d788c101e6 0x78460b8d7303c6 0x1c603883010092)) (q (w 0xbac17d832d1b55 0x367e1968c849183 0xc1419585031649 0xc144d38d9f1812) (w 0xb8c1968c509bf3 0x23046ee832b1b3e 0x37e407981210232 0x314602480710372)))))) (q (q (q (q (q (w 0xb946cf87e11095 0x3826114850e9bbb 0x377270cce1b10a5 0x1c46fc8c511182) (w 0x3312628c1b90092 0xe442904ddd8fc2 0x2a3c1508b251bf3 0x22d443b4b25860a)) (q (w 0xa846348c851902 0x386c0f38d9e9c37 0x9526cfcb25151e 0xbac17d8dab0676) (w 0x1b8c46f890d1b3e 0x31441308b25117a 0x12603880490372 0x279212ac3e51c31))) (q (q (w 0x31461978b8f1bb6 0x3e46384d9f81e6 0x314446189e501ea 0xaa44cc80470372) (w 0x367c17382e50402 0x6e403880490602 0x29c00388cc8093 0x382a466c33d00e3)) (q (w 0x1c6434c518816 0xada638c00d03d6 0xcfc70142b78672 0x140462782e6990f) (w 0x367e2d38ccd0a06 0x385c233806116c9 0x24fc2058e0d1bb7 0x1da2706c12101e6)))) (q (q (q (w 0x19461f288450ca2 0x132c267846d1c1a 0xcfc70f88a50d3e 0x102c7094e0d81e6) (w 0x38b61cc8b909c37 0x114c1b2833d014d 0xa8c101850915ce 0x367c70682e505ce)) (q (w 0xe3405d4d9f8986 0x18402e8b6f0fa6 0x25d42c6829100da 0x13bc57e8c831c2e) (w 0x3cc5b9840b06ae 0x36cc0a9884480db 0x1f4e0d0819d0122 0x251419f833d19b1))) (q (q (w 0x229434f84cb08da 0x181c03689758fa6 0xbec26180f305ba 0x114a036cd9f0602) (w 0x10cc1c3850715ce 0x2dbe19e800c95cf 0xcf4662833f1ba1 0xc040368ae70816)) (q (w 0x155c6cf82fb060a 0x1240dc81250986 0x24fc6ed8a8e80db 0x157407987030816) (w 0x133c23686510242 0x387c452869f0996 0x1c0e0798261067e 0x385a627c5a7189d))))) (q (q (q (q (w 0x25d42058b730a6a 0x6e426182610aba 0xbec18082dd01e6 0x1b402481b90e06) (w 0x25d61f28cde8e07 0x33661728cc51bf6 0x1de2470c8e10fa5 0x367e42988631b7a)) (q (w 0x21143b4839f1b31 0xf941f5880b0f56 0x3d407c8d9f19be 0x2664023833f11c2) (w 0x2ff419e8cd90402 0x14946288e0b1822 0x1240dc82610aba 0xab415182e700da))) (q (q (w 0x114a07cc70305ca 0x23321cfc433070e 0x984261845306ca 0xbec3818125080e) (w 0x3e418280490602 0x185c22948cd80da 0x10cc03883870a96 0x9842ae88cd133e)) (q (w 0x1b402481250986 0xc0418282fb0e06 0x198c312406d81f2 0x152e0798c8681f3) (w 0x152a218c4311c11 0x133a2a5c0490372 0xcfc452869f0ca2 0x140c35b46178fa6)))) (q (q (q (w 0x152c17382e51c26 0xce41c58abc8a07 0x140c17382091ae6 0x1b409284c304c2) (w 0x32f21c5c0490a96 0x140e6628dcb1c5a 0x347c229836516dd 0x1946261840d080a)) (q (w 0xe7c286836b1455 0x194626186510866 0x1944281c33d0a05 0xe2c17d83050602) (w 0x155c03681b9024a 0x2ea1c5c54b0092 0x3724234805900ae 0x2a3c10e8219039e))) (q (q (w 0xf6c49f82b705c6 0x1a7c26584cf08da 0x185c19f8e1f114a 0x3cc09081190c0e) (w 0x20b415b421d84c2 0x98410e82e51c16 0xade130855d043b 0xbec180833d1bb9)) (q (w 0x1b402481b9056e 0x12602483310716 0x1b602487e10f11 0x307215bcddf1839) (w 0x10821c5c04914ce 0xe2c17d83010676 0x373c6f3870f0092 0x126024812500da)))))))))) (q (q (q (q (q (w 0x1b654782a30841 0x1e22092cce10635 0xfb4702438b87ca 0x279453d86e307d6) (w 0xfae28988bd19be 0x32ea2a5c4c31939 0x185e399833b066e 0x1cfc3ab8751160e)) (q (w 0x1c32331c0490ca3 0x14fc2588719160e 0xcdc19d8cbc8963 0xb943168dbe8d6f) (w 0x12ec26582970d56 0x225435b8775090a 0x73c6044703902e 0x29c00381cf8022))) (q (q (w 0xcdc19d800d03d6 0x1c6446a870c919b 0x12c625882851b8e 0x4f403f82851485) (w 0x12c440e877b0e62 0xd0412c87da8963 0x269c33188cd05fa 0x160c62446638aae)) (q (w 0x147c1738c090b8e 0xcdc6e745838406 0xbf41a048d59976 0x160e2c1866291c3) (w 0x54c26588c70639 0x38743a3466388e6 0x1d5c3a882350cc6 0x231e2ab80490e7e)))) (q (q (q (w 0x2e943e782350cc5 0x198e19b833b1bfe 0x31cc14b8d551b59 0x132c355862d0c02) (w 0x1c0c26186630da2 0x2e52331c557118e 0xcec64180a709ea 0x386a463c33715fe)) (q (w 0x1aac3168e1f01e6 0x160c33188c71c1e 0xd1414986068b07 0x160c10182e701e6) (w 0x1c2c53388d48b07 0x339a303c34504b2 0x3694331c727066e 0x343451048c78376))) (q (q (w 0x8d459086d70df6 0xcdc35b8ba50f9e 0x1ade1a2825904f6 0x238435b82031831) (w 0x6ec1a282590c0e 0x160e2ab80490b06 0x203235bc2c518e5 0xd0246ac763027e)) (q (w 0x8d44e446b78d6e 0x32f413d81ed11c3 0xd14515cc17174a 0x1ada57fc3370676) (w 0x194235bc3450522 0x160c6b98557088a 0x12c43814b078092 0x194457f86b715fe))))) (q (q (q (q (w 0x160c6b985570092 0x1ee4262898a8963 0x1de43ba877704f6 0x12c40da8c31068a) (w 0x130c2ab8b0715fe 0x15c2258c5831ae6 0x14fc38045839afe 0x189448e89ac8ca3)) (q (w 0xfc40dd88c28d6f 0xa1446b8b8c8e07 0x124381870a91af 0x16bc60b4703888a) (w 0x12ec30b4aff934e 0x181c5338a8f052e 0x181e055873f0eae 0xd0430bc2c5151d))) (q (q (w 0x1f6c1498291119a 0x9844d387030c0e 0x27ba303c4b10092 0x22f436587038a26) (w 0x1243aa870b0e9e 0x23341308c1a919b 0x832466c4b10c0e 0x144c57d40338066)) (q (w 0x29c1f2887713df 0xa4c5478cc518d2 0xcec19b834504f6 0x355c1a04afb84c2) (w 0x2c1e1a282770526 0x181c258826115f6 0x311c60b4607919a 0xcdc5338b6f951e)))) (q (q (w 0x2a3c1628b6e9837 0x9843038c1b13b6 0x2e92258c8cd0962 0x14fc1fe46079a82) (w 0x306e39888cd8e56 0xa5c15186071979 0x2f7a303c261151e 0x1bc44444bdf8a7e)) (w 0x4d2623c88f1116 0xc8781d6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(22,101167351849095),(23,126457931284623),(25,1035937327380496551),(27,1094498417932353582),(32,7822338328240803946633),(36,55314185995010661887107097),(49,15906463915),(54,4929195041722767182270459830059038),(56,569521333595312034896233693334),(62,100949106390483070995275783),(76,788223404620783751),(82,95668115996815),(83,1026919683100868776),(89,7379494858986439647366),(114,85837127803393394184757267),(116,1302623),(124,157783878352922),(130,842274297670213779),(133,716156463526002742),(138,101167351980179),(146,11585266932798737309746),(156,123615100178952994481725446),(157,1012654900665982928595003260938),(161,13651113095330943262770),(172,1825580289944514897476308764278790),(177,986374640459890766),(188,837756402579759239),(189,564566551012904980684949651611),(190,981886983952629915),(191,878304192523108507),(194,102266796662930),(198,121508115734677),(211,716158662482206859),(226,80273610948643),(231,41376846238571189365592172508507881606),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(235,14905419600110310195234),(236,626468390451556076598863610028),(237,873793445264703622),(238,873797843311214726),(245,107214464712872),(251,576529478961578076),(252,10847144907794660253702),(253,10847144912192706764806),(261,819750800968704134),(262,1035923583082487942),(263,55919534564749182701256838),(269,833262149740863630),(270,189339183926211121832269150240842096188705502509924383),(271,128108541313191),(276,1908921),(284,163425616307353245215308726278),(285,10994736881380184383498),(291,837765199746654346),(292,1053937981860438154),(293,579412160262253580686080598158),(298,76171477310706640390594616),(315,1507501),(326,8412728724089973784721),(330,99517682008208),(335,282270278373146871828672757766),(339,1121529911972421813),(343,1094477525197996179),(344,837769598330101906),(345,1089973376620331187),(346,1089971177462849682),(347,1121483179171127326),(352,15532680958410100195348),(356,12282405030),(380,576527279736995896),(382,133602945179801),(387,1121521114201645228),(410,32342123337914710390710289),(428,30226244894692669781499910),(442,1878064824006098994),(443,1468229558448218118),(444,9298140900131283918875),(445,8412471994168711987334),(447,126457260597382),(453,86867928817694),(462,1835103),(463,9150593983438795243670),(464,12175328519691929477130),(468,1053962723422060682),(473,1630361895557636173),(474,9298276025712023183453),(477,1067478471113531586),(478,11677712430),(501,21270163250965454466994218360239570976),(509,15034097808),(510,13577380165530235494448),(512,1522266157712302098),(513,1751962932847730706),(520,1094498968963268755),(521,133055739748507),(528,810742502202261534),(529,9298276039463032750258),(532,55617229232785142051913864),(533,76171477324292764208873657),(534,80273610948686),(536,1040455771153023127),(539,136904500150466),(547,1121521666641985730),(548,8412728728487013326993),(560,2596457946619469231782160786137102),(575,123314123386407213708361757),(576,122408351372412926619615298),(577,8634058081589755764803),(586,8412710713539151020189),(591,8412728729037172129949),(595,9335079443521531822237),(599,1135030266232520860),(600,41874454851028377850183728412334874655),(605,37782510797047329315872797),(607,10603978843),(612,579421831705618402075981856815),(620,194620672491619),(621,194621209362531),(622,194621209395299),(624,15705358563),(625,16242229475),(626,16242262243),(627,29922832695026112912244742),(628,206716776947813),(641,5132029051555356928749199692136479),(656,128108541313192),(657,13355929156955920621615),(664,9335169527061367455956),(665,7158165463545855164550),(673,309517956149306867213540851746),(675,13429788191944845393964),(677,102814941192222),(680,138554371817644),(681,130307833036972),(682,16913375436),(694,1657393389597687888),(699,63145348290971402350547985950191345693),(704,576512433309696026),(705,61147084264056980494191129919144460322),(721,511805950012342414503419297276739015213122),(722,13724936103172250435636),(724,1121529913448792245),(726,1139544311555596466),(727,623997044361362754161677336743),(728,1135043461982617785),(729,1135043461982617780),(731,940945655755223054158175608880),(736,101166345224239),(738,9298140884736309698590),(741,14020088512500852416604),(749,28455207006),(756,14351864145614343323654),(757,4722929496601989546032),(758,14499438098204019736582),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,10671513742),(765,1026944424864284875),(766,3481969),(767,1859759),(768,3547451),(769,1094477526070542490),(771,330793345231443673427520899065745379147823),(774,3481873),(775,3514641),(776,3547409),(778,15101296841),(779,8486331036855291986088),(780,3514649),(781,133597307232307),(782,9664471121),(783,3514653),(784,3547421),(785,3023135),(789,4722789838828884672526),(790,3547423),(791,14647165183078376472610),(792,28992077918),(793,1135006074023149614),(794,3187043),(795,96217939001483),(796,3186983),(799,4722911475605470371865),(801,716155913770188824),(802,599232499111764944048062873734),(804,4722789847075960176654),(806,38689463510749826800467982),(807,14315123807345938333762),(808,576529479565664350),(809,3318087),(810,16616688732438838669006218255830958086),(811,2580791),(812,4722789852024635015190),(814,1292563883072208918),(815,3547447),(816,16645005533),(817,774711505421729808),(820,86744375574962615928217629),(821,24181431293125797785845777),(822,80273610948709),(823,14942313105852063088706),(824,2028448957264014187361744988487686),(825,711649014735487006),(826,1035908187906162790),(827,15052993570294320398402),(829,1089951383434608754),(831,3187019),(833,3023183),(836,3481935),(837,3514703),(839,871556941372245885759537807384),(841,3383643),(842,15385534868678362488858),(843,626472924476854024459007885506),(844,3514715),(846,702641815480746012),(848,1094498968560877746),(849,36573806509522562973106208),(851,4722789871818260496410),(852,1116972981198831736),(854,1053922586415644778),(857,3383655),(858,35063091988392191935791142),(859,1292591920887226394),(860,3481959),(863,3383659),(864,32644945066125572801159182),(865,3481963),(870,576512433309761562),(872,1135030266030686301),(873,136355885244595),(874,1058466873409683661),(876,3383667),(877,55617118538808251510825103),(878,3449203),(880,125356607938735),(882,3023201),(883,62871522033746114272919691),(884,436899746692022286),(886,38689094629935189986861085),(888,14020102025499160502379),(889,68725987041312),(891,1612355193965133894),(892,100617260703910),(894,125358554357963),(895,837771247731761298),(896,576529479565672542),(897,111225898316020939988787217),(898,8458366497383761163935109322858522),(899,986403780672577675),(900,1414180314733232157),(905,837771247530205330),(906,5132034008455146133830219586699419),(924,684627416971264024),(942,1657384043413250121),(943,6420169582762187407393),(958,15101198429),(959,1099011913835569335),(973,127007687368839),(974,1058466873409224843),(976,101715093700662),(978,837749804301860922),(979,576527279669887032),(980,4722911475055714557977),(982,8634085096041432768608),(984,981864992377716826),(986,1008905283852796000),(988,563016481593081948),(989,1139539913039519898),(991,130307229188301),(993,23287824478),(995,4722848418613416312911),(997,466993),(999,1135006073687965820),(1001,5801308944722386373620524371927062),(1003,1094477526137757862),(1004,13873068559290258481248),(1005,16711549081),(1007,1058466873409495179),(1008,576514084926251040),(1046,1035943925054292115),(1102,1008901983707070513),(1103,1504255607157899334),(1104,1026937277300441282),(1105,11142049619144025038865),(1106,3383583),(1107,13651113095330943262802),(1108,1117019166458323040),(1109,3449209),(1110,3088753),(1111,125358017364121),(1112,12550660243),(1113,13909268387536241344526),(1114,206716307144807),(1115,8486484160886587252763),(1116,128654538793098),(1117,92369178402950),(1118,27717009502),(1119,9335151508264073208012),(1120,623996742129714172080839524446),(1121,576514084926259232),(1122,3383611),(1123,6346436645264831029279),(1124,711647912471961630),(1125,2028448957264014187371642338213922),(1126,7464506133608252709607241985425424),(1127,1090000867967975594),(1128,133605428519114),(1129,8633918497494601515146),(1130,8043618171433854951451),(1131,4722834908913240236049),(1132,133605830647955),(1133,11142297321521979711530),(1134,37782879826509344557883406),(1135,28723642462),(1136,38689574254270711222100006),(1137,225322920576877649162462814222),(1138,10551947470165694996494),(1139,11142315338119512449038),(1140,747772005199160331514836926478),(1141,8965991420966902775942),(1142,100615985512590),(1143,1134992874514653265),(1144,1711436585998581813),(1145,1657391190573965353),(1146,10551974489564368805902),(1147,11179150264627227738126),(1148,10551947470165694996502),(1149,1053958323832209555),(1150,8412728728488691384474),(1151,1139547611231568050),(1152,1292559484488826894),(1153,37782916796577929243131933),(1154,10671571097),(1155,10671562894),(1156,76171477058551796274004120),(1157,86871955701790),(1158,3514721),(1159,4722848418062922276878),(1160,125909182128248),(1161,232756908816962640674497576974),(1162,3449143),(1163,2596388618048149606709343794995214),(1164,76171292780263892996948136),(1165,28413151371721600143802394),(1166,3416379),(1167,2580767),(1168,3121499),(1169,1134987379708313724),(1170,1008886590141939808),(1171,6862904954082770862138),(1172,1135009372759793820),(1173,1135009373028253852),(1174,15101239504),(1175,28186771550),(1176,38689205256349839109177376),(1177,9335079445721964413122),(1178,3481903),(1179,837748699420827695),(1180,133605831188693),(1181,64080595611984007657504902),(1182,14094508182),(1183,14765744323),(1184,125359426732182),(1185,69292378558581835830669463462978478111),(1186,16980418780),(1187,9335065931623943520450),(1188,232749654376493142173167067150),(1189,1139544860908986573),(1190,6715398548333900587023),(1191,1507377),(1192,819735405792378934),(1193,38689426680315922522431502),(1194,3547439),(1195,819741997224288271),(1196,76472970792326687394119834),(1197,3416445),(1198,3514655),(1199,87421241925767),(1200,954862087452139666),(1201,9335065932174168965274),(1202,87421711753363),(1203,102815008759955),(1204,16309330098),(1205,873791246241448070),(1206,87421510361227),(1207,842260551895662682),(1208,842269348257251467),(1209,1597590),(1210,544988887534657568),(1211,120410617782426),(1212,2176963526167573512214),(1213,1139547611231699122),(1214,14698143891),(1215,3383631),(1216,2892111),(1217,316941969976585266140543500302),(1218,3416411),(1219,1134993976173994014),(1220,2744607),(1221,4722929491653247500336),(1222,138555109933185),(1223,16644833409),(1224,95668115595310),(1225,1612355193964904486),(1226,136350046027871),(1227,10671538203),(1228,824241204979908742),(1229,8080597228530393317516),(1230,8265123215508995563547),(1231,16309330130),(1232,232747236229651964539936358414),(1233,8486340030308973068315),(1234,4722789838828884639758),(1235,16711983288),(1236,16913375441),(1237,806231205188165770),(1238,1414189110826229786),(1239,1116994424628682904),(1240,3039547),(1241,8486484158686758821927),(1242,1094498968359362743),(1243,1135009373095297180),(1244,1026944423790395545),(1245,86441553675596823252877329),(1246,3121529),(1247,93698650796002461044006934),(1248,123709823754385),(1249,2028404384168011861222355525255174),(1250,576527280542302264),(1251,9298275992726473170974),(1252,4722789847626051567654),(1253,3088755),(1254,11142315338119445266446),(1255,92368641532038),(1256,563016481593081912),(1257,13651153631026661179442),(1258,93698170950993854387904562),(1259,15369437304),(1260,9298167940976341516444),(1261,138550948733084),(1262,9150639005139001606187),(1263,11437499272096421175334),(1264,11142189231282564939793),(1265,11142297321521979711502),(1266,576514084926357536),(1267,13208332681418425950255),(1268,3121467),(1269,8670987649669068832938),(1270,8264857500385557954656),(1271,4722911475055714762800),(1272,1693423836756500536),(1273,139104060407925),(1274,2176968032516785356826),(1275,13651108582383788974135),(1276,94018915745931),(1277,11476918411),(1278,138555110105300),(1279,128657558593683),(1280,990912328639144083),(1281,76473561164708137047490754),(1282,1414193508872806426),(1283,109411771653779054783848495),(1284,3984978645767281827866),(1285,3416427),(1286,8670987648569556943002),(1287,576512433309761578),(1288,14698438810),(1289,599232499111764944048062873743),(1290,1135040155125456974),(1291,936859235224002700),(1292,1693419987257778232),(1293,208915598762076),(1294,120407194837142),(1295,133605361270938),(1296,1657393389530382384),(1297,3449191),(1298,8412728729038447247554),(1299,1026942225169875094),(1300,125359158337730),(1301,2698708704225926717034452153248480845621870639),(1302,116010826260658),(1303,125359426732226),(1304,104576031414278396255133725),(1305,38690238458685343312314418),(1306,116009148268691),(1307,102815746965555),(1308,8929061901822569136274),(1309,1914089222441615402),(1310,981864992377716831),(1311,8634067138824709439682),(1312,15369715807),(1313,3947868970543292301326),(1314,10671472667),(1315,10670530575),(1316,1482928),(1317,12148129936),(1318,1630371791766306890),(1319,15906717900),(1320,86441664356061815668711446),(1321,5756068777307792465944),(1322,62871522110316104501043340),(1323,9335174031210079281335),(1324,1504255607157899278),(1325,120407194837134),(1326,950360688727310483),(1327,4722789838828884672534),(1328,15637872809),(1329,1657384043480358991),(1330,106390194929471083222999072),(1331,12349415569),(1332,1035925232752582790),(1333,14094483479),(1334,27918336094),(1335,4722929486155688968221),(1336,316950432973840415854866948125),(1337,25569525854),(1338,4722929496601989464156),(1339,11812544649),(1340,1855553423610380396),(1341,66528238952542),(1342,6510313551),(1343,38689094629935189449990173),(1344,4722803383716721328160),(1345,4722789853673566847002),(1346,1585320401323024416),(1347,10671538315),(1348,1441849),(1349,1950088878576943126),(1350,12987084341976450695247),(1351,8486331036855090659496),(1352,576529478290464848),(1353,1058469622188753101),(1354,1139547611231781084),(1355,990879339733221515),(1356,15101296721),(1357,12765561280205473407007),(1358,74961665912330613857763511),(1359,104576695564619044209549341),(1360,109416789780675346681192522),(1361,10551893412126692425745),(1362,9298276039463033012434),(1363,66498742214450520209424524),(1364,134156726722611),(1365,123708816728209),(1366,15975303723791711125518),(1367,2914918847062709837841),(1368,65893320141506466781773968),(1369,990912328639324365),(1370,133053122240658),(1371,82209907469565501607387150),(1372,10671472663),(1373,226507516346448),(1374,101166748074128),(1375,8929264565456209174663),(1376,563008784273490000),(1377,13577366647034503503951),(1378,343045005923507239738332630102115289923615),(1379,120960977551387),(1380,12765709898993713274909),(1381,1089973926376136850),(1382,14094033031),(1383,1765467133854670854),(1384,8929066404872709161106),(1385,96217939026059),(1386,86441664338046867269173273),(1387,827042477460491789297842208840),(1388,1139547061408858332),(1389,94909679945352030904270907),(1390,1711436585998639196),(1391,626472622208469602208008650905),(1392,12766097243746845032539),(1393,120960977158219),(1394,623996742166823858302160109778),(1395,626472622245376600603949727894),(1396,16309305557),(1397,138555110105268),(1398,130306826453197),(1399,1026915284316037259),(1400,9335169527060293624013),(1401,127007687123079),(1402,6775141880085588885621298107613254),(1403,1139536065151606978),(1404,9335174031210213761218),(1405,41210733279158480550413568650129424431),(1406,124806851911818),(1407,623997044361362731071933178036),(1408,6715326495144419672203),(1409,9335174031210347692209),(1410,10671595667),(1411,5111768928499411287047854225588369),(1412,68916852301775236653883546),(1413,5132063721132041249219137427275970),(1414,8265136760399987286172),(1415,819750800968704143),(1416,125359158288584),(1417,38689094629935189449990175),(1418,819754099772031030),(1419,486445940870864928),(1420,133055538421906),(1421,38689463587335211869143072),(1422,1139505275000307742),(1423,9335079445721091997890),(1424,130873009199293903900368938),(1425,139103322202320),(1426,623997044361362731621621809320),(1427,9335174022963675136194),(1428,1612413468148555814),(1429,309521584144417456451582492706),(1430,104575551798932480008347677),(1431,6715331001493094449206),(1432,309521583849251543470790049826),(1433,10671472775),(1434,1058448728715903115),(1435,123615100291544634567647238),(1436,122407096840658888262115334),(1437,986403780672577695),(1438,11812544665),(1439,133606435250389),(1440,6899902026121131114550),(1441,981870484633411611),(1442,11342651537),(1443,100066833702966),(1444,601707171482019217629267410998),(1445,102816552386614),(1446,100062068351030),(1447,1360112928807854094),(1448,101716369547318),(1449,10551947455322220896270),(1450,12349415561),(1451,711654512695975969),(1452,4612167954169011232794),(1453,1360178899908419598),(1454,3732416491815380238939521087168526),(1455,7158165463547197513866),(1456,1950085030084952078),(1457,1026941125658214554),(1458,873796744135131270),(1459,120407194714251),(1460,8966135548799832473746),(1461,87421711663243),(1462,8486511180284925698087),(1463,599232499111769452597506064552),(1464,126457931284614),(1465,133605831172274),(1466,133605831172277),(1467,8966135553747634798738),(1468,16617053857906804222948496783427518481),(1469,8929066404873044705419),(1470,9335174031210683580598),(1471,1040432681274695830),(1472,981872140075745370),(1473,8634085135073625366571),(1474,711647911263723535),(1475,129207649484896),(1476,86871082655759),(1477,2039903),(1478,13577380156182440050705),(1479,38689094571364202219560982),(1480,3579024175355299889183),(1481,1058469622188712090),(1482,134156727894235),(1483,837756402579128347),(1484,106390195055573523063111709),(1485,6789163014883785252999),(1486,1089970077414260850),(1487,1026919682966675591),(1488,68915929865480813361356946),(1489,128655344099466),(1490,837768498281513018),(1491,986391134678106271),(1492,96217938968711),(1493,120407194804371),(1494,9298276039463032791218),(1495,1099011914909311147),(1496,100616455315603),(1497,1135030815786868892),(1498,8264857502583775559738),(1499,599219503048415525505760116879),(1500,54408008319311827923263546),(1501,73450028905343130795131018),(1502,12282224782),(1503,1099011912761753775),(1504,5801308944721869864786460504481814),(1505,614085967153677263139039805575),(1506,115460466196614),(1507,2535600817310809674953263623241762),(1508,100949253964441708053258310),(1509,827014675118119710667733123086),(1510,1094501163355758726),(1511,788217355763310608),(1512,96217939001479),(1513,1053962719663906954),(1514,986391134476787871),(1515,824246152782233734),(1516,100617260753031),(1517,102815814115470),(1518,824246152782291087),(1519,8929278042715825545325),(1520,9298248963432396005392),(1521,8486321992267675230262),(1522,53199082445646305766228104),(1523,435806883505464542524366454919),(1524,73146911988708436817862795),(1525,123707272921142),(1526,1582191371073917348503010435743750),(1527,11745353863),(1528,6789199049178161004692),(1529,878300895263449260),(1530,1135028616763613340),(1531,16711549097),(1532,1053929182612791326),(1533,127004197077022),(1534,1121530463070388391),(1535,208915598835820),(1536,134705611301043),(1537,7490215850328657715346),(1538,8043492043707663343646),(1539,104576031423286146071388186),(1540,136901480038566),(1541,12282364073),(1542,12282355881),(1543,101167352037535),(1544,134704335896755),(1545,14295900304),(1546,9298212923638247186507),(1547,8929061902373466046630),(1548,101167352037529),(1549,7464550726651088233947452372549648),(1550,92369581219870),(1551,819754100107386934),(1552,8412728727937257545882),(1553,1026944424931451074),(1554,123707272380440),(1555,86441664446142054620454934),(1556,87421443252359),(1557,15033810990),(1558,1053963273782313164),(1559,136355885252795),(1560,9298167906338033598497),(1561,73146875099735434166681735),(1562,70729023428980979499384970),(1563,16712007861),(1564,6715331001493094588470),(1565,120406858768467),(1566,13208386729564038815782),(1567,1117015866649149592),(1568,1134986279256858705),(1569,702640713217220636),(1570,12282405014),(1571,940910601112802831001996697702),(1572,1044962122310926487),(1573,100615985537171),(1574,9187577528183787217063),(1575,1139547611231699095),(1576,8966153568146010071190),(1577,9187577528183787217046),(1578,15100256337),(1579,1135043460975263849),(1580,1099011915244781735),(1581,123154966773841),(1582,96217938968721),(1583,9187523484988258820246),(1584,788216804329463838),(1585,1117025763930816617),(1586,1117021365884239977),(1587,8486529193589360418918),(1588,1116991675178483832),(1589,13087727775),(1590,63140926257734355521085995869398171682),(1591,13355924648408021327914),(1592,1026919682631073959),(1593,101167352135833),(1594,5111781294903814681999943140704350),(1595,76171477315285562537951401),(1596,1026944424931246237),(1597,111225898316020938780835857),(1598,73450729886136926427553966),(1599,1135043461781430389),(1600,76171477310752275358351477),(1601,124806650757288),(1602,8412557571359201657000),(1603,6789108968389319221384),(1604,8412526040113757872262),(1605,9150566931049000927325),(1606,8929206002164486258781),(1607,12349464745),(1608,9150404784419448447030),(1609,15705333935),(1610,13872528070710125191224),(1611,990912328102273181),(1612,6641625098238087536670),(1613,842274295992426526),(1614,123157852962846),(1615,1058466323049701515),(1616,101167352135827),(1617,68915671629080378624761991),(1618,102815612780574),(1619,12349415591),(1620,68915929883495761760870546),(1621,711647909250457630),(1622,120410617364555),(1623,69823878640316744065187990),(1624,601692661014597149105536589850),(1625,9298280542513239851177),(1626,1121530463204958380),(1627,11437499272096421175318),(1628,133605361016971),(1629,810742502202212376),(1630,1053941280395296874),(1631,316941063171481532383222816785),(1632,1026919682631098536),(1633,9298253489576172994732),(1634,98967590600782),(1635,1035927975088218151),(1636,708167594684214036332414230542),(1637,38884340828268089537329373087879389198),(1638,1139547611231748280),(1639,1008926170479853643),(1640,16980418618),(1641,1089933785140699151),(1642,8633913996085943459883),(1643,8264979081079198007328),(1645,1008905284121591904),(1646,702645114417979425),(1647,544988887534665760),(1648,711654509138894875),(1649,6862891406993494630427),(1650,1008885483583037465),(1652,8486529193589024817254),(1653,1035926881885814886),(1654,225322920576877649162462814225),(1655,9150620988537844391975),(1656,1094500068474699926),(1657,28455182430),(1658,86441664356074460052430873),(1659,138555110105273),(1660,87421510344839),(1661,10671571079),(1662,14905496164052754554914),(1663,1008859096243494927),(1664,8634112112688173015079),(1665,13356005718149585920047),(1666,138555110088899),(1667,4612167955269865046033),(1668,47524647472956074956047890093449797664),(1669,222109000056931),(1671,123315045737123898500644930),(1672,123314898185690955624579138),(1673,123617129618052973334986786),(1674,12766061180315008196639),(1675,13208413748962376736815),(1676,96217939001489),(1677,1914089222441812010),(1678,106390084249006641770659857),(1679,73148535320217264954949770),(1680,252561531298705554139634548742),(1681,87421711687819),(1682,117570471193471488694116358),(1683,563008783870836778),(1684,63145347830456800377844449370605707290),(1685,792729753094307879),(1686,28411933665912711857487886),(1687,24764194910),(1688,117570471175457090184601610),(1689,1693488158186725432),(1690,38689094571355955815202833),(1691,32644945142697762320932890),(1692,11437526291494759424041),(1693,6288294709540321106910483858055195),(1694,2028404386284037923464322595741730),(1695,14020102025498824810587),(1696,4722848419710780194863),(1697,1360165705768886310),(1698,13577366647032892481553),(1699,9187505493131415535773),(1700,9335174031210683621558),(1701,549957784193497929607120731413282958934050),(1702,1360188245690073102),(1703,122406174417886809864421391),(1704,950361788171845811),(1705,1089998668676251814),(1706,1414189110826254383),(1708,623997044361362754161677328551),(1709,13208337187768711635017),(1710,86441553765684210439553055),(1711,73146875104243433854066857),(1712,9187505493132220842129),(1713,9335174022963675021457),(1714,15369650290),(1715,9298140877039728304144),(1716,8412557569709464420506),(1717,309517351944682983435171766286),(1718,38689094625413994817773590),(1719,806214708352213018),(1720,981870485908709403),(1721,8929264565456276480169),(1722,4722848419710780170266),(1723,8633724794875492786192),(1724,101167351930931),(1725,15827716260403152658446),(1726,6863008500583537827867),(1728,4722884448507799199770),(1729,6789163011584847675537),(1730,8154397742011788673160),(1731,128651249950798),(1732,68916483330841323259461772),(1733,8412526040113757782044),(1734,122407096840672632358789126),(1735,76171477315259723813372072),(1736,32342344752912628957028366),(1737,6862891410292029530143),(1738,108203104088588605979025455),(1739,1053900590075338767),(1741,5801348558803643785044937996484655),(1742,6862999540671202861114),(1743,41210489820901970435092231805936599071),(1744,16980402344),(1745,1139547610560651491),(1746,702640713216827423),(1747,139104865288312),(1748,8782674590958385179438610970263566),(1749,623996742129682639735615111224),(1751,6862837367096501084191),(1752,554640663541524446173131571247),(1753,837756396002205711),(1754,111230473275186604052709406),(1755,5111627781571352946620957666295822),(1756,79170072092719),(1757,539789009958180624066190499854),(1760,125355601141899),(1761,8264843959342521901073),(1762,6862891436128740794384),(1763,56220806644776541534543899),(1765,981883686357368922),(1766,702645111263338527),(1767,711654513232846881),(1769,9150566947541339070491),(1770,810742502202146832),(1771,54408008319310178454085665),(1772,9298275991627162722397),(1775,16711491729),(1776,9298280512273448837289),(1777,702611574883606555),(1778,708177870553815886262413033503),(1780,711652313672720417),(1781,981863889644150799),(1782,11142815284410213326886),(1783,138554169466958),(1784,702645111263707169),(1785,9298280542513306984598),(1786,1089973376754573478),(1787,14020660531776807731278),(1788,15638249640),(1789,6789212565475876470904),(1790,1089965679099224178),(1791,119858043002970),(1792,76473745663674068514472104),(1793,3772919422484454633838669965025302),(1795,1089950282312065105),(1800,127007687237782),(1801,1040446974993031318),(1802,1121530463070388392),(1804,9298276038904417730616),(1808,1135043461848514770),(1809,41875611074656551368157633697732034657),(1810,1058470721767563474),(1811,9298276039462563029170),(1812,9298212957725321977899),(1813,9297861645066738319392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576101,get4 s2576101 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576101 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c36b83f11441 0x307413d82931642 0x29a66cc235068a 0x31cc17e82e70406) (w 0x33643cc4ce78226 0x12c43c185570f26 0x18046bc8d5499b3 0x1d642428a1b0df6)) (q (w 0x1cd42ab879319b2 0x12c43c187990092 0x1c0c57d870e99b3 0x11143cb88bd0d96) (w 0x33643c880490e6a 0x2c1c3874afb8962 0x1e5c45e86cb0e06 0x1cd41308afb088a))) (q (q (w 0x12c466c87910092 0x11444ed85208e07 0x173c3cb85950b8e 0x2bec3ac84850f72) (w 0x1c0c3ca88bd0dea 0x12c439a879919b2 0xcec65d44518092 0x1144181830105f6)) (q (w 0x388c3a344b18092 0x1d443dc87531962 0x12ec09e82971aea 0x12c46e68733090a) (w 0x1cd439f87570eaa 0x1242288303060a 0x1d12258c33f08a3 0x237c4ae819f0122)))) (q (q (q (w 0x12c4399813d1b9a 0x12ee024873f0e6a 0x14861818b030fb5 0x14846cf811318a1) (w 0x99a290c3030aae 0xc7c3338935129e 0x31cc173829703da 0x98429089dd0226)) (q (w 0x111440d8779027a 0x11143bc81b50606 0xc7e09e862a84cf 0x114425d84b104cd) (w 0x80c205850284cf 0x44c17e82e71c26 0x66c54145038606 0xa5c0f6823504da))) (q (q (w 0x255417282e71b36 0x237c31880f312ba 0x155c28145219c06 0xfaa281c4510976) (w 0xc6c4d1813d0eca 0x18c4371860109d2 0x18ae2ba85c9117a 0x204440383eb1029)) (q (w 0x140c63982970c56 0x12ec18184b10b92 0x99e13384510aea 0xce4281c2931b15) (w 0x36941a282770ee2 0x1144133862b836a 0x99e25d83030962 0xc0c6b984451b4d))))) (q (q (q (q (w 0x294447c876a8e07 0xc0c258852093b7 0x1c0a290c5570976 0x1c0e22884bb04ce) (w 0x99c10ec3030439 0x157422887030976 0x202a381c2610e06 0x1486381852112ea)) (q (w 0x99c290821d0975 0x9842ae421d88a2 0x18ac290821d04cf 0x12ec18184b108a2) (w 0x148622284ba843b 0x18ae181833d19cd 0x14843cb89750f11 0xce464c4521843a))) (q (q (w 0x1482381c345067a 0xc0c10e870316ae 0x87622884b10976 0x1a3c3a24451865e) (w 0x1d5c45e869f065e 0x29d2258c21d0092 0x376450d44bb8a7e 0x224c45e86f5065e)) (q (w 0x12c42ab84451136 0x31f41a24521843a 0x12c4181852104c2 0x16bc60c468f843a) (w 0x9844d38b2503c2 0x214a381c21d0606 0x1c0c6ec8a8107ca 0x12c410e832f0d1e)))) (q (q (q (w 0xcbc6e644b18a42 0xcb46f08d8a8a43 0xcbc4d387db0656 0xcbc3bc468f8606) (w 0x6d4290868f0e07 0x2d72258c21d0962 0x31dc65d452180fe 0x1a3e155832b065a)) (q (w 0x1a3a4bac7b90ea5 0x1ccc2428975158a 0x16d410e826108a2 0x12625880490eae) (w 0x12602484511b99 0x1f5c19585090845 0xcbc71544518556 0x23dc13444b1843a))) (q (q (w 0x1a3e3b88d8a8a13 0x874258832f16ad 0xcac19685028faf 0xcbc281c771068a) (w 0xc0c25881b50fae 0x874198821d0092 0x6a2024c21d0a96 0x1214621421d823e)) (q (w 0x86460744b19882 0x9840248345157a 0x91e4fd82468a97 0x6b40ae802d0a65) (w 0x17f46a247d78352 0x47c4b987d691ef 0xa4c0f547d79896 0x27ee04a8b6692eb)))))) (q (q (q (q (q (w 0x2ef2528c59714f5 0x29f46f84ac597ba 0x4545624afb93ca 0x26622a5c54b0092) (w 0x312c5eb4b25805a 0x57410e4b678092 0x2b342038bc2843b 0xc1418182fb0986)) (q (w 0x2d9c08d81ad0602 0x46e024854b043a 0x10cc1cf850b0d41 0x1dd45038768843b) (w 0x335c40d46a18ed6 0x5c44cf8cf096cf 0x161c2874bc38816 0x2f7602c80a28b0f))) (q (q (w 0x2f740028bbb0f35 0x47c0d481ad00b2 0x303e08d804904c2 0x3066002820d1761) (w 0x2b32620c0590301 0x6044cc8c438816 0x47c0d481ad00b2 0x98408d8c0f1832)) (q (w 0x46e2a583010092 0x2dc05e838f0089 0x103c10e8bb0808b 0x130c08f8ac5055a) (w 0x46c2a583050606 0x3064562421d8092 0x124130811b043a 0x6b208dc54b0602)))) (q (q (q (w 0x87608f81a917ba 0x124130838f957e 0x284c0d64c0f8236 0x303c628c11f1832) (w 0x152c180804904c2 0x312c5624c0f8236 0x386412a89829933 0x1b4406f843306de)) (q (w 0x6a40d6897d00ee 0x303c64c811f158a 0x152c17583050236 0x1cb208dc0490986) (w 0x434321425599a6 0x190e0e38cfc8a97 0x2f224c1c87718cd 0xbfc62f4bc9897a))) (q (q (w 0x303e0f08cb285ff 0xff225cc4b914c9 0x12dc68e43fd8bc6 0x2f1e0e68bc694cb) (w 0xcd262fc1cb1a79 0x371c65543358366 0x2c265088b0898cf 0x2e3a32ac1cb0ca9)) (q (w 0x12dc48b4b8f8982 0x92e0ef824a922f 0x35622d7c9a70b5d 0x130469a4cb3934e) (w 0x160e2ee858299a7 0x250a2d1c4e90b45 0x179425c44b7896e 0x250e2f08d3e8973))))) (q (q (q (q (w 0x22fa603c4bd180d 0x13b45e348bf8b56 0x2c6e2f38b1a978f 0x245a4c5c5df1315) (w 0x152438a4917836a 0x12f625e8cbe8e2b 0x6b225bc5e1096d 0x2ede45881a9176e)) (q (w 0x46a65fcb191599 0x2ede024811f176e 0xaac172832d1985 0x12408d811f176e) (w 0x1c640e1873e8237 0x302e1498c0a976f 0x314450983010229 0x42509c11f035a))) (q (q (w 0x302c181839f06d6 0x2f7408a80df067a 0xcc45098abf1a3e 0x6a40d680590672) (w 0x4545924bdd823e 0x47c0d481ad00b2 0x2c9619f8180822b 0x1644cc8acd0816)) (q (w 0x314608f81a9035a 0x31442078ae71831 0xc0408f8bdd0662 0xc145eec1150606) (w 0x130c024811b022a 0x14fc436404984c2 0x2e1e5c3886c8237 0x119c23182ad1805)))) (q (q (q (w 0x2e343c44c038b26 0x1caa66bc70f1956 0xc7466cc235050a 0x249267ec625123a) (w 0x24d44734d0d9a46 0x206444c889119e6 0x347e51088169a3b 0x315a69ac1490ef5)) (q (w 0x1c3269ec2f913a2 0x1b443dc4d3f836e 0x3516438886f10e6 0x1cd26abc1531485) (w 0x6c43bd4a5394a6 0xcac6344d598f32 0xcac5ce4d75865a 0xcdc66d4d79865a))) (q (q (w 0x362e19b8c689aff 0x366e3bc8d998676 0x34fe52981b11a7d 0x37ec003800d039d) (w 0x16d41958de103d6 0x73e12c8305134e 0xff24b1c48f12c5 0x31ec3a24d9f8a7e)) (q (w 0x237263dc70b0e9e 0x114463e4da587d2 0x31f60a48b5888a3 0x19ba50bca1714a9) (w 0x12262e881d70912 0x22b61fe88ad1169 0x21cc4378a5110d5 0xbe469e8c6294a3))))))) (q (q (q (q (q (q (w 0x1c8c6e1878c94ab 0xa246c54c6396ae 0x1caa69ec3450516 0x335c29f8b5d00fe) (w 0x362e45e86cb0ade 0x36b639785210f2d 0x36f639485210f21 0x362c29f8c0b1979)) (q (w 0x22f4365851307fa 0x302c2908c1a9b17 0x9ec6c587cf0f32 0x29ea60dc8bd0d96) (w 0x1d5a5efc3fd17be 0x311c60d8bdf1ab2 0x1b2c196832b04f6 0x36b25efc8bd0dea))) (q (q (w 0x1de43cb8c0b0362 0x4545ef87551aea 0x17aa5efc34304f6 0x1f94289853f0b2e) (w 0x1fa43f587e30fce 0x17ac1978bde8bd7 0x1bc443647e384f6 0xd62378c86f10e6)) (q (w 0x19421acc4fb0046 0x1f3c328ccbd1902 0x29241a2832d0602 0x2445ae47e38fc6) (w 0x1fae423878d0fcb 0x2d7428986cb19ad 0x9ec6de8dad117a 0x2bc09485be97bf)))) (q (q (q (w 0x18b430888ab0342 0xfa45c686d70d9e 0x18460d8876c8253 0x1243a48c9d0fd6) (w 0x10d437e46cf865e 0x11b429e84d30a76 0x1fae2cb87b90b9a 0x1fac3bb81b10f29)) (q (w 0x2f7c1348d590456 0x2af45c48c7b03c6 0x1bd4365827b09c6 0x4542ed8935117a) (w 0x33140d887e48fd7 0x302c2818c9b1976 0x1de2281c32f0656 0x2f7c3aa87970362))) (q (q (w 0x9dc2818b890fd6 0x9ec08a86cf065e 0x1cba281c3450fc6 0xcb463a46cf836e) (w 0xef428182fb0602 0x1f8e19584228a07 0xd123f5c2850e51 0xaac1968cc308a2)) (q (w 0x367c65e44518a06 0x140e145827b1306 0xcb445e86cb0656 0xa846544bdf868a) (w 0x13ec0f682e30552 0x22544478c5709ae 0x288c44c88871086 0xc8c23442a9925e))))) (q (q (q (q (w 0x7f42368c8b05c6 0xe541978d751436 0x223444984d7149a 0x11441548bdf112e) (w 0x29b450588bd0dea 0x140e14485028553 0x32042dd851319d5 0xbac45e86e3065a)) (q (w 0x35d4154830105f6 0x1f8a154c2a90602 0x156427082a90556 0x12452842a988a2) (w 0x35d4155827b0bd6 0xb9c1a28219087e 0xaa41818c730226 0x144c26b86b488a3))) (q (q (w 0x2e746408c8510ee 0xcb40fe8c69197a 0x7b4150829708a2 0x31cc155811305ce) (w 0x10a2228c2a90606 0xb9c10c820d004e 0x15641a283030226 0x41419782a108a2)) (q (w 0x416154830318e6 0xa8660b821916dd 0xd1415081e10c2d 0x18cc69785028553) (w 0x7a4370442984c2 0x114608282a90852 0x224c3978d0710a5 0x9ec14784511136)))) (q (q (q (w 0xaa61a281050552 0xaa4228c2eb14a9 0x106c2ce88ca8a07 0x14542e885cd0766) (w 0x220441e87c90a2e 0x1bd412684d70a7e 0xece67986c3117a 0x2b0427c83cb10a5)) (q (w 0x1ae436185290766 0x31a4679853f09ae 0x225c44d888d1126 0xaa417d83010a06) (w 0x14fc4a783fc8553 0x38a44a78b208767 0x128c1a043cb903a 0xf6c2698259145e))) (q (q (w 0x20dc43d827b0ae6 0x181a20dc04910da 0xd1412c841b03c2 0x18c428983cb0766) (w 0x1e621e5c8bd0d96 0x1d5c079811f1376 0xbf439882e510ca 0x10a414782a316ea)) (q (w 0x18b41a2881d09c2 0x26ec3c9441b8c62 0x217c3a880f3023e 0x2dd417e88cd05ca) (w 0x9ec214828f0546 0xecc1a2881709c2 0x1b2c1e583bd0836 0x41431888bd0c5a)))))) (q (q (q (q (q (w 0x8d459043b38552 0x47c4dd87908797 0xb9442e874f01e6 0xa8c5ba82fd0e52) (w 0xf2c1de8983051e 0x18c41a2862d04f6 0x13841d988151112 0x2e5217ec2a9020a)) (q (w 0x173442e83b38b2a 0xef220dc5d108f6 0xcec66d44298796 0xbf417587a68a07) (w 0x1dcc19d8ce88a2b 0x14fc45e86f50836 0x145444788771112 0xc0417d82a909c2))) (q (q (w 0xecc64542fd85fa 0x10a21d9c5d10b9a 0x18c41a28d3d04f6 0xcec634441b9036) (w 0x106c214c2fb0602 0x14fc45e86f50766 0x1e5a1d9c89b1126 0x106e03b807f177a)) (q (w 0x138415482fd0765 0x156454742a9820a 0x96410c8341058a 0x41415483451bea) (w 0x9dc525834085fb 0xbf41d9c559160e 0x122217ec2a9020a 0x14642cf85a11656)))) (q (q (q (w 0x1bd417c89c50a36 0x1dcc675824d117a 0x1e9c3de883110ea 0xc6c5548b2c8913) (w 0x28ba28ac8c50d26 0x167620585179526 0xc0417d82eb0911 0xa5c384448985fa)) (q (w 0x12243d3888e8b77 0x357a17ec2fd05d6 0x1564150448983c2 0xaa417e8345066e) (w 0xa82228c451020a 0x2ab436b45eb866e 0x181e0798b8d036e 0x86414982e70e32))) (q (q (w 0x202c3c18db30a26 0x9ec40a873f174a 0x336c1498c5a8c2f 0x216c68a853a8c67) (w 0x128c51784ef0f1e 0x18cc269846d0922 0xff411583db0a7a 0x17f459089850ae6)) (q (w 0x144c679863114da 0x9ec19b81150092 0xe5403246b5868a 0xf54115813700ce) (w 0x1a2418c831b015a 0x1894314891d0c1a 0x2d941f481b70342 0x29414b80f30242))))) (q (q (q (q (w 0xa4c17182e70e52 0x33ac3c880910432 0x185c35a874f109a 0x9ec19b8115077a) (w 0x10fc66d4067868a 0x2b608982e70432 0xd1413b833700ce 0x33aa033c3bd0092)) (q (w 0xbac3d381138676 0xbf4033830105f6 0xaa422885591a0a 0x181c3984067820a) (w 0x864149875705ce 0x9ec04887cf015a 0xd1413b8799066e 0x2462303c049022a))) (q (q (w 0x181c306c3010676 0x19c4438c5710aa 0xbf42288559077a 0x2445ad40678552) (w 0xd143cb8df504f6 0x214c67989351426 0xaa444d8559077a 0x67a17ec067020a)) (q (w 0x1e5c09e80910362 0xbf418187551426 0x1de44298559077a 0x206c318862d0552) (w 0xd1217ec067020a 0xbf42148d3d0bd6 0x60217ec067020a 0x3064214c1a9150e)))) (q (q (q (w 0x16ec3824451823e 0x6c46ae8625123a 0x218c0a484510f2e 0xc042ce87551916) (w 0x220c3bc83b30606 0x214c44d881b107e 0x15641de804910e2 0x19c08282a905fa)) (q (w 0x1cbc0db8520820b 0x31a405682930eaa 0x9dc3cb833704f6 0x18340248115068a) (w 0xbf42ac83bd020a 0x19e15480671106 0x32ac3878d070f11 0x1bd437841058f26))) (q (q (w 0x274468e42a9917a 0x414316819f18ce 0x369217ecb890c62 0x4f466943b3850a) (w 0x1dec42a87990e62 0x35ca17ec2fd103a 0xcac6c744518602 0x16ee2ab82ab18ee)) (q (w 0x11b4368839511a1 0x4f429f8b591412 0x1db4407878d10da 0x1e241f48db68bd7) (w 0x2e243c98cab0e1e 0x217c23d87048c0f 0x4f466589ad052e 0x18366648625123a)))))))) (q (q (q (q (q (q (q (w 0x18343ba853f0d41 0x183666486251416 0x31f230bc13d0635 0x1e4c3ac878b08f6) (w 0x141c21946a18f06 0x10ac16e85890d6b 0x312465742dd9c4e 0x2af40f18203044a)) (q (w 0x1942215c34504b2 0xd1412c842b1816 0x19c2ab84e50656 0x1f3c149842a8ca3) (w 0x155c19584e50ca2 0x19461a2825900ce 0x1b863c188e10f25 0x1cfc6d981b116b9))) (q (q (w 0x365c13546f18ec6 0x1dda1e5c9550796 0x18c23f1c7530362 0xef437086f10796) (w 0x7b41628c730aae 0x9643288df50682 0x19c08a834504f6 0x41608287988797)) (q (w 0x19461e583011181 0x2b145d880df1c21 0x2afc08f81a9043a 0x41469f82fc8dc3) (w 0x14fc4e38700820b 0xbf63cc87930f2a 0x2e9409e80911485 0xa443478cbd198a)))) (q (q (q (w 0xfcc4a046f184f6 0x1c0416f84308e03 0x26dc12e81e7142e 0xc0418182fb0de2) (w 0x41417e84e5077a 0xbac03382a90dc2 0xef402483cb0606 0x41603385570ca2)) (q (w 0x3162154c5eb10e5 0xd0415182c9059e 0x2b3216fc34504b2 0xbf602c80051776) (w 0x10cc2858cf70b1d 0x26642078bb1055a 0x6a40d6805905fa 0x341c38c42fd823e))) (q (q (w 0x2e2430688171016 0x33f466443cb8d42 0xf2c218c93718ce 0xf2e5c486a11a7e) (w 0x2154398833510c9 0xf2c44a877b0f32 0x155c20582dc8797 0x2a40078a2e85bb)) (q (w 0xfcc3808121008a 0x26dc12e81e7142e 0xc0c17d86a10de2 0xef402482a90602) (w 0x356407c8de48553 0x1e643ab8865027a 0xaa440e877b1c52 0xc0c17e82dd0796))))) (q (q (q (q (w 0x155c2dd83bd05be 0x156c033810501f3 0xaa6197810580ce 0x28aa16fc95511cd) (w 0x36aa1e5c345066e 0x11441e582eb05f6 0xcec15483bd00ce 0xf2e0338557020a)) (q (w 0xdf4114858705d1 0x6b44cc8acd0412 0x45462581a902ba 0x36c4436450b823e) (w 0xc6c68f4587901e 0x1894314891d0bfa 0x6541ed81370346 0x3bc251806f09a6))) (q (q (w 0xa5c2c38435145e 0x238a077cd0501e6 0x1d5c3988865036e 0x3bc2c7c81d1c52) (w 0x12442c3887281df 0x3bc205816708ce 0x34142998b890c0e 0x339c17382ad0242)) (q (w 0x9ec0f182030df2 0xd1455e833b066e 0x3be1de850b0aae 0x1c6440584611019) (w 0x355c65e4461902e 0x11842f5c33b1bfe 0x181c16e8b8905f6 0x142c02480ef0602)))) (q (q (q (w 0x11861de80670aae 0x183629f81531a6d 0x36e4142872b0e42 0x181c16e8461126e) (w 0x155c285804901de 0x163a230c3bd00ce 0xc0c2308731050a 0x3bc30382dd1712)) (q (w 0x19c2ab850b0092 0x124456340ef877a 0x1b042f58a43072a 0x32f4662853f0122) (w 0x9ec5d287cf19b6 0x118619d8345066e 0x32f4662860d1b95 0xbec16e8ba50f9e))) (q (q (w 0x302c19d8c1d08c2 0xf2c2ab850b01de 0x19c15483bd0092 0x3be033855b020a) (w 0x41621583011ae9 0x13940828c0b1ae9 0x1c0426941058aae 0x2d64696846d01e6)) (q (w 0xecc3978d9b027a 0x27743cb88530122 0x1fa444186e11126 0x226c082881b08a2) (w 0x12443880670aae 0x214a082c0ef0fd2 0xbf2154c41b0766 0x41216ec1150a16)))))) (q (q (q (q (q (w 0x302c6cc806701f2 0x224c40d82a90e5e 0x1fa408285570b76 0x156c077889b00ce) (w 0xcec6bf406780ce 0x3e623d8adc81df 0x102c60189391549 0x6a409b8580820b)) (q (w 0x1ada154c235023e 0xc0424442fd82a6 0x106e19880668797 0xa82215c8e90f25) (w 0x106c03383390686 0x33ac3d38c688543 0xd1419e82eb0602 0xa8603382a10672))) (q (q (w 0x1a3c04881b1063d 0xc7e65d8cc50842 0x123c6014461974a 0x144c09444898816) (w 0x1e0c49b87191016 0x2e2440d88150e7e 0x1e2428988d68253 0x1222285c7970e1e)) (q (w 0x163e205848f1c4a 0x163c5c48dbb0a15 0x1fac29041298252 0x4a609487910e52) (w 0x2c7a285cc1918a1 0x188c55145218876 0x4f467285730e46 0x1d2431988a90526)))) (q (q (q (w 0x211c3c68cdb0eda 0x1b22c7c27b101e 0x4a41498cc50fca 0x2b419f858f04f6) (w 0x4541a282770092 0x19c19c82a10aba 0x1c3a094c41b077a 0x34fc5298759037a)) (q (w 0x32ec0d8868e8b1f 0x4a42c7829300da 0xd1413b833f015a 0x19c19c8049022a) (w 0x1182036c2a1077a 0xc04285833f067a 0xa8419c806d0606 0x1b620d8067077a))) (q (q (w 0x32f45ce81ed1879 0xbac17c40ad982e 0x24bc5118513015a 0xa5c5a186cc815b) (w 0x162c5ca8421067e 0x29ec1758595022a 0x301a094c3390f4e 0x4a405642a18292)) (q (w 0x30346758ba518d2 0x138420d8339067a 0x1b6033806d0ab2 0x3572056c33d19b5) (w 0x1144056412985fa 0x2b2181c0490672 0x2b619c889d1816 0x215c079840b15cd))))) (q (q (q (q (w 0x211c04881290342 0x302c281876c8837 0x257420d8ce50362 0x24405688e70c96) (w 0xc0c3158749108e 0x21a44078bdd0f1a 0xcc41de8049170e 0x19c03684f70672)) (q (w 0x4dc1ca8aae815b 0x102c247846708c6 0x1c644058335101a 0x205c3c187630e7e) (w 0x18457e84328607 0x122423384630a0e 0x1b1a20dc40b091e 0x151c28d81fb0c72))) (q (q (w 0x2e342b8826b0046 0x24d4335822d072e 0x32f20fdcaaf0bfa 0x2b1419e8bb90552) (w 0xce408f838f0352 0x11440338557077a 0xcf45d242a980da 0x10fc19e831e871f)) (q (w 0x1144154838f067e 0xcc41de8339015a 0x2ec2154c06700da 0x47c628840f1c22) (w 0xc0c605838e863f 0x155c409862b067e 0xe6448943038672 0x1c3c655878b07d2)))) (q (q (q (w 0x14221c7cb890f12 0x8d41c784311686 0x7ec314438f9712 0x10c45a183e919da) (w 0x1d44395885f1a12 0xe3c449884f0f26 0xb4421f841b0b1e 0x2e2418184f70b92)) (q (w 0x155c19883bd063e 0x19c15480ad00da 0x6c417e8cc883f7 0x32ec2108dcb0122) (w 0xcf465e8cc50d1e 0x10fc20d81fb1816 0xaa418f8303067e 0x2b419c8331077a))) (q (q (w 0x156c033806d0aae 0x20d42a1406d80da 0x38451c40ad8f82 0x57c34e41fb85d2) (w 0x35b442242a982d6 0x5b45eb42fd9016 0xc7e203858c8607 0x10421c7c9cf0269)) (q (w 0x5bc3544407855a 0x348c354441182d6 0x2e3c6f18a5e8837 0x118658c8b708863) (w 0x1912281c0e114b9 0x5c4181450b905a 0x1e4c60387888607 0x1e2c26088448a87))))))) (q (q (q (q (q (q (w 0x14fc45644bf897e 0x10d44a385b28bd7 0xe742058b75172a 0xe722d9cb8b0012) (w 0x14c2306c009145e 0x251430683670f7e 0x16cc5c5839d091e 0x1304425462389c2)) (q (w 0x1304426462b8f1e 0x36e42f546338f22 0x13044278a1510aa 0x26541ce89c10c0e) (w 0x30cc4c886331716 0x188c315860d091a 0x16cc0908005073a 0x50a2f5c33109c2))) (q (q (w 0x188e3ca8793138e 0x213c4288a150285 0x1b8c36c86230982 0xb9c14b82eb1432) (w 0x4842ae820517b2 0x17ac3198b8b132a 0x23b20a1c4e10b66 0x81404f8a3902e6)) (q (w 0x50c2ae8121000a 0x1d120a1c4e10b66 0xb9a2d9c7350982 0x102c272850f0452) (w 0x50c104879b06fa 0x267c30641438242 0x8a61ce840b1526 0x80419b833b00e1)))) (q (q (q (w 0x18345c981791472 0x8a4002839d0c56 0x18320bcc1210286 0x153446745eb8c56) (w 0xc0419380710a9b 0xda417382e905f6 0x328c193854c85d3 0xc9e1b4812105ca)) (q (w 0x1c22a6c23f0a99 0xba4100832705f6 0x15341ce8b9306d2 0x50c09082290746) (w 0x50c2ac81790bd6 0x12fc0a1855701d2 0x1465f407181d2 0xd842a48a028243))) (q (q (w 0x5e607484be8287 0x10b2100c44106d9 0x28ba114c6730982 0x102c4cf839d12ee) (w 0x122c100810485d3 0x59c2318489091a 0x8a400782e900c2 0x101c4da8b71023e)) (q (w 0x102c4cf8071073a 0x1e642608854820b 0xd5c28b84e08403 0x102c4cf839d020a) (w 0xba62d5831e820b 0x10f421a842f1549 0x416082817885f7 0x2dc20bcc0710451))))) (q (q (q (q (w 0x1c40bc8119081a 0x10f43544119897e 0x28bc5768ad882f3 0xe742478945085e) (w 0x10145278530863f 0xc9e1ce848f147e 0x4640078b8b063d 0xce4006431f820a)) (q (w 0x1c428581fb03fa 0xe942a7846902ee 0x251400783270a62 0x2dc4202839d091e) (w 0x41408c8071063e 0xe9423141fb9716 0xe742178a2f063f 0x13044284327801e))) (q (q (w 0x1e4c260884e880f 0x101e20387948913 0x153631583270231 0x165c45389cb1169) (w 0x16ae1ce843d132a 0x1c42a68b7107fe 0x41420381fb0402 0x308a0fdc6330912)) (q (w 0x18ac1ce8119001e 0xc9c28541fb83f6 0x1c43ef84630ab2 0x7ec082862b074e) (w 0xe743158c230232 0x46625f8119001e 0x7ee08f83030351 0xc9e08c830380e2)))) (q (q (q (w 0x47c5b88a3508c1 0x1c40828119064e 0xe940bb8468820b 0xc9e269839c8233) (w 0x2e5c6dc8a431015 0x2e2424486070982 0x142e2068a0088c3 0x8a22a6c1190452)) (q (w 0x1e0a114c00f0026 0x30b22f5c80b0982 0x8a4611431f863e 0xc9c315839d00e2) (w 0x2ec20fdc07103f6 0x16421989990a1a 0x1c40d481ad0826 0x4140fd84bf023e))) (q (q (w 0x22c416e4413864e 0x10ec02c89331332 0x104c0d481ad087a 0x47c5208071073a) (w 0x4140fd84bf18d6 0x130438741fb864e 0x18ac51742dd8e3e 0x118426081628827)) (q (w 0xa342a684bf0c0e 0x155c4c88435145e 0x4141ce855b11fa 0x8a425f862b03f6) (w 0x2bc4517416380e2 0xe740b18461887a 0x1c4114862b03f6 0x118c1db8a2e82c7)))))) (q (q (q (q (q (w 0x7ec1ce81630816 0x1c411484bf0c56 0x123424588a082c7 0x12fc11481630a1b) (w 0x7ec038839d0c56 0x28f2181c30302c7 0x87402c82071762 0x10d414681a9035a)) (q (w 0x47c0fd8071073a 0x2904082816318d6 0x13043f940718606 0x8a2038c0710f02) (w 0x28cc10041058012 0xbd42318ad907fe 0x26542d986fd0782 0x10f421f8435145e))) (q (q (w 0x101c315839d0bb2 0x28fa0b1c10500e2 0xa740b141fb9566 0x8761938071080e) (w 0x16f44c888f70dd5 0x18cc2cb82f50ab6 0x10fc2d589950b66 0x1c41ce85d9087a)) (q (w 0x12241ed840707fe 0x7ec202828d05ba 0xe7408283270c56 0x8a419882008453) (w 0x2d3a10ec21d0bd6 0x1bbc4c889551712 0x17ac2de822b0486 0x165c17a82dd119e)))) (q (q (q (w 0x16cc14683c1053a 0x28bc0b186fd132a 0x176421e843f086a 0x1c4203862b073a) (w 0x1c610e8327020a 0xe74082862b08c1 0x1c619380710402 0x12fa0b1c9b10afd)) (q (w 0x7ec269407180e2 0x1c4205839d127e 0x102c4cf851683f7 0x7ec038893f073a) (w 0x4142094071897e 0x1c6038839d091a 0x24009812312e5 0x220c41f836c820b))) (q (q (w 0x12fa0fdc43d0876 0x20c1d9407180e2 0x87608e895e8403 0x10d44a2859d1615) (w 0x1c607480708453 0x3a65988a1b0f81 0x17a216ecbd50651 0x31720a0c141028a)) (q (w 0x10246164145821a 0x35c418e430386ce 0xe760b8879c864f 0x2e405f825b00e9) (w 0xd144d789b684b7 0xd540098b688767 0x195c502440786ae 0x1c445e4409996e))))) (q (q (q (q (w 0x215460388648827 0x34d44324489912a 0x13063e18c06897f 0x1d4228bca1b10bd) (w 0x116c28b454d85ea 0x1c44ad89850912 0x269404087208b57 0x1e4a2d9c0711ada)) (q (w 0x17663c587890f8e 0xbf603885b305f9 0x16ce038815308b5 0x1f1a2f5c0810e61) (w 0x33943c6460787fe 0x336a306cde90e92 0x1bd450d4623918e 0x1c40a4891a8c57))) (q (q (w 0x1ccc31f87608c67 0x18ca31cc0710ef2 0x177c0fb463f8732 0x179c4f241f780e2) (w 0xa4c060464580e2 0x195e08e8b648ca3 0x32c2335c07100d9 0x18fa350c0711ade)) (q (w 0xd8c255463f846a 0x186c22c436386c2 0xe6411a8d550a5e 0x1c435f8693118a) (w 0x186e0a986a088b3 0x192603881f30c91 0x1c442384c110d9 0x1ade0fb87748983)))) (q (q (q (w 0x145a360c1490d41 0x108a36cca6d12b6 0xac2370c1e909de 0x116437a46eb881e) (w 0x36438946f19436 0x91e12b82468df3 0x1c4e50d8921180d 0x226a25bc91d096d)) (q (w 0x1c4540479b8bc6 0x177c36086b68f3b 0x1adc0fb885e8d6f 0xac235bc46d0aae) (w 0x103c2ee87bf80da 0x7a44cf88830dc2 0x144c31c46e180e2 0x1b436087790ee6))) (q (q (w 0x1fd231cc5df00e2 0x21742ee806d0f52 0x1adc31c88630e8e 0x10f421f86e118f2) (w 0x18e6038831508da 0x1e3235bc6f110d9 0x261460346e18c36 0x4340d48a6d026e)) (q (w 0x211a378c07108a6 0xa2c5fb46b78d6e 0xef419d8cdb0fbf 0x211c37883370d6e) (w 0x1e3235bc07110da 0x109423686b71626 0x1c4423886d0732 0xd8c25788570bbe))))))))) (q (q (q (q (q (q (q (q (w 0x29b434a8acc8d6f 0x2b3234ac071085a 0x301c22d86ad07fe 0x1a543e186f180e2) (w 0xf9c26347e580e2 0x237c04b890d0e42 0x56c3f288450f62 0x4340d4813702ba)) (q (w 0x1e223f2c071120e 0x114c3f2861b8c36 0x1adc2f08363084a 0x29f42368639095e) (w 0x1f9623686390d6e 0x21123f4c03f0181 0x11b43f287eb94fa 0x33123f2c6390d6e))) (q (q (w 0x70c38f8ddf0676 0x20b619b87450c8a 0x1f5a43ac53f140d 0x29f441647d7860a) (w 0x111435b84af08da 0x20b60dc89e48d6f 0x1ade31c86b70fc9 0xbc3f2cae10351)) (q (w 0x22860388907021a 0x215c53689850dc2 0x2112370c071131a 0x228426388a787ca) (w 0x29b446f8985121a 0x29f430d48ad80e2 0x263437088ad0fd6 0x6142c6461b88a6)))) (q (q (q (w 0x4dc0d4842f022e 0xc542e786a10b2a 0x1a860388a6d12b6 0x1b862ef87d710ae) (w 0x24405e828f0779 0x257467281a300ee 0x1fdc07d88df1ada 0x12f23ebc07102a6)) (q (w 0x336c6ef87230c1a 0x1f5c182833704ee 0x1e343a483c7077e 0x215c42386e10bbe) (w 0x1adc2ab861b088a 0x18e425783630956 0x1a82370c46d084a 0x377c08946a18bc2))) (q (q (w 0x1243504113866e 0xef43f580710bc2 0x1e22350c0710ab2 0x29f40388745105a) (w 0x1a8423684450bc2 0xd8c2ab861b0dc2 0x1adc23684250c72 0x186e1868c8e86c7)) (q (w 0x1e3231cc3991499 0x29b2350c8571aba 0x226c24489850bc6 0x201225fc071097e) (w 0x178c03687a705ea 0x1d5c25f8557111e 0x10f421f8c791136 0x1c41b1888708da))))) (q (q (q (q (w 0x13843038aa4897f 0x11b453e46b7912a 0xd8c43988550dc3 0xa843b64363897e) (w 0x333c54d878c8543 0x19740ce44bf90da 0x1f0c25f465d80e2 0xd8458644bf80e2)) (q (w 0x1c4376876c8f87 0xa5c649897a8ddb 0x103c3df47d78636 0x267c44185e30b16) (w 0x1c449981e909de 0x1fae2f188528f7f 0x218a416c5e31125 0x1bac2c448c18bc6))) (q (q (w 0x1bae2ad84e1177e 0xdb2462c5e30f2d 0x127425087bf09ea 0x1efe2f1888c893b) (w 0x231e2f183e90e5d 0xce419e8b450d1d 0x267c303887a9197 0xa8442348cd9096)) (q (w 0x29b457b898510da 0xa86038846d119a 0x47c14b86590fed 0x1654513858d01e6) (w 0x12fc3e389c507fe 0x21b4423886908da 0xbd43fb44bf80e2 0x1c4438806d097e)))) (q (q (q (w 0x127621d849c897f 0xd8c24e898f0541 0x12fc3a442a1862a 0xa8425384a90886) (w 0xc5424e898f10d2 0x13546ad42a186c6 0x1b8c51185890b46 0x22f449785950832)) (q (w 0x22a41d583ff14f6 0x155c25686ed10d6 0x10942e4857508da 0x211c4c7882710e2) (w 0xc541b182a1093a 0xa861b1833f00e2 0x236224ec5d30b11 0x10a40d4840f0d6a))) (q (q (w 0x29f43b444a9821a 0x33842a184bf836a 0x27944c284a90a87 0x263c038831514da) (w 0x22842a145a38986 0x168c53689e5130a 0x114c03884c3131e 0x130c212846d0f86)) (q (w 0x150e1b1833f0542 0x131c45684bf0715 0x263c46f89e5121a 0x1f0c22980710986) (w 0x130c212846d0aae 0xd8c19f85430542 0x211437088568543 0xd8c150885b15ee)))))) (q (q (q (q (q (w 0x18043eb83bc8543 0x301c48d869b046a 0x21b43b68ccf0292 0x12fe038843d108e) (w 0x1a7c3008459064d 0x132c193c2350d56 0x1166038884f1be2 0xc9c3ba81490a29)) (q (w 0x1162193c0710d3e 0xc9c2f38071151a 0x13846278c52864f 0xce4375855b060a) (w 0x147c65a44598b4e 0xef22d1c4e10a87 0x11b425f832708b2 0xd8c2d38445062a))) (q (q (w 0x215a193c0710542 0x11b4193884514fa 0xd8c19f82a1087a 0x35c428a8768864f) (w 0x2c0c1a244bf80e2 0x145619e8cdb061e 0x1ad603885e70995 0x375a25fca7d097d)) (q (w 0x1a7c35a8cdd1bbe 0xcf419c8515097e 0x12fe22285a7087a 0x39c1b98141030d) (w 0x1b2433f862f15ea 0x2c6c12985470d8e 0x25fc2fe851114c6 0x1a7c3528ccd0c42)))) (q (q (q (w 0x2a14108830f0d56 0xcf419c8dcb07ca 0x1d1c3b5885d037e 0x21643d7884510ae) (w 0x12b41d584bf1046 0x10942e4846d0aae 0xa842228363087a 0xcfc03883270a4a)) (q (w 0x174c259414186c6 0x12aa150c35d06be 0xd741af8d05087a 0x169c2528a9c864f) (w 0x101c2c482a1064e 0xd6c1aa835106be 0x50618a814106ae 0x22543cc86691bc9))) (q (q (w 0x1dd2150c8550ef6 0x1a521b1c7690f8e 0x6b44c281370de2 0xbec53689710352) (w 0x12ae0388aa5081e 0x12fe0388a731bed 0x1f1c50585951541 0x1c41cc8a6d0976)) (q (w 0x207440d85dd0a2b 0x11b4406880b102e 0x2b241b146698282 0x1c42ec8a6d130a) (w 0x4dc0d482a106c7 0x1c4536898508b6 0x2b41f18aba8543 0x16842cf853f01d2))))) (q (q (q (q (w 0x22f437a85d10b9e 0x145444940ad80e2 0x12fc1088483015a 0x1b9c525832d1906) (w 0x141c219811d03aa 0x156c5fa846d154a 0x12cc1e383bf1162 0xa82056c4af087e)) (q (w 0x26fa074c3ff085e 0x14bc17a813701e6 0x201424484330732 0x215444d88950eae) (w 0x2a9405684d50a0e 0xdc236843f01d2 0x282c4c28bf50ab6 0x16ec318865f14da))) (q (q (w 0x248a074c071095e 0x6f408e87310dce 0x141c3bd87570866 0xefc5fa8aa5015a) (w 0x22c421f84b3078e 0x2b6257843501d2 0xffc217899708b5 0x11b45368985015a)) (q (w 0x177c3cd40ad80e2 0x1e4c28a878881d3 0x1da40d887448543 0x1d440d8877488b7) (w 0xa84218845b0c72 0xa860388a6d1416 0x1dec44a8a310f31 0x29ac150443190aa)))) (q (q (q (w 0xffc55284d50a0e 0x29b44c2843106c6 0x10fc056807101d2 0x11b42ad8037086a) (w 0x2b607484af17ea 0x12ac1b186b710a9 0x10d42ae8aa507fe 0x11b407480ad09c2)) (q (w 0x1b62056c4af0cd2 0x219443185dd08da 0x1cfa056c0ad00e2 0x1c421f87a705ea) (w 0x19c40d88150fda 0x1fca150c07101d2 0x214c3a2884d0f52 0x146c636436380e2))) (q (q (w 0x20c43de84318a32 0x1bd43d382f9138a 0x1d3a22dc071117a 0x27ba241c2f51a2e) (w 0xa4c3fe871707d2 0x288c26a8c830906 0x12ae038827b125e 0xcac2558baf0a75)) (q (w 0xbac1a282770cc2 0x28da22dc46d08b6 0x3cc08e82db0822 0x12ac3f284328957) (w 0x135429b84ff06de 0xbec3f244ab80e2 0x223217dc071154a 0x12ae4018cef0956))))))) (q (q (q (q (q (q (w 0x1e9a1b1c45b06c5 0xd8c44788050906 0x288c17d84d50956 0x18c449789850cbe) (w 0x156401b846d14da 0x2fd425983b9078a 0x12bc21f80e900ce 0x10d40a082a100e2)) (q (w 0xbee25780ad0aae 0x200c22dc13f15a9 0x1c43aa87790f2e 0x1e6422d88048907) (w 0x120c1b1877b0eae 0xdc318862d087e 0xee41e2855917ea 0x12bc07480670966))) (q (q (w 0x50415082fb00e2 0x2b42ab84af086a 0x3cc4af87b08543 0x197c6f682d90dce) (w 0xbd42df86ef12aa 0x144c458843f0e8e 0x16fa17dc85d03e6 0x6c417a80fb1166)) (q (w 0x1e2c048843f0e8e 0x1564289803705f6 0x218c3b5885d0fea 0xf1c1508845101a) (w 0x3a42598067077e 0x5040568557086a 0x19e03884af17ea 0x2b63b48b530f11)))) (q (q (q (w 0x19e257843d00cd 0xa8639481f30e2d 0x14aa17dc43f0625 0xd8e42a884f1b0e) (w 0x7421dcc11b10e5 0x31e403343c58482 0x203a22dc1411026 0x11b4405845b14fa)) (q (w 0x19e033832f0282 0x116e2f385df10e5 0x5044098af700cd 0x1e0c6d98d908957) (w 0x12a439f44bf9016 0xef425f8b67037e 0x203c40b880d0ab6 0x2dc2254c0710ec6))) (q (q (w 0x2da42298005020e 0x12a427084250c0e 0x202c406881708da 0x504407881b0bca) (w 0x19c19f84ab0f86 0xcf46ce80bc88a7 0x1ba426483c700ee 0x11641de84371452)) (q (w 0x205c1cc881308da 0x19c19c880b101a 0x114c19f80710282 0x504255880f00ce) (w 0xd1411380c0817b 0x24dc19e8339174a 0x350c483445384f6 0x6fc36b873f12aa))))) (q (q (q (q (w 0xf942298b1b0ae6 0x1e0c6d9891688a7 0x7cc1f2851308a6 0x12b41de83bf078e) (w 0x203423684250ab2 0x203c40d85e51016 0x19c2ab88150ec6 0x1fb405e80710282)) (q (w 0x19c19f81410956 0x51c073818688a7 0x1b1c36485e90c5e 0x13ec129854703ea) (w 0x33342888b1b162e 0x1acc0728211061e 0x1a7c6d081bf0c42 0x131c39f83ab0d56))) (q (q (w 0x11b43b18445086e 0x20343d188130b92 0x205426a88071022 0x1c440783e50bce) (w 0x114c5be8d49067e 0x1fb425580bd0a4a 0x2f603381411016 0x1932072c071125d)) (q (w 0x1b12073c3e90106 0x1c44f241478c5a 0x114e03886a6830f 0x2f603383310179) (w 0x2c0a22ccc050f25 0x2bdc40744a98442 0x206c409806d0bca 0x2f4033814100e2)))) (q (q (q (w 0x28b2036c0670662 0xaac3bf8333060e 0x1382155c5a714ae 0x314c2ad8c4f0ab2) (w 0x203c2f38049077a 0xaac409830515ee 0x19c05e806d0b4e 0xc9a033c0710282)) (q (w 0x19c1ab8355093a 0x1b650a885280cf 0x2f607c89e90e11 0x3e618d89e915b9) (w 0x6820a0c0710339 0x1c4267419d80e2 0xaae03884ca8343 0x68a0cfc071033d))) (q (q (w 0x1c422e41a380e2 0xc9e03884cc860f 0x117a199c071098d 0x1c41ea445d80e2) (w 0xf5e03883d687ab 0xf621e9c07107a5 0x1c44d243d980e2 0x127603889a088bf)) (q (w 0x1a8a255c07113a1 0x1c432c44ad80e2 0x131e03889c4897f 0x29b2264c0710c61) (w 0x1c446f44cb80e2 0x133e03885da899b 0x2a0a28ac07115ad 0x1c452f453780e2)))))) (q (q (q (q (q (w 0x15de03885768a8f 0x1f22ddc07114e1 0x1c4481407d80e2 0xef603883bc8b7f) (w 0x27522ecc0711185 0x1c453f45db80e2 0x181e0388ac08bcb 0x2f2a310c07114f5)) (q (w 0x1c4489462f80e2 0x19660388a748c63 0x1ee2334c0711991 0x1c4366467f80e2) (w 0x1a8e0388cb08d2b 0x341a353c07119e9 0x1c466f46b380e2 0x1b160388cf28d6f))) (q (q (w 0x34a2363c0711a4d 0x1c46a046c980e2 0x1b66038898a8d9b 0x283a370c0710e09) (w 0x1c44e446e980e2 0x1bb603889528dd7 0x36a22c0c0710b01 0x1c44a446ef80e2)) (q (w 0x1c160388d808de3 0x14221f5c07107d5 0x1c4024450980e2 0x1c260388a548093) (w 0x12ea3bfc0710f4d 0x1c446b44bb80e2 0x1e9e0388d448f37 0x2f023d4c07113b5)))) (q (q (q (w 0x1c45cc47b980e2 0xbe603882f88f7b 0x1f4a3ebc0711c05 0x1c453747d380e2) (w 0x22860388afa8fcb 0x27ba3f0c0710fc1 0x1c46b648ad80e2 0x1c60388c269167)) (q (w 0x37ea45ecd7b0999 0x5fc50848c38546 0x50447c8ce2919b 0x5ee0bd8d6891af) (w 0x127246fc0810339 0x45c33d48e183da 0x238e5b581ad023a 0x23a61cc82350c61))) (q (q (w 0x18b417380f311bd 0x2e3432686d703da 0x156c1de464d8122 0x23b604883d68daf) (w 0x23de1ee8471064d 0x682481c13d033d 0xf94489c8a50d3e 0x33c338491780e2)) (q (w 0x31433840cf882e 0x26041934417883a 0x4ac0628140883b 0x56c33d40c581ea) (w 0x69e0d38c290352 0x19c604b80950cf5 0x1d4a48ccc0f1115 0x1cb40e1891b821a))))) (q (q (q (q (w 0x40c33d49219a46 0x19c447141038212 0x40c3a981c30e5a 0x246a081c1171242) (w 0x40e0818777037e 0x2e7248dc2931bf9 0xd14490c30d0612 0x1cb43bb833b1236)) (q (w 0x6e40dd81b50ea6 0x2e72081c1030f2a 0x2484076891b94ce 0xfc6fe492f8676) (w 0x24844978941826a 0x6d439687770676 0x40c0d487950376 0x62c4908940925f))) (q (q (w 0x360c5ce49418676 0x1cb44a087769293 0x24bc08181bb036a 0x22642f08a909283) (w 0x69c4308e07067e 0x11d453e41a782c2 0x19c4428816d10c2 0x69c3bb81c10e5a)) (q (w 0x24bc4a08795035a 0x19c40d641a78206 0x1ddc497c1a902b6 0x70c0df87950e5a) (w 0x40c0d387530372 0x69e0c980c08207 0x68c4a0c62d0991 0x257e5558a2e92a7)))) (q (q (q (w 0x40c437883b10fe 0x21fc63c84d29307 0x262e081886f1076 0x5844c6c1210cf5) (w 0xf0c553815b02ba 0x21bc4718a2f086a 0x1d4c0db87950206 0x21fc41d898b1452)) (q (w 0xa324c1c9830e5a 0x20ec43f898b886a 0x6f4396810310de 0x26463a989830eee) (w 0xbe426386f50861 0x19ac40082f50826 0x10f43e28839112e 0x21bc4c884d308da))) (q (q (w 0x1482218c7530206 0x40c437883b10fe 0x21bc41d887f1316 0x1ddc0de872d0206) (w 0x10c444c87531306 0x225c6b188988863 0x20ec43f85e30bbe 0x1cb4218810310de)) (q (w 0x1d4c4c18777037a 0x255462f826a8863 0x148626486950b02 0x40c437843f0861) (w 0x10c60b78b348207 0xef24c1c3e510a1 0x7c432a498b8ab2 0x265611a85369323)))))))) (q (q (q (q (q (q (q (w 0xf940d0898107ad 0x265e2a484369303 0xea2451c2851145 0xf5206dc17501b6) (w 0x97406046838d06 0x18b40cf499984b2 0x1a64603468d8d1a 0x140628084e09343)) (q (w 0x2a8a4d2c29d05b5 0xf524c4c3d51312 0x1fc0cf468d8d1a 0x1ea446b880c9363) (w 0x235e23683268f53 0x1b024dac5fd099d 0x177c42a46c188f6 0x1b8623d86e09377))) (q (q (w 0x133a1bac3750995 0x304c55349bf9476 0x272623982aa938b 0x16a2058c0b11b11) (w 0x1b0c26745a98616 0x177c2098a789397 0x11cc54249cf8a7e 0x275607082b493a3)) (q (w 0x682193c3f1064d 0x18541b649db87ca 0x13324eec9c10606 0xe644df49e58d16) (w 0x6740808138937f 0x261c3cb4139833e 0x27a61cc845c930f 0x24da4f7c33f01d1)))) (q (q (q (w 0x2806135826d19b2 0x2622503caf715b1 0x27c43fe49898102 0x19da4f8c8030bc6) (w 0xad21efc3e307be 0xc1a1f1c40d0816 0x12143ce4a0f8292 0x165c32c4a138bc2)) (q (w 0x285621e80e88cb3 0xca2114c43b0451 0x285e120821b00b2 0x286602c8ba104f1) (w 0x28ae44a847b0ee9 0x10c2297c9cb0a5d 0x198423349cb9596 0x28c654584c8945b))) (q (q (w 0x1cba29bc29d0a6d 0xd12519c70b05ea 0x20d20e7c305039e 0x28d61a5834f0a52) (w 0x177451bc43d112d 0x30402a80749473 0x1a0c2b84075817e 0x5d447d83a8817f)) (q (w 0x3ec45946838016 0x142603f850891f7 0xf62256c3e50959 0x1fc24e4a3b8122) (w 0x21cc52c8854947b 0x11a44ec846a947f 0x290636e857a93b3 0x1d3a527c5e70f19))))) (q (q (q (q (w 0x29463c8886b0372 0x1e623d6c7ad10d5 0x294e3c987891586 0x73a52acaab088d) (w 0x17143c641cf8662 0x297630e8c5a94af 0x23923afc75f0fb9 0x12a460b48e59282)) (q (w 0xa441a24a5f8432 0x22743068a3c94c7 0x49251ec1970e46 0x1894171891d052e) (w 0x211c31f876c94d7 0x1b44407885710da 0x29b61f483d68c7f 0x2e82537c28f0689))) (q (q (w 0xa241a242c98592 0x8146088b7094e3 0xb9c1728c5316fe 0x29c2102c66b060a) (w 0x3312538c66b060a 0xc140fe8c4d059e 0xb22538ca710cd6 0x3644108305134e)) (q (w 0x29c41a2866b1812 0x816102866b060a 0x302c1a282591911 0xa444618df48593) (w 0xc142da83450526 0x1b4450d4a719812 0x29d612c8dfa94e7 0x8661a282191579)))) (q (q (q (w 0xd1460582c514e9 0x211a53ac3050b6a 0x8141de8049087a 0xce416442058cd6) (w 0xc144d385df10aa 0xc1460482e50062 0x178c6344031840a 0xce453cc33d0593)) (q (w 0x29fe0748c0b14f7 0x81453f8a750061 0xc40fe82188063 0x298466640318602) (w 0xc040f08031182e 0x8143f582051376 0xcf419c8cc48063 0xe4410f40318062))) (q (q (w 0xa8e15185a91812 0xc610280311375 0x81663485dd0f9d 0x14221c8ca391131) (w 0x284c34e4509827a 0x19ac19880e89377 0x87a530c0311473 0x73c530421f8a0a)) (q (w 0x5cc16e40318062 0x14162308b2285bb 0xaa20fdc43503f5 0x169c2c442a982de) (w 0xd9e1b388be94c3 0xc9a3dec5e10f79 0x17844e443278bce 0x27262f389da917f)))))) (q (q (q (q (q (w 0x36a0a1c3690285 0x73c53840db8016 0xe8e1d1871493b7 0x1f4a38ac2271175) (w 0x177c25d47d3832e 0x1f962f087e48977 0x245a456c5e31159 0xd3406748bb8bce)) (q (w 0x245e00589ca819f 0x50a384c5e30e11 0x178c3bf414386ba 0x26062f389808eff) (w 0x1f8232cc5dd0cb1 0x10f411447e18bce 0x118626884608453 0x1a384c5b50e11))) (q (q (w 0x13824e5c30d0612 0x7fc13c4a718a3e 0xdf40ea41ff813e 0x2f0c678843302da) (w 0xeec2344a758816 0x1db21ddc48f140e 0x263c3354a078292 0x19ac24780e89503)) (q (w 0x3a43354a839502 0x2a460b988fc951b 0x178c3bc813d1035 0x2a762f1872e9537) (w 0x175c10c86d305c5 0xf044a38301181a 0x29fc1fc8c130592 0x2c8c19e83390c2a)))) (q (q (q (w 0x2a04546893f0cd6 0x3cc47046d39506 0x29e2470c2e505c6 0x20c19c83bd181a) (w 0xc453f8a9d01d2 0x24040d149478cd6 0x2a062f187789203 0x206a4f7c9ef0cd5)) (q (w 0xc0408a4a838bc6 0x6cc5358b52822b 0x2a0454e8115118a 0x29fc541821913de) (w 0x28e460689470602 0x29e433586d31182 0x45633580e90672 0x78408a830514bd))) (q (q (w 0x147c66684508433 0xb8a180c115060a 0x16d44eb8dfb18e2 0x862171c115060a) (w 0xd1419c82e30602 0x87e1c4821e8433 0x1e62180c43d0229 0xc1410c43898bd6)) (q (w 0x10f422d4219822a 0x73c13b821908a3 0x86228fc115060a 0x73c08a4219867a) (w 0x1c8c44e89e08bd7 0x4540e782188cd7 0x161417084328433 0x77c2d78a8f0066))))) (q (q (q (q (w 0xc145fe821903ca 0x230c6594033822a 0x45418285b5151e 0xc140198ca70432) (w 0x276c3064033822a 0x2d943c6810f171e 0x30241738b5f01e6 0x45418280310066)) (q (w 0x147c61580491052 0x276c39140338602 0x203c2ab886d0402 0x21cc08a8031039e) (w 0xc0428f8c2b0092 0x10ca087c0330432 0xb841568df3043e 0x45418285030432))) (q (q (w 0x43c10489251942 0xc1461580490066 0xce180851f022a 0xb1c70a410f8ab2) (w 0x8641828aff0796 0x73c60480330ab6 0x2e7c61a4209822a 0x16d44eb802d021e)) (q (w 0x82415181cf060a 0xb608a80330ab6 0x14cc1a2828917e5 0x36410482a3005a) (w 0x4541828c0905ce 0x16fa016c0330ab6 0x24aa087c3e50a7e 0xa8c171833b065a)))) (q (q (q (w 0x7f410c8115060a 0x7f6019855b005a 0x8640fe82cf0b5d 0x4542ad830517fa) (w 0x2ff2016c033005a 0xb941738b711822 0xc08a8305023e 0x1b043b64033805a)) (q (w 0x7f6439880f10ae 0x32e421b8c0113d5 0x171c1d388d111c2 0x193425e851110ae) (w 0x275c2ac8c2b113a 0x147c08a83050b6a 0x20462d802d001e 0x82601883010e46))) (q (q (w 0x117c0798df905fd 0x4541828aff03c2 0x262210fc2190a3e 0xab642b8ccf02a6) (w 0x2dc44bb82e11431 0xab42058cb916e6 0x21b410087dd086e 0x87c151820909c2)) (q (w 0x203c62d878d0102 0x16d44eb88730e46 0x8641808115060a 0xb4005800f0006) (w 0x1762104c0330062 0x73c28f82090c3a 0xc145374209822a 0x45210fc209022a))))))) (q (q (w 0x377c10642a393b6 0x454104821f0546 0x29a2104c02d0006 0x1832106c00304e2) (w 0x8344ed8033088a 0xc1410481cf068a 0xce0168301022a 0x82644e85570b0d)) (q (w 0x30ac02488730546 0xcc10c83010a3e 0xcc2ad8115039e 0x1241048872839f) (w 0xcc0e782071856 0x826180851f0432 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(22,1499274),(23,126457931284623),(24,1499214),(25,1884343),(27,1094498417932353582),(32,7822338328240803946633),(34,53198934853679317580349574),(36,100613904670767),(49,15906463915),(51,16309264602),(54,1135043461780512846),(56,10551893420373096783894),(58,62871669684270893469147272),(62,12322888955985366491143),(76,788223404620783751),(82,95668115996815),(83,1026919683100868776),(86,86444025976184853093416974),(88,564563831446252120141510877327),(89,7379494858986439647366),(94,37783396492986988307562525),(95,38689611084719460719132686),(98,86448526531346436739768339),(103,2028471242300489109506482273075206),(109,1053962721878532243),(114,3440768),(115,38689463506246227173097489),(116,16913465473),(119,123156577886304),(124,37783396492987538063376410),(129,16241279009),(130,107214598815896),(133,716156463526002742),(135,4612167956919132356637),(137,1121522761589727334),(138,2031799),(140,990912328303599755),(141,1053965466496508000),(144,133055537864839),(146,11585266932798737309746),(148,32342123337929554871451679),(156,8296213649545309759541139105619982),(157,1012654900665982928595003260938),(160,1288047087694594070),(161,1139544861915750605),(162,96217938993297),(163,2973983),(172,1825580289944514897476308764278790),(177,1418697111117643826),(188,1013390189769310328),(189,564566551271195428713596698780),(190,981886983952629915),(191,878304192523108507),(194,102266796662930),(195,70375254491168),(198,121508115734677),(206,1288047087694561294),(207,1288047087694594062),(208,1585337444088807456),(209,1288046537603203086),(211,8154397726069675401352),(226,80273610948643),(231,1499302),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(235,14905419600110310195234),(236,626468390451556076598863610028),(237,873793445264703622),(238,873797843311214726),(245,107214464712872),(251,8389484636),(252,10847144907794660253702),(253,15101165688),(254,623995230308496479277219315808),(255,6494042137350383067271),(256,4612167947022185652241),(258,9298276004824792498305),(260,12483747984),(261,819750800968704134),(263,55919534564749182701256838),(268,2072759),(269,833262149740863630),(270,10671497351),(276,9335110970919289053378),(284,163425616307353245215308726278),(285,10994736881380184383498),(291,102266259726495),(292,1053937981860438154),(293,70729023469513376347185294),(298,1089950282311655439),(301,62871669594184056575180936),(307,15705358383),(315,1507501),(326,8412728724089973784721),(330,99517682008208),(335,282270278373146871828672757766),(336,8486322008206566809616),(339,1121529911972421813),(340,842260551895662620),(341,1585337444088905760),(343,1094477525197996179),(344,837769598330101906),(345,1089973376620331187),(346,1089971177462849682),(347,1121483179171127326),(352,15532680958410100195348),(356,1116991675178483841),(366,986391134678147231),(367,15975362285431414972430),(372,139104530112690),(380,70376865202232),(381,9150598472193136820392),(382,539798077492276666531037044758),(384,1843383),(385,1094503367077224661),(387,1558296054712582170),(399,1053963273782313099),(403,1585320401322639377),(409,1585337444088905808),(410,3948013102772724670481),(428,59485062437019639940388342522091995207),(433,13356577745121250492458),(435,1139544312092827861),(442,576524531696025650),(443,1468229558448218118),(444,9298140900131283918875),(445,8412471994168711987334),(447,126457260597382),(452,9297870661063897899023),(453,86867928817694),(455,55616786497414924738887814),(456,1135040162104877170),(462,1058466873409265803),(463,9150593983438795243670),(464,12175328519691929477130),(465,76473229078273864857125019),(468,1053962723422060682),(473,76171477058551796005568664),(474,9298276025712023183453),(476,1135035763991093344),(477,626472622208469602208008650906),(478,1425454),(482,7158178969948368552070),(489,1504246261309063238),(490,1504246261309063182),(491,1504246261309030414),(492,1504245711217672206),(495,15052993570294656000066),(497,986404329086156979),(501,2596455474971368953490505170698272),(509,15034097808),(510,1657391190574424112),(512,1522266157712302098),(513,1751962932847730706),(515,133603750527158),(516,4243016880121228509206),(520,9150427321111833264248),(521,3383424),(523,16617236399593237087901235419493253126),(525,74959267587867864047075448),(526,12359895043470191624224),(528,810742502202261534),(529,9298276039463032750258),(532,8043618173089700036754),(533,747786512751789650465547075598),(534,80273610948686),(536,1058448728715944075),(539,136904500150466),(547,1121521666641985730),(548,8412728728487013326993),(552,16913473665),(553,576511335945879578),(556,8634058098081557733406),(557,16913268865),(558,1558295504352788506),(559,576478346570022926),(560,9335142497766283550914),(575,123314123386407213708361757),(576,122408351372412926619615298),(577,708176662587380121594640662619),(580,104581381609640741120475162),(586,8412710713539151020189),(590,14508844000472858901004302),(591,8412728729037172129949),(595,9335079443521531822237),(596,9335174031210347634857),(597,68727597850680),(598,4464575989930946658336),(599,1135030266232520860),(600,9297861653862831333457),(603,126039482375448200147853343),(604,12987052816778052313120),(605,68727262240860),(607,576491542320398358),(608,70730425165314363635752986),(611,70376865300536),(612,3539072),(613,3408000),(614,3506304),(615,3473536),(620,194620672491619),(621,194621209362531),(622,194621209395299),(624,15705358563),(625,16242229475),(626,16242262243),(627,29922832695026112912244742),(628,206716776947813),(640,15705383139),(642,76473487341701395587489986),(644,146091433479693359695507202065),(645,120960977428627),(646,8412728729038447321282),(650,100957333674368742474727496),(651,14020579458187220713562),(655,1499265),(656,2596396037224723877486678037970958),(657,13355929156955920621615),(663,576519582752784426),(664,9335169527061367455956),(667,4722884429266077171738),(673,9187577554025263235241),(675,576478346570055702),(677,87421308977176),(678,8633760840166997958711),(680,138554371817644),(681,130307833036972),(682,16913375436),(694,1657393389597687888),(699,7708172398800220013494626989596701),(704,70372703944730),(705,7464236255726741517752486557253666),(711,711654513233231905),(718,8966176091094701007042),(721,9187577555674530676905),(722,13724936103172250435636),(724,136905507012789),(725,126039814907800406823944218),(726,1139544311555596466),(728,1135043461982617785),(729,12765561280206010277919),(731,940945655755223054158175608880),(733,38690238400125353480118301),(736,101166345224239),(738,9298140884736309698590),(741,14020088512500852416604),(748,70375254392864),(749,11437765008663691845682),(754,4722780864068108902429),(756,14351864145614343323654),(757,1532087),(758,14499438098204019736582),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,10671513742),(765,1026944424864284875),(766,3481969),(767,1859759),(768,3547451),(769,1094477526070542490),(771,68726658236496),(774,1008893188151312417),(775,3514641),(776,8264843959342521901081),(778,15101296841),(779,1414162721943052317),(780,3514649),(781,11745435801),(782,9664471121),(783,3514653),(784,8121122919),(785,67706487500997273770532895),(789,226507784806492),(790,3547423),(791,100953939833753197487767566),(792,24181431311148993462222862),(793,3394610777814538207261),(794,3187043),(795,96217939001483),(796,13356005718149586182223),(799,623992510225402346361575964719),(801,1819518574713471015),(802,6510313504),(804,4722830383870988599310),(807,14315123807345938333762),(808,936841640957542536),(809,3318087),(810,2028404386284037923462673126735878),(811,873796744672108682),(812,563016481593196636),(814,16926990787607296603275286),(815,3547447),(816,16645005533),(817,774711505421729808),(820,86446239585456102966550542),(821,747783489994383614051980009510),(822,80273610948709),(823,14942313105852063088706),(824,8928940284290255675506),(825,711649014735487006),(826,1035908187906162790),(827,15052993570294320398402),(829,1089951383434608754),(831,68727597850716),(833,1053962721878720659),(836,3481935),(837,3514703),(838,24181431311140196295327758),(839,810742502202245148),(841,3383643),(842,70372704010266),(843,626472924476854024459007885506),(844,3514715),(846,702641815480746012),(848,5801323809674264364125649811922976),(849,73448811159008440918695962),(851,10551803352778528759833),(852,1116972981198831736),(854,1053922586415644778),(857,563008782595391505),(858,193520556802080),(859,66526963695648),(860,3481959),(863,3383659),(864,8965694149300729634845),(865,3481963),(866,3473533),(867,68726658187306),(868,7708172342585058639872490431930394),(870,576519580135342127),(871,9150233644879191466009),(872,1135030266030686301),(874,1058466873409683661),(875,1892398),(876,68726658039856),(877,55617118538808251510825103),(878,3449203),(880,1032515441575166157706720682010),(882,3023201),(883,62871522033746114272919691),(884,70372704010282),(885,576487143736950822),(886,4722830383871055749134),(887,1072103831903888079218748375054),(888,16926990841650492131713038),(889,68725987041312),(891,1612355193965133894),(892,102266997989527),(894,125358554357963),(895,837771247731761298),(896,1026944424125579409),(897,136351992184860),(898,576523978181894170),(899,986403780672577675),(900,1135040162440355896),(905,4612167954171158978586),(906,101715027239046),(924,684627416971264024),(942,1657384043413250121),(943,8264925057129149480993),(958,15101198429),(959,8121016376),(973,576517932210053137),(974,576514084792041504),(976,101715093700662),(978,837749804301860922),(979,76171477310776467701071968),(980,86446239720617418101612566),(982,8634112177563386011744),(984,981864992377716826),(986,1008905283852796000),(988,708167595791243854139286085654),(989,1139539913039519898),(990,1585335794820972573),(991,136354877939814),(993,1008927827197239452),(995,4722848418613416312911),(997,466993),(999,1135006073687965820),(1001,86446239720557494717898774),(1003,460561452939996877705229623318),(1004,13873068559290258481248),(1005,16711549081),(1007,16711540905),(1008,6510207008),(1009,8928926776787827171359),(1010,68725986557981),(1012,7674638261116592070796),(1013,16644055118),(1046,136355146375274),(1082,109412398843077560908603439),(1102,1008901983707070513),(1103,1504255607157899334),(1104,702645113344237660),(1105,1360112928807968785),(1106,3383583),(1107,119853277724753),(1108,1117019166458323040),(1109,3449209),(1110,66527366348848),(1111,125358017364121),(1112,12550660243),(1113,4722776342873476685846),(1114,206716307144807),(1115,8486484160886587252763),(1116,128654538793098),(1117,3579024160510886273046),(1118,4722776328030002585614),(1119,1585335794821455904),(1120,136354072633434),(1122,136350046101534),(1123,1116971881082789967),(1124,711647912471961630),(1125,1139496477900546076),(1126,986395533261389980),(1127,1090000867967975594),(1128,133605428519114),(1129,8633918497494601515146),(1130,8043618171433854951451),(1131,12987503193784427610144),(1132,133605830647955),(1133,11142297321521979711530),(1134,37782879826509344557883406),(1135,10551893412126692392977),(1137,1089958531535323250),(1138,4722776342873476685838),(1139,11142315338119512449038),(1140,264946674421302480245042307086),(1141,8965991420966902775942),(1142,12322785372643577421855),(1143,1134992874514653265),(1144,1711436585998581813),(1145,1657391190573965353),(1146,10551974489564368805902),(1147,106390194929469433955590176),(1148,10551947470165694996502),(1149,38688983800832165461352473),(1150,8412728728488691384474),(1151,1139547611231568050),(1152,14508844000472308809646094),(1153,10551803340134145040398),(1154,10671571097),(1155,10671562894),(1156,76171477058551796274004120),(1157,86871955701790),(1158,3514721),(1159,4722848418062922276878),(1160,125909182128248),(1161,1292603468309725216),(1162,3449143),(1163,8929282580404407361675),(1164,9298280542509078560870),(1165,8929052892974449565810),(1166,3416379),(1167,2580767),(1168,1089972826193207410),(1169,1134987379708313724),(1170,1008886590141939808),(1171,6862904954082770862138),(1172,1135009372759793820),(1173,1135009373028253852),(1174,15101239504),(1175,8928940290337905188978),(1176,38689205256349839109177376),(1177,9335079445721964413122),(1178,3481903),(1179,837748699420827695),(1180,133605831188693),(1181,64080595611984007657504902),(1182,14094508182),(1183,14765744323),(1184,2351232),(1185,1711436585662947419),(1186,16980418780),(1188,4908798740426169514289282929533042),(1189,1139544860908986573),(1190,6715398548333900587023),(1191,1507377),(1192,819735405792378934),(1193,576477796478664718),(1194,3547439),(1195,819741997224288271),(1196,76472970792326687394119834),(1197,3416445),(1198,3514655),(1199,1026944423119003793),(1200,954862087452139666),(1201,1139534415481290906),(1202,87421711753363),(1203,102815008759955),(1204,16309330098),(1205,873791246241448070),(1206,87421510361227),(1207,842260551895662682),(1208,842269348257251467),(1209,1597590),(1210,878300895263424657),(1211,120410617782426),(1212,2176963526167573512214),(1213,1139547611231699122),(1214,14698143891),(1215,3383631),(1216,436892599262117902),(1217,133048558166097),(1218,3416411),(1219,1135043456143466526),(1220,24181431311140196295327761),(1221,1925166),(1222,8929205996668136276082),(1223,16644833409),(1224,16616688732438838669019731254139215882),(1225,1612355193964904486),(1226,4722848400468722704410),(1227,9335174027912148713666),(1228,114360820310152),(1229,8080597228530393317516),(1230,8265123215508995563547),(1231,16309330130),(1232,15827788350986566361114),(1233,8486340030308973068315),(1234,11437499272096353927190),(1235,16711983288),(1236,16913375441),(1237,806231205188165770),(1238,1414189110826229786),(1239,1116994424628682904),(1240,10551749296938616569873),(1241,8486484158686758821927),(1242,3022976),(1243,1135009373095297180),(1244,1026944423790395545),(1245,386281423141359495153294376992),(1246,3121529),(1247,4722852930459380867114),(1248,123709823754385),(1249,2028404384168011861222355525255174),(1250,544756789526413950583724703884),(1251,9298275992726473170974),(1252,193520556695584),(1253,1026922431410020487),(1254,11142315338119445266446),(1255,8389558379),(1256,12987070831177367150624),(1257,13651153631026661179442),(1258,1089987120515678387),(1259,15369437304),(1260,76170591763467142023053466),(1262,601709589665870997896386068625),(1263,11437499272096421175334),(1265,11142297321521979711502),(1266,2744448),(1267,13208332681418425950255),(1268,12765628834200420999194),(1270,8264857500385557954656),(1272,13873068562593222164534),(1273,139104060407925),(1274,2176968032516785356826),(1275,13651108582383788974135),(1276,94018915745931),(1277,120407194738827),(1278,138555110105300),(1279,128657558593683),(1280,91282533294879697443012622),(1281,76473561164708137047490754),(1282,1414193508872806426),(1283,8264843959346414444571),(1284,3984978645767281827866),(1285,3416427),(1286,8670987648569556943002),(1287,12765561280205473407005),(1288,14698438810),(1289,563003285104230429),(1290,16913277057),(1291,6899915547366716153995),(1293,208915598762076),(1294,120407194837142),(1295,133605361270938),(1296,1657393389530382384),(1297,3449191),(1298,8412728729038447247554),(1299,1026942225169875094),(1300,125359158337730),(1301,9298212941231439978587),(1302,1117027412460847258),(1303,125359426732226),(1304,576490992228941846),(1305,9150269686871960772624),(1306,199027308986435),(1307,133056007438450),(1309,12322780866295170981919),(1310,4543690600296139727320391474208790),(1311,12323560071497702260750),(1312,1896079222515712050),(1313,3947868970543292301326),(1314,10671472667),(1315,10670530575),(1316,1482928),(1317,12148129936),(1318,1630371791766306890),(1319,123155906568222),(1320,8486511167094544711713),(1321,111230473617488214890389534),(1322,9187505493130475708561),(1323,9298167939323516395550),(1324,1504255607157899278),(1325,120407194837134),(1326,15033565265),(1328,1139547611231699154),(1329,12349448337),(1330,12987070831177366765585),(1331,12349415569),(1334,1504245710948802574),(1335,12349464721),(1336,1121524965713928361),(1337,114857251031329094979526763),(1338,73450766964296300484616342),(1339,11812544649),(1341,139104865288321),(1342,6510313551),(1344,136349911883804),(1345,136351925149754),(1346,1585320401323024416),(1347,10671538315),(1348,1441849),(1349,1950088878576943126),(1352,68917073743779359821881503),(1353,1058469622188753101),(1354,1139547611231781084),(1355,990879339733221515),(1356,15101296721),(1357,9150422815861192777755),(1358,136349106577424),(1359,104576695564619044209549341),(1362,9298276039463033012434),(1363,66498742214450520209424524),(1365,123708816728209),(1368,65893320141506466781773968),(1370,133053122240658),(1371,82209907469565501607387150),(1372,10671472663),(1373,226507516346448),(1374,101166748074128),(1378,100615985447057),(1382,14094033031),(1383,1765467133854670854),(1384,8929066404872709161106),(1385,96217939026059),(1388,1139547061408858332),(1389,94909679945352030904270907),(1390,1711436585998639196),(1391,626472622208469602208008650905),(1393,120960977158219),(1394,623996742166823858302160109778),(1395,626472622245376600603949727894),(1396,16309305557),(1397,138555110105268),(1399,1026915284316037259),(1401,127007687123079),(1403,1139536065151606978),(1404,9335174031210213761218),(1408,6715326495144419672203),(1410,10671595667),(1412,8412701696994047139994),(1413,5132063721132041249219137427275970),(1415,819750800968704143),(1416,125359158288584),(1418,819754099772031030),(1419,486445940870864928),(1420,133055538421906),(1422,1139505275000307742),(1425,139103322202320),(1426,9335034388280784339082),(1427,9335174022963675136194),(1428,1612413468148555814),(1429,309521584144417456451582492706),(1431,6715331001493094449206),(1432,309521583849251543470790049826),(1433,10671472775),(1435,123615100291544634567647238),(1436,122407096840658888262115334),(1437,986403780672577695),(1438,11812544665),(1439,133606435250389),(1440,6899902026121131114550),(1441,981870484633411611),(1442,11342651537),(1443,100066833702966),(1444,601707171482019217629267410998),(1445,102816552386614),(1446,100062068351030),(1448,101716369547318),(1450,12349415561),(1451,711654512695975969),(1456,1950085030084952078),(1457,1026941125658214554),(1458,873796744135131270),(1460,8966135548799832473746),(1461,87421711663243),(1462,8486511180284925698087),(1464,126457931284614),(1465,133605831172274),(1466,133605831172277),(1467,8966135553747634798738),(1468,16617053857906804222948496783427518481),(1469,8929066404873044705419),(1472,981872140075745370),(1473,8634085135073625366571),(1474,711647911263723535),(1476,86871082655759),(1478,13577380156182440050705),(1479,4722722293080878473238),(1480,3579024175355299889183),(1481,1058469622188712090),(1482,134156727894235),(1483,837756402579128347),(1485,6789163014883785252999),(1486,1089970077414260850),(1487,1026919682966675591),(1488,68915929865480813361356946),(1489,128655344099466),(1490,837768498281513018),(1491,986391134678106271),(1492,96217938968711),(1493,120407194804371),(1494,9298276039463032791218),(1497,1135030815786868892),(1498,8264857502583775559738),(1499,6862873421734660751393),(1500,54408008319311827923263546),(1503,1099011912761753775),(1506,115460466196614),(1507,37783396502000237560561704),(1508,12322906976431257542726),(1510,1094501163355758726),(1511,788217355763310608),(1512,96217939001479),(1513,1053962719663906954),(1515,824246152782233734),(1517,102815814115470),(1520,9298248963432396005392),(1521,8486321992267675230262),(1522,53199082445646305766228104),(1523,435806883505464542524366454919),(1524,73146911988708436817862795),(1525,123707272921142),(1526,1582191371073917348503010435743750),(1527,11745353863),(1528,6789199049178161004692),(1531,16711549097),(1532,1053929182612791326),(1533,127004197077022),(1535,208915598835820),(1539,12765628834750780792858),(1543,1135044011537260713),(1545,14295900304),(1546,9298212923638247186507),(1550,92369581219870),(1551,819754100107386934),(1552,8412728727937257545882),(1553,1026944424931451074),(1554,123707272380440),(1556,87421443252359),(1557,15033810990),(1558,1053963273782313164),(1559,136355885252795),(1560,9298167906338033598497),(1563,16712007861),(1564,6715331001493094588470),(1565,120406858768467),(1566,13208386729564038815782),(1567,1117015866649149592),(1568,8043618171440365453455),(1569,133605360787591),(1570,12282405014),(1578,15100256337),(1579,1135043460975263849),(1581,123154966773841),(1582,96217938968721),(1583,247607957310063223079140941863),(1584,788216804329463838),(1585,1008893188419747873),(1586,1117021365884239977),(1588,1116991675178483832),(1591,13355924648408021327914),(1596,1026944424931246237),(1599,1135043461781430389),(1600,76171477310752275358351477),(1601,124806650757288),(1603,6789108968389319221384),(1606,8929206002164486258781),(1608,9150404784419448447030),(1610,13872528070710125191224),(1611,990912328102273181),(1612,100615985537169),(1614,123157852962846),(1615,1058466323049701515),(1618,102815612780574),(1621,711647909250457630),(1622,120410617364555),(1626,1121530463204958380),(1627,11437499272096421175318),(1629,810742502202212376),(1630,1053941280395296874),(1632,1026919682631098536),(1634,98967590600782),(1635,1035927975088218151),(1638,1139547611231748280),(1639,1008926170479853643),(1640,16980418618),(1642,8633913996085943459883),(1645,1008905284121591904),(1646,702645114417979425),(1648,711654509138894875),(1650,1008885483583037465),(1653,1035926881885814886),(1655,9150620988537844391975),(1656,1094500068474699926),(1660,87421510344839),(1661,10671571079),(1663,1008859096243494927),(1664,8634112112688173015079),(1665,13356005718149585920047),(1666,138555110088899),(1669,222109000056931),(1670,67705712670180088998838368),(1671,123315045737123898500644930),(1672,123314898185690955624579138),(1673,123617129618052973334986786),(1676,96217939001489),(1677,1914089222441812010),(1680,252561531298705554139634548742),(1681,87421711687819),(1682,117570471193471488694116358),(1685,792729753094307879),(1688,117570471175457090184601610),(1689,1693488158186725432),(1692,11437526291494759424041),(1693,6288294709540321106910483858055195),(1699,9187505493131415535773),(1701,549957784193497929607120731413282958934050),(1702,1360188245690073102),(1703,122406174417886809864421391),(1704,950361788171845811),(1705,1089998668676251814),(1706,1414189110826254383),(1708,9297870667660967288857),(1710,86441553765684210439553055),(1712,9187505493132220842129),(1714,15369650290),(1715,9298140877039728304144),(1717,309517351944682983435171766286),(1722,136351992578168),(1723,8633724794875492786192),(1724,133053457694834),(1726,6863008500583537827867),(1727,1008900885806555232),(1730,8154397742011788673160),(1732,68916483330841323259461772),(1734,122407096840672632358789126),(1737,6862891410292029530143),(1738,108203104088588605979025455),(1744,16980402344),(1745,1139547610560651491),(1747,139104865288312),(1751,6862837367096501084191),(1754,111230473275186604052709406),(1756,79170072092719),(1760,125355601141899),(1762,6862891436128740794384),(1765,981883686357368922),(1767,711654513232846881),(1769,9150566947541339070491),(1770,810742502202146832),(1771,54408008319310178454085665),(1772,9298275991627162722397),(1775,16711491729),(1781,981863889644150799),(1782,11142815284410213326886),(1783,138554169466958),(1784,702645111263707169),(1791,119858043002970),(1792,76473745663674068514472104),(1808,1135043461848514770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576101 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x836048813d1201 0x3cc1068ac50f19 0x80c1bd876d188a 0x275c016800b0006) (w 0x203c10483050b6a 0x81c615851f0092 0xc040e781ed0066 0xdec49581150062)) (q (w 0xb400580030406 0x45418285b513ae 0x253c10c8033039e 0xb62f58115060a) (w 0xc62ec84b1030d 0xce6e786110e91 0x1263a380fb0fe9 0x21c417a80fb097d))) (q (q (w 0x4563fb878d0e92 0x73e3cc83790911 0x202a101c2f5098d 0x81e3c4884502a6) (w 0x67a104c15313d1 0x1d12106c66911aa 0x25040cf421991f6 0x9c660a8864843f)) (q (w 0x1fdc3a480fb0a8d 0x21b41dc89be8547 0xab622d8857108e 0xb1e42a8271147d) (w 0x1e5a170c0fb08bd 0x61a171c791192a 0x86440542e588ea 0x97e12f8a948433)))) (q (q (q (w 0xb9e1ea8a5918b5 0x1e2442282190fe5 0xbfe489819e8433 0x1e32180c107190d) (w 0xbd4256430599fe 0x339446f872286f7 0xf2e2218042874f 0x15cc2b783e51bdd)) (q (w 0x12b619b8c628913 0x6b2258cc8d1131 0x23fa012c109004a 0x343a25ec0df01ba) (w 0xaae15581a107c2 0x373a114c48f0451 0x1e2a281c78d065e 0x286c236847b13ba))) (q (q (w 0x132c4e3895b0f2a 0x1e1c3c78793139e 0xc3c2ac89870f32 0xcb453787590842) (w 0xcc4281832b065e 0x140c30d8ca48a07 0x2f614e80bc8a07 0x1e64236867f0f2d)) (q (w 0x1e3c3c387951266 0x2894033451f887a 0x147e28f878f0f0e 0x1ffa299c767145d) (w 0xcd63b08717066a 0x15b22c2c39907a9 0x33843b1456d8a7e 0x1d9c4994587827e))))) (q (q (q (q (w 0x24ca2d7c4a50ee2 0x20322dfc8131012 0x1d22c3cb430b0e 0x1602020c2930082) (w 0x35f43fa4075846a 0xd661ac84f88bd7 0x184617a802d0ec1 0x2f32326ca1f00cd)) (q (w 0x18443994669800a 0x85c10984fa8c23 0x1f765f187fe8da7 0x1bc2461c23511b5) (w 0xe1420b48d580ee 0x105e24f84d2870b 0x54c11dc6410475 0x254c12781511672))) (q (q (w 0x289224fc6490dda 0x317c2c0444d889a 0x70c2ec46418d2a 0x33e452d48e187ce) (w 0x26d42b948fb82c2 0x17643ec886a91ff 0xb8a3ecc4130dc6 0x27ec34e42e3938e)) (q (w 0x244e23e8a7c9203 0xbbc4898b310b99 0x104c37185b90dea 0x2cc415d8d4a9227) (w 0x12042e6853f0a8a 0x18842dc82170a32 0x165c3b2875b0ede 0x104c37a86e308fa)))) (q (q (q (w 0x85e2f180e50dba 0x1de410b84ab0ef1 0x19fc3bc42178eda 0x12aa10bc43f042e) (w 0x85e3bc82170c22 0x239c46d8d4f1a15 0x192426d447d846a 0x17bc0eb86351a9e)) (q (w 0x340c23e827f0506 0x368c65a447d846a 0x184630387988b9b 0x1d9608e81170d51) (w 0x29d40b6817316ed 0x19845ca494199e2 0x16324a3c40b08ce 0x1612330c1850cc2))) (q (q (w 0x524c3c3e90106 0x45c08e854b0386 0x2786207818493b7 0x27a62d38a610b16) (w 0x27ae42780830e55 0x47408b817103a9 0x13bc205894112ee 0xcdc19d80109283)) (q (w 0x286606f8b7093df 0x28e62f084730f39 0x19ea51fc32d1241 0x6b40d5811d02de) (w 0x5cc0b7898c94bf 0x29a64588a5f0352 0x6940158be90cf5 0xb44588a5f14d2)))))) (q (q (q (q (q (w 0x26d64da8582834b 0x1cb252fc51916f1 0x2c1433d4a6992be 0xad2535c21d1a46) (w 0x29d6195802d1162 0x177e2ef83311131 0xcc46bc81f31231 0x225c313891505b6)) (q (w 0x3ec37882f500e2 0x10a378c02d1002 0x28fc09a839316aa 0x214408186f10ea6) (w 0xa5c3f3872d00fe 0x3640028a750f2a 0xcb44a4404381aa 0xcb448d46f1947e))) (q (q (w 0x1f8c46a8be49233 0xa4c113832f0ea6 0xb440082eb173a 0x10c3788919065a) (w 0x2c06c82a501aa 0x2ad453a8795052e 0x17742644043805a 0x18b444b83311132)) (q (w 0x24845338d78854b 0x40c4d846f1865a 0x1f9c15286f10e5a 0x13244aa88a2854b) (w 0x8ac44b85dd0e5a 0x22643f386f10652 0x10c15281370662 0x28fc5cd8d788087)))) (q (q (q (w 0x24140b7867b02be 0x1114021879512ce 0xb417088008087 0x6943ca42a58ea6) (w 0x40c2ef8043054a 0x1e5404888508087 0x10e3f38043034a 0x20ec43f8461164d)) (q (w 0x21bc1c885e3112e 0x6ac3ca41a58bce 0x2392152c13702a6 0x21843ca807f0206) (w 0x190416c42e18e5a 0x9ec2efc34505d6 0x1486264865f0a42 0x6b40ad815d1319))) (q (q (w 0x20e429080f30352 0xb84016880110fa 0x56c03b88e282b7 0x75a0adc81905c2) (w 0x7bc25f8d8d05da 0x9ac116831703e2 0x75e264895504d2 0xbac25f899105b1)) (q (w 0x9ec140827d068a 0x3cc086875303ae 0x55c15281a900ee 0x132432f815b026e) (w 0x200443e88390f8a 0xb843968861005a 0x1f9c0218819034a 0x14840798ab082b7))))) (q (q (q (q (w 0x56c3bb814904aa 0x200443e883905c2 0x6944308819005a 0x270a0adc7e70086) (w 0x8b40f881ef0572 0x9a41358b9d0466 0x1f1413d82930522 0xb4400887d1072)) (q (w 0x1d4c07e865483af 0x20e45ce89210422 0x956016880110fa 0xe5c03484030c09) (w 0x17940c485cf0832 0xcf444c84b108a6 0x1a54119822d04aa 0x75c52483450b02))) (q (q (w 0x1640c080770186 0x2ac07981a9035a 0x13244aa84cd0c3e 0x1ddc0a484cb12b6) (w 0x1a608188611032 0x626264865f0bbd 0xbcc3a9844f112d 0x8b432a82d905e2)) (q (w 0x197c2c086950c82 0x21f401688010992 0x148404780891072 0x200443e883900d2) (w 0x20643bb8149005a 0x40c6ae406990c2 0x206403487950113 0x1a6266895d10c2)))) (q (q (q (w 0x3cc044892f0f29 0x24453587948113 0x200443e88390a42 0x13344ae8089005a) (w 0x89c0d384d28113 0x29241a283130162 0x75c4b28a5501a2 0x1e5403b86710352)) (q (w 0x4dc0aa8153054a 0x13244aa80690112 0x2064016883b10fe 0x1f9c0ad885110c2) (w 0x1dda034c1a50086 0x61c44c8475067e 0x69443081030de6 0x1762034c06910de))) (q (q (w 0xf94044c5e70206 0x21fc2478504811f 0x29a41d940b19076 0x167c4da827b050a) (w 0x134c1ed82030b42 0xe4444c88390f8a 0x225c43f883b0162 0x10fc3a9802d1002)) (q (w 0x10c034808f10de 0x2cc417c40438fce 0x17442e785a10b3e 0x20e43e2804308da) (w 0xe44265895b1132 0x200444b82f50162 0x21bc21f8753005a 0x21bc21e8069011e))))))) (q (q (q (q (q (q (w 0x1c2021c851011e 0xf8433b406981f6 0x23dc0c385d908de 0x2ba047c4cd121a) (w 0x2b8c52c40af8c1e 0x32c22e40b188da 0x133434c814d0a8e 0x11b420e83d48197)) (q (w 0x3462358467072a 0xe5434f88d708c5 0x4dc0cf868d114a 0x156402140d181a2) (w 0x2c0168ad08207 0xe4443741558482 0xf94509415b8bce 0x2264c18088830f))) (q (q (w 0x273a0d2c55b0085 0xce444c41a78b2a 0xa2c1448b9d0db2 0xf6c448804304f6) (w 0x2fdc3bf88968087 0x694445833d173a 0x75e1a282eb1492 0xbac0d28709146d)) (q (w 0x75c044886f068a 0x104c31540438086 0x11b4499889902b6 0x224437883b10fe) (w 0x21bc02184d31122 0xd8451740438112 0x21fc41d808910de 0x237a021c1030086)))) (q (q (q (w 0x54c0d14089836e 0x30f42b086ea8207 0x39a0adc4cf0d72 0xdc38581f3050a) (w 0xb42ac89c10e7a 0x28bc21d859d00ce 0x178c3a2874d0e86 0x1d3c21e87550a26)) (q (w 0x1d5c2cb8620806f 0x1d0c3a680431616 0x10d421d80370eaa 0xde2ab843d0e9e) (w 0x16e423b8d131a21 0x8bc5e384bb098e 0x23cc3718639137e 0x1b0c20986cb0a7e))) (q (q (w 0x1aca073c5e3099e 0x270438581a3850a 0x1cdc0738747144a 0x1d0c3a6874b0e82) (w 0x39e016873d0756 0x39c0d2c3310ead 0x156c3aa873b0ea2 0x1d0c517843d0876)) (q (w 0x13dc01b87450e9a 0x75e2058ada81cf 0x75c02142418b2a 0x273c2ca859704ab) (w 0x289439f843d0eaa 0x180421d874d0e86 0xdc3a880e70992 0xeec205895884fb))))) (q (q (q (q (w 0x10a140c43b087a 0x1d439d42418482 0x1d5c14081370ab6 0x39c39f875104fa) (w 0x178c3a68743006e 0x23a213ec43d0eaa 0x1cec04183e9050a 0xdc3a887450ab6)) (q (w 0x9f43a380e70e7e 0x24cc51789c10e16 0xa0621d874d0e86 0x1c2c152c2010dad) (w 0x14fc2dd873312be 0xe6414087570bba 0x39c39f827d0e8e 0x10f43aa87430e9a))) (q (q (w 0x39e3a280370ea2 0x270213ec597139d 0x16543858b9500ce 0x28bc303862107d2) (w 0x1d143a8874d0e86 0x1d54289803709c2 0xa06073874f087a 0x16242c5833113c1)) (q (w 0x165431042e1805a 0x1d3c21e875505c2 0x1d5c01b80e709c2 0x165c0d242818502) (w 0x10c21e87550c42 0x696073874f0502 0x17dc2a082310a55 0x1b0c37b83710cee)))) (q (q (q (w 0x288c15f86d30b32 0x39417c8621099e 0x10c26b81a50e7e 0x1cdc2f185130502) (w 0x28bc1d5874b0e82 0xdc3a8874d0e86 0x1d54073874f0e8a 0x27945e44037887a)) (q (w 0xa0614288ac834b 0xdd2170c50d00cd 0xa7433f870508ae 0x11c432742f18b2e) (w 0x2c1439c439188de 0x11f21cbcd23043a 0x1b0c14e82990536 0x132426786cd12aa))) (q (q (w 0xeee5b980428537 0x32ec6ef842713f9 0x100e19f833b066e 0x198424c80d9144d) (w 0x75e20581d70b1a 0x19fc2be81371875 0x10c2cb829d0e0a 0x39430086dd03ae)) (q (w 0x32ec6ef87550992 0xcbc19d83370e7e 0xb439e874d0806 0x1d2419f87570bc2) (w 0x14744e9875483af 0x354c2358b0907fe 0x7b40f9836f0e9e 0x1a2c36e82db07ae)))))) (q (q (q (q (q (w 0x1334072829d0cbe 0x2b442f0873f0992 0x287c1f387570086 0x1d14079873b067e) (w 0x16c0d4863700ba 0x296c0b0873900ee 0x183438588fb12fa 0x1cf43a4874d03ae)) (q (w 0x25f439c41d7805a 0x373c66e89fb043a 0x22820ebc74903ae 0x1d242f3873308ea) (w 0x10a201c1d70e8e 0xdc3a4441d896e 0x1c5c04087f2884f 0x1cbc0408852889f))) (q (q (w 0x11f62f387f688af 0x21c224cc5e70e91 0x12c63cb872f0376 0x2e0a25bc5e710ad) (w 0x10f4416450d8bce 0x2a0a28ec5e710da 0xcc421e851d046a 0xcc422d451d942a)) (q (w 0xda286c51d0a1a 0x178c401451d81f6 0x11143ab452b805a 0x15f622287488ac3) (w 0x1022ddc5e710d9 0xa3614684d30942 0x17766668a7114c1 0x163c18c891f1361)))) (q (q (q (w 0x23145418a9b153a 0x29c59e8bf7051a 0x3841b381a9133e 0xacc00980d901ba) (w 0xcc419f833d030a 0xa5c286802d142a 0x163c28445df858a 0x23145408a83153a)) (q (w 0xa4c11185dd026a 0x3540d4899f014e 0xacc06c80dd01c2 0xb4198833f030a) (w 0xd0c13d82c50a1a 0x35650a85df04b2 0x298427085431905 0x61415980e10b4e))) (q (q (w 0x263c22d8331067a 0x354159c2c5005a 0x236c3e589de81ab 0x199c3328935122a) (w 0x14260f9829d0632 0x9b416c80771571 0x199c3328935122a 0x17765d680428a87)) (q (w 0x14c22efc5930085 0x24fa2f0c35f080e 0x179c40745e5891e 0x183e2f3876c8c0b) (w 0x14b230fca1508b5 0x9a22b1c3d50ac6 0x18ae3338935129e 0x14064bd85011999))))) (q (q (q (q (w 0xc62327c5e719b5 0x1404021829d0c56 0x11f4302864f061e 0xcc406a850d005a) (w 0x10f430f8339067a 0x123c2f288fc81ab 0x263c09b81491182 0x290c1428a9c8a03)) (q (w 0xb240f18501105a 0xcfc5408339067a 0x35430f83311506 0x118c20f828c8c57) (w 0xe64460848f0bca 0x18ac3f58563072a 0xc7433386890d86 0xb2454081e30a02))) (q (q (w 0x3544c7882d1506 0xcc419f833d0672 0x1faa06ac50d0c3e 0x263c4e08a9d0106) (w 0x154c2f081d88593 0x251430a833d0592 0x263c07480d5005a 0x18cc1cc87ea83b3)) (q (w 0x764236848f1182 0x2a04416850d1506 0xcc4074898f067e 0xb2621e81d981d2) (w 0x116c19e8ddf0c9d 0x2fdc19e864e883f 0x20c423446388b6 0x107c06a85e70e46)))) (q (q (q (w 0x764164845b0672 0x7662f3886a81ab 0x3802164c5e7108d 0x107e4bd85a70b46) (w 0x6aa286c5e71051 0x3522a9c5f90302 0xce450a45638aae 0x17864e08a2e8b47)) (q (w 0x29ea2f3c5e3107d 0x9dc10245f9887a 0xb42d183130bf2 0x178c3aa4205887a) (w 0x140417584088b47 0x13ea204c52b068a 0x18d424e84dd0ad2 0x8b432a85ef0116))) (q (q (w 0x7cc06a85250466 0xc7441e8881053a 0x197448e8a2305ea 0x1a9c0d886250c4e) (w 0x7cc4bc82990396 0x159c057449d8a56 0x137413584fb0c96 0x2a7431a807b006a)) (q (w 0x9ec14986550bde 0xbd41a2883d1102 0x245451182d905d6 0x7cc10880d50a4a) (w 0x14ac14e82990396 0x2a7201ac22d0466 0xa4c32a826b00f6 0xd1441e888104f6)))))))) (q (q (q (q (q (q (q (w 0x14ac10882eb05ea 0x9aa03dc22d0466 0x13ec27f8569003e 0x19542f7863509ba) (w 0x354292883d1102 0xa7414c81cb03e6 0x178c11682330a56 0x1ec16c865b0d72)) (q (w 0x7cc10880350c8e 0xba414640358a56 0x8140f181df0bce 0x236a03dc43d142a) (w 0x150c49a82eb129e 0x6f401a831d0cce 0x1274462807b153a 0x25e414b829d0086))) (q (q (w 0x158c3df81f30422 0xcc454185010a56 0x8140f1833f1502 0x10a201aca15087a) (w 0x1ee01786690816 0x199c17589351a99 0x10c14e8a0513ea 0x23140d6807700f6)) (q (w 0x140401a80f301f6 0x7cc0f183311506 0x2a0429585630f7e 0x10f41028a15067e) (w 0xd621f843d0b46 0x118a03dc30b0c9d 0x1ea057c03503ca 0x2bc1a2807b861e)))) (q (q (q (w 0x19c54a40af806a 0x35427989968397 0x81601a850d08b6 0xbb433284e71481) (w 0x8b411980fd01ee 0x14244bc89f50636 0x183c3028149053a 0x7cc22d833f0662)) (q (w 0x1654016803508fa 0x126410882250b8e 0x1ec19c84450c9e 0x10c19e803508b6) (w 0x76405782050396 0x12dc06a845b0aae 0xe8c3dd40af806a 0x8164d384368397))) (q (q (w 0x15240e5869709c5 0x1ec4d3820506c2 0xd4286845b067a 0x263c05780d50aae) (w 0x2be4c58035806a 0x193a06acb3d0931 0xef41458a7b087a 0x72e19c833d006a)) (q (w 0x134c2e1894b088d 0xa5c5df4225928a 0x1804502831b0086 0x372c0a48c070d36) (w 0x1a3c23685d3091e 0x2bc65e81eb067e 0xce401a83bd198a 0x8941a242e9867a))))) (q (q (q (q (w 0xcf40f581cb05d2 0x72c5fb41eb8672 0x72c1a241eb83d6 0xe644c488c4844b) (w 0x2dcc21788c10852 0x1384198802d0dfe 0x231c057882d0ab6 0x6f401a83bd0fd6)) (q (w 0x168c19f8a81153a 0xd9c280828d081e 0xcf41aa82251502 0x2cf40f180af067e) (w 0x8960e581eb14f6 0x164c5b486f90cd1 0x156c2708331005a 0xd140578035077a))) (q (q (w 0x92a112c1cb044a 0x3cc28e88c5005e 0xd14540855b0812 0x78c0578331067e) (w 0xef40f58a7b167a 0x89402181cb006a 0x281426b8162851b 0x20b42ad85010f7e)) (q (w 0xcfc01a83bd1502 0x7ac53d81e3015e 0xffc1128043053a 0x7ae4c78163851a) (w 0x32dc36f82ed0b49 0x10cc1b880f30cde 0x144427c836f0592 0x172410285c70756)))) (q (q (q (w 0x199c35c850d0b6a 0x13b41a683ff122a 0x165406a857f0832 0xa7433286dd0af6) (w 0x16ec2ad81d909ae 0x78c20f8043140a 0xd41de80af0566 0x58c0f5864f00f6)) (q (w 0x2be0e58339067a 0x11a420683a512d5 0x8145e8849712ee 0x52409e84b7149e) (w 0x183c32780af026e 0x58c0f5807b0a1a 0xcfc19e8035077a 0x2fdc295407b8672))) (q (q (w 0x2c5401a83bd0516 0xb403d8339067a 0xcf43ef8ba480f7 0x1ec01a83bd0672) (w 0xcc403d8a830662 0x1ee2118042806b 0x3a2057c58b0085 0xd422840d5806a)) (q (w 0x5c431b403581aa 0x224c487886281ab 0xf8c51640e9806a 0x10fc3ec4163972a) (w 0x2f142c481230b2a 0x1de20e5c0350bfe 0xe4409f887112be 0x72c1ff87c708ba)))))) (q (q (q (q (q (w 0x115c04683710bd2 0x220441e80e9034a 0x223441f88830f92 0x224c1cc80cb032e) (w 0x133434c886310a6 0x120a0d2c0350ab2 0x21c4397844912be 0x25740d283e507d2)) (q (w 0x58c4318067099a 0x17fc429883f1106 0xca41578035032e 0x11c00186030656) (w 0x35d41458d2a808f 0x200c264865f05b6 0x27419482970c06 0x11c3cb897101e6))) (q (q (w 0x186c6ba4047806a 0x1d540d8870282c7 0x11c31b879702c6 0x6c422b845e808f) (w 0xcbc6ba87790132 0x1e5c3aa80fb006a 0x2cf46ba40999006 0xcac4418099173e)) (q (w 0x7fc6ba40998c06 0x23ac04c8883173e 0x20fc194832b008e 0x11c0168ab4808f) (w 0x2d945b84099800a 0x26435480e1107e 0x11e194804702aa 0x2e9a04cc09f0821)))) (q (q (q (w 0x3a20aac3a901c2 0x1dc13a815507d2 0x1aa42ac88530132 0x26c397809d013e) (w 0x55659e87548133 0x10a0b1c2af0085 0x6dc0aa41a58cd2 0x87a0aac72f0f2e)) (q (w 0xca0e5c0350122 0x1f6a0ecc1970676 0xd447f41eb851e 0x372c1488dea83ff) (w 0x11ec5228712840b 0x331403b832f0d1e 0x81414887cf197a 0x8d44df421f8526))) (q (q (w 0x3314102821f174a 0xa4c3e78cbd0a7e 0x2882102c0350522 0x199c50485fd079a) (w 0x4dc0b98ba5135a 0x32f429f82050356 0x1f3c662807704f6 0x28c2102c2910526)) (q (w 0xd429b829d04ca 0xa840418cc6843f 0x4dc079821e844b 0xa3603b81ab035a) (w 0x20143fb848514f9 0x2082157c7f30ec2 0x10a159c7870122 0x163402142c98816))))) (q (q (q (q (w 0xbb62c8804285d3 0x13921b3c4df0085 0x15d415a43718aea 0x68601a81a0856b) (w 0x16f21d1c5a70085 0xd42dc43a5806a 0x1026207804287c7 0x1742205c0350ae1)) (q (w 0xd42b7440d806a 0xcce01a8332881f 0x15ca20fc0350b9d 0xd422f4423806a) (w 0x115e50f804288a3 0x10a22dc57509c5 0xd4498445f954a 0x11f601a84be88c7))) (q (q (w 0x14c224ccae50085 0xd4209449d8aea 0x12de01a84c68827 0x39225fc0350991) (w 0xd426540e5806a 0x132601a84cc898f 0x10a265c035099d 0xd42a344cd9272)) (q (w 0x137e01a8576899f 0x2c2a271caf90085 0x15d456c44e58aea 0x140659f804289ff) (w 0x10a284cb770085 0xd42ec450d96ea 0x14c62ba8ad08a57 0x10a2a1c57516f5)))) (q (q (q (w 0xd448745479692 0x159e01a8b8c8ac7 0x10a2b4c97b0085 0x15d45f0456f977e) (w 0x15ce5ca80428ae3 0x31fa2bbc0350f39 0x15d464045898aea 0x16362d680428b17)) (q (w 0x303a2c8cd050085 0xa9c02145938aea 0x168e5b48042854f 0x10a2d2c0350d29) (w 0x10a2d3c0350d46 0x15d446745ad99e2 0x16ee01a86c88b73 0x1ba22dec0350d99))) (q (q (w 0xd437545c3806a 0x13a601a84e88b8f 0x2e3a2e7c0350dd9 0xd42c045d1806a) (w 0x174e01a87048b03 0x1c221f5c03507d5 0xd43cd45d98aea 0x179e2ba87a68bc7)) (q (w 0xbe22cec59d0085 0x2b9c02142f9806a 0x180e01a87d68bf3 0x22ca302c0351141) (w 0x15d4090460f806a 0x11862ba84608243 0x10a30fc8d90085 0xd4324406780ce))))))) (q (q (q (q (q (q (w 0xc0e18180428c4b 0x114a313c8d10085 0x101c0214453806a 0x10c01a86c0880f) (w 0xbf601a82fc8c57 0x10a036c57500d9 0x298402144a98952 0x18d64ee80428c67)) (q (w 0x2fa29bc0350a6d 0xd445e40bf806a 0x16a62d480428c8f 0x26fa297c0350a5d) (w 0xd41724649806a 0x192e2ba891685cb 0x1b82327c03512a5 0x2c6232dc043006a))) (q (q (w 0x15d4282465d8aea 0xd40fe80428a0b 0xc601a803083fb 0x10a1bac03506e9) (w 0xd417f466592d2 0x97e12f804285ff 0x2b7a25ec4bd0085 0x193402146678aea)) (q (w 0x19a601a89948c9b 0x452101c0350405 0xd41554115806a 0x86601a82188557) (w 0x1222151c0350545 0x27a40214489806a 0x62601a81888cdf 0x190203ac03500e9)))) (q (q (q (w 0x19840214641806a 0x130601a84c08cc3 0x26d224fc035093d 0xd40474671806a) (w 0xb8e01a82e2811f 0x244a33bcae90085 0xd4290467b806a 0x15d62ba89d48a43)) (q (w 0x2382346ce210085 0x25040214695806a 0x1a8e4a380428d2f 0x342353cc430085) (w 0xd406540d1806a 0x56e01a815a8197 0x10a2dbc0350b6d 0xd4178404385c2))) (q (q (w 0xd601a829a85c3 0x7f214dc44d0891 0x2474407818309be 0x215c263895b130a) (w 0x245407242f190e6 0xb743d8444d85b6 0xfa434582970b0a 0x1ab421684c908fa)) (q (w 0x152c4a882f5002a 0x27404c88b101e6 0x6ac68c81a900ee 0x2662ac802d17de) (w 0x276c52e832f1375 0x6a468c8923124a 0x10f45f786371162 0x132204cc3310132))))) (q (q (q (q (w 0x248a16ec47b1342 0xaa409b82dd0662 0x10b42ac86ad12de 0x2640b58bef02de) (w 0x18de16483a88133 0xc72360cbd712a1 0xc760a4847b0b76 0x11f22ddc3e503fd)) (q (w 0x135c68d46c9853a 0x213442786cd8996 0x202c324880c8da7 0x1b7e2898c3c8c93) (w 0x205c40a8d950fd9 0x1ba610e8d0c8dc3 0x202a375c55f06b1 0x1fca376c80f0fc2))) (q (q (w 0x6d43c946f18fc2 0xa7433446ff8eea 0x348c10e89508cd3 0x1e0438b8703960a) (w 0x1c5a382c1b90386 0x1f0c34a8b2f043a 0x6fc32246958fee 0x1a540b087610e13)) (q (w 0x10ec22187f70e7a 0x29f43fb469588da 0x2012385c46d0fe6 0x1cb640187138cfe) (w 0x1c2c236843d0942 0x10943fd87f106da 0x191234ac7f30d2a 0x5f459187f7036a)))) (q (q (q (w 0x1fda0bec7610f02 0x1a540be473395ee 0x11b43fd87f11452 0x11b4401867f100a) (w 0x1e04482873c82fb 0x1fdc32281b5037e 0x5f433f880515ee 0x11b43f887fb1006)) (q (w 0x1c243fb417d8ec2 0x1c26222843d0e7a 0x5f63b0846d02fa 0x1c263b0846d0e11) (w 0x1c2440183310e25 0x9f43ff470988da 0xcc42ac8713900a 0xcc37847399006))) (q (q (w 0x1fdc04c8781088a 0x241239cc739087a 0x1cf438b821d1682 0x6d40df81c10f02) (w 0x1c5a39dc7610de2 0x1ffa3a0c1bd1382 0x25443f9864b0ac6 0x22c403b87f507b6)) (q (w 0x2d040d58a9109a6 0x25422b1c7f10ff6 0x191c3fa850b0232 0x27042b18781129a) (w 0x228c11585308233 0x12fc0e58955026e 0x142e38b83bd0fe6 0x158e08e81210359)))))) (q (q (q (q (q (w 0x1428587811522 0x1fc43fd89c10232 0x28bc21f80370e82 0x1fc43fd873b0fee) (w 0x46639c87090ec2 0x5f2285c4850cfd 0xbdc59841198232 0x12ac5ff83e3090e)) (q (w 0x1fbc3cf8c910cfe 0x1bd437188030ec2 0x1184402417d8826 0x10fc01b84d302fa) (w 0x1fc43fd8119087a 0xbde1b08c3e82fb 0x5f43fb81bf0de1 0x2d3419943618ec2))) (q (q (w 0x13144a7840a890f 0x14f42a78b510de2 0x201408c848709fe 0x104c34f86cb0a16) (w 0x1cf445784451006 0x1fec0be87f706c2 0x254208cc7610fe2 0x30a40becbab13f6)) (q (w 0xd863c0873d0e2e 0x157c0db8ab70339 0x307c1458717129a 0xcdc5a38bff068a) (w 0x25741f1843f0e7a 0xbac30586e30dea 0x165c25584130992 0xf8e5f587810232)))) (q (q (q (w 0x1fc4252846109a5 0x4641f188050ff6 0xdb41e18aa687c7 0x18542698435090f) (w 0x2cba262c1610922 0x1fc421f84c50ac6 0x121c1f181190ff6 0x1fec30a84d3086a)) (q (w 0x10fc08c83e30fe2 0x12946a3872c87c7 0x1fec1f1846d1452 0x1fda1f1c1190fe2) (w 0x129623683e30c8a 0xcdc5a38c1f0fd1 0x6ec39e87170326 0x1fdc08c84a50372))) (q (q (w 0x1fc4514878107c6 0x10d41fb41198ff6 0x189c1c683b706da 0x1c5c38187608327) (w 0x6e40e181bf0f02 0x1fc43fd873d0e66 0xd1419c8c1e86db 0x1cca1fbc33d16a2)) (q (w 0x1fec1fb87170382 0x1d821b6c36d0fe2 0xdb61b684a5867e 0x13fe0df85e10fed) (w 0xdb43f887fb0ec2 0xdb619f83f70e7a 0x1cf41fbc43f0fed 0xcfc3b081bd0382))))) (q (q (q (q (w 0x30921b6c36d0e2e 0x18aa29ec7610e82 0x299c5a587ed09be 0x1cf40e0871716a2) (w 0x104c37a87f7037e 0x12fc30084c90d32 0x18aa2a7c36d100a 0xd1440187a10a16)) (q (w 0x1fd41b688050fb6 0x6d43c08c2902fa 0x6fc39e81c10e2e 0x14f415745e18fee) (w 0x1a7c19942af86da 0x17862f087608a7b 0x1d842f082910a9d 0x1124614817d0fea))) (q (q (w 0x1cf20bec7f10ff6 0x1fc43fd817d09fe 0x26e43fb417d8ec2 0x1c5c0de81c10e7a) (w 0x1d843f887fb02fa 0x112438b417d855e 0x6d40d9873d0fee 0x1fec0be87810362)) (q (w 0xd820bec7610fe2 0x12bc0df81c1036a 0x1d840be836d0fee 0xd1409980c08367) (w 0xabe21f81b28267 0x5f424683e300cd 0x1fec22343618366 0x111e1b081b30fe2)))) (q (q (q (w 0x12cc496867f0085 0xdb440287f10ff6 0xd840d9817d08da 0x102021c4471006) (w 0x10c512848b07ea 0x292422389af0626 0x5f43f887fb068a 0x10e1b082af0366)) (q (w 0x105449683db0ce1 0x20143f7879f0966 0xd840d9817d06da 0x10c60f82b904f6) (w 0x1fc43fd8c231006 0x6cc21e81b302fa 0x1c5c0de8c248087 0x10e3b081b30086))) (q (q (w 0x5f63f887fb115d 0x1ce02180b900e6 0x5f205cc1910085 0xcdc60f417d8786) (w 0x1cc0be80b70086 0x1cc05a834480e7 0x10c180895082fb 0x64603981350056)) (q (w 0x1640ca81190c99 0x64404a806b00ba 0x302035c0730086 0x307c035817d0172) (w 0x1ae021806b01da 0x1ac021830d168d 0x37c06e82e880d7 0xfc5a3804280e7))))))))) (q (q (q (q (q (q (q (q (w 0x42c09a403f80d6 0x1ae59e8a970446 0x2e63c081bb07ed 0x1c5c0218b4700d6) (w 0xcec5a8406b807e 0x2fa035c04300d6 0x1ffa05fc53f0732 0x128c4dc40c18aae)) (q (w 0x4660ae890481db 0x3b43fb81bb0f02 0x1fec3f8804300d6 0x19a0bec03f0e2e) (w 0x42c0d48a1d0d2a 0x1fdc0dd878102fa 0x1fc43fd806b01da 0x62c01f87170086))) (q (q (w 0x464021810b0352 0xfc38b80b90086 0x1ae14b82e8807f 0x2e63f887fb12bd) (w 0x1fec63c40ed8086 0x466021810b8fe2 0x201450d80c113e1 0x30637a86e306da)) (q (w 0x15b451088f114bd 0x27c42ab87ff0a7e 0x1bd4060847908ee 0x1e7c3fc86cb0dc6) (w 0x10c26287f50fde 0xdb440287fb0fe2 0x134c1ed88030422 0xfc39e81b70f02)))) (q (q (q (w 0x2cbc03b8b328183 0x155c21a84870c5e 0x1dfc06087fd12fe 0x46430a84d307b6) (w 0x2d1c1758bf71006 0x1e0426287f5068a 0xfc39e8717036e 0x3063fd87f10086)) (q (w 0xdb440282010fe5 0x1b2c595840e8233 0x22b4289841307de 0x1ffc2ab87fd0c42) (w 0xa2c3f687d10232 0x200c5a3832f0422 0x201402187ef0f3e 0x1c5c060827b06da))) (q (q (w 0x1fda060c43d01da 0x1cf402180c10e0a 0x584610403f807e 0x30643a86d68087) (w 0x1f4426983db0501 0x200c05c87170ab2 0x3b62ab810b0ffa 0x42e0cf862d097d)) (q (w 0x28bc1648977026e 0xf8c01f87f10ff6 0x31e454c41198f02 0x3b4264868b0c5e) (w 0x3b63fa87f10ff6 0x1fec07684c50231 0x30e40d540ed8fe2 0x1dc0408781035a))))) (q (q (q (q (w 0x1fcc05c871701da 0x19a05cc43d087e 0xf6c19940ed8922 0x5f609e85d28233) (w 0x218a0c8ca0710ad 0x17c20d9c7790292 0xb5416c80c9057a 0x1e3c0da87708193)) (q (w 0xc34006428190d2 0x6d434e42af8612 0x6ec00a42bd924a 0x87c3274301924a) (w 0x1d340d8877086c3 0xdc0d8853287df 0x65c01984a107de 0x2edc40743ef867e))) (q (q (w 0x6b44ed892487eb 0x45c4f643f79666 0x2e940a485d2882b 0x7a40f187710662) (w 0xcf4016836d067e 0x112617a847c888f 0x11e64b980f303f6 0x11e414e83310b7d)) (q (w 0x2bdc3a1835b0942 0x111e016836d088e 0x111c42d8825145d 0x1d1a223c4a1091e) (w 0x11e6390876b037a 0x1a72245cdcf0f19 0x12864fd821d12fa 0x6a414e81370b49)))) (q (q (q (w 0x22c408b87630947 0x29dc05b44af837e 0xce46eb82930967 0x1a7404a81ab00ae) (w 0xb41b6821d095e 0x111c24581bf067a 0x2492257c3ef067e 0x131610e89fb12fa)) (q (w 0x130427fc55716e1 0x24940d4813701be 0x131442b821d082a 0x1d7c10f85208a67) (w 0x209c433802d06da 0x153e1078344843f 0x2ed4079821f051e 0x6ac0d6813700be))) (q (q (w 0x12bc10e8533012a 0x111c245802d08da 0x111c20183ef067e 0x6f43b6405f867e) (w 0x17c66e87230e92 0x1ed202fc33f088e 0x87e2e4830d0612 0xce466d818d17e1)) (q (w 0x6a410f8345067a 0xf2a10fc05f021a 0x63409a80250446 0x636631810d0352) (w 0x88e6ea81c10d1d 0x17c1a283390319 0xc2419e8222831b 0x318c10f818d061a)))))) (q (q (q (q (q (w 0x10fc02f418d80be 0x143a0c6c18d043f 0xaf43c3437186e2 0xaf6004800f0026) (w 0xf2e3b581b510ad 0x203a1f7c33919b5 0xdb40da817d82fa 0x15ea223c331005a)) (q (w 0x16f411684d90c86 0x7c42f986af0632 0xb6c0a7814b03e6 0x197c14e836108fa) (w 0x39436e84bf0c02 0xd840cc85d286c3 0x111e22388ca86c3 0x12be19e861b1639))) (q (q (w 0x125c2dc86fd0081 0x1e2c11587930926 0x49418c85bd0842 0x1e0c19e85d50672) (w 0xef425f86010662 0x111c3c1829d095e 0xb41b682bd0662 0x63402f821f0502)) (q (w 0x17e34484ca8083 0xeec30f80d90b59 0xc8c4bb41258a12 0x6361dd82c9145e) (w 0x49423383230775 0x10da10fc2c90ff6 0x1fec16487f112ee 0x113c60f80ba8503)))) (q (q (q (w 0x3cc03b84330052 0x1e0401f8141033e 0x1ad434f8173114a 0x12d42a383bf078e) (w 0xa0409b816902ee 0x1434164803f08be 0x11b426187fb024a 0x3cc0a04029899a)) (q (w 0x125c3558a270c5a 0x6343fb80290d6a 0x1fc401f81730f02 0x11b43fd81250592) (w 0x63614086a28053 0x87c0c681370051 0x1fdc1f284628053 0xdf43f984e10b3a))) (q (q (w 0x1fc401f843306de 0xe5401482c90ff6 0x133c3c0418d8c4e 0x634079803f023a) (w 0x6361648467026e 0x10cc1c3850706fd 0x1840c6895101ae 0xa4164862708ce)) (q (w 0x1ae2ca806a8053 0xa43f88c230e15 0xfc37840298ff6 0x87e1f1818d8fee) (w 0x14f2140c2f10ed9 0x14442dd42bd87b6 0xbc6524827b186e 0xdb63f987e10fed))))) (q (q (q (q (w 0x3921bfc46d0d69 0xf409a43878dba 0xed61da8870807b 0x5b60b681710f49) (w 0x2aea0b8c48f1289 0x14fc366444787b6 0x19946a88d6488c7 0x16f41de449383d2)) (q (w 0x12be53e884a892f 0x25b225ac94508da 0x30a44b3893b02de 0x20bc1b5836906ca) (w 0x141e18889a6899b 0x12bc242832f0ee1 0x79c0f184b50f9e 0x172c2b944af83d2))) (q (q (w 0x216c50e878e8a13 0x11cc0dc8dd701e6 0x1f3c53e87e108fa 0x78c25a81e903ce) (w 0xb43fd8493053a 0x269c17584af1026 0x141e42585070e9a 0x20ac3db867b0955)) (q (w 0x7a40f387cf0ff6 0x141c2c4888303c6 0xb42578493096a 0x10fc28e44af9096) (w 0x141e3e585ce896b 0x78c0f4843d0625 0x143601684af10d2 0x264c0ff83cf0b9d)))) (q (q (q (w 0x7cc4eb894f0a26 0xef43fd80e51446 0x1432299c02d1096 0x12bc4348533087e) (w 0x275c488850c8a67 0x3342286c4af10d2 0x19942c58547996e 0x78c0f4847d052e)) (q (w 0x12fc32f87fb03ce 0x2ee449d456d805a 0xb4c0d48a870b7a 0x78c1b281e901e6) (w 0x20bc1b5836903ce 0x221a1b2c02d0ff6 0xa5c4e786650a8e 0xdf41b2847d0ada))) (q (q (w 0x16d43fd874d05ea 0xb425f865f0a1a 0x13bc27881ed0a1e 0x1f3c0d1872686cb) (w 0x78c0f48331099a 0x16f20d1c84b03ce 0x204c2498369853a 0x9aa1b5c02d0ff6)) (q (w 0x253c55e8345040a 0xcc40d1831306ca 0x255428685b506d6 0x21ec1de81e9097e) (w 0xb429988770aae 0x1df432c41a383c6 0x159421e85731106 0x14ec1ca83d507b6))))))) (q (q (q (q (q (q (w 0x1a2427984f509de 0x189411585cf0996 0x1084048855719d6 0x7a40f381e30346) (w 0x12bc43483bd1096 0x127a102c02d0ff6 0x20ac3db8373096a 0x68c21080910ff6)) (q (w 0x12bc43483bd1096 0xb42ab8ceb0a4a 0xd960f481e303ce 0x288c27e856b11d9) (w 0x7cc265868901ca 0x108404887fb0b9e 0x7a40f381e30346 0xdae01683bd1096))) (q (q (w 0x216c0b882050f9d 0x155c675836b06ca 0x21a40f381e303d2 0xcbc5f24205895e) (w 0x9ec14288131baa 0x9c13589cd0006 0x2440f6820b161e 0x7a40f381a30842)) (q (w 0x212c1de84bf12aa 0x78c016820510f6 0x1f3c2368508804f 0xe6442d817109a6) (w 0xdbc4768a3b07b6 0x21dc28680270a1e 0x1a24102887b0a66 0x13bc20984cb0dea)))) (q (q (q (w 0x68c21084f109ea 0x212c0f481e703c6 0x9e2578869077a 0x104c55d41718ab6) (w 0x10f4441872707d2 0x68e42584af10d2 0x144c0d182fb14dd 0x10f44418027005a)) (q (w 0x5c467584af10d2 0x9e0f481e303ce 0x5c60bf8491127d 0x24da0bfc07f08a1) (w 0x19ca081ccab0206 0x6ec0bf41a38602 0x33ba0bfc72910d6 0xcbc01941e385ea))) (q (q (w 0x1cac01a873083cf 0x1c6438d87250e22 0x28843728a6483d3 0x1d8423a8326840b) (w 0x82e3fb87170fea 0x3702102c3f10409 0x36bc40742fb804e 0xfc0f982db053a)) (q (w 0x13244ae817f0f72 0x26920bfc0e5122a 0x1e443c0878303e6 0x5fe072891502fe) (w 0xcfc0c289fd05d1 0xa4c5774301805a 0x164037833b016e 0xcec2a840b7804e))))) (q (q (q (q (w 0x21c21b2c3c9067e 0x73c199811b0cb2 0x15641b2846d094e 0x1a64486817f077a) (w 0x29741fd802d0992 0x155c1b2411b804e 0x3c180811b031e 0x5940b3806100de)) (q (w 0x10fc22280b707f6 0x3c45784430872 0x40c42b4061804e 0x24344aa82690666) (w 0x132425f822b12ba 0xef40528b8900ca 0x11b421f861b14ba 0x266c0ca84431622))) (q (q (w 0xcdc19d800d065e 0x9c00788af00de 0xcdc19d800d0ca2 0x22bc03780611b12) (w 0x3cc217812f0262 0xb40018123001e 0x9c4af4003804e 0x196013843680c3)) (q (w 0x171c25f822516c1 0x2de0138932814b 0x23f2081c027115d 0x9c517411b804e) (w 0x4c601385fa825f 0x420b2c0270931 0x9c0064011804e 0x1e0138006801b)))) (q (q (q (w 0x138a0b3c0271405 0x9c514417f804e 0x6560138494831f 0x29a0e7c02709c9) (w 0x9c5b140a7804e 0xc060138958844b 0x16b21b2c0271741 0x9c660436b804e)) (q (w 0xf26013870086e7 0x11821f8c0270b39 0x9c57b43fb804e 0x11860138a24886f) (w 0x5ea249c02718f1 0x9c31a417b804e 0x12660138c20892b 0x272a24fc0270a09))) (q (q (w 0x9c33344a7804e 0x133601389ee895f 0x358220bc027082d 0x9c14d44e3804e) (w 0x121e01384868537 0x10a0c9c0270325 0x9c1574043804e 0x4960138124855f)) (q (w 0x1d2013c0271845 0x273403b81ab026e 0x24944be8cce89cb 0x27404f809b05ce) (w 0x21b4264868b00ee 0x69c3da409d908e 0x1be41258cb70ade 0x6b4524834501e6)))))) (q (q (q (q (q (w 0x245401687f71052 0x69e436880f01ca 0x32dc0c2858d10e5 0x211c07980d70d66) (w 0xb43fb85ff035a 0x24543918cdb101e 0x9ec145828f0512 0x27443681a701ca)) (q (w 0x2740d540d78132 0xa2c1f7409d81ae 0xbac06bc33d068a 0x9ec2db41a7813a) (w 0x1b62173c2eb068a 0xd1413d828f14ba 0x27417581a710e6 0xa2c6bf409d90da))) (q (q (w 0x1b2a0d3c33b068a 0x4f415143ef8826 0x7643b6832d101e 0xc441878cdb0676) (w 0x16a2151c02d0616 0x336c288832b02fa 0xa2c144876d081e 0xa8c1a281a704f6)) (q (w 0xb43fb83b907de 0x336a0d3c09d0f1a 0x35c19e830b061e 0x12ac2b741a7834e) (w 0xb2c161833910e6 0xbac0d388711052 0xa5c30b880e8547 0xcec03d832d0eda)))) (q (q (q (w 0x12fc300878d0bfe 0x69c1518cdb067a 0xcf4439827d013a 0x21c443682a319b6) (w 0x79c22842a3834e 0x211c5f283a683cf 0x285c0f38077065e 0x18b414b829d101e)) (q (w 0x77c0d384bf022a 0x1d2407d82270442 0x2743c682a3061a 0x2ba0f3c02d0fee) (w 0x22ac14b886b1a66 0x39408a855b0bfe 0xbac151830d03ce 0x69c438802d013a))) (q (q (w 0xff42ad886a813b 0xee41a2887104f6 0x27406b84130d96 0xe14096409d834e) (w 0x1e0a06bc3af0256 0x3184529412b993a 0x1e342ac84130d96 0xef411a852e834f)) (q (w 0x79e403834f0696 0x8861a6834f13ed 0xd2c1a4805f1475 0x8861c382208547) (w 0xb0e1a7834913cd 0x209a165c0f306d5 0x1a1c2c3db1646 0xb0c41843878076))))) (q (q (q (q (w 0x288c52688350aae 0xd2c34286871416 0x114c41143a7869e 0x134c09b817308da) (w 0x1dc41383db0356 0xf6444f83d30f0a 0xd241d3881f1476 0x134a1d3c34d0696)) (q (w 0x209c1ed83af886e 0x132c344889f07a6 0x207c1a3834b0692 0xd1e3ea83a71082) (w 0x1e141ec8a4708b9 0x132415186890d32 0xd2c1a488230996 0xe1442042a3869a))) (q (q (w 0x1a2c362889f07a6 0x20c416186bb0d72 0xd24151812506ce 0x20d43ea82d10696) (w 0x201c110834703ce 0x28d20f3c81f068e 0x13e41e9855f0ab2 0x132c51186890d86)) (q (w 0xd3c1a5834901ca 0x886418881f03ce 0x79e110855b03cd 0x79e0f3802d0fdd) (w 0x8860438151033d 0x3d60f380f50275 0x841c180531a41 0x22ec4c082ff018e)))) (q (q (q (w 0x79c1f280911722 0x1e3407d84ce8043 0x25c0d7413b8e92 0xe4c12d4097823a) (w 0x2c1410e841a84b7 0xb0e212839e8547 0x4ba17fc25706e5 0x18439843479382)) (q (w 0x35640dc81b710e6 0x4ba1a4c8430f32 0x11d4453434b9526 0x5921a6c6450a56) (w 0x5961b384090cee 0x12721a7c0290fe9 0x1654057406380c6 0xe421c1c297015f))) (q (q (w 0x25741f082211a62 0x79c264852b0c8a 0x17b41f08ace870b 0x1a2c08083d507b2) (w 0xe4e0f384c908a2 0x6aa1d3ca6f0779 0x79c00043b98146 0xf4e0f385f28003)) (q (w 0x17a21f0c1e70be9 0x79c2f643ef83ce 0x103e0f38b2a87fb 0x8e220dc1e7166d) (w 0x79c240423983ce 0x12060f38d0e884b 0x34c224ec1e71a9d 0x79c32a44ef83ce)))))))) (q (q (q (q (q (q (w 0x13ce0f38d2489e3 0x11fa27ac1e718bd 0x79c0ac447f83ce 0xa7e0f3829e82b3) (w 0x160a1f5c1e707d5 0x79c09c44f983ce 0xf7e0f383de8273 0xaaa27ec1e717d9)) (q (w 0x79c0c442ab83ce 0x14160f386408313 0x23a284c1e70ce1 0x79c290408f83ce) (w 0xd60f380348a1b 0xd821c8c1e70721 0x79c06b436183ce 0x79e079847c81af))) (q (q (w 0x143e25f865f05b1 0x3612290c05d0355 0x4dc2674533877e 0x12dc035847c8a8f) (w 0x1546079842f00d7 0x161a019c1970065 0x2c001455f832e 0xce019848a8007)) (q (w 0x14c2245c02d0309 0x17942574565805a 0x15ae0168908895f 0x180a172c1b505c9) (w 0xb41d9456d832e 0xbf618a82fc8767 0x1c3a2b9ca211135 0x23246da41e983d2)))) (q (q (q (w 0x160e0dd87931956 0x1e343ac8a130f31 0x162616484668b0f 0x8e202fc05f058d) (w 0xe64637852904a2 0x31400c815884a3 0x35a062c04b025a 0x1ad40d0801902a2)) (q (w 0x2434096814111ea 0x3ec0dc861912ba 0x214c17a87448033 0x1d1c2398a7c81af) (w 0xcec331412d8eae 0xb6c079897282a3 0xb1e01687f082b3 0x162e2ab855b1171))) (q (q (w 0x244068c3e501a1 0x167621f81228b1b 0x7cc0ac45a592e6 0x177a0acc0e5122a) (w 0x7440ea83550642 0x1dc5ed82b28b53 0x162c33a822b0c4a 0x74416381d1077a)) (q (w 0x11b454289248567 0x24fc0b485e50082 0xe644128b3b1422 0x118c297890d1086) (w 0x1ab421684d70992 0x8ac2d482b30ab2 0x19d40e8835306aa 0x15645d140418b16))))) (q (q (q (q (w 0xb420342b38082 0x254414e81588b53 0xacc1de85a9005a 0x19d40e880410f4a) (w 0x5c450840418b16 0x24fc24d88cc82b3 0x12e4277839082e3 0x22144ae890d0442)) (q (w 0x13f2159c4730f9a 0x4fc1938307009e 0x1eac3b480ad08ea 0x11d61f0808e815b) (w 0x133c046814d07c1 0x1fe404780f508a2 0x13244ae82210f3e 0xf541d6857681eb))) (q (q (w 0xeb6264868b07ba 0x3e21eec0fb0ba1 0x364c3c1449b853a 0x1d540dc879689fb) (w 0x6e4255890a8b17 0xb401f82f51b9e 0x294428083028b53 0x3cc2ed839f0586)) (q (w 0xb24174806b052e 0x69c25f865f007e 0x80c53e85950b8a 0x162c17a87890986) (w 0x16a419f81b9007e 0x69e0168dcf0b16 0xb0e26186d10c09 0x348c10e8a7d0859)))) (q (q (q (w 0xc0e58283330c3a 0x87449184730f61 0xcce5828d671a46 0x69c0e182c30606) (w 0x752161c4130d3e 0xcbc235812500ba 0xb40b08a5b11f6 0x2402181c97d0592)) (q (w 0x25f41818cdd043a 0xb0e0d381bf0586 0x6ac1de81370311 0x10a404a856f01e6) (w 0x1dbc3b3869d0916 0x17e401741898ec6 0x2c08b840917ca 0xcc41a282270312))) (q (q (w 0x80c6eb85950526 0x87419e84a10672 0x6fc2618cdd0ef2 0x69c161802d007e) (w 0x80a0c4c2c3067e 0x80a113c72f0ae2 0xa8c49182c38b2e 0xcfc113821d1a46)) (q (w 0x70c016803f160a 0x128a113c189034e 0x1d8c65b82a381e6 0x12fc3bd865f0662) (w 0x89c3bc82f50956 0xfc0df81a70312 0x1dfc3c84189805a 0x277c09382da834f)))))) (q (q (q (q (q (w 0xadc6e74127853a 0xcac6eb42278c1a 0xade6ef8763065a 0xcdc19d832f1749) (w 0x6246ef81bf056e 0x23742ab86ac856f 0x9ec2e783e50226 0x13c2089c3bd1a46)) (q (w 0x9a40f881ef04a6 0x55c18b840d05b2 0x143437a89550cbe 0xccc20984bf08fa) (w 0xbac36483030f62 0xcfc4918113068a 0x34640798077077a 0x348c33681a90356))) (q (q (w 0x177a089c21d160a 0xfc22983ff0ba6 0xcfc1994157805a 0x4dc0b087b102ae) (w 0x29c6628c830226 0xcdc582833b1a46 0x8740e1802d007e 0x29e0c482b71bbe)) (q (w 0x1b4438a81191331 0x1a3c148833d068a 0x130c20982f10d3e 0x37c40c48ddf043a) (w 0x29e05381bf0942 0x4660d68b6b13b5 0x1c7c19f8d6714f9 0x55e0e180a719ba)))) (q (q (q (w 0x12fc14e82a11515 0xcfc0a883f50b26 0xc0c0d480f3065e 0x2f3c1de815702c2) (w 0x29c66e8b050232 0x70c261802d007e 0x7cc09340a78312 0x29c11341198cbe)) (q (w 0x29e26181b90312 0x49e0168361007d 0x100a0abc3ff08a5 0xcfc09641898986) (w 0x29c0eb81890e8a 0x2c1437440a78986 0x203c100886c825b 0x21ac44e85ce8313))) (q (q (w 0x21cc0c48557037f 0x27c03b83bd067e 0x57c0ae892507ee 0x1c8c582802d007e) (w 0x27e0538847025a 0xef401681bf007d 0x4b439181890aae 0x6ac19f887300ee)) (q (w 0x6a420a8ad3077a 0xcbc0538847013e 0x2ed44b68924813f 0x6fe10e83151162) (w 0x1db423d85d30b4d 0x70e407819110ae 0x21ca0ebc5590139 0xa4466d81c30672))))) (q (q (q (q (w 0x12cc02241c38526 0x6ac02b81850386 0xb401f800b012a 0x1c8c0df84c5043a) (w 0x109c04f876d037a 0x12f42fc400b814e 0x37c0d285570c7e 0x19a427f886c808b)) (q (w 0x26c06f83bd008a 0x105449281ad0352 0x6fc40781910016 0x6f4391821d098a) (w 0xb401f809f0eda 0xd1a005c0a7084e 0x13b42f74045886e 0x8b4119857b07de))) (q (q (w 0x207204ac1c9053a 0x25204fc81b0586 0x27c116823309ce 0x9a413581f103de) (w 0xae403389550dba 0x4426984bf01ca 0x9ec1498291016a 0x30c21e80450766)) (q (w 0x154c0c080770026 0x19d408c84be812b 0x49433486ad0aae 0xfc4be816d03aa) (w 0x80c0fd409f826e 0xd542e982ed0b2a 0x2aac49381d50916 0x27c04a8b0500c2)))) (q (w 0x109c016803f026e 0x25610e800b014e 0x25d204fc42f0bbd 0xcdc1a280610676) (w 0x11f40a482eb0d3a 0x2e0404f829d0ba6 0x8743d281d501e6 0x4fc1170916)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787947744971800582),(1,86871955923083),(3,98967590600839),(5,123155973865505),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,8701401337294232373236341236031513),(16,259998239437354191283791593503),(18,87421443186823),(19,123709890977986),(20,120408737988662),(22,183),(23,126457931284623),(24,1134992877668802592),(25,1008893188419813409),(26,309517352276634317414853787679),(27,15100739608),(30,6789163011584847675527),(31,12214255649),(32,94018043199622),(33,1013430325702025373),(34,139103321997457),(35,74961887160650264221007992),(36,8043600154838469697559),(47,9298212978622351769614),(48,123708078530705),(49,76473708666594335116320883),(50,16711778498),(51,14832844914),(52,86441110935733452277014553),(53,7748177509188844838934),(54,1135043453391888462),(56,10551893420373096783894),(57,134150821666930),(58,58827831894042),(61,9298276030114096889970),(62,12322888955985366491143),(68,10551893411576533925905),(71,15052993577442152669216),(74,460561755134666433489344520225),(75,87421510361223),(76,12550791327),(78,128657894269024),(79,557138910998495071778192310327),(82,8486322008206633984042),(83,10201341985),(86,32156894439508493173050992332832041090945592213510),(87,124256760275058),(88,100953386305333496042348558),(89,7379494858986439647366),(91,1139534415615557826),(92,123707273224246),(94,37783396492986988307603485),(95,37782879876060487411433486),(96,109416309633894777524707387),(98,26127463994128974080537096271970471788561473650703),(100,421969577253844349444863903249165602570274),(101,409868250168680467),(103,2028471242300489109506482273075206),(104,66196436693304502038814734),(106,120408268595339),(107,1116976275706552375),(109,1053962721878532243),(114,420),(115,127008693747736),(116,74962034874184199735730190),(118,123709890470002),(119,123156577886304),(122,450639494108667310295430193177),(124,37783396492987538063376410),(129,13691797657),(130,107214598815896),(133,17594266632206),(135,4612167956919132356637),(137,41375446660692208489385645880025473040),(138,74961665777194034512265266),(141,1013430877135847578),(144,119856365101171),(146,1017933924792713330),(147,4243016875172016955423),(148,32342123337929554871451679),(149,123155905986590),(150,1008893738242678880),(151,15101165762),(152,123709823811787),(153,936845489785151628),(156,1012721392360838498943123038222),(157,67705675754146449611554842),(160,1288047087694594070),(161,1139544861915750605),(162,96217938993297),(163,2973983),(168,92369514004496),(170,74959894831216162702819361),(171,116004651491354),(172,1013430325769355422),(173,34760639186070445586989094),(177,842266599142613106),(178,9298276035065321513074),(179,9335151509363584729282),(184,1139531115335729310),(188,1013390189769310328),(189,65893357062023359596052636),(190,67706708605181391133728797),(191,1139547609620824178),(194,102266796662930),(195,563003285037121565),(196,579423645094208186041808314385),(198,15033876534),(199,14832771266),(200,8265123215508995792923),(201,990912328572092530),(202,995415927595483293),(206,1288047087694561294),(207,1288047087694594062),(208,193520556703776),(209,67705675727151245697269793),(210,126453904728178),(211,1035914783834439710),(217,9150566931048664883227),(223,1008909131539685472),(226,80273610948643),(229,355810211233259546),(231,626472621950201667229092167795),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(235,15033819232),(236,1008901434487611423),(237,873793445264703622),(238,873797843311214726),(241,614087779435048035776272326681),(243,83016886444082),(244,623992508823179557685485232144),(245,136900942962833),(251,8389484636),(252,10847144907794660253702),(253,15101165688),(254,76170591758953643703681120),(255,6979977264),(256,4612167947022185652241),(257,66528238559257),(258,37782879903088130409103377),(259,981886983951990811),(260,104576031409769848825667615),(261,871577495546406289803884019744),(262,86446239720617418101612558),(263,55919534564749182701256838),(267,1116978477884399644),(268,65893320177534713775898656),(269,833262149740863630),(270,10671497351),(271,12214755382),(272,10551947481160811274251),(273,54408008319310177917214753),(274,120410617741466),(276,1139539913442287810),(284,17531121683048928624328710),(285,14905446625006609326090),(288,11585546190611995836475),(291,102266259726495),(292,1053937981860438154),(293,70729023469513376347185294),(296,60149737269758787654810196241998233606),(298,11585654277559653646395),(301,62871669796852087322165386),(303,1139547609687761010),(307,15705358383),(312,9298212975317508284491),(315,1507501),(318,68727597850731),(320,9298167939325395959904),(326,5866582561836069412879),(330,99517682008208),(333,1013430325701976209),(335,34456525915544701768908806),(336,8486322008206566809616),(337,716135566630379543),(338,8522958770836408328209),(339,1121511768487010418),(340,842260551895662620),(341,123323420671525002857275424),(342,9298212978622351540266),(343,101716369547403),(344,837769598330101906),(345,583966414772609378673503750622413647503383),(346,819754100241612915),(350,226513421869148),(352,15532680958410100195348),(355,1597494),(356,14698569842),(357,120406858940439),(366,4612167953620597448730),(367,15975362285431414972430),(368,4612231017210325721143),(369,931007081019862663705517293598),(370,53332421107741),(371,14021182889409729364025),(372,134154512908402),(374,1099002567986659442),(379,136354475909272),(380,8121024568),(381,11275575435),(382,8043428966921446613014),(383,12080996520),(384,9335038905077571535002),(386,1008893184392421391),(387,1558296054712582170),(398,940939013525403961419945697309),(399,1053963273782313099),(403,1585320401322639377),(409,76170370132296434296004624),(410,579410950266383153657041829919),(419,123709823664273),(420,1134993975837728793),(421,1058469622188753090),(422,119853277249565),(423,100063209275446),(428,7261360160768999016160686343028808),(432,34758794277445106810495007),(433,13356577745121250492458),(434,7158147446950403104914),(435,129208120270962),(436,517972784979566639),(437,120406859235442),(438,123157516566560),(440,8634121188616502034547),(441,98967590625448),(442,63779392602162),(443,1468229558448218118),(444,9298140900131283918875),(445,36573806509514314957979673),(447,193528878342176),(449,124252666609715),(450,2028481148238765635681188743208983),(451,810742500658585735),(452,9297870661063897899023),(453,86867928817694),(455,55616786497414924738887814),(456,14315123814493904920648),(457,138851324195685375636296540695680367312906),(459,716158662616424472),(462,1058466873409265803),(464,12175328519691929477130),(465,139104933027954),(466,206716307144760),(467,12349218862),(468,1053962723422060682),(470,436892599731879950),(471,139103322112194),(473,9298276008123595718808),(474,9298276029017134923869),(476,6420183094663736017030),(477,124259512238194),(478,1425454),(482,7158178969948368552070),(484,123709085106321),(485,8265123215508592926751),(489,1823976541990764550),(490,1504246261309063182),(491,1504246261309030414),(492,1504245711217672206),(494,2914833287466285522969),(495,1837523629186359375),(496,1841990940500246534),(497,123707272880182),(501,37481165033586331208130592),(503,1751918947952836614),(504,1058469622188621938),(509,1139534414810202227),(510,1769933346462318598),(512,1522266157712302098),(515,107214867447922),(516,14161174642),(517,202317387923504),(518,208915598770268),(519,37783396502004084039286818),(520,9150427321111833264248),(521,413),(523,1013424278791012509),(525,15089702383366206349318),(526,126035128894307208792596511),(527,208915598835804),(528,810742502202261534),(529,202317119488048),(530,14942425704640249831496),(531,10201333784),(533,747786512751789650465547075598),(534,80273610948686),(536,1058448728715944075),(547,226513422065768),(548,544965794837241878),(550,30239925518358),(551,819734300642762767),(552,17594266599438),(553,50583642456090),(555,120410080493682),(556,8634058098081557733406),(557,15436898419),(558,1558295504352788506),(559,9298276030116244635762),(560,1013431426891710658),(561,563013182521401386),(570,2028481148238765541104496117104646),(572,8043483061251782426657),(574,30790016974870),(575,15052993577442286829597),(576,15053106169082507141192),(577,708176662587380121594640662619),(579,4462655062553778140784560132276376),(580,13577938674006167920688),(581,12483715218),(585,123709890773149),(586,70730462473201303583596658),(587,95664692748338),(588,1013430325702008986),(589,37783396492987538063417370),(590,14942074387581001416719),(591,9335065932174168965235),(594,139100435169308),(595,101716369547399),(596,9335174024059965218930),(597,68727597850680),(598,1008905832937685025),(599,9335169517714377220211),(600,9150593953747551846433),(602,123698749366295),(603,8121122872),(604,12987052816778052313120),(605,68727262240860),(607,432),(608,8634085085595334041626),(610,1008926723725729888),(611,416),(612,428),(613,424),(614,11275575443),(615,17594266632214),(620,194620672491619),(621,194621209362531),(622,194621209395299),(623,940939013525403965817992208413),(624,15705358563),(625,1121520017038917777),(626,11142549551689152978982),(627,29922832695026112912244742),(628,25233924197),(631,14351814606019314769930),(632,247605841542286926641138581510),(633,14351832620417824284678),(634,30225322453892447301099559),(636,911161652310393251677830774818),(638,6862900449929494741025),(641,6899870500373311791134),(642,3689614557359649382426),(643,463902101391925262),(644,37783396353369352075345954),(645,563016481593106461),(646,30225322453890246868385806),(647,30790016876566),(650,100957333674368742474727496),(651,14020579458187220713562),(654,1013393482733314071),(655,1013431425616298014),(656,111611101790347),(657,13355929156955920621615),(661,6510215200),(663,58830449360938),(664,6899902032168378056819),(665,995408227322675336),(667,517946396431958042),(670,226505905635408),(673,6899902034917157068915),(675,85214298890262),(677,87421308977176),(678,8633760840166997958711),(679,6715407572583371096198),(680,680110071837294647),(682,16913375436),(687,981886983817388059),(688,138555176222744),(689,119857438842995),(690,842266599142604915),(691,1657381842778980369),(692,1139547610090455154),(693,9298276008123864154264),(694,6862891382802493988886),(697,111230473680517719153836080),(698,950359589014364275),(699,53332488618016),(702,136904230830104),(704,3959767066),(705,7464550726651604814825912380170257),(706,12322906976431257542670),(707,76170591488721168286089246),(708,120960977158258),(710,66196436693304503045455903),(711,711654513233231905),(712,138555109695602),(713,1135044010798555251),(718,8301854575173032886406),(721,8338874179505261527154),(722,8301913135162797998214),(725,126039814907800406823944218),(727,1139534415615557660),(728,1135043461982617785),(729,12765561280206010277919),(734,58827831918639),(736,101166345224239),(737,3959832618),(741,14020088512500852416604),(742,9335174031760170967212),(743,463901001410535438),(744,355810211233259542),(745,63225878470682),(748,1135033558055673912),(750,9298276030114432434290),(751,124258908258418),(753,57179906629649),(754,139103322202307),(755,76171477229708371712434272),(757,8043618185727237677083),(759,14315123789751604543522),(763,15089887040847405711394),(766,3481969),(767,1859759),(768,3547451),(771,68726658236496),(774,1008893188151312417),(775,409860003831472150),(776,9297870640721590616094),(778,15101296841),(779,1414162721943052317),(781,11745435801),(785,67706487500997273770532895),(786,463901001343385614),(787,120960977551474),(789,563012631691485213),(790,3547423),(791,100953939833753197487767566),(792,24181431311148993462222862),(793,1139547610090717298),(795,1053962719663833202),(796,13356005718149586182223),(799,623992510225402346361575964719),(801,1819518574713471015),(802,6510313504),(803,409845160357371918),(804,8043618145048864440362),(805,8670811987840037118067),(806,121509592121458),(807,17044175241230),(809,3318087),(811,873796744672108682),(813,126037084298727963754733594),(814,119860928594035),(815,3547447),(816,74961555222845776997793906),(820,4243233054552609906714),(821,747783489994383614051980009510),(822,80273610948709),(823,9335174021861546049650),(826,1035908187906162790),(831,68727597850716),(833,1053962721878720659),(836,3481935),(837,3514703),(838,1135043460707532914),(839,810742502202245148),(841,3383643),(843,69823841890955329526816882),(844,3514715),(846,702641815480746012),(848,5801323809674264364125649811922976),(851,120406120915058),(852,1116972981198831736),(854,1053922586415644778),(857,563008782595391505),(858,193520556802080),(859,66526963695648),(860,3481959),(863,3383659),(864,716152614362857526),(865,3481963),(866,3473533),(867,68726658187306),(868,517946396499173398),(870,517973337956999210),(871,9150233644879191466009),(872,1135030266030686301),(873,8634112117639532363818),(874,1058466873409683661),(875,1892398),(876,68726658039856),(877,55617118538808251510825103),(878,3449203),(879,13208413755560050876454),(880,7261682063565781206096727329161263),(883,62871522033746114272919691),(885,59485163849067658198740463907750117448),(886,123157785034784),(887,1072103831903888079218748375054),(889,68725987041312),(891,1612355193965133894),(895,8633787881006215995425),(899,986403780672577675),(905,9298212955526097952822),(942,1657384043413250121),(946,1116980128896860280),(959,8121016376),(978,837749804301860922),(980,86446239720617418101612566),(982,8634112177563386011744),(984,981864992377716826),(990,1585335794820972573),(999,1135006073687965820),(1001,86446239720557494717898774),(1005,16711549081),(1006,8634112154473641828406),(1008,6510207008),(1010,68725986557981),(1102,1008901983707070513),(1105,1360112928807968785),(1106,3383583),(1107,119853277724753),(1108,1117019166458323040),(1110,66527366348848),(1112,12550660243),(1114,206716307144807),(1115,8486484160886587252763),(1119,1585335794821455904),(1121,91277847448039477437923375),(1129,8633918497494601515146),(1133,11142297321521979711530),(1135,10551893412126692392977),(1139,11142315338119512449038),(1143,1134992874514653265),(1145,1657391190573965353),(1148,10551947470165694996502),(1149,120407194837127),(1153,10551803340134145040398),(1154,10671571097),(1155,10671562894),(1157,86871955701790),(1158,3514721),(1162,3449143),(1166,3416379),(1169,1134987379708313724),(1170,1008886590141939808),(1172,1135009372759793820),(1173,1135009373028253852),(1178,3481903),(1179,837748699420827695),(1182,14094508182),(1185,1711436585662947419),(1192,819735405792378934),(1194,3547439),(1195,819741997224288271),(1197,3416445),(1198,3514655),(1200,954862087452139666),(1201,1139534415481290906),(1202,87421711753363),(1203,102815008759955),(1205,873791246241448070),(1206,87421510361227),(1207,842260551895662682),(1209,1597590),(1211,120410617782426),(1214,14698143891),(1215,3383631),(1216,436892599262117902),(1218,3416411),(1219,12322906976431190171665),(1221,1925166),(1225,1612355193964904486),(1230,8265123215508995563547),(1233,8486340030308973068315),(1236,16913375441),(1237,806231205188165770),(1240,10551749296938616569873),(1241,8486484158686758821927),(1243,1135009373095297180),(1246,3121529),(1248,123709823754385),(1250,544756789526413950583724703884),(1251,9298275992726473170974),(1252,193520556695584),(1255,8389558379),(1256,12987070831177367150624),(1257,13651153631026661179442),(1260,76170591763467142023053466),(1263,11437499272096421175334),(1265,11142297321521979711502),(1267,13208332681418425950255),(1269,1053921484755820559),(1272,13873068562593222164534),(1273,139104060407925),(1276,94018915745931),(1277,120407194738827),(1279,128657558593683),(1280,91282533294879697443012622),(1282,1414193508872806426),(1285,3416427),(1286,8670987648569556943002),(1287,12765561280205473407005),(1288,14698438810),(1289,563003285104230429),(1292,1035913136513900678),(1293,208915598762076),(1294,120407194837142),(1296,1657393389530382384),(1297,3449191),(1301,9298212941231439978587),(1305,9150269686871960772624),(1308,563003285842821152),(1310,4543690600296139727320391474208790),(1316,1482928),(1317,12148129936),(1321,111230473617488214890389534),(1323,9298167939323516395550),(1324,1504255607157899278),(1326,15033565265),(1329,12349448337),(1330,12987070831177366765585),(1331,12349415569),(1334,1504245710948802574),(1335,12349464721),(1337,114857251031329094979526763),(1339,11812544649),(1346,1585320401323024416),(1347,10671538315),(1348,1441849),(1359,104576695564619044209549341),(1363,66498742214450520209424524),(1373,226507516346448),(1374,101166748074128),(1382,14094033031),(1385,96217939026059),(1390,1711436585998639196),(1397,138555110105268),(1401,127007687123079),(1408,6715326495144419672203),(1410,10671595667),(1418,819754099772031030),(1419,486445940870864928),(1425,139103322202320),(1426,9335034388280784339082),(1428,1612413468148555814),(1433,10671472775),(1438,11812544665),(1442,11342651537),(1446,100062068351030),(1450,12349415561),(1451,711654512695975969),(1462,8486511180284925698087),(1464,126457931284614),(1474,711647911263723535),(1476,86871082655759),(1481,1058469622188712090),(1483,837756402579128347),(1490,837768498281513018),(1491,986391134678106271),(1492,96217938968711),(1497,1135030815786868892),(1498,8264857502583775559738),(1506,115460466196614),(1507,37783396502000237560561704),(1513,1053962719663906954),(1522,53199082445646305766228104),(1523,435806883505464542524366454919),(1527,11745353863),(1528,6789199049178161004692),(1531,16711549097),(1532,1053929182612791326),(1533,127004197077022),(1535,208915598835820),(1539,12765628834750780792858),(1545,14295900304),(1550,92369581219870),(1556,87421443252359),(1558,1053963273782313164),(1559,136355885252795),(1560,9298167906338033598497),(1568,8043618171440365453455),(1578,15100256337),(1579,1135043460975263849),(1582,96217938968721),(1585,1008893188419747873),(1586,1117021365884239977),(1588,1116991675178483832),(1601,124806650757288),(1608,9150404784419448447030),(1611,990912328102273181),(1612,100615985537169),(1614,123157852962846),(1615,1058466323049701515),(1621,711647909250457630),(1622,120410617364555),(1627,11437499272096421175318),(1629,810742502202212376),(1630,1053941280395296874),(1634,98967590600782),(1635,1035927975088218151),(1639,1008926170479853643),(1642,8633913996085943459883),(1645,1008905284121591904),(1655,9150620988537844391975),(1661,10671571079),(1664,8634112112688173015079),(1681,87421711687819),(1692,11437526291494759424041),(1693,6288294709540321106910483858055195),(1701,549957784193497929607120731413282958934050),(1706,1414189110826254383),(1710,86441553765684210439553055),(1717,309517351944682983435171766286),(1723,8633724794875492786192),(1727,1008900885806555232),(1744,16980402344),(1747,139104865288312),(1756,79170072092719),(1762,6862891436128740794384),(1765,981883686357368922),(1769,9150566947541339070491),(1770,810742502202146832),(1772,9298275991627162722397),(1775,16711491729),(1782,11142815284410213326886),(1783,138554169466958),(1791,119858043002970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576101 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7423e82f502f1 0x7543d2809f024a 0x2540d480f3022e 0x29c213802d007e) (w 0x195a04ac21d0016 0x2e9c0d4809f9422 0x10f42c840b582e6 0x195c198802d0a62)) (q (w 0x10419481a91162 0x5e2061c21d1162 0x138a08cc47b0cfe 0x19c2ef807b06aa) (w 0xcc4491832b0232 0x10405a87b103aa 0x87406182a91162 0x2c04a80c30646))) (q (q (w 0x30e1f9812e812b 0x11402b8bb30dce 0x3c69189fb12da 0x1d8a02bc00b012a) (w 0x143204ac719037a 0x1dbc38687690106 0x1aa08cc1ad01e6 0x10bc21e872f1466)) (q (w 0x6f4035c0f30ba6 0x1640d680950232 0xb401f813702ba 0x2c02b80a7084e) (w 0x11e40a4806a8233 0x6a4016803f08ae 0x4640d5805d0016 0x15c0c18095037a)))) (q (q (q (w 0x28ca035c0a7084e 0xa7423e816d887a 0x60c0de809500d6 0x29c213802d007e) (w 0x4640d480f300ae 0xbd42a8406b8016 0x10d421e84870ef2 0x109c326861509a6)) (q (w 0x1ac0d4800f014e 0x2c08c81ab00ba 0x1de20bcc02d007e 0xa7423e82f5087a) (w 0x60e016803f012a 0x70e21a8493154d 0x109c03581790306 0x3cc0078057014e))) (q (q (w 0x6ac02a800b0352 0xbd43bf40558232 0x19c21e821680d7 0x4bc269877b091a) (w 0x155c3ba4119875e 0x1dec2e782010ee6 0x80a0bcc083050a 0x1de40b3c1670b2a)) (q (w 0x10f409783c102f2 0x4643b4870d0876 0x254005802d007e 0x5e6053842700ae) (w 0x60e1d982951251 0x60c1d783c102cd 0x10ec21e812f0e5e 0xb401f8179037a))))) (q (q (q (q (w 0x109c02b800b04c2 0x6f43b34167814e 0x109c0b381798e3a 0x210a0b3c057014e) (w 0xbd42d1833f0956 0xd5c1aa835d03f6 0x29c213802d007e 0x13e20c1c00b160a)) (q (w 0x2074100c5a10b3e 0x1dc13581c70a0a 0x2af413d896b1666 0x104c3658261068a) (w 0x13c2113c4bf12aa 0xc6c2c0822d0466 0x802129c4bf0c02 0x94c40e87a3126e))) (q (q (w 0xc4c108896b002e 0xb42748203044e 0x80620986e30d96 0x5e00b821104a5) (w 0x1aa440d888118d2 0xcfc19b833b0402 0x105c1ed8487026e 0x10d421d843d0926)) (q (w 0x1540b38183160a 0x29c213802d007e 0x1dea02ac0570016 0x85a0b3c731037a) (w 0x8062da867f08f6 0xa1410185a10a11 0x11dc23d875b0e1a 0x1c3414284f8844f)))) (q (q (q (w 0xa8406442958eb6 0x375439582110aae 0x167c14a81bd0e22 0x107c27585450b42) (w 0xbd4113840d03ee 0x197c20986f50d96 0x804016803f097e 0xf6c03384d28193)) (q (w 0xc5423c82010192 0xcc40b3832b065a 0x15c02a800b065e 0x2d2064c0a7084e) (w 0x2d60b98cfb0082 0x16c02e85650c99 0x6ac508811b016a 0xee202ec8b102e6))) (q (q (w 0x17406440b599f6 0x1cba02ec00b00aa 0x10f4064c779037a 0x2c02b80a7084e) (w 0x15602a832f00ba 0x83a02bc35d03f5 0xb4537828f0136 0x3c00980090082)) (q (w 0x1740c1817880bb 0xef404c80a7084e 0x9ec359417980aa 0xc4c3e78cbd068a) (w 0x25ac00a853b067e 0x754020842d03ba 0x105c1e083b717de 0xb421d843d025e)))))) (q (q (q (q (q (w 0x60e19d8ad3160a 0x19c23c80bd042d 0xebc2698167004e 0x10f40648099012a) (w 0x109c016803f0306 0x1541de8179014e 0x174c2a840bd8016 0x2540d581ad026e)) (q (w 0x10f406482f50132 0xfc05384270306 0x5e402a83bd005a 0x27cc10140958016) (w 0x59c13983b282cf 0x2f40c783c1012a 0x60c21e812f0192 0x29c213802d007e))) (q (q (w 0x1541de80990016 0x95c107409582f2 0x26c0308045136e 0x25410e8a6f051e) (w 0x1541de809902f2 0xeca005c02d0016 0x156030828f087a 0x140c0d880c30231)) (q (w 0x2c053842700aa 0x2f1204ac04500c2 0x241aa80130246 0x256005802d012a) (w 0x2f63c381b70e39 0x1b2423e82970bb9 0x2fdc38c83450bfe 0x544197833f0516)))) (q (q (q (w 0xfc0db80fb02da 0x163c0538427005a 0x2fea061c00b012a 0x9543c8878b0182) (w 0x1b0c0768aeb0efe 0x12fc26584ab0c02 0x2fdc1a2815505d6 0xcfc19b87830516)) (q (w 0x1e24197890b183a 0x2c04a858f0186 0x21ca04ac0a703ae 0xcbc19f880f006a) (w 0x1e3443387b3077a 0x29c016803f10da 0x1132061c0950016 0x2db428740c996da))) (q (q (w 0xd14175802d0aae 0xfc3c680fb0186 0x2c0538427005a 0x1692061c095077a) (w 0x30c03080090026 0x182061c00b005a 0xa446bf802d020a 0x2c05380c30526)) (q (w 0x7cc2ab87728187 0x3ec25f865f05b2 0x109c016803f0362 0x2541de80c3014e) (w 0x4bc28f89c081db 0x4663c381058876 0x2c061803301da 0x2dc0fb834881db))))) (q (q (q (q (w 0x4640d887750ece 0x29c213800b0066 0xbd423680c301da 0xb401f843d0ef2) (w 0x4640d88767068e 0x109c06180330876 0x124a05bc00b014e 0x163c0538427017a)) (q (w 0x2f600580b70c1a 0x19e2061c6cf0f2d 0x7c41bb805307fa 0xf5c1ea877f0a32) (w 0x1c7c16b82d9019a 0x6dc07d864f0e22 0x132434582f505f2 0x2fea066c4bf0cbe))) (q (q (w 0x102c1ea87910a4e 0x32ac3c4877f04d2 0x1b2c3458955019a 0x2e2420984c9097e) (w 0x10f41ed80c305ea 0x2dc30680bd09a6 0x109c0058095077a 0x2e016803f014e)) (q (w 0x2a04ac2170ef5 0x13bc32740a7887e 0x2f65a2800a816f 0x30e19b833b0f9d) (w 0x3ba066c0bd067e 0x29c0668dff08e6 0x12ac63440cd817a 0x4941a282eb0622)))) (q (q (q (w 0xcdc19d80c31906 0x2c01680cd067e 0x2a2465b40cd817a 0x3e437d81990cbe) (w 0xa743ed8c6915ba 0x30c6418ba5024a 0xcfc19b833b183a 0x2f4016803f0016)) (q (w 0x126c2ef40ed819a 0x320c1888c6902ae 0x3be5d28153068a 0x1bd450280af1285) (w 0x16cc34d86930c02 0x2be5d281531906 0x37fc0c280ef0185 0xcdc19d8c1d099a))) (q (q (w 0xfc06680ed067e 0xcbc05e800b005a 0xfc1b08124819b 0x7146418ba5005a) (w 0x3b60038011001a 0x2bc077c3ff0bbd 0x7146e58473024e 0x320c0038cdb01da)) (q (w 0x13340c280c3174a 0xcfc19b8c1d05f6 0xa3c14883bd065e 0xb401f80bd019a) (w 0x6d466d40af814e 0x69a061c68f0842 0x1d6424281f717f6 0x30c3cb833d1862))))))) (q (q (q (q (q (q (w 0x2c175830d0622 0x33605780a70f1a 0x61421c840908bd 0x41c1b540ed80f6) (w 0x1654174818501ba 0x1bd43c5841f0592 0x298a07cc4130c56 0x299c2104127819a)) (q (w 0x30a066c0cd024e 0x2f605380af017a 0x1db2093c6ff10d9 0x1f6c04a415182fa) (w 0x334057800b036a 0x54405e833d0522 0xb401f80bd065a 0x2f606680af014e))) (q (q (w 0x3b44548b2910d5 0x3944368a230aae 0x1f6c61880350a0a 0xb401f8291067a) (w 0x203c09e88670f66 0x75c1de80cd0eda 0x2c05380af017a 0x30e5a280c2806b)) (q (w 0x2bc053800b006a 0x144c2228778806b 0xf2c09284d509f6 0x131c0f986b9083a) (w 0x15643b983bd0d8a 0x2c016803f0aae 0x90436840ed836a 0x7dc4e7860108da)))) (q (q (q (w 0x30c40768127097e 0x30c27e80a7067a 0x29c057800b006a 0x30a01ac0bd019a) (w 0x2bc0058035065a 0x10741e54035814e 0x25417484c70592 0x2f661881b509fa)) (q (w 0x1e5c242850b01f1 0x30e3c687590f06 0x196c17482c910ad 0x203c09e84c70ba6) (w 0xfc06180bd0eda 0x29c618800b005a 0xce416782c5088a 0xcac057800b006a))) (q (q (w 0x13cc05b4035806a 0x8b40f781f10bde 0x2554134826b0466 0xd425640af897e) (w 0xf400340b7814e 0x68a01ec111094e 0x318c00581070006 0x3072001c0a7006a)) (q (w 0x318c19d830d0c46 0x13341868b54817b 0x2c053803518c6 0xbec1578b548187) (w 0xcec01e80c30346 0x2dc053803518c6 0x2f409a40c38016 0xcec01e80030186))))) (q (q (q (q (w 0x29c01a8c630016 0x340d14003816e 0x6ec3cc400d800e 0x2a061c8730e62) (w 0x168416040cd888a 0x394177829901db 0x219c3c6880f015e 0x9dc00640f98f66)) (q (w 0x318c05b800301d6 0x3ae00580a7006a 0x7a203fc07f01f1 0x1fc39140f98b06) (w 0xbbc076407f8f1a 0x1c3c38c80af09ea 0x9a40e4826b01ca 0x1e42057c4bf12aa))) (q (q (w 0x173c05781bb0aae 0x13a403f80f91712 0x9ec20986cb0dc6 0xfc1a285c90962) (w 0xc07180cd005a 0x29c01a8c63065e 0x2c075861b077a 0xd405b800b017a)) (q (w 0xb7c25f4003814e 0x318a03fc86d101e 0xd400180c3067e 0xcfc1114003814e) (w 0x3c201ac61b03ae 0x28c002803d067e 0x10fc19e8339006a 0x241448380590872)))) (q (q (q (w 0x2fc201ac00b0006 0x34c0088b3d061a 0x174c1dd8b24814f 0x29c0ea87a50562) (w 0xd410e8331067a 0x434016803f0672 0x241409b890700b2 0x114a01ac00b0006)) (q (w 0x11cc057c1d501de 0x25ac49283bb1b96 0x29c0ea892303a6 0x874482813700b2) (w 0x4344838973087e 0x4cc15e863e816f 0x6940b286d10826 0xcec0ed87db12fa))) (q (q (w 0x2dc148832d04ba 0x25cc4828059087e 0x31741de8907043a 0x74c03d40b7821a) (w 0x26cc6f640bd83aa 0xcec19681808187 0x241402c86a7000a 0x258401e40cd920e)) (q (w 0x10e44828005019a 0x3360c5838e807b 0xc442d8815705d9 0x372c1118473019a) (w 0x74c4b589250776 0x16405381d51246 0x10e44828137120e 0x4344b980b7087e)))))) (q (q (q (q (q (w 0x2c0018035007a 0x111457582e881a7 0x34c0ed840901ba 0x24144838059007a) (w 0xc0868973006a 0x94059403d8016 0x292416681350886 0x784001810d120e)) (q (w 0xf4012c00b0612 0x22c44b28340807b 0x241c02c81df12d6 0x111420840b3920a) (w 0xd044b7847b0cfe 0x34e49189050d3a 0x34c066818b0db5 0x241c02c89730166))) (q (q (w 0x4341a28259014e 0x104c29e40b3920a 0x28c09983db0502 0x974017855b0da2) (w 0x22c448380590686 0x94059830d0022 0x37c21f810d007a 0xd40058965120a)) (q (w 0xe92017c00312fa 0x10fc4928943137a 0x28e2cb80590f62 0x28c0b98161136d) (w 0xbc49186a903b6 0x2cc175831112e6 0x24144838059021a 0xf401a800b0006)))) (q (q (q (w 0xbac255402f804a 0x28c2e9881a8147 0x482051c92b026e 0x21cc0e0877b143a) (w 0x87401a803d0e62 0x434483802f087e 0x28a059c00b0006 0x5cc0b0892b0622)) (q (w 0xbc0598121120a 0x241c01a803d004a 0xb401f800b0006 0x2e32e84328007) (w 0x10fc0ae806f0385 0xbe48289c4804b 0xf6201ac2790779 0x69201eca6d1aee))) (q (q (w 0x47c203403f820e 0x134c1f983c9025e 0x27e04f8ba680df 0x1ec409b848b015d) (w 0x8746918b0502c2 0x2be0ee80bc8147 0xbd43648407067e 0x2ce3d289510d52)) (q (w 0x174c19f83330145 0x2cc089813702c2 0x25442a580f30156 0x2c143d2842d1932) (w 0x1602051cd23043a 0x3f407b83e10466 0x174c05b408f811e 0x23c1cb8337067e))))) (q (q (q (q (w 0x32644a880030a1a 0x2c1469181c50cda 0x10b43d883bd043a 0x4dc0b080770136) (w 0x1e9405181a9035a 0x23e10e8b051a46 0x213a051c3ff06e9 0xef2059c0030fc2)) (q (w 0x23420d40b783d6 0x229434f87bc817b 0x34e00187e0819b 0x14ba06ec14d099d) (w 0xef2029c05100a6 0x2cc43640df847a 0x38e37987568167 0x3ae0fc83d30c79))) (q (q (w 0xff4043814f0c9d 0xb6c17981f90c76 0x12fc32f829d196e 0x3be46f871881db) (w 0x14aa078c7e11099 0x71c13640f787da 0x4400640f98392 0x3f61f086b0801b)) (q (w 0xf841ef410789ba 0x47e27488808227 0x49e2bb83cd060d 0x4ce40883850fd9) (w 0xed423982b31009 0x25740cf84cf024e 0x4cc40741278992 0x4d60308b888267)))) (q (q (q (w 0x16220a6c3e70a55 0x1914267846d026e 0x55603a83bc82a3 0x133a0abc1010339) (w 0xf8205ec451017a 0x2f605e810101fe 0x65c0ce81350ad9 0x127a09ac4c912ba)) (q (w 0x215a0aec48f0bca 0x21642f741618982 0x67a0b2c15309e6 0x54c0934087810e) (w 0x32da093c4c90d32 0x3194211416d8a3a 0x5f62cb8bfe82f3 0x262a068c0d110e1))) (q (q (w 0x2340ab41818396 0x616222874482af 0x48a0bfc17102fd 0x240098973088a) (w 0x1f0436387cc8247 0x1820c5c1c9039a 0x1a436b418f904a 0x257421f80e70432)) (q (w 0x1a60cb802d0992 0x1fb43ff81290dad 0x155c03487f50fe6 0x71c0754069805a) (w 0x29bc51940eb8426 0xf7404482eb077a 0x10fc073851d02da 0x39448a84c912ba)))))))) (q (q (q (q (q (q (q (w 0x10fc06b816c81cf 0x39e072891501ce 0x147440481350dad 0xb41f180e7087e) (w 0x4dc5c4810a81cf 0x9c2338367092a 0x56401682c9024a 0x39c2ad83bd032e)) (q (w 0x4dc24c406980d2 0x65c0ac84cf0ada 0x1a621e806881cf 0x42e427831d0ed1) (w 0x4a60d088bf114d 0x1ea43908ddf1bfd 0x97c2e6413591f2 0x5b601683a30cde))) (q (q (w 0x1aac31687d30dad 0x5b440e880d117e 0x666034880f00ce 0x3ec0d0c4450e7d) (w 0x2ac09a41998332 0x2ae264895d05fa 0x38e02480e30e91 0x2ac07d81a3888a)) (q (w 0xb4033816d0332 0x174436b416d80d2 0x69e30788450333 0x69e0d381991015) (w 0x1a840d8c09d0779 0x2f420d8086836f 0x1ebc42c88650556 0x2574209869f024e)))) (q (q (q (w 0xcfc10640878992 0x21c2ad83bd0122 0x155c0cb802d036e 0x21e264895d0202) (w 0x1bcc3b4833f10a9 0x21c422884705ca 0x21e0d3816d00d2 0x1e8c40681331015)) (q (w 0x1a401681a7010e 0x2f60e586d6810f 0xb404387f30bd6 0x49e01681a2810f) (w 0x13244ae8d5d0dad 0x5b4222804882db 0x81c2e9416d805a 0x21c0cb80ab02da))) (q (q (w 0x204406e84748157 0x13244ae82210f46 0x20344058157070a 0x2ac40887a3101e) (w 0x2ae264895d00d2 0x52c3d7801d01d9 0x1f4c16d8dd3040e 0x65c22884cf0c1e)) (q (w 0x39448a84c912ba 0x54c2e9416d853a 0x19f41bb89808347 0xef404881cb0836) (w 0x215c42284b90ab6 0x4040d188630f5e 0x1a7c03484f702da 0x5b605580870826))))) (q (q (q (q (w 0x3741f783910c89 0x12e40ab82210266 0x206c407880d1016 0x2ac0b688110f46) (w 0x104c264869f12ba 0x21c10f8069005a 0x125c4364087805a 0x65408186d5013a)) (q (w 0x185c1ff876d127a 0x2ae14e882913a6 0x244481833f0ed9 0x2ac439855b077a) (w 0x3b2055c80f01e6 0x2ac26780710296 0x257436e860102ae 0x132407284bf022a))) (q (q (w 0x21c440787b3053a 0x1a427b8197005a 0x16f41d04071810e 0x106c0a786810726) (w 0x24407c81cb075a 0xa7425f89550dae 0x3fc055c45509ee 0x1a437640dd8202)) (q (w 0x664043807101ba 0x136411980fc80e3 0x1b42de85c30af6 0x39436e829d0f56) (w 0x8b424e8d4a81bb 0x257429b819f0cd2 0x245469c86dd0992 0x2e5a076c29d01ca)))) (q (q (q (w 0xef406e80ed067e 0x65c07f81010ab6 0x202c424885309ee 0x372076c0710f56) (w 0xff431d81f9067e 0x52c5cb82f3003a 0x133c23e82db0096 0x39448a80ed08a2)) (q (w 0x214c40587ab053a 0x1c627b819700e2 0x21c1b581370179 0x55205ec0f300e2) (w 0x2f4405884f0ab6 0x3cc2ab836b026e 0x66405ec08700e2 0x3740a8884681bb))) (q (q (w 0x21c0348071017a 0x25740ab80aa80e3 0x3ec2be81a10992 0x1c4043806901fe) (w 0x52c07582da8157 0x66205ec29d196e 0x3ec0c240ab8156 0x2f4132831881bb)) (q (w 0x133c16d804b003a 0x202c14e80dd08a2 0x12fc48a86010156 0x2ae03884f701ca) (w 0x11141b789810e91 0x3cc07d82c90866 0x156c1de809100d2 0x11440558071010e)))))) (q (q (q (q (q (w 0x3ae2ad83bd0122 0x8d40a0814706c5 0xd9c4bb80b3026e 0x4940bf806509aa) (w 0xb420381970592 0x374405855b077a 0x1a403880ab01d6 0xb410f4069810e)) (q (w 0x21c034802900d2 0x15344494069805a 0x261448e810a80e3 0x12b4006408792b6) (w 0xd14145828f0512 0x138c2258460801b 0x134c30a83f88157 0x1a6001806881d7))) (q (q (w 0x1ffc66a86c71009 0x1292076c3690fba 0x65c01689571206 0x2db40f980f081fb) (w 0x3f414e86691a76 0x2454264895d046a 0x3b425f895501ca 0x3b601680690166)) (q (w 0x3c601685eb00e9 0x13c2076c00301d9 0x49207ec28304fe 0x1a4085c4e1005a) (w 0x2ca076c3bd01da 0x3c607683bd01e2 0x216469d808b01f9 0x53c46181f30c4a)))) (q (q (q (w 0x245411a88b702a6 0x1d425f895501ca 0xef4059806901e2 0xb40c640ed81da) (w 0x5f4222888c81e3 0x1a4447874f0a7e 0x100208ac4130dea 0x4ce2bf857b0832)) (q (w 0x106c348811509ae 0x39436e810101f6 0x62c14e814b02a6 0x150411886cc822b) (w 0x2f426b857b0c86 0x32dc16d801d07a6 0x9840c5811508a2 0x53c07286dd122a))) (q (q (w 0xb4092829d0296 0x3c407680b309c2 0x120428b401d80d2 0x2f642c84130dea) (w 0x7c09a89931ba5 0x4040fa845100f2 0x14fc3ae80bd0836 0x7445b83790f5e)) (q (w 0x3b404e80b302a6 0x13244ae84130d96 0x1a407880e51446 0xb42e98124803b) (w 0x2174379888e803f 0x2a14193809280f3 0x41f086090902 0x13c026852c8003))))) (q (q (q (q (w 0x1bcc3ae88590002 0x104c365869f0a7e 0x25740cf84c71416 0xfac44d404f8992) (w 0x174c0278885024e 0x27413080b30316 0x133c07d810101fe 0x138400e801f00f2)) (q (w 0x1a407880ed013a 0x65c19f89a2803b 0xec4375404f80d2 0x11b42948577150a) (w 0x11ac2338381072a 0xffc27684190602 0xa7426b857f0af6 0x1b7451184130d3e))) (q (q (w 0x4942638a0b01ca 0x4dc0cb8171005a 0x13e03484e1009e 0x13e027833f0abd) (w 0x331203cc7e11089 0x2b43a2833b0c36 0x9840cb80790412 0x1a644ae84130d3e)) (q (w 0x6942d183ff0992 0x3ec00f85d30672 0x133c07980ff0202 0xb4078801d009e) (w 0x274059806909c2 0x76465d401d81da 0x34188830f0616 0xc00e400d832e)))) (q (q (q (w 0x296200fc559003b 0xeb420d86810742 0x66c08080dd01f2 0x12fc4aa84c90d16) (w 0x331c16d404f829e 0x28c06840798ba2 0x139c17782bf10a6 0x173c4ef822d042a)) (q (w 0x4cc26c81f30c4a 0x106c02786b10d22 0x53c0a5819b01f2 0x12fc4aa86dd0a4a) (w 0x7403c810108aa 0xef40728915053a 0x174c0168069003e 0x277c0cd8506809f))) (q (q (w 0x54c45b89b305b6 0x39448a83bd005a 0x174c049c29d00d2 0x236a027c01f009e) (w 0x2124051c31701fa 0x17440458079109a 0x4dc0a782cb08a2 0x12fc4aa80e5122a)) (q (w 0x1b54081874480f3 0xb241ab864508da 0x72c26780fb024a 0x11146e940ad80f2) (w 0xa0c16a816505de 0x18942e78317045a 0x24540cd81010092 0x1a44d988b701ca))))))) (q (q (q (q (q (q (w 0x2f60a987af005a 0x114416d808b0145 0x22dc4d98859017a 0x24540168153029e) (w 0x1a425f895501ca 0x2f60e681068147 0x61427d851310a5 0x394511884d198e)) (q (w 0x3ec04280bd0396 0x133c0cf80ff0202 0xb402780ad0146 0x25741de801d0a4a) (w 0x13e034801f0992 0x34ec1158a0d0205 0x255400e81370126 0x109c22d8829097e))) (q (q (w 0x2db414e80c901f6 0x39448a802d077a 0x7c02785d300d2 0xb403c80a2803b) (w 0x72c423407980d2 0xef4027801d00f2 0x2c4542401d803e 0x4dc2f587f312ae)) (q (w 0x1fca027c3bd032e 0x1a7c345804f0396 0xb41de84130992 0x1e60168028809f) (w 0x7400f804f0fed 0x763768003005a 0x7200fc2bb053d 0x7c16c401d8006)))) (q (q (q (w 0x12c0f9808b05b6 0x93c1e9823a803f 0x66c31285cf00a2 0x72c025c0ff0202) (w 0x7c0ce404f877a 0x7e316865f0282 0x13a028c4b50039 0x20543d185250ab2)) (q (w 0x13e01687ed00d2 0x202c02785d11315 0xb402883e2809f 0x5641f84093803a) (w 0x6043f940a3832e 0x24c05180510bd6 0x262a049c01d005a 0x157a051c01d01ce))) (q (q (w 0x133c30782fd031e 0x13c04980a3003a 0xa3c1d9404f8006 0x1182049c29b0156) (w 0x151a051c48d04b6 0x7405c849900a2 0x258c04940ad805a 0x4dc5cb80811b8a)) (q (w 0x740cb84cf08a2 0x2b4034804f0aba 0x29bc17589f08103 0x1d84481844f0156) (w 0x2b404080510fda 0x104c37184c912ba 0x13c2ae802d003a 0x206a034c00300d2))))) (q (q (q (q (w 0x20640a873f00d6 0x72028c051099d 0x12d405c409380c2 0x81a055c01d005a) (w 0x2ac0a082fd01de 0x257403481970126 0x133a049c0030992 0x157c02840ab896a)) (q (w 0xd1a028c0690126 0x132434c8c0708da 0x1443ff87f50fe6 0x157c027801d005a) (w 0x1fca056c0690126 0x2b402887f5066a 0x24c034804f005a 0x21140438854809f))) (q (q (w 0x13e001804e80a3 0x20943b3849108c9 0xd5409b8153027a 0xc40480ab06a6) (w 0xb400e804f0fe2 0x13e2368576803b 0x3552034cbf90f31 0x29944474087853a)) (q (w 0xb6a049c1f30542 0x122a055c29d0546 0x2b62b4863301c2 0x2c625f895509c9) (w 0x1e2205ec2850409 0x743c680c98fc2 0x1d945d486a881a3 0xef43f08cc681bb)))) (q (q (q (w 0x197c37680ab0ab2 0x386068802d097e 0x19d43d281f30155 0x23ec10e803081cf) (w 0xe7452e804e81db 0x2db44c5404f93f6 0x12fc32f802d0156 0x28640d440ef901e)) (q (w 0x197c2b180e7022e 0x2aa078c3bd097e 0x197c016880d1366 0x38407740fd897e) (w 0x295c2bb40e181a2 0x155c07040ef8716 0x2fbc3f0842c81c3 0x1bb404383bd01aa))) (q (q (w 0x2cc06484bf0c02 0x3244ff801d01c2 0xd62083c01d01c2 0x144c238846f01ee) (w 0x2124422885309ae 0x1f840728a23109a 0x38408380b30c8a 0xfb402980ce820f)) (q (w 0x14ac32283ab0ba6 0x135c0fa857f00ca 0x21243d5829d0156 0x12fc32f880b109a) (w 0x7406480e50dba 0x38405981070fc2 0x8d40ad8522819f 0x21ac3d683bd16da)))))) (q (q (q (q (q (w 0x2cc016880f013a 0x38406784c71416 0x156c6aa83bc819f 0xa7425f86010166) (w 0x33e06780e10dda 0x1912070c01d0191 0x137435783eb084a 0x15641de81f309f6)) (q (w 0x212442980f70a26 0x288c29280cf109a 0x7fa083c7e101ca 0x13142ac8a5d113a) (w 0x19ac1758a66822b 0xef466d8b6d0efe 0xb42ac8339067a 0xef2093c84710d6))) (q (q (w 0x4b439185590bc6 0x22a4093811503fa 0x2554083884710e2 0x41e06880cf097e) (w 0x25f429a86610c4d 0x45601681250592 0x2b46d084a917ed 0x25f407681d4815b)) (q (w 0x13e016804f024a 0x132448688550252 0x41c056804e81db 0x2172027c0cf01a2) (w 0x20c2e7826b0126 0x1b44199808f050a 0x1324486802d150a 0x3b402784bf12aa)))) (q (q (q (w 0x2b42ac83bd01a2 0x7f2027c0cf020e 0x2db4335812d098a 0xef4056804f108e) (w 0x41c25f855912aa 0x155c06880cf005a 0x1a5c1bf8c2c809f 0x243409282c909c2)) (q (w 0x13c070802d0992 0xd343b440ad819e 0x33e05687e1067e 0x2274391808300fd) (w 0xec5f3407f877a 0x27fc4fd892511f6 0xcfc0c8807481a3 0xcf466d829301a2))) (q (q (w 0x27442383bd00fe 0xce4067878d101e 0x1fe02780b3003a 0x14451c808f14b9) (w 0x131c4058855108a 0x2b400e80c90fc2 0x18fa047c07f009e 0x62439184c5025a)) (q (w 0x2744238873077a 0x7403f808f0f1a 0x144405404f809e 0x2414620890680a3) (w 0xb4027836c80ff 0x23e51c87f4809f 0x13c41487e11041 0x20c14289e2809f))))) (q (q (q (q (w 0x2763b4870d0ee6 0x15fc1ff8cad0a5d 0x1c82056c0e50dba 0x326398870d063a) (w 0x1e4421f806b0e69 0x29a067c01d0f2e 0x1fe03f8905021a 0x33c2578339067e)) (q (w 0x179411440a7867a 0x3861fd83ae81a3 0x130c053806b084d 0x206c0d985d2814f) (w 0xe340e740d181a2 0x20cc02283af1826 0x29e19f80d1014e 0x6cc397807d04a5))) (q (q (w 0x204345888110a6 0x223203ec4c90406 0x320c108807d0406 0x50c2a485950a76) (w 0x10d409783db0262 0xef4123843f006e 0xd1c19f833d0672 0x19c2ac840709a6)) (q (w 0x29c067802d022a 0x3404055407d809e 0x12fc300865f010e 0xce419e807e814f) (w 0x206c28986e080ff 0x288c01680a7102a 0x283c2d740a781ca 0x174075839908da)))) (q (q (q (w 0x20244128821106e 0xef4070835b06ba 0x1a64067815d014e 0x8ac2a7405d8992) (w 0x16142c0828b00ee 0x218c0d988931b4e 0x2041e0816710a6 0x109c5f7812f07b6)) (q (w 0x1fc2ae840709a6 0x132434584c300ce 0x174085833f005a 0x27ac500405d819e) (w 0x1fe25f89550162 0x176027807d00b9 0x1f66558b890b9d 0x176027843d00b9))) (q (q (w 0x1b8c3cb89c71169 0xfc400e87910826 0x1cd2067c01d0f0e 0x1e5c17182f5087e) (w 0x34600e84130dc6 0xef43ac806100f9 0x3443c385590c56 0x1e443cc80cf0f16)) (q (w 0x22d2067c01d0f06 0x207440a881b0b2e 0x274c1ff834a81a3 0xef40f98cef111e) (w 0x34414e80ab0ab2 0x1b8c25f865f005a 0x33c07286dd0826 0x4c073898a81a3))))))))) (q (q (q (q (q (q (q (q (w 0x197c0688009001e 0xfc4068c0cf097e 0x3442c8804f00ba 0x152068c04f00ba) (w 0x137c4314055828a 0x206a070c81b1136 0x39e05582d905ea 0x33bc40a82e1111d)) (q (w 0x43421380e703e6 0x3c407e8a8701e6 0x130c0168559077a 0x39e25f865f019e) (w 0x4dc641801703a9 0x14ec039833b004a 0x15ac040811f154e 0x26a41e183b715d6))) (q (q (w 0x91c21f80eb086a 0x1bc2698a4b077a 0x1b8c06780670ab2 0x34402780e70826) (w 0x155429d401780ba 0x4c1a9835d0082 0x5c1ab8009001e 0x464387401780ba)) (q (w 0x144c30883e900df 0x1e443cb87930f12 0x33e1f4860680e7 0x1ab2068c1f300fd) (w 0x54491842d019e 0x15406e8bef0a26 0x25f405383bd01aa 0xb403984e1024a)))) (q (q (q (w 0xa3c1de4015803a 0x223c13e812481ab 0x138400a888d1112 0x33c38c4015805a) (w 0x1762067c81d1016 0x60c04a80e105ea 0x1a64261842700aa 0x1bd425f86010992)) (q (w 0x1cc05383bd0826 0x15621f8015003a 0x9ec0bc806b0ae5 0x104c36581830766) (w 0xd1c261843f084e 0x15403384d307b6 0x1ae00e8073002a 0xd1c03580d10779))) (q (q (w 0x5402a80670102 0x1ae21f801d00e6 0x1b6428d8287178d 0x1ca455d82030c72) (w 0x21744268889111e 0x134c1ed806b111a 0x130c2138067068e 0x542638a0b0826)) (q (w 0xbe200ac055087e 0x20dc289853f05ce 0x5441f88331086 0x5c20986cb0dea) (w 0x13c21e805d009e 0x32ac5c4842a802b 0x123c2ad8495077a 0x1ba00bc01d02ba))))) (q (q (q (q (w 0x1e2400b8799054a 0x12fc4aa87930f06 0x2e1436b4017803a 0xebc08c83db0b0a) (w 0x1e2c264868b0f26 0x15600e80170f12 0x1e2402a80c10f31 0x1e4c3c180170f16)) (q (w 0x5e00e84c71416 0x92202ac2430779 0xa2c1de405d84c2 0x1be04d83bc80d7) (w 0x2a2040c2750779 0x9bc1de409b84c2 0x2a614483bc814f 0xef2060c2611495))) (q (q (w 0xd941de40d18a86 0x38612583bc81bb 0xef2073c20f0779 0x98446940ed8436) (w 0x3f6130868281e3 0x28f2083c2610cd5 0x140c1de410d84c2 0x11e02383bc822b)) (q (w 0xef2092c3c50779 0x98444e40998132 0x2d613080b4824f 0xc4a006c00d0779) (w 0x39c0d680ed0212 0xb406a806f074e 0xe9c52480e105fe 0x2f92037c0d500de)))) (q (q (q (w 0xc02740d58076 0x560018014809f 0x10f402740ed8aae 0x5e00b804e8213) (w 0x57424781931645 0x1b5c00a4129809e 0x261c0228718825b 0x202c094880d0dae)) (q (w 0x54264868b102e 0x1412094c04f01da 0x46c03f8137023e 0x57424786d7092a) (w 0x5400b84130dc6 0x46e094804f01da 0x159c1b7851106e1 0x114395803d050a))) (q (q (w 0xa34043884f10be 0x1b2c05581ed025a 0x197c264868b0826 0x5400b84bf0c02) (w 0x46c094804f01da 0x2ae21f804e807b 0x14142ca82030365 0x3ac1e0811f0bae)) (q (w 0x1b8c0338037075e 0x2ac022807f0826 0x46c01e86d7067e 0x13c07680170252) (w 0x21c096403d802a 0x4c40488370b46 0x180401e835706aa 0xf601680ed097e)))))) (q (q (q (q (q (w 0x3ae38c89370d65 0x1b5c07580270929 0x1bd417384ab1016 0x205c29f84130d96) (w 0x5401e881d1036 0x1452075c04f01da 0x1c6406783e90a32 0x13dc264868b00de)) (q (w 0x206c07688171016 0x80a067c015007a 0x33c479822f178e 0x1abc32980ab0e7e) (w 0x19241cc863909b6 0xb9c25580eb101a 0x205c40d880b0a7e 0x104c37a86cb103a))) (q (q (w 0xf427b84c71416 0x33e0768015002e 0x225421f80710955 0x180436b80871126) (w 0x3b400a803d097e 0x79a043c0cf009e 0x9a417581a909ea 0xa14041892b026e)) (q (w 0x1fc39580c10a0a 0x21e442784bf12aa 0x103a075c0ed007a 0x12dc20683810a36) (w 0x1c4236846105f2 0x2254075829b092a 0x104c37a87c11126 0x5c02180cf007a)))) (q (q (q (w 0x13c00a86d701da 0xe6c27840eb810e 0xd8c2de824d09d6 0x13541a085230a5e) (w 0x282c14d80c100f6 0x122c021803d098e 0x7bc0f8823513fe 0x3b400b80eb0162)) (q (w 0x13c00a86d7019e 0x134405140b1810e 0x9a424a89fb00ee 0xecc2b5827b0182) (w 0x1b5c07582350162 0xf425f89550086 0x13c0768015002e 0x1412021c087019e))) (q (q (w 0xf0c03f802f026e 0x4b4067812f00c2 0x21c03384d310f2 0x3b400a80170086) (w 0x103c206402f809e 0xbc28c851b1456 0x1d4403882f90406 0x224c42f88950156)) (q (w 0xf420986f50f82 0x4ba017c04301da 0x1d409b80b5004a 0x19c1a3402580c2) (w 0x9ec47380830192 0x2ac01280510766 0x21c021812d005e 0x1bd42638017019e))))) (q (q (q (q (w 0x255426486990826 0x13c07684bf0c02 0x117a00ac03d002a 0xd5c29f82e70956) (w 0x210c41f835f06aa 0xf400a8837002f 0x3b420986cb0dea 0xb41f140158212)) (q (w 0x178c0228716804b 0x144c3f8898b0fe6 0x5401688030ffa 0x1fc41f8402f809e) (w 0xb400a804f004a 0xf431587f4807b 0x1fb4012802f100a 0x5402780b90ec2))) (q (q (w 0x1dc070402f805a 0x1fd4035862f068a 0x1fcc0858b1507d2 0x1a2c037833d0e2e) (w 0x1e0426480250672 0x13c00a802d003a 0x760178267005e 0x20143038c551435)) (q (w 0x1ff40278513003a 0x104c37a87ff1006 0x42400a802d005e 0x1fd40a482dc803b) (w 0xf62ab801c805f 0xf6c14280830c61 0xe6402283af0e2e 0x33543f980790fea)))) (q (q (q (w 0x1ffc00e87f10dae 0x54016803d004a 0x11b424a4043809e 0x1fc415281f70e2e) (w 0x1fcc017802d0ffe 0x1fb40128043100a 0x7402780b90ec2 0xb400a803d0ffe)) (q (w 0x197c1c182d4802b 0x217a00ec4bf096e 0x8458b40259456 0xbe04788048043) (w 0xf63c988df0e55 0x211c3b487e510a9 0x11618a80148087 0x11fa027c3310029))) (q (q (w 0x14654283d10272 0x226a030c32f0029 0x452037c88d08c6 0x1f340284071836a) (w 0x1bdc27588050f32 0x1b3423183630a5e 0x18b4209869f09ae 0x132c36186b9097e)) (q (w 0x61c426405181ee 0x1460288075911e 0x144038c07116ad 0x6c4030809500de) (w 0x1be00a822b0166 0x114406380530471 0x93c01a8077033e 0x12240f6802304f6))))))) (q (q (q (q (q (q (w 0x144c36f86f714a6 0x18b420986cb09ae 0x11426586b9097e 0x52011c05100ea) (w 0x3764542403580e2 0x25401a802310a6 0x1a7c05981b100c2 0x262c027806f0826)) (q (w 0x360dc800c8047 0x14bc1ca832508d1 0x223c54284d708da 0x8ac209869f10aa) (w 0x61c3b94035802a 0xd4028c463109a 0x2cc02780610456 0x4ac4c581b1001a))) (q (q (w 0x215201ac0450046 0x14602880538fc2 0xca406885750751 0x1d5a037c0150656) (w 0x215407d8389016e 0x3fc0004071900a 0x6c3b0876f0003 0x1fcc424800080eb)) (q (w 0x600d8075030e 0x1d741f68a130ee5 0x724026853f0002 0x104c365869f00a2) (w 0x4dc0cf84cf00e2 0xd4030804f00de 0x4ac05981b1001a 0x8c4c584bf0c5a)))) (q (q (q (w 0x118c3cc4001808a 0x6e1958014801b 0x52011c23f0029 0x15400a4035848a) (w 0x1460bb8014809b 0x5202ac1750029 0x5cc00a407182d2 0x1e60b7801480eb)) (q (w 0x5203fc3230029 0x5ac00a408782be 0x28e1948014811f 0x52055c0df0029) (w 0xc8400a40b1865a 0x3064b38014816f 0x52063c96f0029 0x1c1c00a40c982c6))) (q (q (w 0x37e2b28014819f 0x2ed2068c0d10029 0x22c400a40e1808a 0x3b6617801481d7) (w 0x5207bcc9f0029 0x327400a4109854e 0x456022829e8217 0x5208dc4110029)) (q (w 0x3c400a411f8552 0x4a664b801481e3 0x52095c17b0029 0x36c00a412d8862) (w 0x3f607e801481b7 0x52098c64b0029 0x11c00a41338a62 0x4960928014808f))))) (q (q (q (q (w 0x94204cc0990029 0x1140624135808a 0x27e04f8014818b 0x12a00ac1bf0029) (w 0x11400f404b808a 0x116164868c803f 0x4e6164897700c9 0x111409d87e10085)) (q (w 0x11409c813700e2 0x44c584e10052 0x60168003009e 0x1f744028c910af1) (w 0x1ee05b807a8273 0x6c2017cb4d005d 0x32c09a40b79316 0x4d66f786d28197))) (q (q (w 0x21940c380610ed5 0x37bc206413b908a 0x14c51c847307ca 0x262c20986f50276) (w 0x2dc0018001009e 0x9c426b80ca8003 0x132c361888f112a 0x14e25f862d0442)) (q (w 0x47c06382dd0859 0x2de0478079026e 0x492000c0990001 0x1ba065c04d17a6) (w 0x1be06880cb1316 0x18e247806308d1 0xf4397827d0e61 0xdc28e808901aa)))) (q (q (q (w 0x29c00d8007167a 0x4d403984990102 0x257436e80630272 0x132407283ff080a) (w 0x8ac02680ab0752 0x34403780050266 0x9c2c440078002 0x1e0038001004f)) (q (w 0x25740ce86470091 0x343c9403d8992 0x118c42f400d8f22 0x14a031c85d10ca) (w 0x2cf404684830402 0x6c04a83730c8e 0x13244ae80ab00c2 0x262c1158063001a))) (q (q (w 0x262c115804f026a 0x1d82006c0a7000e 0x25740ce803d0a3a 0x39c1a2403d8992) (w 0x4cc00d801080a7 0x14e02980a900d6 0x2840088b450079 0x344099801b00c2)) (q (w 0x4602980770162 0x1cc00880050265 0x44c5800d009e 0x13c03d400d800e) (w 0x134270800d0036 0xf625a84488023 0x1d844028a9f0fe5 0xf43fa804d8ffe)))))) (q (q (q (q (q (w 0x2c40958b3d006e 0x28c14b801b00c2 0x13201ec4c90d32 0xf2026c7f50172) (w 0x6c064800101ba 0x262c02780730146 0x4402380070002 0x1c4c4014007801a)) (q (w 0x4dc00084cf096a 0x1cc003804f1316 0x364c5804f0002 0x14403889ab0775) (w 0x1c006898b09c2 0x13c25a804c8023 0x132434c8001099e 0x262c0088007026e))) (q (q (w 0xffc03f85de807b 0x1e243c5845908ba 0x1a64270800d007a 0x1c09b80110992) (w 0x421e80031316 0x636b802d0132 0x1fd43b0813f05b9 0x1e043ff88050fe6)) (q (w 0x1a2c1ea8846800f 0xa82006c4c90aee 0x2941368cab1146 0x4626589351712) (w 0xf64d9809316d9 0x179c32288ef0a55 0x26c53b8be4808f 0x11c17b89d8809b)))) (q (q (q (w 0x2e4c09740338066 0xec0198be50242 0x14e401a804100c2 0x13c0088b450526) (w 0x8c1b980010456 0x14030804c8067 0xdcc00882930066 0x8ac00080350046)) (q (w 0x42019c00104ce 0x401183731bbe 0x413380330456 0x15d406c8b708023) (w 0x4409980a3000a 0x8e53980b28023 0x3e4228804b033d 0x132c49a84c912ba))) (q (q (w 0x4600d80108067 0xd6265893504d1 0xee6ef80b11989 0xec03688b510a5) (w 0x72c00d884d0e3e 0x25744d884130dc6 0x400881370992 0x42c08c807c8023)) (q (w 0x400887910f02 0x11e082878c8023 0x155c008c04f0021 0x37c00d82fe8097) (w 0x184011404d81fa 0x13425a84130dea 0x15840cf81370b26 0x114407d84c912ba))))) (q (q (q (q (w 0x4008804f0096 0xee00d803a8047 0x40118b890122 0xf7c1cd83d48047) (w 0x166c2cc85f709ce 0x9fc16980ad06ea 0xffc01a826d0506 0x40c06f89770456)) (q (w 0x3e4264868b01fa 0x14600084bf12aa 0x1d5c02884b500bd 0x3fc44a88851136) (w 0x1cba028c10101f6 0xb4c4e988710536 0x8ac1ff826d1146 0x3f408180df12ee))) (q (q (w 0x39436e84bf12aa 0x14e07d84270002 0x8dc1ea84770225 0x333c43388570b96) (w 0x12d40598871055a 0x1bd434587e100a6 0x12fc4aa80f90826 0x4dc228810101fe)) (q (w 0x4264895d033e 0x67c09b845100a2 0x2ffa028c4c912ba 0x21546f7805380da) (w 0x14620986f500a2 0x37bc20986f500a5 0x8c028809110aa 0x8e000804b009e)))) (q (q (q (w 0x261c52c80470e1d 0x1e4c000878b08b2 0x1c3c65586b280a3 0xe2c038858680a7) (w 0x144023804d0986 0x1e2402984c90d16 0x164c00087930f32 0x4a2008c011009e)) (q (w 0xe2c52c8587072a 0x1a2c02880470986 0x1e643c480530992 0x12ec23680010f26) (w 0x12c3c98011138e 0x46011804f0f32 0x130c1c580610b0d 0x445c4804f008e))) (q (q (w 0xb410f80010046 0x74409940118006 0x2e1be800a8047 0x4cc15a81e500b9) (w 0x61c216404b81e2 0x1e4070811f1246 0x4c4011404d811e 0x1d4005405d8022)) (q (w 0x4ca005c11d011e 0x27e4011405b80b6 0x8e016801101be 0x15dc01e8107108d) (w 0x132448686d10416 0xf652e84bf12aa 0x8e00880eb0045 0x13c01881270069)))))))) (q (q (q (q (q (w 0x4cc1158061012e 0x1408e81af00ee 0xb400880230002 0x14027804c800b) (w 0x13c01e40238022 0x2c03a8001010e 0x8c10e802d000a 0x16c02540058022)) (q (w 0x1600180048017 0xac01680eb00b9 0x8e00881a90356 0xb400081170015) (w 0x8c00881a90356 0x1ab405b89228017 0x12011c08f00f2 0x80408d402b887a))) (q (q (w 0x21c03c80c71246 0xac027800b011e 0xc6008821d0022 0x25ac0ee83130b81) (w 0x2c04780790002 0xc40158011005a 0xac03a85628057 0x12005c0110016)) (q (w 0x2002c00b087e 0x4607d800b8ba2 0xdac31b80db1601 0x2e28e800a8057) (w 0x1e01480b9000d 0x2e43fa8d6b0ec1 0x98c51040318052 0x10404f40358a5a)))) (q (q (q (w 0x3ac1b580f7023a 0x1fda020c0750592 0x148431b402f805e 0x9a025c07508ae) (w 0x16344354027800a 0x1360008791109a 0x9ec05883870175 0x434492826b159a)) (q (w 0x18a435a8935060a 0x3ec00f81410d56 0x16e00081f3000a 0x16c213858d0e89) (w 0x4dc02a846d0216 0x89436a83c7077e 0x3dc026844100ca 0x42ab82c90212))) (q (q (w 0x7c4264055800a 0x400284bf0ba2 0x16e07d8557003f 0x16c02ec0ef0f19) (w 0xca02dc04f00aa 0xce3a2874f0122 0x13c02a805d00b6 0x15600085570a4a)) (q (w 0x154017c029005d 0x156002804f005a 0xcc02dc0fb003d 0xce2ab80010a4a) (w 0x1e443cb837b0f19 0x155c01987350f12 0xb4002802f00aa 0x141f8402f809e))))) (q (q (q (q (w 0x1e44023807c8067 0x72a02ac00100b6 0x2e43fa8761027e 0xcc02a87810fe6) (w 0x155c0168001006e 0x1da2017c02f0986 0x4dc0388141019a 0xbc01680050056)) (q (w 0x1c7a019c04f10aa 0x442280bd0076 0x3ec423803310aa 0x10f4017804f109e) (w 0x1cdc01040118022 0x14fc21380338002 0x443a287570ea2 0x4627b802f009e))) (q (q (w 0xac038810f0eb1 0x1e643c98005005a 0xee3c4802f009e 0x1afc2fe803500a1) (w 0x274434f86a512fe 0x401d878b08b2 0xbc02787990f26 0x1e3201ac78907ca)) (q (w 0x13c0348035087a 0x840004035805e 0x10f43fb40218f3e 0x1ffc29f80210077) (w 0xd400887f3100a 0xbc027802d09ee 0xac03f83ba8023 0x3ec071402b805a)))) (q (w 0x13c016802b0ba2 0x400884e1000a 0x1d12015c43d005e 0x46008802b00b6) (w 0xb41a7802d01e9 0x443f9873d0076 0x42a008c005005a 0x8c011087a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589294),(1,33),(2,1589363),(3,76170960725358116397269046),(5,68009235374614068144111647),(6,8264555720173028638734),(8,1121502970447593504),(10,123155973808224),(11,14021182959237241266283),(12,8701401337294232373236341236031513),(13,181),(14,8338473319547550490662),(15,8486376002472821121046),(16,3935238105927484642944452684677151),(17,1135035759629394054),(18,9298212975319655989341),(19,123709756555418),(20,120408737988662),(22,183),(23,1058452575664406560),(24,37388229089518091684599863459746930702),(25,3935163829525127520127957260820504),(27,15100739608),(30,5111736740246181720337435821727776),(31,126454106054770),(32,129207314407538),(33,1135030261869297696),(34,1135043460707606642),(35,873785198860042270),(36,8043600154838469697559),(37,128657558593650),(38,569520125997793112557144031264),(39,253),(41,47757883100079863347142686),(43,15101091960),(45,8486376002472821121049),(48,157),(51,14832844914),(58,14698143899),(63,1466523),(76,1302574),(78,91282385585819119482429468),(87,76171477094560799264915570),(88,173),(89,15705309290),(90,716157012812054575),(95,37782879876060487411433486),(96,10671562899),(97,91282385865063193073369135),(98,3189387694595781412026389978047633681159471119),(103,120410617757835),(105,794703),(107,1116976275706552375),(114,420),(116,74962034874184199735730190),(118,16645005524),(122,450639494108667310295430193177),(123,129207314825355),(124,166029410197518),(126,128657558495279),(129,13691797657),(138,4206091864025759563782),(145,136902285377694),(149,8043591158639566766236),(150,129204562944139),(166,53331615809553),(176,8634085152665811779610),(229,355810211233259546),(234,124804368777350),(241,614087779435048035776272326681),(251,8389484636),(307,15705358383),(355,1597494),(356,14698569842),(372,134154512908402),(399,1053963273782313099),(419,123709823664273),(450,2028481148238765635681188743208983),(494,2914833287466285522969),(517,202317387923504),(521,413),(547,226513422065768),(552,17594266599438),(574,30790016974870),(611,416),(612,428),(613,424),(615,17594266632214),(624,15705358563),(654,1013393482733314071),(665,995408227322675336),(699,53332488618016),(706,12322906976431257542670),(718,8301854575173032886406),(725,126039814907800406823944218),(743,463901001410535438),(766,3481969),(802,6510313504),(813,126037084298727963754733594),(836,3481935),(851,120406120915058),(858,193520556802080),(859,66526963695648),(864,716152614362857526),(872,1135030266030686301),(874,1058466873409683661),(876,68726658039856),(887,1072103831903888079218748375054),(959,8121016376),(1010,68725986557981),(1110,66527366348848),(1154,10671571097),(1155,10671562894),(1162,3449143),(1178,3481903),(1195,819741997224288271),(1197,3416445),(1198,3514655),(1211,120410617782426),(1225,1612355193964904486),(1230,8265123215508995563547),(1252,193520556695584),(1255,8389558379),(1267,13208332681418425950255),(1297,3449191),(1326,15033565265),(1373,226507516346448),(1401,127007687123079),(1442,11342651537),(1476,86871082655759),(1556,87421443252359),(1579,1135043460975263849),(1601,124806650757288),(1756,79170072092719),(1783,138554169466958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576101 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1d5c3a4853f0065 0x405984f707ba 0x312015c02f009e 0x133c3f2861312ba) (w 0x104c264801908a2 0x35c42a884701f6 0xac42487ab0e8a 0x273a00cc011009e)) (q (w 0x22c04281150b42 0x215423e8451099e 0x2c42980d7109e 0xbc02780190a3a) (w 0x2e00280110002 0x14fc01080310fed 0x255c3f988050ffe 0xbc027802d0016))) (q (q (w 0x2e00284f70002 0x14c34f89c9008d 0x1e243c987990826 0x4017804f0016) (w 0x1d241c280488017 0x3ec07c80450e96 0x14265801f126a 0x4048802d09c2)) (q (w 0x6428e801e8033 0x1fd407a87f68033 0x6439e8029000e 0x2c017804f000a) (w 0x1fca003c02d0022 0x2c003874500b6 0xbd400e4007805a 0x1e043c8879703e6)))) (q (q (q (w 0x2c27080070e6a 0x14000802f0022 0x5401e4007805a 0x1a7c368802d0d6a) (w 0x10402785570826 0x1c00280610002 0x46002804a8017 0x5603086d10c89)) (q (w 0x1b4400a81f710e5 0x1c030804f0022 0x9a005c00b0166 0xbd4074401180ea) (w 0xba414b847d01ae 0x6ac079842f00ee 0x134c1ed80370352 0xa1436c401580ce))) (q (q (w 0x102a00cc8650e42 0x642c28def1b72 0xffc03b85ab004a 0x1fc08e82e9035a) (w 0x3b400a81370046 0x134c21a83db009e 0x155c0088067068e 0x1b2c26380610002)) (q (w 0x1426586890826 0x78c23e4011887a 0x3cc096829705b6 0x245401681a9016a) (w 0x315c55d401581ca 0x4dc03f865b1136 0x27406183db002a 0x13c033834709a6))))) (q (q (q (q (w 0x18401680010082 0x24d42638413006e 0x4421e80050996 0x661338000802b) (w 0x1c0058011002a 0x13c05f8804800f 0x1c5c1ed82850106 0x1fd4033834709a6)) (q (w 0x155c3ff80010052 0xb4002800b0fe6 0x144c2234011800e 0x1ff403384d30826) (w 0x1c014843d1006 0xb4008800b000a 0x2e22280078006 0x4600186450e45))) (q (q (w 0x2d14058801b1905 0x13c0058045000e 0xe540064015800a 0x75418f80cf08da) (w 0xc164804515e6 0x155c07e804f000e 0x5452e80011712 0x1b52006c00b000a)) (q (w 0x1a9c01c81030a66 0xb2401f80f7015e 0x1c006804f000a 0x3400c40158016) (w 0x1af44f34015802a 0x10cc09b836f0dde 0x40c26a811112ee 0x13402280af03e6)))) (q (q (q (w 0xa4164803f01ee 0x13c00380050006 0x2c00080151712 0x11200ac02d001a) (w 0x1400684e10016 0x4aa005c04f002a 0x1c5a2801b0162 0xf2006c0610016)) (q (w 0x56000804f005a 0x1e34423899d0395 0x440a680428033 0x3403086d10032) (w 0xc027800b0002 0x1c03a89048003 0x1114057400b8002 0x14483890500b2))) (q (q (w 0x13c0038c290182 0x15dc0b040058002 0x13c00586d10aae 0x241409b8a5d00c2) (w 0x540008007000a 0xc002800b00c2 0x24000c007087e 0x1e1aa8000800b)) (q (w 0x2004c3510001 0x4c000400b801e 0x48c35b883e801b 0x41f282d10006) (w 0x44108829058e 0x342ce84328007 0xb440048007000a 0xe0008003058e)))))) (q (q (w 0x256c2fe804f002d 0x15c2da84c70996 0x1e0008557106e 0x208400080d31051) (w 0x1e00380098002 0x3e1a282eb0efd 0x9ec2e783cf1159 0x208402b8993001e)) (q (w 0x7cc0728a230012 0x1b0400080071066 0x34002800b0006 0x30132) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h55 h56 h59 h61 h80 h94 h95 h96 h103 h107 h108 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576101 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4047,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,(R Z2086 u43 43),Z3339⟩,⟨⟨Z309,Z4149,Z309,Z309⟩,Z1188,Z2343,Z3670⟩,⟨Z529,(R u96 Z1425 96),(R u119 Z2621 119),Z3882⟩,⟨Z669,Z1799,Z2946,Z3964⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4080 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1007 82),(R u98 Z2148 98),Z3458⟩,⟨(R Z348 u103 103),Z1262,Z2369,Z3759⟩,⟨(R u107 Z558 107),(R u94 Z1478 94),(R Z2696 u120 120),Z3908⟩,⟨(R Z749 u31 31),Z1877,Z2978,Z3984⟩⟩,⟨⟨⟨Z186,Z4101,Z186,Z186⟩,Z1063,(R u108 (R u107 Z2257 107) 108),Z3524⟩,⟨(R Z405 u80 80),(R Z1311 u30 30),(R u63 Z2402 63),Z3803⟩,⟨Z624,(R u94 Z1551 94),(R u56 Z2757 56),Z3926⟩,⟨Z792,(R u98 Z1943 98),(R u108 Z3111 108),Z4007⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4130,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1129,Z2309,Z3589⟩,⟨(R u65 Z452 65),Z1381,Z2537,Z3854⟩,⟨Z648,(R u98 Z1735 98),(R u56 Z2872 56),Z3944⟩,⟨(R u82 Z907 82),Z2016,(R u63 Z3267 63),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,Z963,Z2096,Z3385⟩,⟨⟨Z316,Z4153,Z316,Z316⟩,(R u96 Z1210 96),Z2349,Z3684⟩,⟨Z543,(R u96 Z1432 96),(R u119 Z2633 119),Z3886⟩,⟨(R Z695 u30 30),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),(R u108 (R u98 Z2158 98) 108),Z3464⟩,⟨(R Z352 u103 103),Z1273,Z2375,Z3763⟩,⟨Z573,(R (R Z1499 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z1901 u103 103),Z2995,Z3992⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4106 u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1072,(R u108 Z2262 108),Z3540⟩,⟨(R u1 Z420 1),(R u94 (R u82 Z1325 82) 94),(R Z2457 u44 44),Z3813⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),Z2787,Z3931⟩,⟨(R u18 (R u1 Z836 1) 18),Z1955,Z3177,Z4013⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4134,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3595⟩,⟨Z472,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z654,(R u98 Z1740 98),(R u56 Z2877 56),(R Z3949 u103 103)⟩,⟨(R u82 Z914 82),(R u56 Z2021 56),Z3317,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z2109,Z3399⟩,⟨⟨Z320,Z4159,Z320,Z320⟩,(R u96 Z1222 96),Z2359,Z3706⟩,⟨(R u107 Z547 107),(R u96 Z1439 96),Z2647,Z3898⟩,⟨(R u94 Z714 94),(R u108 (R u98 Z1839 98) 108),(R Z2963 u125 125),Z3975⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1032,(R u108 (R u107 Z2205 107) 108),Z3491⟩,⟨Z383,Z1282,Z2379,Z3774⟩,⟨(R u108 Z600 108),(R u96 (R u94 Z1530 94) 96),(R u119 Z2727 119),Z3917⟩,⟨Z778,(R u34 Z1917 34),Z3016,Z3998⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4111 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R u108 Z2269 108),Z3560⟩,⟨(R u65 Z434 65),Z1341,(R u108 Z2472 108),Z3829⟩,⟨Z633,(R u98 (R u65 Z1689 65) 98),(R Z2801 u120 120),Z3935⟩,⟨(R u82 (R u65 Z862 65) 82),Z1971,(R (R Z3201 u30 30) u61 61),Z4017⟩⟩,⟨⟨⟨Z287,Z4139,Z287,Z287⟩,(R u119 Z1162 119),Z2331,Z3632⟩,⟨(R Z510 u66 66),Z1402,(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨Z659,Z1752,(R u56 (R Z2883 u55 55) 56),Z3954⟩,⟨Z934,(R u56 Z2031 56),Z3324,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4062,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z997 82),(R u34 Z2125 34),Z3437⟩,⟨⟨Z332,Z4166,Z332,Z332⟩,Z1236,Z2364,Z3739⟩,⟨(R u107 Z554 107),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u56 Z2664 56),Z3902⟩,⟨Z725,Z1866,Z2968,Z3980⟩⟩,⟨⟨⟨Z172,Z4097,Z172,Z172⟩,Z1044,(R u108 (R u107 Z2253 107) 108),Z3498⟩,⟨(R Z401 u80 80),Z1288,(R u63 Z2390 63),Z3789⟩,⟨Z619,(R u96 (R u94 Z1539 94) 96),(R u119 Z2742 119),Z3921⟩,⟨Z784,(R u98 Z1936 98),(R (R Z3092 u44 44) u59 59),Z4003⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4125,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u94 (R u82 Z1113 82) 94),(R Z2297 u61 61),Z3575⟩,⟨(R u65 Z446 65),(R (R Z1366 u31 31) u59 59),Z2511,Z3833⟩,⟨Z643,(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2847 119) 127),Z3940⟩,⟨(R u82 Z901 82),(R Z1984 u55 55),(R u63 Z3235 63),(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z305,Z4143,Z305,Z305⟩,(R Z1176 u95 95),Z2337,Z3644⟩,⟨Z517,Z1414,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z665,(R u107 Z1780 107),(R (R Z2933 u59 59) u61 61),Z3959⟩,⟨Z940,(R (R Z2060 u103 103) u120 120),Z3331,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4048,(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,(R Z2088 u43 43),Z3341⟩,⟨⟨Z310,Z4150,Z310,Z310⟩,(R u56 Z1189 56),Z2344,Z3680⟩,⟨Z539,(R u96 Z1426 96),(R u119 Z2627 119),Z3883⟩,⟨Z671,(R u34 Z1802 34),Z2947,Z3965⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1008 82),(R u98 Z2151 98),Z3460⟩,⟨(R Z349 u103 103),Z1265,Z2370,Z3760⟩,⟨Z559,(R u94 Z1479 94),(R Z2699 u120 120),Z3909⟩,⟨(R Z750 u31 31),Z1886,Z2990,Z3985⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4102,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1064,(R u108 (R u107 Z2258 107) 108),Z3536⟩,⟨Z406,(R u82 Z1316 82),Z2435,Z3806⟩,⟨Z625,(R u96 (R u94 Z1643 94) 96),(R u56 Z2767 56),Z3927⟩,⟨Z795,(R u98 Z1944 98),(R u108 Z3113 108),Z4008⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4131,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1132,(R (R Z2323 u111 111) u125 125),Z3591⟩,⟨Z459,(R (R Z1389 u95 95) u123 123),Z2538,Z3858⟩,⟨Z651,(R u98 Z1736 98),(R u56 Z2873 56),Z3945⟩,⟨(R u82 Z909 82),(R u56 Z2017 56),(R u63 (R u56 Z3269 56) 63),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4053 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,Z964,(R u107 Z2102 107),Z3392⟩,⟨⟨Z317,Z4155,Z317,Z317⟩,(R u96 Z1213 96),Z2356,Z3686⟩,⟨Z544,(R u96 Z1433 96),Z2636,Z3895⟩,⟨(R u94 Z703 94),(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,(R u98 Z2160 98),Z3465⟩,⟨Z353,Z1274,Z2376,Z3764⟩,⟨(R Z588 u44 44),(R u96 (R u94 Z1527 94) 96),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1905,Z2997,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4107 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1074,(R u108 Z2266 108),Z3542⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),(R Z2458 u44 44),Z3826⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),Z2788,Z3932⟩,⟨(R u18 (R u1 Z838 1) 18),Z1959,(R Z3198 u61 61),Z4014⟩⟩,⟨⟨⟨Z275,Z4135,Z275,Z275⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z486,Z1394,(R u34 (R u18 Z2560 18) 34),Z3862⟩,⟨Z656,(R u98 Z1742 98),(R u56 Z2878 56),Z3951⟩,⟨(R u82 (R Z916 u66 66) 82),(R u56 Z2025 56),Z3318,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z972 18),Z2115,Z3432⟩,⟨⟨Z323,Z4160,Z323,Z323⟩,(R u96 Z1225 96),Z2361,Z3733⟩,⟨(R u107 Z548 107),Z1444,(R u56 Z2652 56),Z3899⟩,⟨(R u94 Z717 94),(R u108 (R u98 Z1840 98) 108),(R (R Z2964 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4092,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1037,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3493⟩,⟨Z385,Z1283,Z2380,Z3784⟩,⟨(R u108 Z611 108),(R u94 Z1535 94),Z2736,Z3918⟩,⟨Z779,(R u34 Z1922 34),Z3017,Z3999⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4112 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),(R u108 Z2275 108),Z3566⟩,⟨(R u65 Z437 65),Z1355,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3830⟩,⟨Z634,(R u98 (R u65 Z1692 65) 98),(R Z2802 u120 120),Z3937⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1979 u55 55),(R u94 Z3222 94),Z4018⟩⟩,⟨⟨⟨Z288,Z4140,Z288,Z288⟩,(R u119 Z1165 119),Z2332,Z3633⟩,⟨Z512,Z1403,(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨Z660,Z1765,(R u56 (R Z2884 u55 55) 56),Z3955⟩,⟨Z935,Z2052,Z3325,(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4063,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),(R u34 Z2134 34),Z3439⟩,⟨⟨Z334,Z4167,Z334,Z334⟩,Z1247,Z2365,Z3741⟩,⟨Z555,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u56 Z2665 56),Z3904⟩,⟨Z735,Z1868,Z2969,Z3981⟩⟩,⟨⟨⟨Z173,Z4098,Z173,Z173⟩,Z1048,(R u108 (R u107 Z2254 107) 108),Z3500⟩,⟨Z402,(R u18 Z1290 18),(R u63 Z2392 63),Z3791⟩,⟨Z620,(R u96 (R u94 Z1540 94) 96),(R Z2751 u125 125),Z3922⟩,⟨Z786,(R u98 Z1937 98),(R Z3093 u59 59),Z4004⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4126,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),(R Z2299 u61 61),Z3577⟩,⟨(R u65 Z447 65),(R (R Z1367 u31 31) u59 59),Z2512,Z3835⟩,⟨Z645,(R u98 Z1730 98),(R u127 (R u119 Z2850 119) 127),Z3941⟩,⟨(R u82 Z902 82),Z2011,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4024⟩⟩,⟨⟨⟨Z306,Z4144,Z306,Z306⟩,Z1182,Z2339,Z3649⟩,⟨Z518,(R u96 Z1421 96),(R (R Z2616 u55 55) u59 59),Z3879⟩,⟨Z666,(R u107 Z1781 107),(R (R Z2934 u59 59) u61 61),Z3960⟩,⟨Z941,(R (R Z2061 u103 103) u120 120),Z3333,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,(R u107 Z2091 107),Z3372⟩,⟨⟨Z314,Z4151,Z314,Z314⟩,(R u56 Z1192 56),Z2345,Z3682⟩,⟨Z541,(R u96 Z1427 96),Z2630,Z3884⟩,⟨Z676,(R u34 Z1812 34),Z2948,Z3967⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4084,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1009 82),(R u108 (R u98 Z2154 98) 108),Z3462⟩,⟨(R Z350 u103 103),Z1267,Z2371,Z3761⟩,⟨Z565,(R u94 Z1481 94),Z2700,Z3910⟩,⟨Z761,Z1887,Z2991,Z3986⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4104 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1069,(R u108 (R u107 Z2259 107) 108),Z3538⟩,⟨(R u1 Z411 1),(R u94 (R u82 Z1319 82) 94),Z2450,Z3809⟩,⟨Z626,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u56 Z2768 56),(R Z3928 u103 103)⟩,⟨Z830,(R u98 Z1948 98),(R u108 Z3117 108),Z4011⟩⟩,⟨⟨⟨Z244,Z4132,Z244,Z244⟩,Z1141,(R Z2324 u111 111),Z3593⟩,⟨Z460,(R (R Z1390 u95 95) u123 123),Z2539,Z3859⟩,⟨Z652,(R u98 Z1737 98),(R u56 Z2875 56),Z3947⟩,⟨(R u82 Z910 82),(R u56 Z2019 56),(R u63 Z3270 63),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4055,(R u65 Z29 65),(R u65 Z29 65)⟩,Z966,(R u107 Z2103 107),Z3395⟩,⟨⟨Z318,Z4156,Z318,Z318⟩,Z1214,Z2357,Z3688⟩,⟨(R u107 Z545 107),(R u96 Z1437 96),(R u119 Z2639 119),Z3896⟩,⟨Z704,(R u108 (R u98 Z1836 98) 108),(R (R Z2961 u123 123) u125 125),Z3972⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4089,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1025,(R u98 Z2161 98),Z3467⟩,⟨Z377,Z1277,Z2377,Z3765⟩,⟨(R Z590 u44 44),(R u96 (R u94 Z1528 94) 96),(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 Z1910 34),Z2998,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4108 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1076,(R u108 Z2267 108),Z3543⟩,⟨(R u1 Z423 1),(R u94 (R u82 Z1331 82) 94),Z2459,Z3827⟩,⟨Z631,(R u34 (R u1 Z1668 1) 34),Z2789,Z3933⟩,⟨(R u18 (R u1 Z840 1) 18),Z1962,(R (R Z3199 u30 30) u61 61),Z4015⟩⟩,⟨⟨⟨Z276,Z4136,Z276,Z276⟩,(R (R Z1155 u31 31) u55 55),Z2329,Z3613⟩,⟨Z497,Z1397,(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨Z657,(R u98 (R Z1745 u66 66) 98),(R u56 (R Z2880 u55 55) 56),Z3952⟩,⟨Z917,(R u56 Z2028 56),Z3319,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4059,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z981 18),Z2117,Z3433⟩,⟨⟨Z328,Z4161,Z328,Z328⟩,(R Z1231 u120 120),Z2362,Z3735⟩,⟨Z550,Z1447,(R u56 Z2653 56),Z3900⟩,⟨(R Z719 u80 80),Z1852,Z2965,Z3978⟩⟩,⟨⟨⟨Z146,Z4093,Z146,Z146⟩,Z1038,(R u108 (R u107 Z2250 107) 108),Z3495⟩,⟨Z389,Z1285,Z2381,Z3786⟩,⟨(R Z612 u80 80),(R u94 Z1536 94),(R u119 Z2738 119),Z3919⟩,⟨Z781,(R u34 Z1924 34),Z3071,Z4000⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4113 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1095 18),Z2276,Z3572⟩,⟨(R u65 Z440 65),(R (R Z1363 u31 31) u59 59),Z2488,Z3831⟩,⟨Z637,(R u98 (R u65 Z1694 65) 98),(R Z2805 u120 120),Z3938⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1982 u55 55),(R u94 Z3223 94),Z4020⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4141,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u119 Z1171 119),Z2333,Z3639⟩,⟨Z513,Z1404,(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨Z663,(R Z1768 u43 43),Z2912,Z3956⟩,⟨Z937,Z2055,Z3327,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),(R u34 Z2135 34),Z3445⟩,⟨Z340,Z1248,Z2367,Z3756⟩,⟨(R u107 Z556 107),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2681,Z3905⟩,⟨(R Z747 u31 31),Z1872,Z2972,Z3982⟩⟩,⟨⟨⟨Z175,Z4099,Z175,Z175⟩,Z1051,(R u108 (R u107 Z2255 107) 108),Z3505⟩,⟨(R Z403 u80 80),(R u18 Z1297 18),(R u63 Z2396 63),Z3792⟩,⟨Z621,(R u96 (R u94 Z1541 94) 96),Z2753,Z3923⟩,⟨Z788,(R u98 Z1938 98),(R (R Z3094 u44 44) u59 59),Z4005⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4127,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u94 (R u82 Z1119 82) 94),(R Z2300 u61 61),Z3578⟩,⟨(R u65 Z449 65),Z1370,Z2513,Z3837⟩,⟨Z646,(R u98 Z1731 98),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z3942⟩,⟨(R u82 Z903 82),Z2013,(R u63 Z3265 63),Z4025⟩⟩,⟨⟨⟨Z307,Z4147,Z307,Z307⟩,Z1185,Z2341,Z3651⟩,⟨Z520,Z1423,(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨Z667,(R u107 Z1792 107),(R (R Z2935 u59 59) u61 61),Z3962⟩,⟨Z948,(R (R Z2062 u103 103) u120 120),Z3335,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R u107 Z2093 107),Z3375⟩,⟨⟨Z315,Z4152,Z315,Z315⟩,(R u56 Z1198 56),Z2348,Z3683⟩,⟨(R u107 Z542 107),Z1429,(R u119 Z2632 119),Z3885⟩,⟨(R Z694 u30 30),(R u108 (R u98 Z1827 98) 108),Z2958,Z3968⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1010 82),(R u108 (R u98 Z2157 98) 108),Z3463⟩,⟨(R Z351 u103 103),Z1268,Z2374,Z3762⟩,⟨Z571,Z1490,Z2710,Z3911⟩,⟨(R (R Z771 u80 80) u95 95),Z1898,Z2992,Z3990⟩⟩,⟨⟨⟨Z194,(R Z4105 u103 103),Z194,Z194⟩,Z1070,(R u108 Z2261 108),Z3539⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),(R Z2456 u44 44),Z3810⟩,⟨Z627,Z1659,Z2778,Z3930⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨Z247,Z4133,Z247,Z247⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3594⟩,⟨Z471,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨Z653,(R u98 Z1739 98),(R u56 Z2876 56),Z3948⟩,⟨(R u82 Z912 82),Z2020,(R u63 (R u56 Z3272 56) 63),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4056,(R u65 Z30 65),(R u65 Z30 65)⟩,Z967,(R u107 Z2106 107),Z3397⟩,⟨⟨Z319,Z4157,Z319,Z319⟩,(R u96 Z1216 96),Z2358,Z3697⟩,⟨Z546,(R u96 Z1438 96),(R Z2644 u123 123),Z3897⟩,⟨(R u94 Z707 94),(R u98 Z1838 98),(R Z2962 u123 123),Z3974⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4090,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1027,(R u108 (R u107 Z2200 107) 108),Z3488⟩,⟨Z378,Z1280,Z2378,Z3773⟩,⟨(R u108 Z595 108),(R u96 (R u94 Z1529 94) 96),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1916 34),Z3015,Z3997⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4109 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),(R u108 Z2268 108),Z3559⟩,⟨(R u1 Z424 1),(R u94 (R u82 Z1332 82) 94),(R Z2460 u44 44),Z3828⟩,⟨Z632,(R u34 (R u1 Z1669 1) 34),Z2799,Z3934⟩,⟨(R u82 (R u65 Z859 65) 82),Z1965,(R (R Z3200 u30 30) u61 61),Z4016⟩⟩,⟨⟨⟨Z282,Z4138,Z282,Z282⟩,(R u119 Z1159 119),Z2330,Z3620⟩,⟨(R Z509 u66 66),Z1398,(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨Z658,Z1746,(R u56 (R Z2881 u55 55) 56),Z3953⟩,⟨Z922,(R u56 Z2030 56),Z3321,Z4036⟩⟩⟩,⟨⟨⟨⟨Z88,Z4060,Z88,Z88⟩,(R u18 Z985 18),(R u34 Z2122 34),Z3434⟩,⟨⟨Z331,Z4165,Z331,Z331⟩,Z1235,Z2363,Z3738⟩,⟨(R u107 Z551 107),Z1464,(R u56 Z2654 56),Z3901⟩,⟨Z724,Z1854,Z2966,Z3979⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,Z1039,(R u108 (R u107 Z2252 107) 108),Z3496⟩,⟨(R Z400 u80 80),Z1286,(R u63 Z2385 63),Z3787⟩,⟨Z618,(R u96 (R u94 Z1538 94) 96),(R u119 Z2739 119),Z3920⟩,⟨Z782,(R u98 Z1932 98),Z3086,Z4002⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4124,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u94 (R u82 Z1107 82) 94),Z2283,Z3574⟩,⟨(R u65 Z443 65),(R (R Z1364 u31 31) u59 59),Z2499,Z3832⟩,⟨Z638,(R u98 (R u65 Z1695 65) 98),(R u127 (R u119 Z2843 119) 127),Z3939⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1983 u55 55),(R (R Z3224 u125 125) u128 128),Z4021⟩⟩,⟨⟨⟨Z300,Z4142,Z300,Z300⟩,(R u119 Z1174 119),Z2335,Z3641⟩,⟨Z515,Z1410,Z2594,Z3874⟩,⟨Z664,(R Z1770 u43 43),Z2922,Z3958⟩,⟨Z938,(R (R Z2058 u103 103) u120 120),Z3328,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4079 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),(R u108 (R u98 Z2145 98) 108),Z3456⟩,⟨Z343,Z1260,Z2368,Z3758⟩,⟨(R u107 Z557 107),(R (R Z1473 u31 31) u61 61),Z2682,(R Z3906 u103 103)⟩,⟨(R Z748 u31 31),Z1875,Z2977,Z3983⟩⟩,⟨⟨⟨Z184,Z4100,Z184,Z184⟩,Z1058,(R u108 (R u107 Z2256 107) 108),Z3506⟩,⟨(R Z404 u80 80),(R u18 Z1303 18),(R u63 Z2398 63),Z3801⟩,⟨Z622,(R u96 (R u94 Z1542 94) 96),(R u56 Z2755 56),Z3924⟩,⟨Z790,(R u98 Z1942 98),(R (R Z3096 u44 44) u59 59),Z4006⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4128,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u94 (R u82 Z1120 82) 94),(R Z2302 u61 61),Z3579⟩,⟨(R u65 Z450 65),Z1375,Z2525,Z3848⟩,⟨Z647,(R u98 Z1732 98),(R u56 Z2871 56),Z3943⟩,⟨(R u82 Z906 82),(R u56 Z2014 56),(R u63 (R u56 Z3266 56) 63),Z4026⟩⟩,⟨⟨⟨Z308,Z4148,Z308,Z308⟩,(R u56 Z1186 56),Z2342,Z3661⟩,⟨Z524,Z1424,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨Z668,(R Z1795 u103 103),(R (R Z2938 u59 59) u61 61),Z3963⟩,⟨Z949,Z2064,Z3337,Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
